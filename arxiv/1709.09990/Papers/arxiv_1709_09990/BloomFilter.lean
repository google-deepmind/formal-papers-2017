module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom C. van der Zanden, Hans L. Bodlaender,
   "Computing Treewidth on the GPU", arXiv:1709.09990, https://arxiv.org/abs/1709.09990.
   Original paper copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.DataStructure.ApproximateMembership.Spec
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_1709_09990.Algorithm

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Bloom Filter Duplicate Elimination and Monte Carlo Soundness

This module formalizes Section 3.2 (`main.tex:160-169`) and the state-list truncation guarantees
of Section 4.2 (`main.tex:231-233`) of Tom C. van der Zanden and Hans L. Bodlaender,
"Computing Treewidth on the GPU" (`arXiv:1709.09990`):

- **Classical Bloom filter (`main.tex:162`)**: `@[ext] structure BloomFilter (m : ℕ)` with bitwise
  array `bits : Fin m → Bool`, insertion, membership query, GPU atomic bitwise-OR union
  (`main.tex:168`), and Kirsch–Mitzenmacher linear double hashing
  `H_i(S) = h₁(S) + i · h₂(S) (mod m)` (`main.tex:164`).
- **Zero false negatives (`main.tex:162`)**: proved directly (`BloomFilter.mem_insertList_of_mem`,
  `BloomFilter.not_mem_of_query_false`) and bridged to `CslibFrontier`'s
  `Cslib.DataStructure.ApproximateMembership.NoFalseNegatives` (`bloomTrace_noFalseNegatives`).
- **Exact false-positive probability analysis (`main.tex:162, 166`)**:
  exact zero-bit probability `(1 - 1/m)^(k*n)` over uniform hash tables, exponential comparison
  `1 - exp(-k*n/m) ≤ 1 - (1 - 1/m)^(k*n)`, conditional false-positive probability
  `(|setBits| / m)^k`, and formal verification that `m / n ≥ 24` and `k = 17` yield
  `(1 - exp(-17 * n / m)) ^ 17 ≤ 1 / 100000` (`main.tex:166`).
- **Monte Carlo one-sided error and capacity truncation (`main.tex:166, 231-233`)**:
  any pruned wavefront (from Bloom-filter false positives or list-capacity caps) can only
  overestimate treewidth (`treewidth_le_of_prunedWavefront_nonempty`,
  `treewidth_le_of_bloomWavefront_nonempty`), recovers exact treewidth whenever at least one
  optimal elimination ordering avoids false positives (`bloomWavefront_exact_of_surviving_order`),
  and preserves exactness/lower bounds under capacity truncation (`main.tex:231-233`).

## Main definitions

- `Papers.arxiv_1709_09990.BloomFilter`, `Papers.arxiv_1709_09990.BloomFilter.insert`,
  `Papers.arxiv_1709_09990.BloomFilter.mem`, `Papers.arxiv_1709_09990.BloomFilter.union`,
  `Papers.arxiv_1709_09990.doubleHash`
- `Papers.arxiv_1709_09990.bloomRunTrace`
- `Papers.arxiv_1709_09990.PrunedWavefrontSeq`,
  `Papers.arxiv_1709_09990.bloomDeduplicate`,
  `Papers.arxiv_1709_09990.bloomWavefront`

## Main results

- `Papers.arxiv_1709_09990.BloomFilter.mem_insertList_of_mem`,
  `Papers.arxiv_1709_09990.BloomFilter.union_ofFinset`,
  `Papers.arxiv_1709_09990.bloomTrace_noFalseNegatives`
- `Papers.arxiv_1709_09990.zeroBitProb_eq`,
  `Papers.arxiv_1709_09990.one_sub_exp_le_one_sub_zeroBitProb`,
  `Papers.arxiv_1709_09990.queryFalsePositiveProb_eq`,
  `Papers.arxiv_1709_09990.paper_bloom_fp_bound`
- `Papers.arxiv_1709_09990.treewidth_le_of_prunedWavefront_nonempty`,
  `Papers.arxiv_1709_09990.treewidth_le_of_bloomWavefront_nonempty`,
  `Papers.arxiv_1709_09990.bloomWavefront_exact_of_surviving_order`,
  `Papers.arxiv_1709_09990.treewidth_eq_of_exact_below_and_pruned_hit`,
  `Papers.arxiv_1709_09990.le_treewidth_of_exact_empty_below`
-/

public section

namespace Papers.arxiv_1709_09990

open SimpleGraph
open Cslib.DataStructure.ApproximateMembership

section BloomFilterCore

/-- A classical Bloom filter bit array of `m` bits (`main.tex:162`). -/
@[ext]
structure BloomFilter (m : ℕ) where
  /-- The underlying `m`-bit array `A : Fin m → Bool`. -/
  bits : Fin m → Bool
  deriving DecidableEq

namespace BloomFilter

/-- The all-zero empty Bloom filter of `m` bits. -/
def empty (m : ℕ) : BloomFilter m where
  bits := fun _ ↦ false

/-- Bitwise OR of two Bloom filters, modeling concurrent GPU atomic-OR updates (`main.tex:168`). -/
def union {m : ℕ} (b₁ b₂ : BloomFilter m) : BloomFilter m where
  bits := fun j ↦ b₁.bits j || b₂.bits j

/-- Insert an element `x` into `b` using `k` hash functions `h : Fin k → α → Fin m`
(`main.tex:162`). -/
def insert {α : Type*} {m k : ℕ} (h : Fin k → α → Fin m) (b : BloomFilter m) (x : α) :
    BloomFilter m where
  bits := fun j ↦ b.bits j || decide (∃ i : Fin k, h i x = j)

/-- Membership query returning `true` iff every bit `A[H_i(x)]` is set (`main.tex:162`). -/
def mem {α : Type*} {m k : ℕ} (h : Fin k → α → Fin m) (b : BloomFilter m) (x : α) : Bool :=
  decide (∀ i : Fin k, b.bits (h i x) = true)

/-- Insert a list of elements sequentially into `b`. -/
def insertList {α : Type*} {m k : ℕ} (h : Fin k → α → Fin m) (b : BloomFilter m)
    (xs : List α) : BloomFilter m :=
  xs.foldl (insert h) b

/-- Bloom filter encoding a finite set `S : Finset α` (`main.tex:162`). -/
def ofFinset {α : Type*} {m k : ℕ} (h : Fin k → α → Fin m) (S : Finset α) : BloomFilter m where
  bits := fun j ↦ decide (∃ x ∈ S, ∃ i : Fin k, h i x = j)

@[simp]
theorem bits_empty (m : ℕ) (j : Fin m) : (empty m).bits j = false := by rfl

@[simp]
theorem bits_union {m : ℕ} (b₁ b₂ : BloomFilter m) (j : Fin m) :
    (b₁.union b₂).bits j = (b₁.bits j || b₂.bits j) := by rfl

@[simp]
theorem bits_insert {α : Type*} {m k : ℕ} (h : Fin k → α → Fin m) (b : BloomFilter m)
    (x : α) (j : Fin m) :
    (b.insert h x).bits j = (b.bits j || decide (∃ i : Fin k, h i x = j)) := by rfl

/-- Commutativity of bitwise-OR union (`main.tex:168`). -/
theorem union_comm {m : ℕ} (b₁ b₂ : BloomFilter m) : b₁.union b₂ = b₂.union b₁ := by
  ext j; simp [Bool.or_comm]

/-- Associativity of bitwise-OR union (`main.tex:168`). -/
theorem union_assoc {m : ℕ} (b₁ b₂ b₃ : BloomFilter m) :
    (b₁.union b₂).union b₃ = b₁.union (b₂.union b₃) := by
  ext j; simp [Bool.or_assoc]

/-- Idempotence of bitwise-OR union (`main.tex:168`). -/
theorem union_self {m : ℕ} (b : BloomFilter m) : b.union b = b := by
  ext j; simp

/-- Bitwise-OR of two set-encoded Bloom filters equals the Bloom filter of their union
(`main.tex:168`). -/
theorem union_ofFinset {α : Type*} [DecidableEq α] {m k : ℕ} (h : Fin k → α → Fin m)
    (S₁ S₂ : Finset α) :
    (ofFinset h S₁).union (ofFinset h S₂) = ofFinset h (S₁ ∪ S₂) := by
  ext j
  rw [Bool.eq_iff_iff]
  simp only [bits_union, ofFinset, Bool.or_eq_true, decide_eq_true_eq, Finset.mem_union]
  constructor
  · rintro (⟨x, hx, hi⟩ | ⟨x, hx, hi⟩)
    · exact ⟨x, .inl hx, hi⟩
    · exact ⟨x, .inr hx, hi⟩
  · rintro ⟨x, hx | hx, hi⟩
    · exact .inl ⟨x, hx, hi⟩
    · exact .inr ⟨x, hx, hi⟩

/-- Characterization of `mem` returning `true`. -/
theorem mem_eq_true_iff {α : Type*} {m k : ℕ} {h : Fin k → α → Fin m} {b : BloomFilter m}
    {x : α} : b.mem h x = true ↔ ∀ i : Fin k, b.bits (h i x) = true := by
  simp [mem]

/-- Inserting `x` guarantees `mem h x = true` (zero false negatives on single insert). -/
theorem mem_insert_self {α : Type*} {m k : ℕ} (h : Fin k → α → Fin m) (b : BloomFilter m) (x : α) :
    (b.insert h x).mem h x = true := by
  rw [mem_eq_true_iff]
  intro i
  simp only [bits_insert, Bool.or_eq_true, decide_eq_true_eq]
  exact .inr ⟨i, rfl⟩

/-- Insertion is monotone on membership queries. -/
theorem mem_insert_mono {α : Type*} {m k : ℕ} (h : Fin k → α → Fin m) (b : BloomFilter m)
    (x y : α) (hy : b.mem h y = true) : (b.insert h x).mem h y = true := by
  rw [mem_eq_true_iff] at hy ⊢
  intro i
  simp [hy i]

/-- Bit characterization of `insertList`. -/
theorem bits_insertList_eq_true_iff {α : Type*} {m k : ℕ} (h : Fin k → α → Fin m)
    (b : BloomFilter m) (xs : List α) (j : Fin m) :
    (b.insertList h xs).bits j = true ↔
      b.bits j = true ∨ ∃ x ∈ xs, ∃ i : Fin k, h i x = j := by
  induction xs generalizing b with
  | nil => simp [insertList]
  | cons a tl ih =>
    simp only [insertList, List.foldl_cons] at ih ⊢
    rw [ih (b.insert h a)]
    simp only [bits_insert, Bool.or_eq_true, decide_eq_true_eq, List.mem_cons]
    constructor
    · rintro ((hb | ha) | ⟨x, hx, hi⟩)
      · exact .inl hb
      · exact .inr ⟨a, .inl rfl, ha⟩
      · exact .inr ⟨x, .inr hx, hi⟩
    · rintro (hb | ⟨x, rfl | hx, hi⟩)
      · exact .inl (.inl hb)
      · exact .inl (.inr hi)
      · exact .inr ⟨x, hx, hi⟩

/-- `insertList` starting from `empty m` equals `ofFinset` on `xs.toFinset` (order-independence). -/
theorem insertList_empty_eq_ofFinset {α : Type*} [DecidableEq α] {m k : ℕ}
    (h : Fin k → α → Fin m) (xs : List α) :
    (empty m).insertList h xs = ofFinset h xs.toFinset := by
  ext j
  rw [Bool.eq_iff_iff, bits_insertList_eq_true_iff]
  simp [ofFinset]

/-- **Zero false negatives (`main.tex:162`)**: every element in `xs` queries `true` after
`insertList`. -/
theorem mem_insertList_of_mem {α : Type*} {m k : ℕ} (h : Fin k → α → Fin m)
    (b : BloomFilter m) {xs : List α} {x : α} (hx : x ∈ xs) :
    (b.insertList h xs).mem h x = true := by
  rw [mem_eq_true_iff]
  intro i
  rw [bits_insertList_eq_true_iff]
  exact .inr ⟨x, hx, i, rfl⟩

/-- Contrapositive (`main.tex:162`): if any hash bit of `x` is zero (query returns `false`),
then `x` was definitely not yet inserted. -/
theorem not_mem_of_query_false {α : Type*} {m k : ℕ} (h : Fin k → α → Fin m)
    {xs : List α} {x : α} (hq : ((empty m).insertList h xs).mem h x = false) :
    x ∉ xs := fun hx ↦ by
  have := mem_insertList_of_mem h (empty m) hx
  simp [hq] at this

end BloomFilter

/-- Kirsch–Mitzenmacher linear double hashing `H_i(S) = h₁(S) + i · h₂(S) (mod m)`
(`main.tex:164`). -/
def doubleHash {α : Type*} {m k : ℕ} [NeZero m] (h₁ h₂ : α → Fin m) (i : Fin k) (x : α) : Fin m :=
  ⟨((h₁ x).val + i.val * (h₂ x).val) % m, Nat.mod_lt _ (NeZero.pos m)⟩

/-- Index-0 hash of `doubleHash` recovers `h₁`. -/
theorem doubleHash_zero {α : Type*} {m k : ℕ} [NeZero m] (h₁ h₂ : α → Fin m) (hk : 0 < k)
    (x : α) : doubleHash h₁ h₂ ⟨0, hk⟩ x = h₁ x := by
  ext
  simp [doubleHash, Nat.mod_eq_of_lt (h₁ x).isLt]

/-- Deterministic execution of a Bloom filter on an `ApproximateMembership.Op U` operation list,
returning the transcript of `Label U` observations (bridging to `CslibFrontier`). -/
def bloomRunTraceFrom {U m k : ℕ} (h : Fin k → Fin U → Fin m) :
    BloomFilter m → List (Op U) → List (Label U)
  | _, [] => []
  | b, .insert u :: rest => ⟨.insert u, PUnit.unit⟩ :: bloomRunTraceFrom h (b.insert h u) rest
  | b, .delete u :: rest => ⟨.delete u, PUnit.unit⟩ :: bloomRunTraceFrom h b rest
  | b, .query u :: rest => ⟨.query u, b.mem h u⟩ :: bloomRunTraceFrom h b rest

/-- Deterministic Bloom-filter transcript starting from `BloomFilter.empty m`. -/
def bloomRunTrace {U m k : ℕ} (h : Fin k → Fin U → Fin m) (ops : List (Op U)) : List (Label U) :=
  bloomRunTraceFrom h (BloomFilter.empty m) ops

private lemma bloomRunTraceFrom_invariant {U m k : ℕ} (h : Fin k → Fin U → Fin m) :
    ∀ (ops : List (Op U)) (S : Finset (Fin U)) (b : BloomFilter m),
      (∀ u ∈ S, b.mem h u = true) →
      ∀ idx < ops.length, ∀ u : Fin U,
        ops[idx]? = some (.query u) →
        u ∈ activeSetFrom S (ops.take idx) →
        (bloomRunTraceFrom h b ops)[idx]? = some ⟨.query u, true⟩ := by
  intro ops
  induction ops with
  | nil => intro _ _ _ idx hidx; simp at hidx
  | cons o rest ih =>
    intro S b hb idx hidx u hop hu
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hop
      subst hop
      simp only [List.take_zero, activeSetFrom_nil] at hu
      simp only [bloomRunTraceFrom, List.getElem?_cons_zero, hb u hu]
    | succ idx' =>
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at hidx
      simp only [List.getElem?_cons_succ] at hop
      simp only [List.take_succ_cons, activeSetFrom_cons] at hu
      cases o with
      | insert w =>
        have hb' : ∀ x ∈ stepSet S (.insert w), (b.insert h w).mem h x = true := by
          intro x hx
          simp only [stepSet_insert, Finset.mem_insert] at hx
          rcases hx with rfl | hxS
          · exact BloomFilter.mem_insert_self h b x
          · exact BloomFilter.mem_insert_mono h b w x (hb x hxS)
        simpa [bloomRunTraceFrom] using ih (stepSet S (.insert w)) (b.insert h w) hb' idx' hidx u
          hop hu
      | delete w =>
        have hb' : ∀ x ∈ stepSet S (.delete w), b.mem h x = true := by
          intro x hx
          exact hb x (Finset.mem_of_mem_erase hx)
        simpa [bloomRunTraceFrom] using ih (stepSet S (.delete w)) b hb' idx' hidx u hop hu
      | query w =>
        simpa [bloomRunTraceFrom] using ih S b hb idx' hidx u hop hu

/-- **Zero-false-negative contract (`CslibFrontier` `ApproximateMembership.NoFalseNegatives`)**:
for any hash family `h`, `bloomRunTrace h ops` satisfies `NoFalseNegatives ops` (`main.tex:162`). -/
theorem bloomTrace_noFalseNegatives {U m k : ℕ} (h : Fin k → Fin U → Fin m) (ops : List (Op U)) :
    NoFalseNegatives ops (bloomRunTrace h ops) := by
  intro idx hidx u hop hu
  exact bloomRunTraceFrom_invariant h ops ∅ (BloomFilter.empty m) (by simp) idx hidx u hop hu

end BloomFilterCore

section FalsePositiveProbability

/-- Number of hash tables `H : Fin n → Fin k → Fin m` leaving a fixed bit `j : Fin m` zero. -/
def zeroBitCount (m k n : ℕ) (j : Fin m) : ℕ :=
  (Finset.univ.filter fun (H : Fin n → Fin k → Fin m) ↦ ∀ r i, H r i ≠ j).card

/-- Exact count of hash tables leaving bit `j` equal to `0`: `(m - 1) ^ (k * n)`. -/
theorem zeroBitCount_eq (m k n : ℕ) (j : Fin m) :
    zeroBitCount m k n j = (m - 1) ^ (k * n) := by
  have hbij :
      (Finset.univ.filter fun (H : Fin n → Fin k → Fin m) ↦ ∀ r i, H r i ≠ j).card =
        Fintype.card (Fin n → Fin k → {x : Fin m // x ≠ j}) := by
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun H hH r i ↦ ⟨H r i, (Finset.mem_filter.mp hH).2 r i⟩)
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · intro H₁ _ H₂ _ hEq
      funext r i
      exact congrArg Subtype.val (congrFun (congrFun hEq r) i)
    · intro F _
      refine ⟨fun r i ↦ (F r i).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r i ↦ (F r i).2⟩,
        rfl⟩
  have hcard_sub : Fintype.card {x : Fin m // x ≠ j} = m - 1 := by
    simp [Fintype.card_fin]
  rw [zeroBitCount, hbij]
  simp only [Fintype.card_fun, hcard_sub, Fintype.card_fin, ← pow_mul]

/-- **Exact zero-bit probability (`main.tex:162`)**: over uniformly random independent hash tables
`H : Fin n → Fin k → Fin m` (`0 < m`), the probability that a fixed bit `j` remains `0` is
`(1 - 1 / m) ^ (k * n)`. -/
theorem zeroBitProb_eq {m : ℕ} (hm : 0 < m) (k n : ℕ) (j : Fin m) :
    (zeroBitCount m k n j : ℝ) / (Fintype.card (Fin n → Fin k → Fin m) : ℝ) =
      (1 - 1 / (m : ℝ)) ^ (k * n) := by
  rw [zeroBitCount_eq]
  have hcard : Fintype.card (Fin n → Fin k → Fin m) = m ^ (k * n) := by
    simp [← pow_mul]
  rw [hcard]
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  have hsub : ((m - 1 : ℕ) : ℝ) / (m : ℝ) = 1 - 1 / (m : ℝ) := by
    rw [Nat.cast_sub (Nat.succ_le_of_lt hm), Nat.cast_one, sub_div, div_self hm_ne]
  rw [Nat.cast_pow, Nat.cast_pow, ← div_pow, hsub]

/-- **Exponential comparison (`main.tex:162`)**: for `m > 0`,
`(1 - 1 / m) ^ (k * n) ≤ exp (-k * n / m)`, and therefore
`1 - exp (-k * n / m) ≤ 1 - (1 - 1 / m) ^ (k * n)`. -/
theorem one_sub_exp_le_one_sub_zeroBitProb {m : ℕ} (hm : 0 < m) (k n : ℕ) :
    1 - Real.exp (-(k * n : ℝ) / (m : ℝ)) ≤ 1 - (1 - 1 / (m : ℝ)) ^ (k * n) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have h1 : 0 ≤ 1 - 1 / (m : ℝ) := by
    have hge1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
    have : 1 / (m : ℝ) ≤ 1 := (div_le_one hm_pos).mpr hge1
    linarith
  have h2 : 1 - 1 / (m : ℝ) ≤ Real.exp (-(1 / (m : ℝ))) := by
    have := Real.add_one_le_exp (-(1 / (m : ℝ)))
    linarith
  have hpow : (1 - 1 / (m : ℝ)) ^ (k * n) ≤ (Real.exp (-(1 / (m : ℝ)))) ^ (k * n) :=
    pow_le_pow_left₀ h1 h2 (k * n)
  have hexp : (Real.exp (-(1 / (m : ℝ)))) ^ (k * n) = Real.exp (-(k * n : ℝ) / (m : ℝ)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  linarith

/-- **Conditional query false-positive probability (`main.tex:162`)**: given a Bloom filter `b`
with `s` set bits out of `m > 0`, the exact fraction of query hash vectors `q : Fin k → Fin m`
for which all `k` probed bits are `true` equals `(s / m) ^ k`. -/
theorem queryFalsePositiveProb_eq {m : ℕ} (hm : 0 < m) (k : ℕ) (b : BloomFilter m) :
    ((Finset.univ.filter fun (q : Fin k → Fin m) ↦ ∀ i, b.bits (q i) = true).card : ℝ) /
        (Fintype.card (Fin k → Fin m) : ℝ) =
      (((Finset.univ.filter fun j : Fin m ↦ b.bits j = true).card : ℝ) / (m : ℝ)) ^ k := by
  have hbij :
      (Finset.univ.filter fun (q : Fin k → Fin m) ↦ ∀ i, b.bits (q i) = true).card =
        ((Finset.univ.filter fun j : Fin m ↦ b.bits j = true).card) ^ k := by
    have h1 :
        (Finset.univ.filter fun (q : Fin k → Fin m) ↦ ∀ i, b.bits (q i) = true).card =
          Fintype.card (Fin k → {j : Fin m // b.bits j = true}) := by
      rw [← Finset.card_univ]
      refine Finset.card_bij (fun q hq i ↦ ⟨q i, (Finset.mem_filter.mp hq).2 i⟩)
        (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
      · intro q₁ _ q₂ _ hEq
        funext i
        exact congrArg Subtype.val (congrFun hEq i)
      · intro f _
        exact ⟨fun i ↦ (f i).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦ (f i).2⟩, rfl⟩
    rw [h1, Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype]
  have hcard : Fintype.card (Fin k → Fin m) = m ^ k := by simp
  have _ : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [hbij, hcard, Nat.cast_pow, Nat.cast_pow, div_pow]

/-- **Paper experimental parameter bound (`main.tex:166`)**: with `m / n ≥ 24` and `k = 17`,
the theoretical Bloom-filter false-positive approximation `(1 - exp (-17 * n / m)) ^ 17` is
strictly below `1 / 100000` (matching `"around 1 in 100.000"`). -/
theorem paper_bloom_fp_bound {m n : ℝ} (hn : 0 < n) (hratio : 24 ≤ m / n) :
    (1 - Real.exp (-(17 : ℝ) * n / m)) ^ 17 ≤ 1 / 100000 := by
  have hm : 0 < m := by
    have h1 : 24 * n ≤ m := (le_div_iff₀ hn).mp hratio
    linarith
  have hneg_eq : -(17 : ℝ) * n / m = -((17 : ℝ) * n / m) := by ring
  have harg : -(17 : ℝ) / 24 ≤ -(17 : ℝ) * n / m := by
    have h1 : 24 * n ≤ m := (le_div_iff₀ hn).mp hratio
    have h2 : (17 : ℝ) * n / m ≤ 17 / 24 := by
      rw [div_le_div_iff₀ hm (by norm_num : (0 : ℝ) < 24)]
      linarith
    rw [hneg_eq]
    linarith
  have hexp_mono : Real.exp (-(17 : ℝ) / 24) ≤ Real.exp (-(17 : ℝ) * n / m) :=
    Real.exp_le_exp.mpr harg
  -- Bound exp(-17/24) ≥ 123/250 via Real.exp_bound with 5 Taylor terms
  have hx_abs : |(-(17 : ℝ) / 24)| ≤ 1 := by norm_num
  have hbd := Real.exp_bound (x := -(17 : ℝ) / 24) (n := 5) hx_abs (by norm_num)
  have hsum :
      (∑ j ∈ Finset.range 5, (-(17 : ℝ) / 24) ^ j / (j.factorial : ℝ)) -
        |(-(17 : ℝ) / 24)| ^ 5 * ((5 + 1 : ℝ) / ((Nat.factorial 5 : ℝ) * 5)) ≤
      Real.exp (-(17 : ℝ) / 24) := by
    have := (abs_sub_le_iff.mp hbd).2
    linarith
  have hlow : (123 : ℝ) / 250 ≤ Real.exp (-(17 : ℝ) / 24) := by
    have hnum :
        (123 : ℝ) / 250 ≤
          (∑ j ∈ Finset.range 5, (-(17 : ℝ) / 24) ^ j / (j.factorial : ℝ)) -
            |(-(17 : ℝ) / 24)| ^ 5 * ((5 + 1 : ℝ) / ((Nat.factorial 5 : ℝ) * 5)) := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    exact hnum.trans hsum
  have hbase_nonneg : 0 ≤ 1 - Real.exp (-(17 : ℝ) * n / m) := by
    have hneg : -(17 : ℝ) * n / m ≤ 0 := by
      have : 0 ≤ (17 : ℝ) * n / m := div_nonneg (by linarith) (le_of_lt hm)
      rw [hneg_eq]
      linarith
    have : Real.exp (-(17 : ℝ) * n / m) ≤ 1 := Real.exp_le_one_iff.mpr hneg
    linarith
  have hbase_le : 1 - Real.exp (-(17 : ℝ) * n / m) ≤ 127 / 250 := by linarith
  calc
    (1 - Real.exp (-(17 : ℝ) * n / m)) ^ 17 ≤ ((127 : ℝ) / 250) ^ 17 :=
      pow_le_pow_left₀ hbase_nonneg hbase_le 17
    _ ≤ 1 / 100000 := by norm_num

end FalsePositiveProbability

section MonteCarloAndTruncation

variable {V : Type*} [Fintype V]

/-- A pruned wavefront sequence for `(G, k)` (`main.tex:166, 231-233`): models any state-pruning
mechanism (Bloom-filter false positives or list-capacity truncation) that starts from a subset of
`{∅}` and at each level keeps a subset of `wavefrontStep G k`. -/
def PrunedWavefrontSeq (G : SimpleGraph V) (k : ℕ) (W : ℕ → Finset (Finset V)) : Prop :=
  W 0 ⊆ {∅} ∧ ∀ i : ℕ, W (i + 1) ⊆ wavefrontStep G k (W i)

/-- Characterization of `PrunedWavefrontSeq`. -/
theorem prunedWavefrontSeq_iff {G : SimpleGraph V} {k : ℕ} {W : ℕ → Finset (Finset V)} :
    PrunedWavefrontSeq G k W ↔ W 0 ⊆ {∅} ∧ ∀ i : ℕ, W (i + 1) ⊆ wavefrontStep G k (W i) := by
  rfl

/-- Every level of a pruned wavefront sequence is a subset of the exact `wavefront`. -/
theorem prunedWavefront_subset_wavefront {G : SimpleGraph V} {k : ℕ}
    {W : ℕ → Finset (Finset V)} (hW : PrunedWavefrontSeq G k W) (i : ℕ) :
    W i ⊆ wavefront G k i := by
  induction i with
  | zero => rw [wavefront_zero]; exact hW.1
  | succ i ih => rw [wavefront_succ]; exact (hW.2 i).trans (wavefrontStep_mono ih)

/-- **One-sided soundness of pruned wavefronts (`main.tex:166, 231-233`)**:
if a pruned wavefront sequence is nonempty at depth `|V| - 1 - k`, then `G.treewidth ≤ k`
(pruning can never cause the algorithm to underestimate treewidth). -/
theorem treewidth_le_of_prunedWavefront_nonempty {G : SimpleGraph V} {k : ℕ}
    {W : ℕ → Finset (Finset V)} (hW : PrunedWavefrontSeq G k W)
    (hne : (W (Fintype.card V - 1 - k)).Nonempty) : G.treewidth ≤ k :=
  wavefront_early_nonempty_iff.mp (hne.mono (prunedWavefront_subset_wavefront hW _))

omit [Fintype V] in
/-- Bloom-filter deduplication pass over a list of candidate sets (`main.tex:162, 166`):
inserts each candidate `T` into `b` and emits `T` iff `b.mem h T = false`. -/
def bloomDeduplicate [DecidableEq V] {m kf : ℕ} (h : Fin kf → Finset V → Fin m) :
    List (Finset V) → BloomFilter m → Finset (Finset V) → Finset (Finset V)
  | [], _, acc => acc
  | T :: rest, b, acc =>
    if b.mem h T then
      bloomDeduplicate h rest b acc
    else
      bloomDeduplicate h rest (b.insert h T) (insert T acc)

omit [Fintype V] in
private lemma bloomDeduplicate_subset [DecidableEq V] {m kf : ℕ} (h : Fin kf → Finset V → Fin m) :
    ∀ (xs : List (Finset V)) (b : BloomFilter m) (acc : Finset (Finset V)),
      bloomDeduplicate h xs b acc ⊆ acc ∪ xs.toFinset := by
  intro xs
  induction xs with
  | nil => intro b acc; simp [bloomDeduplicate]
  | cons T rest ih =>
    intro b acc
    dsimp only [bloomDeduplicate]
    split_ifs
    · refine (ih b acc).trans ?_
      intro x hx
      simp only [Finset.mem_union, List.toFinset_cons, Finset.mem_insert] at hx ⊢
      exact hx.imp_right .inr
    · refine (ih (b.insert h T) (insert T acc)).trans ?_
      intro x hx
      simp only [Finset.mem_union, List.toFinset_cons, Finset.mem_insert] at hx ⊢
      rcases hx with (rfl | hx) | hx
      · exact .inr (.inl rfl)
      · exact .inl hx
      · exact .inr (.inr hx)

omit [Fintype V] in
private lemma bloomDeduplicate_acc_subset [DecidableEq V] {m kf : ℕ}
    (h : Fin kf → Finset V → Fin m) (cands : List (Finset V)) :
    ∀ (b : BloomFilter m) (acc : Finset (Finset V)),
      acc ⊆ bloomDeduplicate h cands b acc := by
  induction cands with
  | nil => intro b acc; exact Finset.Subset.rfl
  | cons T rest ih =>
    intro b acc
    dsimp only [bloomDeduplicate]
    split_ifs
    · exact ih b acc
    · exact (Finset.subset_insert T acc).trans (ih (b.insert h T) (insert T acc))

omit [Fintype V] in
/-- If `T` appears in `pref ++ T :: suff` and does not trigger a Bloom-filter false positive
against `b` plus all candidates in `pref`, then `T` survives `bloomDeduplicate`. -/
theorem bloomDeduplicate_mem_of_no_fp [DecidableEq V] {m kf : ℕ}
    (h : Fin kf → Finset V → Fin m) (pref suff : List (Finset V)) (T : Finset V) :
    ∀ (b : BloomFilter m) (acc : Finset (Finset V)),
      (b.insertList h pref).mem h T = false →
      T ∈ bloomDeduplicate h (pref ++ T :: suff) b acc := by
  induction pref with
  | nil =>
    intro b acc hnoFP
    simp only [List.nil_append, bloomDeduplicate]
    have hfalse : b.mem h T = false := by simpa [BloomFilter.insertList] using hnoFP
    simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
    exact bloomDeduplicate_acc_subset h suff (b.insert h T) (insert T acc)
      (Finset.mem_insert_self T acc)
  | cons x rest ih =>
    intro b acc hnoFP
    simp only [List.cons_append, bloomDeduplicate]
    split_ifs with hx
    · apply ih b acc
      rw [Bool.eq_false_iff] at hnoFP ⊢
      intro htrue
      apply hnoFP
      rw [BloomFilter.mem_eq_true_iff] at htrue ⊢
      intro i
      have hi := htrue i
      rw [BloomFilter.bits_insertList_eq_true_iff] at hi ⊢
      rcases hi with hb | ⟨y, hy, j, hj⟩
      · exact .inl hb
      · exact .inr ⟨y, List.mem_cons_of_mem x hy, j, hj⟩
    · apply ih (b.insert h x) (insert x acc)
      simpa [BloomFilter.insertList] using hnoFP

omit [Fintype V] in
/-- Bloom-filter-pruned wavefront expansion step using a candidate enumeration `enumStep`
producing candidate successors of `inp` (`main.tex:162-168`). -/
def bloomWavefrontStep [DecidableEq V] {m kf : ℕ} (h : Fin kf → Finset V → Fin m)
    (enumStep : Finset (Finset V) → List (Finset V)) (inp : Finset (Finset V)) :
    Finset (Finset V) :=
  bloomDeduplicate h (enumStep inp) (BloomFilter.empty m) ∅

omit [Fintype V] in
/-- Level-`i` Bloom-filter-pruned BFS wavefront (`main.tex:162-168`). -/
def bloomWavefront [DecidableEq V] {m kf : ℕ} (h : Fin kf → Finset V → Fin m)
    (enumStep : Finset (Finset V) → List (Finset V)) : ℕ → Finset (Finset V)
  | 0 => {∅}
  | i + 1 => bloomWavefrontStep h enumStep (bloomWavefront h enumStep i)

/-- If `enumStep` generates only valid `wavefrontStep G k` successors, then `bloomWavefront`
is a `PrunedWavefrontSeq G k`. -/
theorem bloomWavefront_isPruned [DecidableEq V] {G : SimpleGraph V} {k m kf : ℕ}
    (h : Fin kf → Finset V → Fin m) (enumStep : Finset (Finset V) → List (Finset V))
    (hsound : ∀ inp, (enumStep inp).toFinset ⊆ wavefrontStep G k inp) :
    PrunedWavefrontSeq G k (bloomWavefront h enumStep) := by
  refine ⟨Finset.Subset.rfl, fun i ↦ ?_⟩
  dsimp only [bloomWavefront, bloomWavefrontStep]
  refine (bloomDeduplicate_subset h _ _ _).trans ?_
  rw [Finset.empty_union]
  exact hsound _

/-- **Monte Carlo one-sided error guarantee (`main.tex:166`)**:
if the Bloom-filter-pruned BFS wavefront is nonempty at level `|V| - 1 - k`, then
`G.treewidth ≤ k` — false positives can only cause the algorithm to report a higher treewidth,
never a lower one. -/
theorem treewidth_le_of_bloomWavefront_nonempty [DecidableEq V] {G : SimpleGraph V} {k m kf : ℕ}
    (h : Fin kf → Finset V → Fin m) (enumStep : Finset (Finset V) → List (Finset V))
    (hsound : ∀ inp, (enumStep inp).toFinset ⊆ wavefrontStep G k inp)
    (hne : (bloomWavefront h enumStep (Fintype.card V - 1 - k)).Nonempty) :
    G.treewidth ≤ k :=
  treewidth_le_of_prunedWavefront_nonempty (bloomWavefront_isPruned h enumStep hsound) hne

private lemma list_split_first_mem {α : Type*} {x : α} :
    ∀ {l : List α}, x ∈ l → ∃ pref suff, l = pref ++ x :: suff ∧ x ∉ pref
  | [], hx => nomatch hx
  | y :: ys, hx => by
    classical
    by_cases hxy : x = y
    · subst hxy; exact ⟨[], ys, rfl, by simp⟩
    · have hx' : x ∈ ys := (List.mem_cons.mp hx).resolve_left hxy
      obtain ⟨pref, suff, hEq, hnot⟩ := list_split_first_mem hx'
      exact ⟨y :: pref, suff, by simp [hEq], by simp [hxy, hnot]⟩

/-- **Single surviving optimal ordering exactness (`main.tex:166`)**:
suppose `enumStep k` enumerates the exact successor states of `wavefrontStep G k`, and there
exists an optimal elimination ordering `σ` (`elimWidth G σ = G.treewidth`) whose prefixes
`P (i + 1)` (`i < |V| - 1 - G.treewidth`) suffer no Bloom-filter false positive against earlier
candidates at their first occurrence in `enumStep G.treewidth`. Then the Bloom-filter wavefront at
width `G.treewidth` is nonempty at level `|V| - 1 - G.treewidth`, while every `k < G.treewidth`
produces an empty wavefront at level `|V| - 1 - k`, so iterative deepening recovers `G.treewidth`
exactly. -/
theorem bloomWavefront_exact_of_surviving_order [DecidableEq V] {G : SimpleGraph V} {m kf : ℕ}
    (h : Fin kf → Finset V → Fin m) (enumStep : ℕ → Finset (Finset V) → List (Finset V))
    (henum : ∀ k inp, (enumStep k inp).toFinset = wavefrontStep G k inp)
    {σ : Fin (Fintype.card V) ≃ V} (hσ : elimWidth G σ = G.treewidth)
    (hnoFP : ∀ (i : ℕ) (_hi : i < Fintype.card V - 1 - G.treewidth) (pref suff : List (Finset V)),
      let P : ℕ → Finset V := fun r ↦
        (Finset.univ.filter fun j : Fin (Fintype.card V) ↦ j.val < r).image σ
      enumStep G.treewidth (bloomWavefront h (enumStep G.treewidth) i) =
          pref ++ P (i + 1) :: suff →
        P (i + 1) ∉ pref →
        ((BloomFilter.empty m).insertList h pref).mem h (P (i + 1)) = false) :
    (bloomWavefront h (enumStep G.treewidth) (Fintype.card V - 1 - G.treewidth)).Nonempty ∧
    ∀ k < G.treewidth, bloomWavefront h (enumStep k) (Fintype.card V - 1 - k) = ∅ := by
  let P : ℕ → Finset V := fun r ↦
    (Finset.univ.filter fun j : Fin (Fintype.card V) ↦ j.val < r).image σ
  have hP_mem : ∀ i ≤ Fintype.card V - 1 - G.treewidth,
      P i ∈ bloomWavefront h (enumStep G.treewidth) i := by
    intro i
    induction i with
    | zero =>
      intro _
      have hP0 : P 0 = ∅ := by ext x; simp [P]
      simp [hP0, bloomWavefront]
    | succ i ih =>
      intro hi
      have hPi : P i ∈ bloomWavefront h (enumStep G.treewidth) i := ih (by omega)
      have hi_lt : i < Fintype.card V := by omega
      let idx : Fin (Fintype.card V) := ⟨i, hi_lt⟩
      have hPi_eq : P i = prefixSet σ idx := by
        ext u
        rw [mem_prefixSet_iff]
        simp only [P, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, idx]
        constructor
        · rintro ⟨j, hj, rfl⟩; simpa using Fin.lt_def.mpr hj
        · intro hlt; exact ⟨σ.symm u, hlt, σ.apply_symm_apply u⟩
      have hnotMem : σ idx ∉ P i := by rw [hPi_eq, mem_prefixSet_iff]; simp
      have hdeg : elimDeg G (P i) (σ idx) ≤ G.treewidth := by
        rw [hPi_eq]
        exact elimWidth_le_iff.mp (le_of_eq hσ) idx
      have hPsucc : P (i + 1) = insert (σ idx) (P i) := by
        ext u
        simp only [P, Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
          true_and, idx]
        constructor
        · rintro ⟨j, hj, rfl⟩
          by_cases hji : j.val = i
          · exact .inl (congrArg σ (Fin.ext hji))
          · exact .inr ⟨j, by omega, rfl⟩
        · rintro (rfl | ⟨j, hj, rfl⟩)
          · exact ⟨idx, by simp [idx], rfl⟩
          · exact ⟨j, by omega, rfl⟩
      have hstep_mem : P (i + 1) ∈
          wavefrontStep G G.treewidth (bloomWavefront h (enumStep G.treewidth) i) := by
        apply wavefrontStep_mono (Finset.singleton_subset_iff.mpr hPi)
        rw [hPsucc]
        exact insert_mem_wavefrontStep_singleton hnotMem hdeg
      have hin_list : P (i + 1) ∈
          enumStep G.treewidth (bloomWavefront h (enumStep G.treewidth) i) := by
        rw [← List.mem_toFinset, henum]
        exact hstep_mem
      obtain ⟨pref, suff, hsplit, hnot⟩ := list_split_first_mem hin_list
      have hfp := hnoFP i (by omega) pref suff hsplit hnot
      dsimp only [bloomWavefront, bloomWavefrontStep]
      rw [hsplit]
      exact bloomDeduplicate_mem_of_no_fp h pref suff (P (i + 1)) (BloomFilter.empty m) ∅ hfp
  refine ⟨⟨P (Fintype.card V - 1 - G.treewidth), hP_mem _ le_rfl⟩, fun k hk ↦ ?_⟩
  by_contra hne
  have htw := treewidth_le_of_bloomWavefront_nonempty h (enumStep k)
    (fun inp ↦ le_of_eq (henum k inp)) (Finset.nonempty_iff_ne_empty.mpr hne)
  omega

/-- **Capacity-truncation exactness (`main.tex:233`, e.g. `myciel5`)**:
if no states were lost for widths `k' < k` and all `k' < k` failed, while a pruned wavefront `W`
at width `k` still finds a solution, then `G.treewidth = k`. -/
theorem treewidth_eq_of_exact_below_and_pruned_hit {G : SimpleGraph V} {k : ℕ}
    {W : ℕ → Finset (Finset V)}
    (hpruned : PrunedWavefrontSeq G k W)
    (hbelow : ∀ k' < k, wavefront G k' (Fintype.card V - 1 - k') = ∅)
    (hhit : (W (Fintype.card V - 1 - k)).Nonempty) :
    G.treewidth = k := by
  have hle : G.treewidth ≤ k := treewidth_le_of_prunedWavefront_nonempty hpruned hhit
  have hge : k ≤ G.treewidth := by
    by_contra hlt
    push Not at hlt
    have hne : (wavefront G G.treewidth (Fintype.card V - 1 - G.treewidth)).Nonempty :=
      wavefront_early_nonempty_iff.mpr le_rfl
    rw [hbelow G.treewidth hlt] at hne
    exact Finset.not_nonempty_empty hne
  omega

/-- **Capacity-truncation lower bound (`main.tex:233`, e.g. `1ubq`)**:
if no states were lost before width `k₀` and all widths `k' < k₀` produced empty final wavefronts,
then `k₀ ≤ G.treewidth`. -/
theorem le_treewidth_of_exact_empty_below {G : SimpleGraph V} {k₀ : ℕ}
    (hbelow : ∀ k' < k₀, wavefront G k' (Fintype.card V - 1 - k') = ∅) :
    k₀ ≤ G.treewidth := by
  by_contra hlt
  push Not at hlt
  have hne : (wavefront G G.treewidth (Fintype.card V - 1 - G.treewidth)).Nonempty :=
    wavefront_early_nonempty_iff.mpr le_rfl
  rw [hbelow G.treewidth hlt] at hne
  exact Finset.not_nonempty_empty hne

end MonteCarloAndTruncation

end Papers.arxiv_1709_09990
