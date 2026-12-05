module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: André Pedroso Kowacs, "Studies on the Pea
   Pattern Sequence", arXiv:1708.06452 (v9), https://arxiv.org/abs/1708.06452. Original paper
   copyright (c) 2017–2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Dynamics.PeriodicPts.Defs
public import Papers.arxiv_1708_06452.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.Count
import Mathlib.Tactic.FinCases

/-!
# Pea Pattern Sequence: Fixed-Point and Cycle Exponent Inequalities

This module proves support invariance along periodic orbits of the Pea Pattern transformation
`𝒫_k`, the canonical descending block decomposition of fixed points, the fixed-point and `p`-cycle
exponent inequalities (Theorems 2 and 3 of `arXiv:1708.06452v9`), the length and parity bounds of
Corollaries 1 and 2 (`|w| < 2k + 2` for `k > 4`, and `2k - 2 ≤ |w|` for odd fixed points), and
structural multiplicity bounds for fixed points across all bases `k ≥ 3`.

## Main declarations

- `Papers.arxiv_1708_06452.activeDigitSet_iterate_eq_of_isPeriodicPt` and
  `activeDigits_iterate_eq_of_isPeriodicPt`: support invariance along periodic orbits.
- `Papers.arxiv_1708_06452.isFixedPt_block_decomposition`: canonical descending block
  decomposition of any fixed point.
- `Papers.arxiv_1708_06452.fixedPt_exponent_ineq`, `fixedPt_exponent_ineq_int`, and
  `fixedPt_block_exponent_ineq_int`: Theorem 2 in natural-number, integer, and block-indexed
  forms.
- `Papers.arxiv_1708_06452.periodicPt_exponent_ineq`, `periodicPt_exponent_ineq_int`,
  `cycle_activeDigitSet_const`, and `cycle_exponent_ineq_int`: Theorem 3 for periodic points and
  explicit `p`-cycles.
- `Papers.arxiv_1708_06452.fixedPt_count_lt_sq`: every symbol multiplicity in a fixed point
  satisfies `|x|_b < k^2` for `k ≥ 3`.
- `Papers.arxiv_1708_06452.fixedPt_card_ge_base_le_one`: at most one symbol has multiplicity
  `≥ k` in a fixed point for `k ≥ 4`.
- `Papers.arxiv_1708_06452.multiDigitFixedPtOmit`, `multiDigitFixedPtAll`, and
  `fixedPt_of_exists_ge_base`: complete classification of fixed points with a multiplicity `≥ k`
  for all `k ≥ 4`.
- `Papers.arxiv_1708_06452.length_lt_two_mul_add_two_of_isFixedPt` and
  `two_mul_sub_two_le_length_of_isFixedPt_odd`: Corollaries 1 and 2 on fixed-point length and odd
  length lower bounds.
- `Papers.arxiv_1708_06452.fixedPt_singleDigit_bounds_general` and
  `fixedPt_singleDigit_bounds`: multiplicity bounds for single-digit-count fixed points across
  all bases `k ≥ 3` (and specialized `3 ≤ k ≤ 6`).

## Source correspondence

- `main.tex` (`arXiv:1708.06452v9`), Section 3, lines 95–153
  (block decomposition, Theorem 2, and Theorem 3) and lines 169–219 (Corollaries 1 and 2).
- Structural corollaries of Theorem 2 extend the paper's necessary conditions to classify fixed
  points cleanly under standard Lean axioms.
-/

public section

namespace Papers.arxiv_1708_06452

/-! ### Private Finset and arithmetic helpers -/

private lemma card_filter_add_card_filter_not {α : Type*} (s : Finset α) (p : α → Prop)
    [DecidablePred p] :
    (s.filter p).card + (s.filter (fun a ↦ ¬p a)).card = s.card := by
  simpa only [Finset.sum_const, smul_eq_mul, mul_one] using
    Finset.sum_filter_add_sum_filter_not s p (fun _ ↦ (1 : ℕ))

private lemma card_le_sum_count {k : ℕ} {x : List (Fin k)} {t : Finset (Fin k)}
    (ht : t ⊆ activeDigitSet x) :
    t.card ≤ ∑ b ∈ t, x.count b := by
  calc t.card = ∑ _b ∈ t, 1 := by simp
    _ ≤ ∑ b ∈ t, x.count b := Finset.sum_le_sum fun b hb ↦ by
        have := mem_activeDigitSet.mp (ht hb); omega

private lemma eq_of_le_of_sum_eq_mul {α : Type*} {s : Finset α} {f : α → ℕ}
    {c : ℕ} (hle : ∀ a ∈ s, c ≤ f a) (hsum : ∑ a ∈ s, f a = c * s.card) :
    ∀ a ∈ s, f a = c := by
  classical
  intro a ha
  have hrest : c * (s.erase a).card ≤ ∑ b ∈ s.erase a, f b := by
    calc c * (s.erase a).card = ∑ _b ∈ s.erase a, c := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ b ∈ s.erase a, f b :=
          Finset.sum_le_sum fun b hb ↦ hle b (Finset.mem_of_mem_erase hb)
  have hcard : (s.erase a).card + 1 = s.card := Finset.card_erase_add_one ha
  have hsp := Finset.add_sum_erase s f ha
  have hfa := hle a ha
  have hmul : c * s.card = c + c * (s.erase a).card := by
    rw [← hcard, Nat.mul_add, Nat.mul_one, add_comm]
  omega

private lemma sum_ite_val_eq {k : ℕ} (a : ℕ) (ha : a < k) :
    ∑ j : Fin k, (if j.val = a then (1 : ℕ) else 0) = 1 := by
  rw [Finset.sum_eq_single ⟨a, ha⟩]
  · simp
  · intro j _ hj; simp [show j.val ≠ a from fun h ↦ hj (Fin.ext h)]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma sum_ite_eq_self {k : ℕ} (d : Fin k) :
    ∑ j : Fin k, (if j = d then (1 : ℕ) else 0) = 1 := by
  rw [Finset.sum_eq_single d]
  · simp
  · intro j _ hj; simp [hj]
  · intro h; exact absurd (Finset.mem_univ d) h

/-! ### Support invariance along cycles -/

private lemma iterate_mul_eq_of_isPeriodicPt {α : Type*} {f : α → α} {p : ℕ} {x : α}
    (hx : Function.IsPeriodicPt f p x) (q : ℕ) :
    f^[q * p] x = x := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, Function.iterate_add_apply, hx.eq, ih]

/-- Every iterate of a periodic point of `𝒫_k` has the same set of active digits. -/
theorem activeDigitSet_iterate_eq_of_isPeriodicPt {k p : ℕ} (hp : 0 < p) {x : List (Fin k)}
    (hx : Function.IsPeriodicPt (peaPattern k) p x) (i : ℕ) :
    activeDigitSet ((peaPattern k)^[i] x) = activeDigitSet x := by
  apply Finset.Subset.antisymm
  · have hle : i ≤ i * p := Nat.le_mul_of_pos_right i hp
    have hsub : activeDigitSet ((peaPattern k)^[i] x) ⊆
        activeDigitSet ((peaPattern k)^[i * p - i] ((peaPattern k)^[i] x)) :=
      activeDigitSet_subset_iterate _ _
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hle,
      iterate_mul_eq_of_isPeriodicPt hx i] at hsub
    exact hsub
  · exact activeDigitSet_subset_iterate x i

/-- Two words with the same active-digit set have the same descending list of active digits. -/
lemma activeDigits_eq_of_activeDigitSet_eq {k : ℕ} {x y : List (Fin k)}
    (h : activeDigitSet x = activeDigitSet y) :
    activeDigits k x = activeDigits k y := by
  rw [activeDigits_def, activeDigits_def]
  refine List.filter_congr fun b _ ↦ ?_
  have hiff : x.count b ≠ 0 ↔ y.count b ≠ 0 := by
    rw [← mem_activeDigitSet, ← mem_activeDigitSet, h]
  simp [hiff]

/-- Every iterate of a periodic point of `𝒫_k` has the same descending list of active digits. -/
theorem activeDigits_iterate_eq_of_isPeriodicPt {k p : ℕ} (hp : 0 < p) {x : List (Fin k)}
    (hx : Function.IsPeriodicPt (peaPattern k) p x) (i : ℕ) :
    activeDigits k ((peaPattern k)^[i] x) = activeDigits k x :=
  activeDigits_eq_of_activeDigitSet_eq (activeDigitSet_iterate_eq_of_isPeriodicPt hp hx i)

/-! ### Canonical block decomposition of fixed points -/

private lemma sum_fin_activeDigits {α : Type*} [AddCommMonoid α] {k : ℕ}
    (x : List (Fin k)) (f : Fin k → α) :
    ∑ j : Fin (activeDigits k x).length, f (activeDigits k x)[j] =
      ∑ b ∈ activeDigitSet x, f b := by
  refine Finset.sum_bij (fun (j : Fin (activeDigits k x).length) _ ↦ (activeDigits k x)[j])
    ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro j _
    exact mem_activeDigitSet.mpr (mem_activeDigits.mp (List.getElem_mem j.2))
  · intro j₁ _ j₂ _ heq
    exact Fin.ext (((activeDigits_nodup k x).getElem_inj_iff).mp heq)
  · intro b hb
    obtain ⟨i, hi, rfl⟩ :=
      List.mem_iff_getElem.mp (mem_activeDigits.mpr (mem_activeDigitSet.mp hb))
    exact ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩

/-- Any fixed point of `𝒫_k` decomposes canonically into blocks `a_j ‖ b_j` with strictly
descending tag digits `b₁ > b₂ > ... > b_r`, where each count prefix `a_j` has length
`⌊log_k |x|_{b_j}⌋ + 1`, nonzero leading digit, and base-`k` value `|x|_{b_j}`. -/
theorem isFixedPt_block_decomposition {k : ℕ} (hk : 2 ≤ k) {x : List (Fin k)}
    (hx : Function.IsFixedPt (peaPattern k) x) :
    let r := (activeDigits k x).length
    let b : Fin r → Fin k := fun j ↦ (activeDigits k x)[j]
    let n : Fin r → ℕ := fun j ↦ Nat.log k (x.count (b j))
    let a : Fin r → List (Fin k) := fun j ↦ baseDigits k (x.count (b j))
    x = (List.finRange r).flatMap (fun j ↦ a j ++ [b j]) ∧
      StrictAnti b ∧
      (∀ j, (a j).length = n j + 1) ∧
      (∀ j (hne : a j ≠ []), ((a j).head hne).val ≠ 0) ∧
      (∀ j, Nat.ofDigits k ((a j).map Fin.val).reverse = x.count (b j)) := by
  intro r b n a
  have hcount_ne : ∀ j : Fin r, x.count (b j) ≠ 0 := fun j ↦
    mem_activeDigits.mp (List.getElem_mem j.2)
  refine ⟨?_, ?_, fun j ↦ length_baseDigits hk (hcount_ne j),
    fun j hne ↦ head_baseDigits_val_ne_zero hk (hcount_ne j) hne,
    fun _ ↦ ofDigits_reverse_baseDigits hk⟩
  · have hmap : (List.finRange r).map b = activeDigits k x := by
      apply List.ext_getElem
      · simp [r]
      · intro i _ _
        simp [b]
    calc x = peaPattern k x := hx.eq.symm
      _ = (activeDigits k x).flatMap (fun d ↦ baseDigits k (x.count d) ++ [d]) :=
        peaPattern_eq_flatMap_activeDigits k x
      _ = ((List.finRange r).map b).flatMap (fun d ↦ baseDigits k (x.count d) ++ [d]) := by
        rw [hmap]
      _ = (List.finRange r).flatMap (fun j ↦ a j ++ [b j]) := by
        rw [List.flatMap_map]
  · intro i j hij
    exact (List.pairwise_iff_getElem.mp (activeDigits_pairwise_gt k x)) i.1 j.1 i.2 j.2 hij

/-! ### Fixed-point exponent inequality -/

/-- For any base `k ≥ 2` and fixed point `x` of `𝒫_k`, the base-`k` log-exponents
`n_b = ⌊log_k |x|_b⌋` satisfy `∑_{b ∈ S} k^{n_b} ≤ (∑_{b ∈ S} n_b) + 2 |S|`. -/
theorem fixedPt_exponent_ineq {k : ℕ} (hk : 2 ≤ k) {x : List (Fin k)}
    (hx : Function.IsFixedPt (peaPattern k) x) :
    ∑ b ∈ activeDigitSet x, k ^ Nat.log k (x.count b) ≤
      (∑ b ∈ activeDigitSet x, Nat.log k (x.count b)) + 2 * (activeDigitSet x).card := by
  have hlen : x.length =
      (∑ b ∈ activeDigitSet x, Nat.log k (x.count b)) + 2 * (activeDigitSet x).card := by
    have h := length_peaPattern_eq_sum_add_two_mul_card hk x
    rw [hx.eq] at h
    exact h
  have hpow : ∑ b ∈ activeDigitSet x, k ^ Nat.log k (x.count b) ≤
      ∑ b ∈ activeDigitSet x, x.count b :=
    Finset.sum_le_sum fun b hb ↦ Nat.pow_log_le_self k (mem_activeDigitSet.mp hb)
  rw [sum_count_activeDigitSet x] at hpow
  exact hpow.trans_eq hlen

/-- Integer form of the fixed-point exponent inequality:
`(∑_{b ∈ S} k^{n_b}) - 2 |S| ≤ ∑_{b ∈ S} n_b`. -/
theorem fixedPt_exponent_ineq_int {k : ℕ} (hk : 2 ≤ k) {x : List (Fin k)}
    (hx : Function.IsFixedPt (peaPattern k) x) :
    (∑ b ∈ activeDigitSet x, (k : ℤ) ^ Nat.log k (x.count b)) -
        2 * (activeDigitSet x).card ≤
      ∑ b ∈ activeDigitSet x, (Nat.log k (x.count b) : ℤ) := by
  have hnat : ((∑ b ∈ activeDigitSet x, k ^ Nat.log k (x.count b) : ℕ) : ℤ) ≤
      (((∑ b ∈ activeDigitSet x, Nat.log k (x.count b)) + 2 * (activeDigitSet x).card : ℕ) : ℤ) :=
    Nat.cast_le.mpr (fixedPt_exponent_ineq hk hx)
  push_cast at hnat
  omega

/-- Block-indexed integer form of the fixed-point exponent inequality over the `r` active blocks
in descending order. -/
theorem fixedPt_block_exponent_ineq_int {k : ℕ} (hk : 2 ≤ k) {x : List (Fin k)}
    (hx : Function.IsFixedPt (peaPattern k) x) :
    (∑ j : Fin (activeDigits k x).length,
        (k : ℤ) ^ Nat.log k (x.count (activeDigits k x)[j])) -
        2 * (activeDigits k x).length ≤
      ∑ j : Fin (activeDigits k x).length,
        (Nat.log k (x.count (activeDigits k x)[j]) : ℤ) := by
  rw [sum_fin_activeDigits x (fun b ↦ (k : ℤ) ^ Nat.log k (x.count b)),
    sum_fin_activeDigits x (fun b ↦ (Nat.log k (x.count b) : ℤ)),
    length_activeDigits x]
  exact fixedPt_exponent_ineq_int hk hx

/-! ### Periodic-point and `p`-cycle exponent inequalities -/

private lemma sum_fin_shift {p : ℕ} (hp : 0 < p) (f : Fin p → ℕ) :
    ∑ i : Fin p, f ⟨(i.1 + 1) % p, Nat.mod_lt _ hp⟩ = ∑ i : Fin p, f i := by
  refine Finset.sum_bij (fun i _ ↦ (⟨(i.1 + 1) % p, Nat.mod_lt _ hp⟩ : Fin p))
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ (fun _ _ ↦ rfl)
  · intro i₁ _ i₂ _ heq
    have hmod : (i₁.1 + 1) % p = (i₂.1 + 1) % p := congrArg Fin.val heq
    apply Fin.ext
    by_cases h1 : i₁.1 + 1 < p <;> by_cases h2 : i₂.1 + 1 < p
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod; omega
    · have hi2 : i₂.1 + 1 = p := by omega
      rw [Nat.mod_eq_of_lt h1, hi2, Nat.mod_self] at hmod; omega
    · have hi1 : i₁.1 + 1 = p := by omega
      rw [hi1, Nat.mod_self, Nat.mod_eq_of_lt h2] at hmod; omega
    · omega
  · intro j _
    by_cases hj : j.1 = 0
    · refine ⟨⟨p - 1, by omega⟩, Finset.mem_univ _, Fin.ext ?_⟩
      have hsub : p - 1 + 1 = p := by omega
      simp [hsub, hj]
    · refine ⟨⟨j.1 - 1, by omega⟩, Finset.mem_univ _, Fin.ext ?_⟩
      have hsub : j.1 - 1 + 1 = j.1 := by omega
      simpa [hsub] using Nat.mod_eq_of_lt j.2

/-- For any base `k ≥ 2` and `p`-periodic point `x` of `𝒫_k` (`p > 0`), the summed exponent
inequality holds along the entire orbit of length `p`. -/
theorem periodicPt_exponent_ineq {k p : ℕ} (hk : 2 ≤ k) (hp : 0 < p) {x : List (Fin k)}
    (hx : Function.IsPeriodicPt (peaPattern k) p x) :
    ∑ i : Fin p, ∑ b ∈ activeDigitSet x, k ^ Nat.log k (((peaPattern k)^[i.1] x).count b) ≤
      (∑ i : Fin p, ∑ b ∈ activeDigitSet x, Nat.log k (((peaPattern k)^[i.1] x).count b)) +
        2 * p * (activeDigitSet x).card := by
  have hstep_le : ∀ i : Fin p,
      ∑ b ∈ activeDigitSet x, k ^ Nat.log k (((peaPattern k)^[i.1] x).count b) ≤
        ((peaPattern k)^[i.1] x).length := by
    intro i
    calc ∑ b ∈ activeDigitSet x, k ^ Nat.log k (((peaPattern k)^[i.1] x).count b)
        = ∑ b ∈ activeDigitSet ((peaPattern k)^[i.1] x),
            k ^ Nat.log k (((peaPattern k)^[i.1] x).count b) := by
          rw [activeDigitSet_iterate_eq_of_isPeriodicPt hp hx i.1]
      _ ≤ ∑ b ∈ activeDigitSet ((peaPattern k)^[i.1] x), ((peaPattern k)^[i.1] x).count b :=
          Finset.sum_le_sum fun b hb ↦ Nat.pow_log_le_self k (mem_activeDigitSet.mp hb)
      _ = ((peaPattern k)^[i.1] x).length := sum_count_activeDigitSet _
  have hstep_eq : ∀ i : Fin p,
      ((peaPattern k)^[(i.1 + 1) % p] x).length =
        (∑ b ∈ activeDigitSet x, Nat.log k (((peaPattern k)^[i.1] x).count b)) +
          2 * (activeDigitSet x).card := by
    intro i
    have hnext : (peaPattern k)^[(i.1 + 1) % p] x = peaPattern k ((peaPattern k)^[i.1] x) := by
      rw [← Function.iterate_succ_apply' (peaPattern k) i.1 x]
      by_cases hi : i.1 + 1 < p
      · rw [Nat.mod_eq_of_lt hi]
      · have hip : i.1 + 1 = p := by omega
        rw [Nat.succ_eq_add_one, hip, Nat.mod_self, hx.eq]
        rfl
    rw [hnext, length_peaPattern_eq_sum_add_two_mul_card hk,
      activeDigitSet_iterate_eq_of_isPeriodicPt hp hx i.1]
  have hsum_le :
      ∑ i : Fin p, ∑ b ∈ activeDigitSet x, k ^ Nat.log k (((peaPattern k)^[i.1] x).count b) ≤
        ∑ i : Fin p, ((peaPattern k)^[i.1] x).length :=
    Finset.sum_le_sum fun i _ ↦ hstep_le i
  have hshift := sum_fin_shift hp (fun i : Fin p ↦ ((peaPattern k)^[i.1] x).length)
  have hsum_eq :
      ∑ i : Fin p, ((peaPattern k)^[i.1] x).length =
        (∑ i : Fin p, ∑ b ∈ activeDigitSet x, Nat.log k (((peaPattern k)^[i.1] x).count b)) +
          2 * p * (activeDigitSet x).card := by
    rw [← hshift]
    calc ∑ i : Fin p, ((peaPattern k)^[(i.1 + 1) % p] x).length
        = ∑ i : Fin p,
            ((∑ b ∈ activeDigitSet x, Nat.log k (((peaPattern k)^[i.1] x).count b)) +
              2 * (activeDigitSet x).card) := Finset.sum_congr rfl fun i _ ↦ hstep_eq i
      _ = (∑ i : Fin p, ∑ b ∈ activeDigitSet x, Nat.log k (((peaPattern k)^[i.1] x).count b)) +
            p * (2 * (activeDigitSet x).card) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul]
      _ = (∑ i : Fin p, ∑ b ∈ activeDigitSet x, Nat.log k (((peaPattern k)^[i.1] x).count b)) +
            2 * p * (activeDigitSet x).card := by
          rw [← mul_assoc, mul_comm p 2]
  exact hsum_le.trans_eq hsum_eq

/-- Integer form of the periodic-point exponent inequality along a `p`-cycle. -/
theorem periodicPt_exponent_ineq_int {k p : ℕ} (hk : 2 ≤ k) (hp : 0 < p) {x : List (Fin k)}
    (hx : Function.IsPeriodicPt (peaPattern k) p x) :
    (∑ i : Fin p, ∑ b ∈ activeDigitSet x,
        (k : ℤ) ^ Nat.log k (((peaPattern k)^[i.1] x).count b)) -
        2 * p * (activeDigitSet x).card ≤
      ∑ i : Fin p, ∑ b ∈ activeDigitSet x,
        (Nat.log k (((peaPattern k)^[i.1] x).count b) : ℤ) := by
  have hnat :
      ((∑ i : Fin p, ∑ b ∈ activeDigitSet x,
          k ^ Nat.log k (((peaPattern k)^[i.1] x).count b) : ℕ) : ℤ) ≤
      (((∑ i : Fin p, ∑ b ∈ activeDigitSet x, Nat.log k (((peaPattern k)^[i.1] x).count b)) +
          2 * p * (activeDigitSet x).card : ℕ) : ℤ) :=
    Nat.cast_le.mpr (periodicPt_exponent_ineq hk hp hx)
  push_cast at hnat
  omega

/-- Every entry of an explicit `p`-cycle is an iterate of its initial word. -/
lemma cycle_eq_iterate {k p : ℕ} (hp : 0 < p) (cycle : Fin p → List (Fin k))
    (hcyc : ∀ i : Fin p, peaPattern k (cycle i) = cycle ⟨(i.1 + 1) % p, Nat.mod_lt _ hp⟩)
    (n : ℕ) :
    (peaPattern k)^[n] (cycle ⟨0, hp⟩) = cycle ⟨n % p, Nat.mod_lt _ hp⟩ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, hcyc]
    congr 1
    exact Fin.ext (by simp [Nat.add_mod])

/-- Every word in an explicit `p`-cycle has the same set of active digits. -/
theorem cycle_activeDigitSet_const {k p : ℕ} (hp : 0 < p) (cycle : Fin p → List (Fin k))
    (hcyc : ∀ i : Fin p, peaPattern k (cycle i) = cycle ⟨(i.1 + 1) % p, Nat.mod_lt _ hp⟩)
    (i : Fin p) :
    activeDigitSet (cycle i) = activeDigitSet (cycle ⟨0, hp⟩) := by
  have hper : Function.IsPeriodicPt (peaPattern k) p (cycle ⟨0, hp⟩) := by
    change (peaPattern k)^[p] (cycle ⟨0, hp⟩) = cycle ⟨0, hp⟩
    rw [cycle_eq_iterate hp cycle hcyc p]; simp
  have hi : cycle i = (peaPattern k)^[i.1] (cycle ⟨0, hp⟩) := by
    rw [cycle_eq_iterate hp cycle hcyc i.1]
    congr 1; exact Fin.ext (Nat.mod_eq_of_lt i.2).symm
  rw [hi]
  exact activeDigitSet_iterate_eq_of_isPeriodicPt hp hper i.1

/-- Exponent inequality for an explicit `p`-cycle family of words under `𝒫_k`. -/
theorem cycle_exponent_ineq_int {k p : ℕ} (hk : 2 ≤ k) (hp : 0 < p)
    (cycle : Fin p → List (Fin k))
    (hcyc : ∀ i : Fin p, peaPattern k (cycle i) = cycle ⟨(i.1 + 1) % p, Nat.mod_lt _ hp⟩) :
    (∑ i : Fin p, ∑ b ∈ activeDigitSet (cycle ⟨0, hp⟩),
        (k : ℤ) ^ Nat.log k ((cycle i).count b)) -
        2 * p * (activeDigitSet (cycle ⟨0, hp⟩)).card ≤
      ∑ i : Fin p, ∑ b ∈ activeDigitSet (cycle ⟨0, hp⟩),
        (Nat.log k ((cycle i).count b) : ℤ) := by
  have hper : Function.IsPeriodicPt (peaPattern k) p (cycle ⟨0, hp⟩) := by
    change (peaPattern k)^[p] (cycle ⟨0, hp⟩) = cycle ⟨0, hp⟩
    rw [cycle_eq_iterate hp cycle hcyc p]; simp
  have hcongr : ∀ i : Fin p, (peaPattern k)^[i.1] (cycle ⟨0, hp⟩) = cycle i := fun i ↦ by
    rw [cycle_eq_iterate hp cycle hcyc i.1]
    congr 1; exact Fin.ext (Nat.mod_eq_of_lt i.2)
  have h := periodicPt_exponent_ineq_int hk hp hper
  have hl :
      (∑ i : Fin p, ∑ b ∈ activeDigitSet (cycle ⟨0, hp⟩),
          (k : ℤ) ^ Nat.log k (((peaPattern k)^[i.1] (cycle ⟨0, hp⟩)).count b)) =
        ∑ i : Fin p, ∑ b ∈ activeDigitSet (cycle ⟨0, hp⟩),
          (k : ℤ) ^ Nat.log k ((cycle i).count b) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [hcongr i]
  have hr :
      (∑ i : Fin p, ∑ b ∈ activeDigitSet (cycle ⟨0, hp⟩),
          (Nat.log k (((peaPattern k)^[i.1] (cycle ⟨0, hp⟩)).count b) : ℤ)) =
        ∑ i : Fin p, ∑ b ∈ activeDigitSet (cycle ⟨0, hp⟩),
          (Nat.log k ((cycle i).count b) : ℤ) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [hcongr i]
  rw [hl, hr] at h
  exact h

/-! ### Structural fixed-point bounds -/

private lemma add_one_le_pow {k : ℕ} (hk : 3 ≤ k) (m : ℕ) : m + 1 ≤ k ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc m + 1 + 1 ≤ (m + 1) * 3 := by omega
      _ ≤ k ^ m * k := Nat.mul_le_mul ih hk
      _ = k ^ (m + 1) := by rw [pow_succ]

private lemma add_base_add_two_le_pow {k : ℕ} (hk : 3 ≤ k) {m : ℕ} (hm : 2 ≤ m) :
    m + k + 2 ≤ k ^ m := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hm
  clear hm
  induction t with
  | zero =>
    have hsq : 3 * k ≤ k * k := Nat.mul_le_mul_right k hk
    rw [add_zero, pow_two]; omega
  | succ t ih =>
    calc 2 + (t + 1) + k + 2 ≤ (2 + t + k + 2) * 3 := by omega
      _ ≤ k ^ (2 + t) * k := Nat.mul_le_mul ih hk
      _ = k ^ (2 + (t + 1)) := by rw [← Nat.add_assoc, pow_succ]

/-- For every base `k ≥ 3` and fixed point `x` of `𝒫_k`, every symbol occurs strictly fewer than
`k^2` times in `x`. -/
theorem fixedPt_count_lt_sq {k : ℕ} (hk : 3 ≤ k) {x : List (Fin k)}
    (hx : Function.IsFixedPt (peaPattern k) x) (b : Fin k) :
    x.count b < k ^ 2 := by
  by_contra hnot
  have hge : k ^ 2 ≤ x.count b := Nat.le_of_not_lt hnot
  have hpos : 0 < x.count b := lt_of_lt_of_le (by nlinarith) hge
  have hb_mem : b ∈ activeDigitSet x := mem_activeDigitSet.mpr hpos.ne'
  have hlog : 2 ≤ Nat.log k (x.count b) := Nat.le_log_of_pow_le (by omega) hge
  have hineq := fixedPt_exponent_ineq (by omega) hx
  have hcard_pos : 1 ≤ (activeDigitSet x).card := Finset.card_pos.mpr ⟨b, hb_mem⟩
  have hcard_le : (activeDigitSet x).card ≤ k := card_activeDigitSet_le x
  have hlhs_split := (Finset.add_sum_erase (activeDigitSet x)
    (fun d ↦ k ^ Nat.log k (x.count d)) hb_mem).symm
  have hrhs_split := (Finset.add_sum_erase (activeDigitSet x)
    (fun d ↦ Nat.log k (x.count d)) hb_mem).symm
  have hb_bound := add_base_add_two_le_pow hk hlog
  have herase_bound :
      (∑ d ∈ (activeDigitSet x).erase b, Nat.log k (x.count d)) +
          ((activeDigitSet x).card - 1) ≤
        ∑ d ∈ (activeDigitSet x).erase b, k ^ Nat.log k (x.count d) := by
    rw [← Finset.card_erase_of_mem hb_mem]
    calc (∑ d ∈ (activeDigitSet x).erase b, Nat.log k (x.count d)) +
            ((activeDigitSet x).erase b).card
        = ∑ d ∈ (activeDigitSet x).erase b, (Nat.log k (x.count d) + 1) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
      _ ≤ ∑ d ∈ (activeDigitSet x).erase b, k ^ Nat.log k (x.count d) :=
            Finset.sum_le_sum fun d _ ↦ add_one_le_pow hk _
  omega

private lemma log_count_eq_one_of_ge {k : ℕ} (hk : 3 ≤ k) {x : List (Fin k)}
    (hx : Function.IsFixedPt (peaPattern k) x) {b : Fin k} (hb : k ≤ x.count b) :
    Nat.log k (x.count b) = 1 := by
  have hlt : x.count b < k ^ 2 := fixedPt_count_lt_sq hk hx b
  have hge1 : 1 ≤ Nat.log k (x.count b) :=
    Nat.le_log_of_pow_le (by omega) (by simpa [pow_one] using hb)
  have hlt2 : Nat.log k (x.count b) < 2 := Nat.log_lt_of_lt_pow (by omega) hlt
  omega

private lemma fixedPt_sum_log_eq_card_ge {k : ℕ} (hk : 3 ≤ k) {x : List (Fin k)}
    (hx : Function.IsFixedPt (peaPattern k) x) :
    ∑ b ∈ activeDigitSet x, Nat.log k (x.count b) =
      ((activeDigitSet x).filter (fun b ↦ k ≤ x.count b)).card := by
  rw [← Finset.sum_filter_add_sum_filter_not (activeDigitSet x) (fun b ↦ k ≤ x.count b)]
  have h1 : ∑ b ∈ (activeDigitSet x).filter (fun b ↦ k ≤ x.count b), Nat.log k (x.count b) =
      ((activeDigitSet x).filter (fun b ↦ k ≤ x.count b)).card := by
    calc ∑ b ∈ (activeDigitSet x).filter (fun b ↦ k ≤ x.count b), Nat.log k (x.count b)
        = ∑ _b ∈ (activeDigitSet x).filter (fun b ↦ k ≤ x.count b), 1 :=
          Finset.sum_congr rfl fun b hb ↦ log_count_eq_one_of_ge hk hx (Finset.mem_filter.mp hb).2
      _ = ((activeDigitSet x).filter (fun b ↦ k ≤ x.count b)).card := by simp
  have h0 : ∑ b ∈ (activeDigitSet x).filter (fun b ↦ ¬k ≤ x.count b), Nat.log k (x.count b) = 0 :=
    Finset.sum_eq_zero fun b hb ↦ Nat.log_of_lt (Nat.lt_of_not_ge (Finset.mem_filter.mp hb).2)
  rw [h1, h0, add_zero]

private lemma fixedPt_length_eq_two_mul_card_add_ge {k : ℕ} (hk : 3 ≤ k) {x : List (Fin k)}
    (hx : Function.IsFixedPt (peaPattern k) x) :
    x.length = 2 * (activeDigitSet x).card +
      ((activeDigitSet x).filter (fun b ↦ k ≤ x.count b)).card := by
  have hlen := length_peaPattern_eq_sum_add_two_mul_card (by omega) x
  rw [hx.eq, fixedPt_sum_log_eq_card_ge hk hx] at hlen
  omega

/-- For every base `k ≥ 4` and fixed point `x` of `𝒫_k`, at most one symbol occurs at least `k`
times in `x`. -/
theorem fixedPt_card_ge_base_le_one {k : ℕ} (hk : 4 ≤ k) {x : List (Fin k)}
    (hx : Function.IsFixedPt (peaPattern k) x) :
    ((activeDigitSet x).filter (fun b ↦ k ≤ x.count b)).card ≤ 1 := by
  set S := activeDigitSet x
  set A₁ := S.filter (fun b ↦ k ≤ x.count b)
  set A₀ := S.filter (fun b ↦ ¬k ≤ x.count b)
  have hcard_split : A₁.card + A₀.card = S.card :=
    card_filter_add_card_filter_not S (fun b ↦ k ≤ x.count b)
  have hcard_le : S.card ≤ k := card_activeDigitSet_le x
  have hlhs : ∑ b ∈ S, k ^ Nat.log k (x.count b) = k * A₁.card + A₀.card := by
    have h1 : ∑ b ∈ A₁, k ^ Nat.log k (x.count b) = k * A₁.card := by
      calc ∑ b ∈ A₁, k ^ Nat.log k (x.count b)
          = ∑ _b ∈ A₁, k := Finset.sum_congr rfl fun b hb ↦ by
              rw [log_count_eq_one_of_ge (by omega) hx (Finset.mem_filter.mp hb).2, pow_one]
        _ = k * A₁.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have h0 : ∑ b ∈ A₀, k ^ Nat.log k (x.count b) = A₀.card := by
      calc ∑ b ∈ A₀, k ^ Nat.log k (x.count b)
          = ∑ _b ∈ A₀, 1 := Finset.sum_congr rfl fun b hb ↦ by
              rw [Nat.log_of_lt (Nat.lt_of_not_ge (Finset.mem_filter.mp hb).2), pow_zero]
        _ = A₀.card := by simp
    rw [← Finset.sum_filter_add_sum_filter_not S (fun b ↦ k ≤ x.count b), h1, h0]
  have hineq := fixedPt_exponent_ineq (by omega) hx
  have hlog_sum := fixedPt_sum_log_eq_card_ge (by omega) hx
  have hbase_ineq : k * A₁.card + A₀.card ≤ A₁.card + 2 * (A₁.card + A₀.card) := by
    change ∑ b ∈ S, k ^ Nat.log k (x.count b) ≤
      (∑ b ∈ S, Nat.log k (x.count b)) + 2 * S.card at hineq
    change ∑ b ∈ S, Nat.log k (x.count b) = A₁.card at hlog_sum
    omega
  have hmul : (k - 2) * A₁.card ≤ k := by
    have h2 : (k - 2) * A₁.card = k * A₁.card - 2 * A₁.card := Nat.sub_mul k 2 A₁.card
    omega
  by_cases hk5 : 5 ≤ k
  · by_contra hgt
    have h2 : (k - 2) * 2 ≤ (k - 2) * A₁.card := Nat.mul_le_mul_left (k - 2) (by omega)
    omega
  · have hk4 : k = 4 := by omega
    subst hk4
    by_contra hgt
    have hA1 : A₁.card = 2 := by omega
    have hA0 : A₀.card = 2 := by omega
    have hS4 : S.card = 4 := by omega
    have hlen : x.length = 10 := by
      have h := fixedPt_length_eq_two_mul_card_add_ge (by omega) hx
      change x.length = 2 * S.card + A₁.card at h; omega
    have hsum_split : (∑ b ∈ A₁, x.count b) + (∑ b ∈ A₀, x.count b) = 10 := by
      rw [Finset.sum_filter_add_sum_filter_not S (fun b ↦ 4 ≤ x.count b),
        sum_count_activeDigitSet x, hlen]
    have hsum1_ge : 8 ≤ ∑ b ∈ A₁, x.count b := by
      calc 8 = ∑ _b ∈ A₁, 4 := by rw [Finset.sum_const, smul_eq_mul, hA1]
        _ ≤ ∑ b ∈ A₁, x.count b := Finset.sum_le_sum fun b hb ↦ (Finset.mem_filter.mp hb).2
    have hsum0_ge : 2 ≤ ∑ b ∈ A₀, x.count b := by
      rw [← hA0]
      exact card_le_sum_count (Finset.filter_subset _ S)
    have hA1_val : ∀ b ∈ A₁, x.count b = 4 :=
      eq_of_le_of_sum_eq_mul (fun b hb ↦ (Finset.mem_filter.mp hb).2) (by omega)
    have hA0_val : ∀ b ∈ A₀, x.count b = 1 :=
      eq_of_le_of_sum_eq_mul (fun b hb ↦ by
        have := mem_activeDigitSet.mp (Finset.mem_filter.mp hb).1; omega) (by omega)
    have hSuniv : S = Finset.univ := Finset.eq_univ_of_card S (by simp [hS4])
    have hd1_mem : (1 : Fin 4) ∈ S := by rw [hSuniv]; exact Finset.mem_univ _
    have hd1_ne : x.count (1 : Fin 4) ≠ 0 := mem_activeDigitSet.mp hd1_mem
    have hbase_cnt : ∀ b ∈ S, (baseDigits 4 (x.count b)).count (1 : Fin 4) = 1 := by
      intro b hb
      by_cases h4 : 4 ≤ x.count b
      · rw [hA1_val b (Finset.mem_filter.mpr ⟨hb, h4⟩)]; decide
      · rw [hA0_val b (Finset.mem_filter.mpr ⟨hb, h4⟩)]; decide
    have hcnt1 : x.count (1 : Fin 4) = 5 := by
      have hcp := count_peaPattern x (1 : Fin 4)
      rw [hx.eq] at hcp
      have hsum_ones : ∑ b ∈ S, (baseDigits 4 (x.count b)).count (1 : Fin 4) = 4 := by
        calc ∑ b ∈ S, (baseDigits 4 (x.count b)).count (1 : Fin 4)
            = ∑ _b ∈ S, 1 := Finset.sum_congr rfl hbase_cnt
          _ = 4 := by simp [hS4]
      change x.count (1 : Fin 4) = (if x.count (1 : Fin 4) = 0 then 0 else 1) +
        ∑ b ∈ S, (baseDigits 4 (x.count b)).count (1 : Fin 4) at hcp
      split_ifs at hcp <;> omega
    by_cases h4 : 4 ≤ x.count (1 : Fin 4)
    · have := hA1_val (1 : Fin 4) (Finset.mem_filter.mpr ⟨hd1_mem, h4⟩); omega
    · have := hA0_val (1 : Fin 4) (Finset.mem_filter.mpr ⟨hd1_mem, h4⟩); omega

/-! ### Universal multi-digit fixed-point families (`k ≥ 4`) -/

/-- The fixed point in base `k ≥ 4` omitting a single digit `d ≠ 1`, generated from counts
`c 1 = k + 1`, `c d = 0`, and `c j = 1` for all other digits `j`. -/
@[expose] def multiDigitFixedPtOmit (k : ℕ) (d : Fin k) : List (Fin k) :=
  peaFromCounts k (fun j ↦ if j.val = 1 then k + 1 else if j = d then 0 else 1)

/-- Defining equation for `multiDigitFixedPtOmit`. -/
lemma multiDigitFixedPtOmit_def (k : ℕ) (d : Fin k) :
    multiDigitFixedPtOmit k d =
      peaFromCounts k (fun j ↦ if j.val = 1 then k + 1 else if j = d then 0 else 1) :=
  rfl

/-- The fixed point in base `k ≥ 4` using all `k` digits, generated from counts
`c 1 = k + 1`, `c 2 = 2`, and `c j = 1` for all other digits `j`. -/
@[expose] def multiDigitFixedPtAll (k : ℕ) : List (Fin k) :=
  peaFromCounts k (fun j ↦ if j.val = 1 then k + 1 else if j.val = 2 then 2 else 1)

/-- Defining equation for `multiDigitFixedPtAll`. -/
lemma multiDigitFixedPtAll_def (k : ℕ) :
    multiDigitFixedPtAll k =
      peaFromCounts k (fun j ↦ if j.val = 1 then k + 1 else if j.val = 2 then 2 else 1) :=
  rfl

private lemma baseDigits_add_one {k : ℕ} (hk : 4 ≤ k) :
    baseDigits k (k + 1) = [⟨1, by omega⟩, ⟨1, by omega⟩] := by
  have hsq : k + 1 < k * k := by nlinarith
  have hdiv : (k + 1) / k = 1 := by
    have h1k : 1 / k = 0 := Nat.div_eq_of_lt (by omega)
    rw [Nat.add_comm, Nat.add_div_right 1 (by omega)]; omega
  have hmod : (k + 1) % k = 1 := by
    rw [Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
  rw [baseDigits_two_digit (by omega) (by omega) hsq]
  simp [hdiv, hmod]

/-- Exact digit counts of `multiDigitFixedPtOmit k d` for `k ≥ 4` and `d ≠ 1`. -/
lemma count_multiDigitFixedPtOmit {k : ℕ} (hk : 4 ≤ k) (d : Fin k) (hd : d.val ≠ 1) (b : Fin k) :
    (multiDigitFixedPtOmit k d).count b =
      if b.val = 1 then k + 1 else if b = d then 0 else 1 := by
  set c : Fin k → ℕ := fun j ↦ if j.val = 1 then k + 1 else if j = d then 0 else 1
  rw [multiDigitFixedPtOmit_def, count_peaFromCounts]
  have hbase1 := baseDigits_add_one hk
  have hbase_one : baseDigits k 1 = [⟨1, by omega⟩] :=
    baseDigits_of_lt (by omega) (by omega) (by omega)
  have hsum : (∑ j : Fin k, if c j = 0 then 0 else (baseDigits k (c j)).count b) =
      if b.val = 1 then k else 0 := by
    by_cases hb1 : b.val = 1
    · have hbeq : (⟨1, by omega⟩ : Fin k) = b := Fin.ext hb1.symm
      have hterm : ∀ j : Fin k,
          (if c j = 0 then 0 else (baseDigits k (c j)).count b) +
            (if j = d then 1 else 0) = 1 + (if j.val = 1 then 1 else 0) := by
        intro j
        by_cases hj1 : j.val = 1
        · have hjd : j ≠ d := fun h ↦ hd (h ▸ hj1)
          have hcj : c j = k + 1 := by simp [c, hj1]
          simp [hcj, hbase1, hbeq, hj1, hjd]
        · by_cases hjd : j = d
          · subst hjd
            have hcj : c j = 0 := by simp [c, hd]
            simp [hcj, hd]
          · have hcj : c j = 1 := by simp [c, hj1, hjd]
            simp [hcj, hbase_one, hbeq, hj1, hjd]
      have htot : (∑ j : Fin k, if c j = 0 then 0 else (baseDigits k (c j)).count b) + 1 =
          k + 1 := by
        calc (∑ j : Fin k, if c j = 0 then 0 else (baseDigits k (c j)).count b) + 1
            = ∑ j : Fin k, ((if c j = 0 then 0 else (baseDigits k (c j)).count b) +
                (if j = d then 1 else 0)) := by
              rw [Finset.sum_add_distrib, sum_ite_eq_self d]
          _ = ∑ j : Fin k, (1 + if j.val = 1 then 1 else 0) :=
              Finset.sum_congr rfl fun j _ ↦ hterm j
          _ = k + 1 := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one,
                sum_ite_val_eq 1 (by omega)]
      simp only [hb1, ↓reduceIte]; omega
    · have hbne : (⟨1, by omega⟩ : Fin k) ≠ b := fun h ↦ hb1 (congrArg Fin.val h).symm
      simp only [hb1, ↓reduceIte]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hj1 : j.val = 1
      · have hcj : c j = k + 1 := by simp [c, hj1]
        simp [hcj, hbase1, hbne]
      · by_cases hjd : j = d
        · subst hjd
          have hcj : c j = 0 := by simp [c, hd]
          simp [hcj]
        · have hcj : c j = 1 := by simp [c, hj1, hjd]
          simp [hcj, hbase_one, hbne]
  rw [hsum]
  by_cases hb1 : b.val = 1
  · simp [hb1]; omega
  · by_cases hbd : b = d
    · subst hbd; simp [hd]
    · simp [hb1, hbd]

/-- For every base `k ≥ 4` and digit `d ≠ 1`, `multiDigitFixedPtOmit k d` is a nonempty fixed
point of `𝒫_k`. -/
theorem isFixedPt_multiDigitFixedPtOmit {k : ℕ} (hk : 4 ≤ k) (d : Fin k) (hd : d.val ≠ 1) :
    Function.IsFixedPt (peaPattern k) (multiDigitFixedPtOmit k d) ∧
      multiDigitFixedPtOmit k d ≠ [] := by
  constructor
  · change peaPattern k (multiDigitFixedPtOmit k d) = multiDigitFixedPtOmit k d
    rw [peaPattern_def]
    conv_rhs => rw [multiDigitFixedPtOmit_def]
    congr 1; funext b; exact count_multiDigitFixedPtOmit hk d hd b
  · rw [multiDigitFixedPtOmit_def, ne_eq, peaFromCounts_eq_nil_iff]
    push Not
    exact ⟨⟨1, by omega⟩, by simp⟩

/-- Exact digit counts of `multiDigitFixedPtAll k` for `k ≥ 4`. -/
lemma count_multiDigitFixedPtAll {k : ℕ} (hk : 4 ≤ k) (b : Fin k) :
    (multiDigitFixedPtAll k).count b =
      if b.val = 1 then k + 1 else if b.val = 2 then 2 else 1 := by
  set c : Fin k → ℕ := fun j ↦ if j.val = 1 then k + 1 else if j.val = 2 then 2 else 1
  rw [multiDigitFixedPtAll_def, count_peaFromCounts]
  have hbase1 := baseDigits_add_one hk
  have hbase2 : baseDigits k 2 = [⟨2, by omega⟩] :=
    baseDigits_of_lt (by omega) (by omega) (by omega)
  have hbase_one : baseDigits k 1 = [⟨1, by omega⟩] :=
    baseDigits_of_lt (by omega) (by omega) (by omega)
  have hsum : (∑ j : Fin k, if c j = 0 then 0 else (baseDigits k (c j)).count b) =
      if b.val = 1 then k else if b.val = 2 then 1 else 0 := by
    by_cases hb1 : b.val = 1
    · have hbeq1 : (⟨1, by omega⟩ : Fin k) = b := Fin.ext hb1.symm
      have hbne2 : (⟨2, by omega⟩ : Fin k) ≠ b := fun h ↦ by
        have := congrArg Fin.val h; simp at this; omega
      have hterm : ∀ j : Fin k,
          (if c j = 0 then 0 else (baseDigits k (c j)).count b) +
            (if j.val = 2 then 1 else 0) = 1 + (if j.val = 1 then 1 else 0) := by
        intro j
        by_cases hj1 : j.val = 1
        · have hcj : c j = k + 1 := by simp [c, hj1]
          simp [hcj, hbase1, hbeq1, hj1]
        · by_cases hj2 : j.val = 2
          · have hcj : c j = 2 := by simp [c, hj2]
            simp [hcj, hbase2, hbne2, hj2]
          · have hcj : c j = 1 := by simp [c, hj1, hj2]
            simp [hcj, hbase_one, hbeq1, hj1, hj2]
      have htot : (∑ j : Fin k, if c j = 0 then 0 else (baseDigits k (c j)).count b) + 1 =
          k + 1 := by
        calc (∑ j : Fin k, if c j = 0 then 0 else (baseDigits k (c j)).count b) + 1
            = ∑ j : Fin k, ((if c j = 0 then 0 else (baseDigits k (c j)).count b) +
                (if j.val = 2 then 1 else 0)) := by
              rw [Finset.sum_add_distrib, sum_ite_val_eq 2 (by omega)]
          _ = ∑ j : Fin k, (1 + if j.val = 1 then 1 else 0) :=
              Finset.sum_congr rfl fun j _ ↦ hterm j
          _ = k + 1 := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one,
                sum_ite_val_eq 1 (by omega)]
      simp only [hb1, ↓reduceIte]; omega
    · have hbne1 : (⟨1, by omega⟩ : Fin k) ≠ b := fun h ↦ hb1 (congrArg Fin.val h).symm
      by_cases hb2 : b.val = 2
      · have hbeq2 : (⟨2, by omega⟩ : Fin k) = b := Fin.ext hb2.symm
        simp only [hb2, ↓reduceIte]
        have hterm : ∀ j : Fin k,
            (if c j = 0 then 0 else (baseDigits k (c j)).count b) =
              if j.val = 2 then 1 else 0 := by
          intro j
          by_cases hj1 : j.val = 1
          · have hcj : c j = k + 1 := by simp [c, hj1]
            have hj2 : j.val ≠ 2 := by omega
            simp [hcj, hbase1, hbne1, hj2]
          · by_cases hj2 : j.val = 2
            · have hcj : c j = 2 := by simp [c, hj2]
              simp [hcj, hbase2, hbeq2, hj2]
            · have hcj : c j = 1 := by simp [c, hj1, hj2]
              simp [hcj, hbase_one, hbne1, hj2]
        rw [Finset.sum_congr rfl fun j _ ↦ hterm j, sum_ite_val_eq 2 (by omega)]
        simp
      · have hbne2 : (⟨2, by omega⟩ : Fin k) ≠ b := fun h ↦ hb2 (congrArg Fin.val h).symm
        simp only [hb1, hb2, ↓reduceIte]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        by_cases hj1 : j.val = 1
        · have hcj : c j = k + 1 := by simp [c, hj1]
          simp [hcj, hbase1, hbne1]
        · by_cases hj2 : j.val = 2
          · have hcj : c j = 2 := by simp [c, hj2]
            simp [hcj, hbase2, hbne2]
          · have hcj : c j = 1 := by simp [c, hj1, hj2]
            simp [hcj, hbase_one, hbne1]
  rw [hsum]
  by_cases hb1 : b.val = 1
  · simp [hb1]; omega
  · by_cases hb2 : b.val = 2
    · simp [hb2]
    · simp [hb1, hb2]

/-- For every base `k ≥ 4`, `multiDigitFixedPtAll k` is a nonempty fixed point of `𝒫_k`. -/
theorem isFixedPt_multiDigitFixedPtAll {k : ℕ} (hk : 4 ≤ k) :
    Function.IsFixedPt (peaPattern k) (multiDigitFixedPtAll k) ∧
      multiDigitFixedPtAll k ≠ [] := by
  constructor
  · change peaPattern k (multiDigitFixedPtAll k) = multiDigitFixedPtAll k
    rw [peaPattern_def]
    conv_rhs => rw [multiDigitFixedPtAll_def]
    congr 1; funext b; exact count_multiDigitFixedPtAll hk b
  · rw [multiDigitFixedPtAll_def, ne_eq, peaFromCounts_eq_nil_iff]
    push Not
    exact ⟨⟨1, by omega⟩, by simp⟩

/-- Complete classification of fixed points with at least one multiplicity `≥ k` for every base
`k ≥ 4`: any such fixed point is either `multiDigitFixedPtOmit k d` (for a unique omitted digit
`d ≠ 1`) or `multiDigitFixedPtAll k`. -/
theorem fixedPt_of_exists_ge_base {k : ℕ} (hk : 4 ≤ k) {x : List (Fin k)}
    (hx : Function.IsFixedPt (peaPattern k) x) (hge : ∃ b : Fin k, k ≤ x.count b) :
    (∃ d : Fin k, d.val ≠ 1 ∧ x = multiDigitFixedPtOmit k d) ∨
      x = multiDigitFixedPtAll k := by
  set S := activeDigitSet x
  set A₁ := S.filter (fun b ↦ k ≤ x.count b)
  obtain ⟨d₀, hd₀_ge⟩ := hge
  have hd₀_mem : d₀ ∈ S := mem_activeDigitSet.mpr (by omega)
  have hd₀_A1 : d₀ ∈ A₁ := Finset.mem_filter.mpr ⟨hd₀_mem, hd₀_ge⟩
  have hA1_le : A₁.card ≤ 1 := fixedPt_card_ge_base_le_one hk hx
  have hA1_eq : A₁ = {d₀} := by
    ext b
    simp only [Finset.mem_singleton]
    exact ⟨fun hb ↦ Finset.card_le_one.mp hA1_le b hb d₀ hd₀_A1, fun h ↦ h ▸ hd₀_A1⟩
  have hA1_card : A₁.card = 1 := by rw [hA1_eq]; simp
  have hother_lt : ∀ b : Fin k, b ≠ d₀ → x.count b < k := by
    intro b hne
    by_contra hnot
    have hb_A1 : b ∈ A₁ :=
      Finset.mem_filter.mpr ⟨mem_activeDigitSet.mpr (by omega), Nat.le_of_not_lt hnot⟩
    rw [hA1_eq, Finset.mem_singleton] at hb_A1
    exact hne hb_A1
  set E := S.erase d₀
  have hE_card : E.card + 1 = S.card := Finset.card_erase_add_one hd₀_mem
  have hS_le : S.card ≤ k := card_activeDigitSet_le x
  have hE_le : E.card ≤ k - 1 := by omega
  have hlen : x.length = 2 * E.card + 3 := by
    have h := fixedPt_length_eq_two_mul_card_add_ge (by omega) hx
    change x.length = 2 * S.card + A₁.card at h; omega
  have hsum_split : x.count d₀ + ∑ b ∈ E, x.count b = 2 * E.card + 3 := by
    have h := Finset.add_sum_erase S (fun b ↦ x.count b) hd₀_mem
    rw [sum_count_activeDigitSet x, hlen] at h; exact h
  have hsum_E_ge : E.card ≤ ∑ b ∈ E, x.count b :=
    card_le_sum_count (Finset.erase_subset d₀ S)
  set u := x.count d₀ - k
  have hd₀_eq : x.count d₀ = k + u := by omega
  have hu_le : u ≤ 2 := by omega
  have hbase_d0 : baseDigits k (x.count d₀) = [⟨1, by omega⟩, ⟨u, by omega⟩] := by
    have hsq : x.count d₀ < k * k := by nlinarith
    have hdiv : x.count d₀ / k = 1 := by
      have huk : u / k = 0 := Nat.div_eq_of_lt (by omega)
      rw [hd₀_eq, Nat.add_comm, Nat.add_div_right u (by omega)]; omega
    have hmod : x.count d₀ % k = u := by
      rw [hd₀_eq, Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
    rw [baseDigits_two_digit (by omega) hd₀_ge hsq]; simp [hdiv, hmod]
  let N : Fin k → ℕ := fun q ↦ (E.filter (fun b ↦ x.count b = q.val)).card
  have hcount_formula : ∀ q : Fin k,
      x.count q = (if x.count q = 0 then 0 else 1) +
        (if q.val = 1 then 1 else 0) + (if q.val = u then 1 else 0) + N q := by
    intro q
    have hcp := count_peaPattern x q
    rw [hx.eq] at hcp
    have hsplit : (∑ b ∈ S, (baseDigits k (x.count b)).count q) =
        (baseDigits k (x.count d₀)).count q + ∑ b ∈ E, (baseDigits k (x.count b)).count q :=
      (Finset.add_sum_erase S (fun b ↦ (baseDigits k (x.count b)).count q) hd₀_mem).symm
    have hd0_cnt : (baseDigits k (x.count d₀)).count q =
        (if q.val = 1 then 1 else 0) + (if q.val = u then 1 else 0) := by
      rw [hbase_d0]
      simp only [List.count_cons, List.count_nil, beq_iff_eq, Fin.ext_iff, zero_add]
      split_ifs <;> omega
    have hE_cnt : (∑ b ∈ E, (baseDigits k (x.count b)).count q) = N q := by
      have hterm : ∀ b ∈ E, (baseDigits k (x.count b)).count q =
          if x.count b = q.val then 1 else 0 := by
        intro b hb
        have hpos : x.count b ≠ 0 := mem_activeDigitSet.mp (Finset.mem_erase.mp hb).2
        rw [baseDigits_of_lt (by omega) hpos (hother_lt b (Finset.mem_erase.mp hb).1)]
        simp only [List.count_singleton, beq_iff_eq, Fin.ext_iff]
      rw [Finset.sum_congr rfl hterm, Finset.sum_boole, Nat.cast_id]
    change x.count q = (if x.count q = 0 then 0 else 1) +
      ∑ b ∈ S, (baseDigits k (x.count b)).count q at hcp
    rw [hsplit, hd0_cnt, hE_cnt] at hcp
    omega
  have hN_bound : ∀ q : Fin k, (k + u) + q.val * N q ≤ E.card + N q + 3 := by
    intro q
    set Eq := E.filter (fun b ↦ x.count b = q.val)
    set Enq := E.filter (fun b ↦ ¬x.count b = q.val)
    have hcard_q : Eq.card + Enq.card = E.card :=
      card_filter_add_card_filter_not E (fun b ↦ x.count b = q.val)
    have hsum_q : (∑ b ∈ Eq, x.count b) = q.val * Eq.card := by
      calc ∑ b ∈ Eq, x.count b = ∑ _b ∈ Eq, q.val :=
            Finset.sum_congr rfl fun b hb ↦ (Finset.mem_filter.mp hb).2
        _ = q.val * Eq.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hsum_nq : Enq.card ≤ ∑ b ∈ Enq, x.count b :=
      card_le_sum_count ((Finset.filter_subset _ E).trans (Finset.erase_subset d₀ S))
    have hE_sum : ∑ b ∈ E, x.count b = (∑ b ∈ Eq, x.count b) + ∑ b ∈ Enq, x.count b :=
      (Finset.sum_filter_add_sum_filter_not E (fun b ↦ x.count b = q.val)
        (fun b ↦ x.count b)).symm
    change (k + u) + q.val * Eq.card ≤ E.card + Eq.card + 3
    omega
  have hN_le_E : ∀ q : Fin k, N q ≤ E.card := fun q ↦ Finset.card_filter_le _ _
  have hd0_val : d₀.val = 1 := by
    by_contra hne1
    have hcnt := hcount_formula d₀
    by_cases h0 : d₀.val = 0
    · have hN0 : N d₀ = 0 := Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun b hb ↦ by
        have := mem_activeDigitSet.mp (Finset.mem_of_mem_erase hb); omega)
      split_ifs at hcnt <;> omega
    · have hbd := hN_bound d₀
      have hNd_le := hN_le_E d₀
      by_cases hdu : d₀.val = u
      · split_ifs at hcnt <;> omega
      · have hNd_ge : 3 ≤ N d₀ := by split_ifs at hcnt <;> omega
        have hmul : 2 * N d₀ ≤ d₀.val * N d₀ := Nat.mul_le_mul_right (N d₀) (by omega)
        omega
  have hd0_cnt := hcount_formula d₀
  have hNd0_le := hN_le_E d₀
  have hu_eq_one : u = 1 := by
    by_cases hu2 : u = 2
    · split_ifs at hd0_cnt <;> omega
    · by_cases hu0 : u = 0
      · have hNd0 : N d₀ = k - 2 := by split_ifs at hd0_cnt <;> omega
        let q0 : Fin k := ⟨0, by omega⟩
        have hq0_val : q0.val = 0 := rfl
        have hN0 : N q0 = 0 :=
          Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun b hb ↦ by
            have := mem_activeDigitSet.mp (Finset.mem_of_mem_erase hb); omega)
        have hcnt0 := hcount_formula q0
        have hq0_cnt : x.count q0 = 2 := by
          simp only [hq0_val, hu0, hN0, Nat.zero_ne_one, ↓reduceIte, add_zero] at hcnt0
          by_cases h0 : x.count q0 = 0 <;> simp [h0] at hcnt0; omega
        have hq0_E : q0 ∈ E := Finset.mem_erase.mpr
          ⟨fun h ↦ by have := congrArg Fin.val h; omega, mem_activeDigitSet.mpr (by omega)⟩
        set E1 := E.filter (fun b ↦ x.count b = 1)
        have hE1_card : E1.card = k - 2 := by simpa [N, hd0_val] using hNd0
        have hinsert_sub : insert q0 E1 ⊆ E := fun b hb ↦ by
          rcases Finset.mem_insert.mp hb with rfl | hb1
          · exact hq0_E
          · exact (Finset.mem_filter.mp hb1).1
        have hinsert_card : (insert q0 E1).card = k - 1 := by
          rw [Finset.card_insert_of_notMem (by simp [E1, hq0_cnt]), hE1_card]; omega
        have hE_eq_insert : insert q0 E1 = E :=
          Finset.eq_of_subset_of_card_le hinsert_sub (by omega)
        have hE_card_full : E.card = k - 1 := by rw [← hE_eq_insert, hinsert_card]
        have hE_univ : E = Finset.univ.erase d₀ := Finset.eq_of_subset_of_card_le
          (fun b hb ↦ Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hb).1, Finset.mem_univ b⟩)
          (by rw [Finset.card_erase_of_mem (Finset.mem_univ d₀), Finset.card_univ,
              Fintype.card_fin]; omega)
        let q2 : Fin k := ⟨2, by omega⟩
        have hq2_E : q2 ∈ E := by
          rw [hE_univ]
          exact Finset.mem_erase.mpr
            ⟨fun h ↦ by have := congrArg Fin.val h; simp [q2] at this; omega, Finset.mem_univ q2⟩
        have hq2_E1 : q2 ∈ E1 := by
          rw [← hE_eq_insert] at hq2_E
          rcases Finset.mem_insert.mp hq2_E with h | h
          · exact absurd (congrArg Fin.val h) (by simp [q2, q0])
          · exact h
        have hq2_cnt1 : x.count q2 = 1 := (Finset.mem_filter.mp hq2_E1).2
        have hNq2_ge : 1 ≤ N q2 :=
          Finset.card_pos.mpr ⟨q0, Finset.mem_filter.mpr ⟨hq0_E, hq0_cnt⟩⟩
        have hcnt2 := hcount_formula q2
        split_ifs at hcnt2 <;> omega
      · omega
  have hNd0 : N d₀ = k - 2 := by split_ifs at hd0_cnt <;> omega
  set E1 := E.filter (fun b ↦ x.count b = 1)
  have hE1_card : E1.card = k - 2 := by simpa [N, hd0_val] using hNd0
  have hE_sub : E ⊆ Finset.univ.erase d₀ := fun b hb ↦
    Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hb).1, Finset.mem_univ b⟩
  have huniv_erase_card : (Finset.univ.erase d₀).card = k - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ d₀), Finset.card_univ, Fintype.card_fin]
  by_cases hE_small : E.card = k - 2
  · left
    have hE1_eq_E : E1 = E := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
    have hsdiff_card : ((Finset.univ.erase d₀) \ E).card = 1 := by
      rw [Finset.card_sdiff_of_subset hE_sub, huniv_erase_card, hE_small]; omega
    obtain ⟨d, hd_eq⟩ := Finset.card_eq_one.mp hsdiff_card
    have hd_mem : d ∈ (Finset.univ.erase d₀) \ E := by rw [hd_eq]; simp
    have hd_ne_d0 : d ≠ d₀ := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hd_mem).1).1
    have hd_val_ne1 : d.val ≠ 1 := fun h ↦ hd_ne_d0 (Fin.ext (by omega))
    have hd_not_E : d ∉ E := (Finset.mem_sdiff.mp hd_mem).2
    refine ⟨d, hd_val_ne1, ?_⟩
    rw [← hx.eq, peaPattern_def, multiDigitFixedPtOmit_def]
    congr 1; funext j
    by_cases hj1 : j.val = 1
    · have hjeq : j = d₀ := Fin.ext (by omega)
      rw [hjeq, hd₀_eq, hu_eq_one]; simp [hd0_val]
    · have hjne : j ≠ d₀ := fun h ↦ hj1 (by rw [h, hd0_val])
      by_cases hjd : j = d
      · subst hjd
        simp only [hj1, ↓reduceIte]
        by_contra hpos
        exact hd_not_E (Finset.mem_erase.mpr ⟨hjne, mem_activeDigitSet.mpr hpos⟩)
      · have hjE : j ∈ E := by
          by_contra hj_notE
          have hmem : j ∈ (Finset.univ.erase d₀) \ E :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hjne, Finset.mem_univ j⟩, hj_notE⟩
          rw [hd_eq, Finset.mem_singleton] at hmem
          exact hjd hmem
        rw [← hE1_eq_E] at hjE
        simp [hj1, hjd, (Finset.mem_filter.mp hjE).2]
  · right
    have hE_full : E.card = k - 1 := by omega
    have hE_eq_univ : E = Finset.univ.erase d₀ :=
      Finset.eq_of_subset_of_card_le hE_sub (by omega)
    have hsdiff_card : (E \ E1).card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hE_full, hE1_card]; omega
    obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hsdiff_card
    have hw_mem : w ∈ E \ E1 := by rw [hw_eq]; simp
    have hw_E : w ∈ E := (Finset.mem_sdiff.mp hw_mem).1
    have hw_not_E1 : w ∉ E1 := (Finset.mem_sdiff.mp hw_mem).2
    have hE_erase_w : E.erase w = E1 := by
      ext b
      constructor
      · intro hb
        by_contra hb1
        have hbd : b ∈ E \ E1 := Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp hb).2, hb1⟩
        rw [hw_eq, Finset.mem_singleton] at hbd
        exact (Finset.mem_erase.mp hb).1 hbd
      · intro hb
        exact Finset.mem_erase.mpr ⟨fun h ↦ hw_not_E1 (h ▸ hb), (Finset.mem_filter.mp hb).1⟩
    have hsum_E : ∑ b ∈ E, x.count b = x.count w + (k - 2) := by
      rw [← Finset.add_sum_erase E (fun b ↦ x.count b) hw_E, hE_erase_w]
      congr 1
      calc ∑ b ∈ E1, x.count b = ∑ _b ∈ E1, 1 :=
            Finset.sum_congr rfl fun b hb ↦ (Finset.mem_filter.mp hb).2
        _ = k - 2 := by simp [hE1_card]
    have hw_cnt : x.count w = 2 := by omega
    let q2 : Fin k := ⟨2, by omega⟩
    have hq2_E : q2 ∈ E := by
      rw [hE_eq_univ]
      exact Finset.mem_erase.mpr
        ⟨fun h ↦ by have := congrArg Fin.val h; simp [q2] at this; omega, Finset.mem_univ q2⟩
    have hq2_pos : x.count q2 ≠ 0 := mem_activeDigitSet.mp (Finset.mem_of_mem_erase hq2_E)
    have hNq2_ge : 1 ≤ N q2 := Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨hw_E, hw_cnt⟩⟩
    have hcnt2 := hcount_formula q2
    have hq2_not_E1 : q2 ∉ E1 := fun hmem ↦ by
      have h1 : x.count q2 = 1 := (Finset.mem_filter.mp hmem).2
      split_ifs at hcnt2 <;> omega
    have hq2_sdiff : q2 ∈ E \ E1 := Finset.mem_sdiff.mpr ⟨hq2_E, hq2_not_E1⟩
    rw [hw_eq, Finset.mem_singleton] at hq2_sdiff
    have hw_val : w.val = 2 := by rw [← hq2_sdiff]
    rw [← hx.eq, peaPattern_def, multiDigitFixedPtAll_def]
    congr 1; funext j
    by_cases hj1 : j.val = 1
    · have hjeq : j = d₀ := Fin.ext (by omega)
      rw [hjeq, hd₀_eq, hu_eq_one]; simp [hd0_val]
    · by_cases hj2 : j.val = 2
      · have hjeq : j = w := Fin.ext (by omega)
        rw [hjeq, hw_cnt]; simp [hw_val]
      · have hjE : j ∈ E := by
          rw [hE_eq_univ]
          exact Finset.mem_erase.mpr ⟨fun h ↦ hj1 (by rw [h, hd0_val]), Finset.mem_univ j⟩
        have hjE1 : j ∈ E1 := by
          rw [← hE_erase_w]
          exact Finset.mem_erase.mpr ⟨fun h ↦ hj2 (by rw [h, hw_val]), hjE⟩
        simp [hj1, hj2, (Finset.mem_filter.mp hjE1).2]

/-! ### Single-digit multiplicity bounds and fixed-point length corollaries (`k ≥ 2`) -/

/-- For every base `k ≥ 3`, any fixed point `x` of `𝒫_k` whose symbol multiplicities are all
single-digit (`< k`) satisfies `|x|_b ≤ 3` for `b ≥ 2`, `|x|_0 ≤ 1`, `|x|_b ≤ 1` for every
`b ≥ 4` distinct from `|x|_1`, and `|x|_{|x|_1} = 2` whenever `4 ≤ |x|_1`. -/
theorem fixedPt_singleDigit_bounds_general {k : ℕ} (hk3 : 3 ≤ k) {x : List (Fin k)}
    (hx : Function.IsFixedPt (peaPattern k) x) (hlt : ∀ b : Fin k, x.count b < k) :
    (∀ b : Fin k, 2 ≤ b.val → x.count b ≤ 3) ∧
      x.count ⟨0, by omega⟩ ≤ 1 ∧
      (∀ b : Fin k, 4 ≤ b.val → b.val ≠ x.count ⟨1, by omega⟩ → x.count b ≤ 1) ∧
      (4 ≤ x.count ⟨1, by omega⟩ →
        x.count ⟨x.count ⟨1, by omega⟩, hlt ⟨1, by omega⟩⟩ = 2) := by
  set S := activeDigitSet x
  have hS_le : S.card ≤ k := card_activeDigitSet_le x
  have hA1_empty : S.filter (fun b ↦ k ≤ x.count b) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun b _ ↦ Nat.not_le.mpr (hlt b)
  have hlen : x.length = 2 * S.card := by
    have h := fixedPt_length_eq_two_mul_card_add_ge hk3 hx
    change x.length = 2 * S.card + (S.filter (fun b ↦ k ≤ x.count b)).card at h
    rw [hA1_empty, Finset.card_empty, add_zero] at h; exact h
  have hsum_S : ∑ b ∈ S, x.count b = 2 * S.card := by rw [sum_count_activeDigitSet x, hlen]
  let M : Fin k → ℕ := fun q ↦ (S.filter (fun b ↦ x.count b = q.val)).card
  have hcount_formula : ∀ q : Fin k,
      x.count q = (if x.count q = 0 then 0 else 1) + M q := by
    intro q
    have hcp := count_peaPattern x q
    rw [hx.eq] at hcp
    have hterm : ∀ b ∈ S, (baseDigits k (x.count b)).count q =
        if x.count b = q.val then 1 else 0 := by
      intro b hb
      rw [baseDigits_of_lt (by omega) (mem_activeDigitSet.mp hb) (hlt b)]
      simp only [List.count_singleton, beq_iff_eq, Fin.ext_iff]
    change x.count q = (if x.count q = 0 then 0 else 1) +
      ∑ b ∈ S, (baseDigits k (x.count b)).count q at hcp
    rw [Finset.sum_congr rfl hterm, Finset.sum_boole, Nat.cast_id] at hcp
    exact hcp
  have hval_ge_two : ∀ b ∈ S, 2 ≤ x.count ⟨x.count b, hlt b⟩ := by
    intro b hb
    let v : Fin k := ⟨x.count b, hlt b⟩
    have hMv : 1 ≤ M v := Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, rfl⟩⟩
    have hcv := hcount_formula v
    change 2 ≤ x.count v
    split_ifs at hcv <;> omega
  have hzero : x.count ⟨0, by omega⟩ ≤ 1 := by
    have hM0 : M ⟨0, by omega⟩ = 0 :=
      Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun b hb ↦ mem_activeDigitSet.mp hb)
    have hcnt0 := hcount_formula ⟨0, by omega⟩
    split_ifs at hcnt0 <;> omega
  have hge2_le3 : ∀ b : Fin k, 2 ≤ b.val → x.count b ≤ 3 := by
    intro b hb_ge2
    by_cases hb_lt2 : x.count b < 2
    · omega
    · have hb_ge2_cnt : 2 ≤ x.count b := by omega
      set S1 := S.filter (fun j ↦ x.count j = 1)
      set Sge2 := S.filter (fun j ↦ ¬x.count j = 1)
      have hS_card : S1.card + Sge2.card = S.card :=
        card_filter_add_card_filter_not S (fun j ↦ x.count j = 1)
      have hS1_sum : ∑ j ∈ S1, x.count j = S1.card := by
        calc ∑ j ∈ S1, x.count j = ∑ _j ∈ S1, 1 :=
              Finset.sum_congr rfl fun j hj ↦ (Finset.mem_filter.mp hj).2
          _ = S1.card := by simp
      have hS_split : (∑ j ∈ S1, x.count j) + ∑ j ∈ Sge2, x.count j = 2 * S.card := by
        rw [Finset.sum_filter_add_sum_filter_not S (fun j ↦ x.count j = 1), hsum_S]
      have hSge2_sum : ∑ j ∈ Sge2, x.count j = S1.card + 2 * Sge2.card := by omega
      have hSge2_ge2 : ∀ j ∈ Sge2, 2 ≤ x.count j := by
        intro j hj
        have hjS := (Finset.mem_filter.mp hj).1
        have hjne := (Finset.mem_filter.mp hj).2
        have hjpos : 0 < x.count j := Nat.pos_of_ne_zero (mem_activeDigitSet.mp hjS)
        omega
      have hb_Sge2 : b ∈ Sge2 :=
        Finset.mem_filter.mpr ⟨mem_activeDigitSet.mpr (by omega), by omega⟩
      by_cases hS1_zero : S1.card = 0
      · have hconst := eq_of_le_of_sum_eq_mul hSge2_ge2 (by omega) b hb_Sge2
        omega
      · let d1 : Fin k := ⟨1, by omega⟩
        have hMd1 : M d1 = S1.card := rfl
        have hcnt1_f := hcount_formula d1
        have hcnt1_eq : x.count d1 = 1 + S1.card := by
          split_ifs at hcnt1_f <;> omega
        have hd1_Sge2 : d1 ∈ Sge2 :=
          Finset.mem_filter.mpr ⟨mem_activeDigitSet.mpr (by omega), by omega⟩
        have hd1_erase_card : (Sge2.erase d1).card + 1 = Sge2.card :=
          Finset.card_erase_add_one hd1_Sge2
        have hd1_sum := (Finset.add_sum_erase Sge2 (fun j ↦ x.count j) hd1_Sge2).symm
        have herase_sum : ∑ j ∈ Sge2.erase d1, x.count j = 2 * (Sge2.erase d1).card + 1 := by omega
        have hb_ne1 : b ≠ d1 := fun h ↦ by
          have := congrArg Fin.val h
          simp [d1] at this
          omega
        have hb_mem_e : b ∈ Sge2.erase d1 := Finset.mem_erase.mpr ⟨hb_ne1, hb_Sge2⟩
        have hbe_card : ((Sge2.erase d1).erase b).card + 1 = (Sge2.erase d1).card :=
          Finset.card_erase_add_one hb_mem_e
        have hb_sum := (Finset.add_sum_erase (Sge2.erase d1) (fun j ↦ x.count j) hb_mem_e).symm
        have hrest_ge : 2 * ((Sge2.erase d1).erase b).card ≤
            ∑ j ∈ (Sge2.erase d1).erase b, x.count j := by
          calc 2 * ((Sge2.erase d1).erase b).card
              = ∑ _j ∈ (Sge2.erase d1).erase b, 2 := by
                rw [Finset.sum_const, smul_eq_mul, mul_comm]
            _ ≤ ∑ j ∈ (Sge2.erase d1).erase b, x.count j :=
                Finset.sum_le_sum fun j hj ↦ hSge2_ge2 j (Finset.mem_of_mem_erase
                  (Finset.mem_of_mem_erase hj))
        omega
  have hge4_other : ∀ b : Fin k, 4 ≤ b.val → b.val ≠ x.count ⟨1, by omega⟩ → x.count b ≤ 1 := by
    intro b hb4 hne1
    have hMb : M b = 0 := by
      refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun j _ ↦ ?_)
      by_cases hj0 : j.val = 0
      · have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
        rw [hj_eq]; omega
      · by_cases hj1 : j.val = 1
        · have hj_eq : j = ⟨1, by omega⟩ := Fin.ext hj1
          rw [hj_eq]; exact hne1.symm
        · have hle3 := hge2_le3 j (by omega)
          omega
    have hcnt := hcount_formula b
    split_ifs at hcnt <;> omega
  refine ⟨hge2_le3, hzero, hge4_other, fun h1 ↦ ?_⟩
  let d1 : Fin k := ⟨1, by omega⟩
  have h1d : 4 ≤ x.count d1 := h1
  let v : Fin k := ⟨x.count d1, hlt d1⟩
  have hv_mem : v ∈ S := by
    have hv2 : 2 ≤ x.count v := hval_ge_two d1 (mem_activeDigitSet.mpr (by omega))
    exact mem_activeDigitSet.mpr (by omega)
  have hMv : M v = 1 := by
    have hfeq : S.filter (fun j ↦ x.count j = v.val) = {d1} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hjv⟩
        by_contra hne
        by_cases hj0 : j.val = 0
        · have : j = ⟨0, by omega⟩ := Fin.ext hj0
          rw [this] at hjv; simp only [v] at hjv; omega
        · by_cases hj1 : j.val = 1
          · exact hne (Fin.ext hj1)
          · have := hge2_le3 j (by omega)
            simp only [v] at hjv; omega
      · rintro rfl
        exact ⟨mem_activeDigitSet.mpr (by omega), rfl⟩
    change (S.filter (fun j ↦ x.count j = v.val)).card = 1
    rw [hfeq, Finset.card_singleton]
  have hcnt := hcount_formula v
  have hv_pos : x.count v ≠ 0 := mem_activeDigitSet.mp hv_mem
  change x.count v = 2
  split_ifs at hcnt <;> omega

/-- For bases `3 ≤ k ≤ 6`, any fixed point `x` of `𝒫_k` whose symbol multiplicities are all
single-digit (`< k`) satisfies `|x|_b ≤ 3` for all `b`, `|x|_0 ≤ 1`, and `|x|_b ≤ 1` for all
digits `b ≥ 4`. -/
theorem fixedPt_singleDigit_bounds {k : ℕ} (hk3 : 3 ≤ k) (hk6 : k ≤ 6) {x : List (Fin k)}
    (hx : Function.IsFixedPt (peaPattern k) x) (hlt : ∀ b : Fin k, x.count b < k) :
    (∀ b : Fin k, x.count b ≤ 3) ∧
      x.count ⟨0, by omega⟩ ≤ 1 ∧
      (∀ b : Fin k, 4 ≤ b.val → x.count b ≤ 1) := by
  obtain ⟨hge2_le3, hzero, hge4_other, hc1_eq2⟩ :=
    fixedPt_singleDigit_bounds_general hk3 hx hlt
  set S := activeDigitSet x
  have hS_le : S.card ≤ k := card_activeDigitSet_le x
  have hA1_empty : S.filter (fun b ↦ k ≤ x.count b) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun b _ ↦ Nat.not_le.mpr (hlt b)
  have hlen : x.length = 2 * S.card := by
    have h := fixedPt_length_eq_two_mul_card_add_ge hk3 hx
    change x.length = 2 * S.card + (S.filter (fun b ↦ k ≤ x.count b)).card at h
    rw [hA1_empty, Finset.card_empty, add_zero] at h; exact h
  have hsum_S : ∑ b ∈ S, x.count b = 2 * S.card := by rw [sum_count_activeDigitSet x, hlen]
  let M : Fin k → ℕ := fun q ↦ (S.filter (fun b ↦ x.count b = q.val)).card
  have hcount_formula : ∀ q : Fin k,
      x.count q = (if x.count q = 0 then 0 else 1) + M q := by
    intro q
    have hcp := count_peaPattern x q
    rw [hx.eq] at hcp
    have hterm : ∀ b ∈ S, (baseDigits k (x.count b)).count q =
        if x.count b = q.val then 1 else 0 := by
      intro b hb
      rw [baseDigits_of_lt (by omega) (mem_activeDigitSet.mp hb) (hlt b)]
      simp only [List.count_singleton, beq_iff_eq, Fin.ext_iff]
    change x.count q = (if x.count q = 0 then 0 else 1) +
      ∑ b ∈ S, (baseDigits k (x.count b)).count q at hcp
    rw [Finset.sum_congr rfl hterm, Finset.sum_boole, Nat.cast_id] at hcp
    exact hcp
  have hval_ge_two : ∀ b ∈ S, 2 ≤ x.count ⟨x.count b, hlt b⟩ := by
    intro b hb
    let v : Fin k := ⟨x.count b, hlt b⟩
    have hMv : 1 ≤ M v := Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, rfl⟩⟩
    have hcv := hcount_formula v
    change 2 ≤ x.count v
    split_ifs at hcv <;> omega
  have hall_le3 : ∀ b : Fin k, x.count b ≤ 3 := by
    intro b
    by_cases h0 : b.val = 0
    · rw [show b = ⟨0, by omega⟩ from Fin.ext h0]; omega
    · by_cases h2 : 2 ≤ b.val
      · exact hge2_le3 b h2
      · have hb1 : b.val = 1 := by omega
        by_contra hnot
        have hc_ge4 : 4 ≤ x.count b := by omega
        have hb_mem : b ∈ S := mem_activeDigitSet.mpr (by omega)
        set F := S.filter (fun j ↦ x.count j = 1)
        have hF_card : F.card = x.count b - 1 := by
          have hcnt := hcount_formula b
          have hM_eq : M b = F.card := by simp [M, F, hb1]
          split_ifs at hcnt <;> omega
        let v : Fin k := ⟨x.count b, hlt b⟩
        have hv_val : v.val = x.count b := rfl
        have hv_ge2 : 2 ≤ x.count v := hval_ge_two b hb_mem
        have hv_le3 : x.count v ≤ 3 := hge2_le3 v (by omega)
        have hv_mem : v ∈ S := mem_activeDigitSet.mpr (by omega)
        let w : Fin k := ⟨x.count v, hlt v⟩
        have hw_val : w.val = x.count v := rfl
        have hw_ge2 : 2 ≤ x.count w := hval_ge_two v hv_mem
        have hw_le3 : x.count w ≤ 3 := hge2_le3 w (by omega)
        have hw_mem : w ∈ S := mem_activeDigitSet.mpr (by omega)
        have hbv : b ≠ v := fun h ↦ by have := congrArg Fin.val h; omega
        have hbw : b ≠ w := fun h ↦ by have := congrArg Fin.val h; omega
        have hvw : v ≠ w := fun h ↦ by have := congrArg Fin.val h; omega
        have htri_sub : ({b, v, w} : Finset (Fin k)) ⊆ S \ F := by
          intro j hj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl | rfl
          · exact Finset.mem_sdiff.mpr ⟨hb_mem, by simp [F]; omega⟩
          · exact Finset.mem_sdiff.mpr ⟨hv_mem, by simp [F]; omega⟩
          · exact Finset.mem_sdiff.mpr ⟨hw_mem, by simp [F]; omega⟩
        have htri_card : ({b, v, w} : Finset (Fin k)).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hbv, hbw]),
            Finset.card_insert_of_notMem (by simp [hvw]), Finset.card_singleton]
        have hsdiff_card : (S \ F).card + F.card = S.card :=
          Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
        have hsdiff_ge3 : 3 ≤ (S \ F).card := by
          calc 3 = ({b, v, w} : Finset (Fin k)).card := htri_card.symm
            _ ≤ (S \ F).card := Finset.card_le_card htri_sub
        have hc4 : x.count b = 4 := by omega
        have hS6 : S.card = 6 := by omega
        have hF3 : F.card = 3 := by omega
        have hsdiff_eq : S \ F = {b, v, w} :=
          (Finset.eq_of_subset_of_card_le htri_sub (by omega)).symm
        have hsum_F : ∑ j ∈ F, x.count j = 3 := by
          calc ∑ j ∈ F, x.count j = ∑ _j ∈ F, 1 :=
                Finset.sum_congr rfl fun j hj ↦ (Finset.mem_filter.mp hj).2
            _ = 3 := by simp [hF3]
        have hsum_tri : ∑ j ∈ S \ F, x.count j = x.count b + x.count v + x.count w := by
          rw [hsdiff_eq, Finset.sum_insert (by simp [hbv, hbw]),
            Finset.sum_insert (by simp [hvw]), Finset.sum_singleton]; omega
        have hsum_split : (∑ j ∈ S \ F, x.count j) + ∑ j ∈ F, x.count j = 2 * S.card := by
          rw [Finset.sum_sdiff (Finset.filter_subset _ _), hsum_S]
        have hvw_sum : x.count v + x.count w = 5 := by omega
        let u : Fin k := ⟨x.count w, hlt w⟩
        have hu_val : u.val = x.count w := rfl
        have hu_ge2 : 2 ≤ x.count u := hval_ge_two w hw_mem
        have hu_sdiff : u ∈ S \ F :=
          Finset.mem_sdiff.mpr ⟨mem_activeDigitSet.mpr (by omega), by simp [F]; omega⟩
        rw [hsdiff_eq] at hu_sdiff
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu_sdiff
        rcases hu_sdiff with h | h | h
        · have := congrArg Fin.val h; omega
        · have := congrArg Fin.val h; omega
        · have := congrArg Fin.val h; omega
  refine ⟨hall_le3, hzero, fun b hb4 ↦ ?_⟩
  by_cases heq1 : b.val = x.count ⟨1, by omega⟩
  · have := hall_le3 ⟨1, by omega⟩; omega
  · exact hge4_other b hb4 heq1

/-! ### Corollaries 1 and 2 on fixed-point length and parity -/

/-- **Corollary 1** (`arXiv:1708.06452v9`, `main.tex` lines 169–171): for every base `k > 4`,
every fixed point `w` of `𝒫_k` satisfies `|w| < 2k + 2` (in fact for all `k ≥ 4`, `|w| ≤ 2k + 1`).
-/
theorem length_lt_two_mul_add_two_of_isFixedPt {k : ℕ} (hk : 4 < k) {x : List (Fin k)}
    (hx : Function.IsFixedPt (peaPattern k) x) :
    x.length < 2 * k + 2 := by
  have hlen := fixedPt_length_eq_two_mul_card_add_ge (by omega : 3 ≤ k) hx
  have hcard : (activeDigitSet x).card ≤ k := card_activeDigitSet_le x
  have hge : ((activeDigitSet x).filter (fun b ↦ k ≤ x.count b)).card ≤ 1 :=
    fixedPt_card_ge_base_le_one (by omega) hx
  omega

/-- **Corollary 2** (`arXiv:1708.06452v9`, `main.tex` lines 214–216): for every base `k ≥ 2`, any
fixed point `w` of `𝒫_k` of odd length satisfies `2k - 2 ≤ |w|`. -/
theorem two_mul_sub_two_le_length_of_isFixedPt_odd {k : ℕ} (hk : 2 ≤ k) {x : List (Fin k)}
    (hx : Function.IsFixedPt (peaPattern k) x) (hodd : Odd x.length) :
    2 * k - 2 ≤ x.length := by
  have hne : x ≠ [] := by
    rintro rfl
    simp at hodd
  rcases Nat.lt_trichotomy k 3 with hk2 | rfl | hk4
  · have hk_eq2 : k = 2 := by omega
    subst hk_eq2
    by_contra hlt
    have hlen1 : x.length = 1 := by
      rcases hodd with ⟨m, hm⟩
      omega
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hlen1
    fin_cases a
    · exact absurd hx.eq (by decide)
    · exact absurd hx.eq (by decide)
  · have hlen := fixedPt_length_eq_two_mul_card_add_ge (by omega : 3 ≤ 3) hx
    set A₁ := (activeDigitSet x).filter (fun b ↦ 3 ≤ x.count b)
    have hA1_pos : 0 < A₁.card := by
      rcases hodd with ⟨m, hm⟩
      omega
    obtain ⟨b, hb⟩ := Finset.card_pos.mp hA1_pos
    have hb_ge3 : 3 ≤ x.count b := (Finset.mem_filter.mp hb).2
    have hlen_ge3 : 3 ≤ x.length := le_trans hb_ge3 List.count_le_length
    by_contra hlt
    have hlen3 : x.length = 3 := by omega
    have hb_eq3 : x.count b = 3 := by
      have hle := List.count_le_length (a := b) (l := x)
      omega
    have hall_b : ∀ a ∈ x, a = b := by
      intro a ha
      by_contra hneab
      have hpos_a : 0 < x.count a := List.count_pos_iff.mpr ha
      have hdisj : x.count a + x.count b ≤ x.length := by
        calc x.count a + x.count b
            = ∑ d ∈ ({a, b} : Finset (Fin 3)), x.count d := by
              rw [Finset.sum_insert (Finset.notMem_singleton.mpr hneab), Finset.sum_singleton]
          _ ≤ ∑ d : Fin 3, x.count d :=
              Finset.sum_le_sum_of_subset (Finset.subset_univ _)
          _ = x.length := sum_count_eq_length x
      omega
    have hx_eq : x = List.replicate 3 b := List.eq_replicate_iff.mpr ⟨hlen3, hall_b⟩
    rw [hx_eq] at hx
    fin_cases b
    · exact absurd hx.eq (by decide)
    · exact absurd hx.eq (by decide)
    · exact absurd hx.eq (by decide)
  · have hlen := fixedPt_length_eq_two_mul_card_add_ge (by omega : 3 ≤ k) hx
    set A₁ := (activeDigitSet x).filter (fun b ↦ k ≤ x.count b)
    have hA1_pos : 0 < A₁.card := by
      rcases hodd with ⟨m, hm⟩
      omega
    obtain ⟨b, hb⟩ := Finset.card_pos.mp hA1_pos
    have hb_ge : k ≤ x.count b := (Finset.mem_filter.mp hb).2
    rcases fixedPt_of_exists_ge_base (by omega : 4 ≤ k) hx ⟨b, hb_ge⟩ with
      ⟨d, hd1, rfl⟩ | rfl
    · have hS_eq : (activeDigitSet (multiDigitFixedPtOmit k d)).card = k - 1 := by
        have hsub : activeDigitSet (multiDigitFixedPtOmit k d) = Finset.univ.erase d := by
          ext j
          rw [mem_activeDigitSet, count_multiDigitFixedPtOmit (by omega) d hd1 j,
            Finset.mem_erase]
          by_cases hj1 : j.val = 1 <;> by_cases hjd : j = d
          · subst hjd; exact absurd hj1 hd1
          · simp [hj1, hjd]
          · simp [hjd, hd1]
          · simp [hj1, hjd]
        rw [hsub, Finset.card_erase_of_mem (Finset.mem_univ d), Finset.card_univ, Fintype.card_fin]
      rw [hS_eq] at hlen
      omega
    · have hS_eq : (activeDigitSet (multiDigitFixedPtAll k)).card = k := by
        have hsub : activeDigitSet (multiDigitFixedPtAll k) = Finset.univ := by
          ext j
          rw [mem_activeDigitSet, count_multiDigitFixedPtAll (by omega) j]
          simp only [Finset.mem_univ, iff_true]
          split_ifs <;> omega
        rw [hsub, Finset.card_univ, Fintype.card_fin]
      rw [hS_eq] at hlen
      omega

end Papers.arxiv_1708_06452
