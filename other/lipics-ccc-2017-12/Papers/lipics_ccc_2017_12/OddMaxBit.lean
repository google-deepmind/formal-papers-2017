/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mika Göös, Pritish Kamath, Toniann Pitassi,
   Thomas Watson, "Query-to-Communication Lifting for P^{NP}", lipics-ccc-2017-12, DOI:
   https://doi.org/10.4230/LIPIcs.CCC.2017.12. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Log
public import Papers.lipics_ccc_2017_12.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.lipics_ccc_2017_12.DecisionLists

/-!
# Odd-Max-Bit Bounds, Adversary Lower Bound, and Tightness Corollaries

This module formalizes Example 1, Theorem 8, and Corollary 9 from Göös, Kamath, Pitassi, and
Watson (CCC 2017), under standard Lean axioms.

## Main results

* `dldt_oddMaxBit_le_one`, `dldt_oddMaxBit_eq_one`, `pnpdt_oddMaxBit_le`: upper bounds for
  `OMB_n` (Example 1).
* `theorem8_pnpdt_oddMaxBit_lower_pow`, `theorem8_pnpdt_oddMaxBit_lower`:
  adversary lower bound `P^{NPdt}(OMB_n) = Ω(log n)` (Theorem 8).
* `dlcc_liftedFun_oddMaxBit_le`: direct rectangle decision list upper bound for
  `OMB_n ∘ IND_m^n`.
* `corollary9_fact4_tight`, `corollary9_fact5_tight`: tightness of Fact 4 unconditionally and
  of Fact 5 assuming `Conjecture7` (Corollary 9).
-/

public section

namespace Papers.lipics_ccc_2017_12

open Finset
open PaperLib

/-! ### Binary search helper for `≥` queries -/

/-- Binary search `P^NP` decision tree over `[lo, lo + 2 ^ d)`, where query `Q m` tests
`m ≤ idx`. -/
private def binSearchTreeLE {n : ℕ} (w : ℕ) (Q : ℕ → DNF n) (hQ : ∀ m, (Q m).HasWidth w)
    (out : ℕ → Bool) : ℕ → ℕ → PNPDTree n
  | 0, lo => PNPDTree.leaf (out lo)
  | d + 1, lo =>
      let mid := lo + 2 ^ d
      PNPDTree.node w (Q mid) (hQ mid)
        (binSearchTreeLE w Q hQ out d lo) (binSearchTreeLE w Q hQ out d mid)

private theorem binSearchTreeLE_costOn_le {n : ℕ} (w : ℕ) (Q : ℕ → DNF n)
    (hQ : ∀ m, (Q m).HasWidth w) (out : ℕ → Bool) (d lo : ℕ) (x : Fin n → Bool) :
    (binSearchTreeLE w Q hQ out d lo).costOn x ≤ d * w := by
  induction d generalizing lo with
  | zero => simp [binSearchTreeLE]
  | succ d ih =>
    simp only [binSearchTreeLE, PNPDTree.costOn_node]
    rw [Nat.succ_mul]
    split_ifs
    · have := ih (lo + 2 ^ d); omega
    · have := ih lo; omega

private theorem binSearchTreeLE_eval {n : ℕ} (w : ℕ) (Q : ℕ → DNF n)
    (hQ : ∀ m, (Q m).HasWidth w) (out : ℕ → Bool) (d lo : ℕ) (x : Fin n → Bool) (idx : ℕ)
    (hspec : ∀ m, 1 ≤ m → ((Q m).eval x = true ↔ m ≤ idx))
    (hlo : lo ≤ idx) (hhi : idx < lo + 2 ^ d) :
    (binSearchTreeLE w Q hQ out d lo).eval x = out idx := by
  induction d generalizing lo with
  | zero =>
    have heq : lo = idx := by omega
    simp [binSearchTreeLE, heq]
  | succ d ih =>
    simp only [binSearchTreeLE, PNPDTree.eval_node]
    set mid := lo + 2 ^ d
    have hmid1 : 1 ≤ mid := by
      have : 1 ≤ 2 ^ d := Nat.one_le_two_pow
      omega
    have _ : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
    cases hq : (Q mid).eval x
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hlt : idx < mid := by
        by_contra hge
        push Not at hge
        have := (hspec mid hmid1).2 hge
        rw [hq] at this
        exact Bool.false_ne_true this
      exact ih lo hlo hlt
    · simp only [↓reduceIte]
      have hge : mid ≤ idx := (hspec mid hmid1).1 hq
      exact ih mid hge (by omega)

/-! ### Example 1: Upper bounds for `OMB_n` -/

private def ombRules (n : ℕ) : (k : ℕ) → k ≤ n → List (Conjunction n × Bool)
  | 0, _ => []
  | k + 1, hk =>
      (⟨{⟨⟨k, hk⟩, true⟩}⟩, decide (k % 2 = 0)) :: ombRules n k (Nat.le_of_succ_le hk)

private theorem ombRules_hasWidth {n : ℕ} (k : ℕ) (hk : k ≤ n) :
    (ConjunctionDL.mk (ombRules n k hk) false).HasWidth 1 := by
  induction k with
  | zero => intro r hr; simp [ombRules] at hr
  | succ k ih =>
    intro r hr
    simp only [ombRules, List.mem_cons] at hr
    rcases hr with rfl | hr
    · simp [Conjunction.width_eq_card]
    · exact ih (Nat.le_of_succ_le hk) r hr

private theorem ombRules_eval_eq_true {n : ℕ} (k : ℕ) (hk : k ≤ n) (x : Fin n → Bool) :
    (ConjunctionDL.mk (ombRules n k hk) false).eval x = true ↔
      ∃ i : Fin n, i.val < k ∧ x i = true ∧
        (∀ j : Fin n, j.val < k → i < j → x j = false) ∧ i.val % 2 = 0 := by
  induction k with
  | zero =>
    simp [ombRules, ConjunctionDL.eval_eq_match]
  | succ k ih =>
    simp only [ombRules, ConjunctionDL.eval_cons]
    have hceval : (Conjunction.mk {⟨⟨k, hk⟩, true⟩}).eval x = x ⟨k, hk⟩ := by
      simp [Conjunction.eval_eq_decide]
    rw [hceval]
    cases hx : x ⟨k, hk⟩
    · simp only [Bool.false_eq_true, ↓reduceIte, ih (Nat.le_of_succ_le hk)]
      constructor
      · rintro ⟨i, hik, hxi, hmax, hpar⟩
        refine ⟨i, Nat.lt_succ_of_lt hik, hxi, fun j hjk hij => ?_, hpar⟩
        by_cases hjeq : j.val = k
        · have hj' : j = ⟨k, hk⟩ := Fin.ext hjeq
          simpa [hj'] using hx
        · exact hmax j (by omega) hij
      · rintro ⟨i, hik, hxi, hmax, hpar⟩
        have hine : i.val ≠ k := by
          intro heq
          have hi' : i = ⟨k, hk⟩ := Fin.ext heq
          rw [hi', hx] at hxi
          exact Bool.false_ne_true hxi
        exact ⟨i, by omega, hxi, fun j hjk hij => hmax j (Nat.lt_succ_of_lt hjk) hij, hpar⟩
    · simp only [↓reduceIte, decide_eq_true_eq]
      constructor
      · intro hpar
        refine ⟨⟨k, hk⟩, Nat.lt_succ_self k, hx, fun j hjk hij => ?_, hpar⟩
        have : k < j.val := hij
        omega
      · rintro ⟨i, hik, _, hmax, hpar⟩
        by_cases hieq : i.val = k
        · simpa [hieq] using hpar
        · have hilt : i < ⟨k, hk⟩ := by
            change i.val < k
            omega
          have := hmax ⟨k, hk⟩ (Nat.lt_succ_self k) hilt
          rw [hx] at this
          exact absurd this (by decide)

/-- Example 1 (`DL^dt` upper bound): the odd-max-bit function has conjunction decision list width
at most `1`. -/
theorem dldt_oddMaxBit_le_one (n : ℕ) : dldt (oddMaxBit n) ≤ 1 := by
  apply dldtPartial_le_of_hasConjunctionDLOn
  refine ⟨⟨ombRules n n le_rfl, false⟩, ombRules_hasWidth n le_rfl, fun x _ => ?_⟩
  apply Bool.eq_iff_iff.mpr
  rw [ombRules_eval_eq_true n le_rfl x, oddMaxBit_eq_true_iff]
  constructor
  · rintro ⟨i, _, hxi, hmax, hpar⟩
    exact ⟨i, hxi, fun j hij => hmax j j.isLt hij, hpar⟩
  · rintro ⟨i, hxi, hmax, hpar⟩
    exact ⟨i, i.isLt, hxi, fun j _ hij => hmax j hij, hpar⟩

/-- Example 1 (`DL^dt` exact value): for `n ≥ 2`, `DL^dt(OMB_n) = 1`. -/
theorem dldt_oddMaxBit_eq_one {n : ℕ} (hn : 2 ≤ n) : dldt (oddMaxBit n) = 1 := by
  apply le_antisymm (dldt_oddMaxBit_le_one n)
  by_contra hlt
  have h0 : dldt (oddMaxBit n) = 0 := by omega
  obtain ⟨L, hLw, hLe⟩ := hasConjunctionDLOn_dldt (oddMaxBit n)
  rw [h0] at hLw
  let x₀ : Fin n → Bool := fun _ => false
  let x₁ : Fin n → Bool := fun i => decide (i.val = 0)
  have hconst := ConjunctionDL.eval_const_of_hasWidth_zero L hLw x₀ x₁
  have h0val : oddMaxBit n x₀ = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    rw [oddMaxBit_eq_true_iff] at h
    rcases h with ⟨i, hi, -, -⟩
    simp [x₀] at hi
  have h1val : oddMaxBit n x₁ = true := by
    rw [oddMaxBit_eq_true_iff]
    refine ⟨⟨0, by omega⟩, by simp [x₁], fun j hj => ?_, by norm_num⟩
    have hjpos : 0 < j.val := hj
    simp [x₁, Nat.ne_of_gt hjpos]
  have heq : oddMaxBit n x₀ = oddMaxBit n x₁ := by
    rw [← hLe x₀ (Set.mem_univ _), ← hLe x₁ (Set.mem_univ _), hconst]
  rw [h0val, h1val] at heq
  exact Bool.false_ne_true heq

private def maxBitIdx {n : ℕ} (x : Fin n → Bool) : ℕ :=
  let ones := Finset.univ.filter (fun i : Fin n => x i = true)
  if h : ones.Nonempty then (ones.max' h).val + 1 else 0

private def anyGeDNF (n a : ℕ) : DNF n :=
  ⟨((List.finRange n).filter (fun i : Fin n => a ≤ i.val)).map (fun i => ⟨{⟨i, true⟩}⟩)⟩

private theorem anyGeDNF_hasWidth (n a : ℕ) : (anyGeDNF n a).HasWidth 1 := by
  intro C hC
  simp only [anyGeDNF, List.mem_map] at hC
  rcases hC with ⟨i, _, rfl⟩
  simp [Conjunction.width_eq_card]

private theorem anyGeDNF_eval_eq_true {n : ℕ} (a : ℕ) (x : Fin n → Bool) :
    (anyGeDNF n a).eval x = true ↔ a < maxBitIdx x := by
  rw [DNF.eval_eq_true_iff]
  unfold maxBitIdx
  set ones := Finset.univ.filter (fun i : Fin n => x i = true)
  constructor
  · rintro ⟨C, hC, hCx⟩
    simp only [anyGeDNF, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
      decide_eq_true_eq] at hC
    rcases hC with ⟨i, hai, rfl⟩
    have hxi : x i = true := by simpa [Conjunction.eval_eq_decide] using hCx
    have hne : ones.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxi⟩⟩
    rw [dite_eq_left_of_eq_true (eq_true hne)]
    have hle : i.val ≤ (ones.max' hne).val :=
      Finset.le_max' ones i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxi⟩)
    omega
  · intro hlt
    by_cases hne : ones.Nonempty
    · rw [dite_eq_left_of_eq_true (eq_true hne)] at hlt
      let i := ones.max' hne
      have hxi : x i = true := (Finset.mem_filter.mp (Finset.max'_mem ones hne)).2
      refine ⟨⟨{⟨i, true⟩}⟩, ?_, by simp [Conjunction.eval_eq_decide, hxi]⟩
      simp only [anyGeDNF, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
        decide_eq_true_eq]
      exact ⟨i, by omega, rfl⟩
    · rw [dite_eq_right_of_eq_false (eq_false hne)] at hlt
      omega

private theorem oddMaxBit_eq_decide_maxBitIdx {n : ℕ} (x : Fin n → Bool) :
    oddMaxBit n x = decide (maxBitIdx x % 2 = 1) := by
  apply Bool.eq_iff_iff.mpr
  rw [oddMaxBit_eq_true_iff, decide_eq_true_eq]
  unfold maxBitIdx
  set ones := Finset.univ.filter (fun i : Fin n => x i = true)
  by_cases hne : ones.Nonempty
  · rw [dite_eq_left_of_eq_true (eq_true hne)]
    constructor
    · rintro ⟨i, hxi, hmax, hpar⟩
      have heq : ones.max' hne = i := by
        apply le_antisymm
        · refine Finset.max'_le ones hne i fun j hj => ?_
          by_contra hlt
          have hgt : i < j := lt_of_not_ge hlt
          have := hmax j hgt
          have hjt := (Finset.mem_filter.mp hj).2
          rw [this] at hjt
          exact Bool.false_ne_true hjt
        · exact Finset.le_max' ones i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxi⟩)
      rw [heq]
      omega
    · intro hpar
      refine ⟨ones.max' hne, (Finset.mem_filter.mp (Finset.max'_mem ones hne)).2, ?_, by omega⟩
      intro j hj
      by_contra hjt
      have hjt' : x j = true := by cases hx : x j <;> simp_all
      exact not_le_of_gt hj
        (Finset.le_max' ones j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjt'⟩))
  · rw [dite_eq_right_of_eq_false (eq_false hne)]
    constructor
    · rintro ⟨i, hxi, -, -⟩
      exact absurd ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxi⟩⟩ hne
    · intro h; omega

/-- Example 1 (`P^{NPdt}` upper bound): binary search with 1-DNF queries computes `OMB_n` with
cost at most `⌈log₂ (n + 1)⌉`. -/
theorem pnpdt_oddMaxBit_le (n : ℕ) : pnpdt (oddMaxBit n) ≤ Nat.clog 2 (n + 1) := by
  apply pnpdtPartial_le_of_hasPNPDTreeOn
  let Q : ℕ → DNF n := fun m => anyGeDNF n (m - 1)
  have hQ : ∀ m, (Q m).HasWidth 1 := fun m => anyGeDNF_hasWidth n (m - 1)
  let out : ℕ → Bool := fun idx => decide (idx % 2 = 1)
  let d := Nat.clog 2 (n + 1)
  refine ⟨binSearchTreeLE 1 Q hQ out d 0, fun x _ => ?_, ?_⟩
  · rw [oddMaxBit_eq_decide_maxBitIdx]
    have hhi : maxBitIdx x < 0 + 2 ^ d := by
      have hle : maxBitIdx x ≤ n := by
        unfold maxBitIdx
        dsimp only
        split_ifs with hne
        · exact (Finset.max' _ hne).isLt
        · exact Nat.zero_le n
      have hpow : n + 1 ≤ 2 ^ d := Nat.le_pow_clog Nat.one_lt_two (n + 1)
      omega
    refine binSearchTreeLE_eval 1 Q hQ out d 0 x (maxBitIdx x) ?_ (Nat.zero_le _) hhi
    intro m hm
    rw [anyGeDNF_eval_eq_true]
    omega
  · rw [PNPDTree.cost_le_iff]
    intro x
    simpa [d] using binSearchTreeLE_costOn_le 1 Q hQ out d 0 x

/-! ### Theorem 8: Adversary lower bound `P^{NPdt}(OMB_n) = Ω(log n)` -/

private def setOfPairs {n : ℕ} : List (Fin n × Fin n) → Finset (Fin n)
  | [] => ∅
  | p :: ps => insert p.1 (insert p.2 (setOfPairs ps))

private theorem mem_setOfPairs_iff {n : ℕ} (pairs : List (Fin n × Fin n)) (i : Fin n) :
    i ∈ setOfPairs pairs ↔ ∃ p ∈ pairs, i = p.1 ∨ i = p.2 := by
  induction pairs with
  | nil => simp [setOfPairs]
  | cons p ps ih =>
    simp only [setOfPairs, Finset.mem_insert, ih, List.mem_cons]
    constructor
    · rintro (rfl | rfl | ⟨q, hq, h⟩)
      · exact ⟨p, Or.inl rfl, Or.inl rfl⟩
      · exact ⟨p, Or.inl rfl, Or.inr rfl⟩
      · exact ⟨q, Or.inr hq, h⟩
    · rintro ⟨q, rfl | hq, h⟩
      · rcases h with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨q, hq, h⟩)

private structure ValidPairs (n : ℕ) (pairs : List (Fin n × Fin n)) (base : Fin n → Bool) :
    Prop where
  pair_spec : ∀ p ∈ pairs, p.1 < p.2 ∧ p.1.val % 2 = 0 ∧ p.2.val % 2 = 1
  increasing : pairs.Pairwise (fun p q => p.2 < q.1)
  base_below : ∀ p ∈ pairs, ∀ i : Fin n, base i = true → i < p.1

private def IsExtension {n : ℕ} (pairs : List (Fin n × Fin n)) (base x : Fin n → Bool) : Prop :=
  ∀ i : Fin n, i ∉ setOfPairs pairs → x i = base i

private theorem ValidPairs.base_false_of_mem {n : ℕ} {pairs : List (Fin n × Fin n)}
    {base : Fin n → Bool} (hV : ValidPairs n pairs base) {i : Fin n}
    (hi : i ∈ setOfPairs pairs) : base i = false := by
  apply Bool.eq_false_iff.mpr
  intro htrue
  obtain ⟨p, hp, rfl | rfl⟩ := (mem_setOfPairs_iff pairs i).1 hi
  · exact lt_irrefl _ (hV.base_below p hp p.1 htrue)
  · have h1 := hV.base_below p hp p.2 htrue
    have h2 := (hV.pair_spec p hp).1
    exact lt_irrefl _ (lt_trans h1 h2)

private theorem ValidPairs.lt_of_take_drop {n : ℕ} {pairs : List (Fin n × Fin n)}
    {base : Fin n → Bool} (hV : ValidPairs n pairs base) (m : ℕ)
    {p q : Fin n × Fin n} (hp : p ∈ pairs.take m) (hq : q ∈ pairs.drop m) :
    p.2 < q.1 := by
  have hpw := hV.increasing
  rw [← List.take_append_drop m pairs, List.pairwise_append] at hpw
  exact hpw.2.2 p hp q hq

private theorem ValidPairs.nodup {n : ℕ} {R : List (Fin n × Fin n)}
    {base : Fin n → Bool} (hV : ValidPairs n R base) : R.Nodup := by
  have aux : ∀ (L : List (Fin n × Fin n)), (∀ p ∈ L, p.1 < p.2) →
      L.Pairwise (fun a b => a.2 < b.1) → L.Nodup := by
    intro L
    induction L with
    | nil => intro _ _; exact List.nodup_nil
    | cons p ps ih =>
      intro hlt hpw
      rw [List.pairwise_cons] at hpw
      rw [List.nodup_cons]
      refine ⟨fun hp => ?_, ih (fun q hq => hlt q (List.mem_cons_of_mem p hq)) hpw.2⟩
      exact lt_irrefl _ (lt_trans (hlt p (List.mem_cons_self ..)) (hpw.1 p hp))
  exact aux R (fun p hp => (hV.pair_spec p hp).1) hV.increasing

private theorem ValidPairs.lt_or_gt_of_ne {n : ℕ} {R : List (Fin n × Fin n)}
    {base : Fin n → Bool} (hV : ValidPairs n R base)
    {p q : Fin n × Fin n} (hp : p ∈ R) (hq : q ∈ R) (hne : p ≠ q) :
    p.2 < q.1 ∨ q.2 < p.1 := by
  have aux : ∀ (L : List (Fin n × Fin n)), L.Pairwise (fun a b => a.2 < b.1) →
      ∀ p ∈ L, ∀ q ∈ L, p ≠ q → p.2 < q.1 ∨ q.2 < p.1 := by
    intro L
    induction L with
    | nil => intro _ p hp; simp at hp
    | cons a as ih =>
      intro hpw p hp q hq hne'
      rw [List.pairwise_cons] at hpw
      rcases List.mem_cons.mp hp with rfl | hpa <;> rcases List.mem_cons.mp hq with rfl | hqa
      · exact absurd rfl hne'
      · exact Or.inl (hpw.1 q hqa)
      · exact Or.inr (hpw.1 p hpa)
      · exact ih hpw.2 p hpa q hqa hne'
  exact aux R hV.increasing p hp q hq hne

private theorem ValidPairs.filter_len_ge {n : ℕ} {R : List (Fin n × Fin n)}
    {base : Fin n → Bool} (hV : ValidPairs n R base) (C : Conjunction n) :
    R.length ≤
      (R.filter (fun q => decide (⟨q.1, false⟩ ∉ C.lits ∧ ⟨q.2, false⟩ ∉ C.lits))).length +
      C.width := by
  classical
  let pred : Fin n × Fin n → Bool := fun q =>
    decide (⟨q.1, false⟩ ∉ C.lits ∧ ⟨q.2, false⟩ ∉ C.lits)
  have hpart_gen : ∀ L : List (Fin n × Fin n),
      L.length = (L.filter pred).length + (L.filter (fun q => !pred q)).length := by
    intro L
    induction L with
    | nil => simp
    | cons q qs ih =>
      simp only [List.length_cons, List.filter_cons]
      cases pred q <;> simp <;> omega
  rw [hpart_gen R]
  apply Nat.add_le_add_left
  let dropped := R.filter (fun q => !pred q)
  have hnodup : dropped.Nodup := hV.nodup.filter _
  let pick : Fin n × Fin n → Literal n := fun q =>
    if ⟨q.1, false⟩ ∈ C.lits then ⟨q.1, false⟩ else ⟨q.2, false⟩
  have hmaps : Set.MapsTo pick (↑dropped.toFinset : Set (Fin n × Fin n))
      (↑C.lits : Set (Literal n)) := by
    intro q hq
    have hqmem := List.mem_filter.mp (List.mem_toFinset.mp hq)
    have hnot : ¬(⟨q.1, false⟩ ∉ C.lits ∧ ⟨q.2, false⟩ ∉ C.lits) := by
      have h := hqmem.2
      simp only [pred, Bool.not_eq_true', decide_eq_false_iff_not] at h
      exact h
    simp only [Finset.mem_coe, pick]
    by_cases h1 : ⟨q.1, false⟩ ∈ C.lits
    · simp [h1]
    · simp only [h1, ↓reduceIte]
      by_contra h2
      exact hnot ⟨h1, h2⟩
  have hinj : Set.InjOn pick (↑dropped.toFinset : Set (Fin n × Fin n)) := by
    intro p hp q hq heq
    by_contra hne
    have hpR : p ∈ R := (List.mem_filter.mp (List.mem_toFinset.mp hp)).1
    have hqR : q ∈ R := (List.mem_filter.mp (List.mem_toFinset.mp hq)).1
    have hpv_le : (pick p).var ≤ p.2 := by
      unfold pick; split_ifs
      · exact le_of_lt (hV.pair_spec p hpR).1
      · exact le_rfl
    have hqv_ge : q.1 ≤ (pick q).var := by
      unfold pick; split_ifs
      · exact le_rfl
      · exact le_of_lt (hV.pair_spec q hqR).1
    have hqv_le : (pick q).var ≤ q.2 := by
      unfold pick; split_ifs
      · exact le_of_lt (hV.pair_spec q hqR).1
      · exact le_rfl
    have hpv_ge : p.1 ≤ (pick p).var := by
      unfold pick; split_ifs
      · exact le_rfl
      · exact le_of_lt (hV.pair_spec p hpR).1
    have hvareq : (pick p).var = (pick q).var := congrArg Literal.var heq
    rcases hV.lt_or_gt_of_ne hpR hqR hne with hlt | hgt
    · have : (pick p).var < (pick q).var := lt_of_le_of_lt hpv_le (lt_of_lt_of_le hlt hqv_ge)
      exact lt_irrefl _ (hvareq ▸ this)
    · have : (pick q).var < (pick p).var := lt_of_le_of_lt hqv_le (lt_of_lt_of_le hgt hpv_ge)
      exact lt_irrefl _ (hvareq ▸ this)
  calc
    dropped.length = dropped.toFinset.card := (List.toFinset_card_of_nodup hnodup).symm
    _ ≤ C.lits.card := Finset.card_le_card_of_injOn pick hmaps hinj
    _ = C.width := rfl

private theorem oddMaxBit_update_pair {n : ℕ} {pairs : List (Fin n × Fin n)}
    {base : Fin n → Bool} (hV : ValidPairs n pairs base) {p : Fin n × Fin n} (hp : p ∈ pairs) :
    oddMaxBit n (Function.update base p.1 true) = true ∧
    oddMaxBit n (Function.update base p.2 true) = false := by
  have hspec := hV.pair_spec p hp
  constructor
  · rw [oddMaxBit_eq_true_iff]
    refine ⟨p.1, by simp, fun j hj => ?_, hspec.2.1⟩
    have hne : j ≠ p.1 := ne_of_gt hj
    rw [Function.update_of_ne hne]
    apply Bool.eq_false_iff.mpr
    intro htrue
    exact lt_irrefl _ (lt_trans hj (hV.base_below p hp j htrue))
  · apply Bool.eq_false_iff.mpr
    intro h
    rw [oddMaxBit_eq_true_iff] at h
    rcases h with ⟨i, hi, hmax, hpar⟩
    by_cases hieq : i = p.2
    · rw [hieq] at hpar; omega
    · rw [Function.update_of_ne hieq] at hi
      have hilt : i < p.2 := lt_trans (hV.base_below p hp i hi) hspec.1
      have hbad := hmax p.2 hilt
      simp at hbad

private theorem two_mul_add_one_le_four_pow {k : ℕ} (hk : 1 ≤ k) :
    2 * k + 1 ≤ 4 ^ k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0; norm_num
    · have := ih (by omega)
      have _ : 4 ^ (k + 1) = 4 * 4 ^ k := by ring
      omega

private theorem adversary_omb_lower {n : ℕ} (T : PNPDTree n) :
    ∀ (c : ℕ) (pairs : List (Fin n × Fin n)) (base : Fin n → Bool),
      ValidPairs n pairs base →
      (∀ x, IsExtension pairs base x → T.eval x = oddMaxBit n x) →
      (∀ x, IsExtension pairs base x → T.costOn x ≤ c) →
      pairs.length + 1 ≤ 4 ^ c := by
  induction T with
  | leaf b =>
    intro c pairs base hV heval _
    cases pairs with
    | nil =>
      have : 1 ≤ 4 ^ c := Nat.one_le_pow c 4 (by norm_num)
      simpa using this
    | cons p ps =>
      have hmem : p ∈ p :: ps := List.mem_cons_self ..
      have h1_ext : IsExtension (p :: ps) base (Function.update base p.1 true) := by
        intro i hi
        have hne : i ≠ p.1 := fun h => hi ((mem_setOfPairs_iff _ _).2 ⟨p, hmem, Or.inl h⟩)
        exact Function.update_of_ne hne _ _
      have h2_ext : IsExtension (p :: ps) base (Function.update base p.2 true) := by
        intro i hi
        have hne : i ≠ p.2 := fun h => hi ((mem_setOfPairs_iff _ _).2 ⟨p, hmem, Or.inr h⟩)
        exact Function.update_of_ne hne _ _
      have h1 := heval _ h1_ext
      have h2 := heval _ h2_ext
      obtain ⟨ho1, ho2⟩ := oddMaxBit_update_pair hV hmem
      simp only [PNPDTree.eval_leaf] at h1 h2
      rw [ho1] at h1
      rw [ho2] at h2
      exact absurd (h1.symm.trans h2) (by decide)
  | node k D hD t₀ t₁ ih₀ ih₁ =>
    intro c pairs base hV heval hcost
    by_cases hplen : pairs.length = 0
    · have : 1 ≤ 4 ^ c := Nat.one_le_pow c 4 (by norm_num)
      omega
    · have hbase_ext : IsExtension pairs base base := fun _ _ => rfl
      have hkc : k ≤ c := by
        have := hcost base hbase_ext
        simp only [PNPDTree.costOn_node] at this
        omega
      by_cases hk0 : k = 0
      · cases hterms : D.terms with
        | nil =>
          have hDf : ∀ x, D.eval x = false := fun x => by simp [DNF.eval_eq_any, hterms]
          refine ih₀ c pairs base hV (fun x hx => ?_) (fun x hx => ?_)
          · have := heval x hx; simpa [PNPDTree.eval_node, hDf x] using this
          · have := hcost x hx; simpa [PNPDTree.costOn_node, hDf x, hk0] using this
        | cons C cs =>
          have hCw : C.width = 0 := Nat.eq_zero_of_le_zero (hk0 ▸ hD C (by simp [hterms]))
          have hCempty : C.lits = ∅ := Finset.card_eq_zero.mp hCw
          have hDt : ∀ x, D.eval x = true := fun x =>
            (DNF.eval_eq_true_iff D x).2 ⟨C, by simp [hterms], by simp [Conjunction.eval_eq_decide,
              hCempty]⟩
          refine ih₁ c pairs base hV (fun x hx => ?_) (fun x hx => ?_)
          · have := heval x hx; simpa [PNPDTree.eval_node, hDt x] using this
          · have := hcost x hx; simpa [PNPDTree.costOn_node, hDt x, hk0] using this
      · have hk1 : 1 ≤ k := by omega
        let m := pairs.length / 2
        let L := pairs.take m
        let R := pairs.drop m
        have hLlen : L.length = m := List.length_take_of_le (Nat.div_le_self _ _)
        have hRlen : R.length = pairs.length - m := List.length_drop
        by_cases hgood : ∃ C ∈ D.terms,
            (∀ i : Fin n, ¬(⟨i, true⟩ ∈ C.lits ∧ ⟨i, false⟩ ∈ C.lits)) ∧
            (∀ l ∈ C.lits, l.var ∉ setOfPairs pairs → base l.var = l.val) ∧
            (∀ l ∈ C.lits, l.var ∈ setOfPairs R → l.val = false)
        · obtain ⟨C, hCD, hcons, hbaseC, hnoPosR⟩ := hgood
          let base' : Fin n → Bool := fun i =>
            if ⟨i, true⟩ ∈ C.lits then true
            else if i ∈ setOfPairs pairs then false
            else base i
          let R' : List (Fin n × Fin n) :=
            R.filter (fun q => decide (⟨q.1, false⟩ ∉ C.lits ∧ ⟨q.2, false⟩ ∉ C.lits))
          have hVR : ValidPairs n R base := by
            refine ⟨fun q hq => hV.pair_spec q (List.mem_of_mem_drop hq), ?_,
              fun q hq => hV.base_below q (List.mem_of_mem_drop hq)⟩
            have hpw := hV.increasing
            rw [← List.take_append_drop m pairs, List.pairwise_append] at hpw
            exact hpw.2.1
          have hbase'_out : ∀ i, i ∉ setOfPairs pairs → base' i = base i := by
            intro i hi
            dsimp only [base']
            by_cases hlit : ⟨i, true⟩ ∈ C.lits
            · simp only [hlit, ↓reduceIte]
              exact (hbaseC ⟨i, true⟩ hlit hi).symm
            · simp [hlit, hi]
          have hVR' : ValidPairs n R' base' := by
            refine ⟨fun q hq => hVR.pair_spec q (List.mem_of_mem_filter hq),
              hVR.increasing.filter _, fun q hq i hi => ?_⟩
            have hqR : q ∈ R := List.mem_of_mem_filter hq
            have hqP : q ∈ pairs := List.mem_of_mem_drop hqR
            by_cases hlit : ⟨i, true⟩ ∈ C.lits
            · by_cases hiP : i ∈ setOfPairs pairs
              · obtain ⟨p, hp, hip⟩ := (mem_setOfPairs_iff pairs i).1 hiP
                have hpLR : p ∈ L ∨ p ∈ R := by
                  have : p ∈ L ++ R := by simpa [L, R] using hp
                  exact List.mem_append.mp this
                rcases hpLR with hpL | hpR
                · have hlt := hV.lt_of_take_drop m hpL hqR
                  rcases hip with rfl | rfl
                  · exact lt_trans (hV.pair_spec p hp).1 hlt
                  · exact hlt
                · have hiR : i ∈ setOfPairs R := (mem_setOfPairs_iff R i).2 ⟨p, hpR, hip⟩
                  have hbad := hnoPosR ⟨i, true⟩ hlit hiR
                  simp at hbad
              · have hbi : base i = true := hbaseC ⟨i, true⟩ hlit hiP
                exact hV.base_below q hqP i hbi
            · by_cases hiP : i ∈ setOfPairs pairs
              · simp [base', hlit, hiP] at hi
              · rw [hbase'_out i hiP] at hi
                exact hV.base_below q hqP i hi
          have hExtSub : ∀ x, IsExtension R' base' x → IsExtension pairs base x := by
            intro x hx i hiP
            have hiR' : i ∉ setOfPairs R' := by
              intro hmem
              obtain ⟨q, hq, hiq⟩ := (mem_setOfPairs_iff R' i).1 hmem
              exact hiP ((mem_setOfPairs_iff pairs i).2
                ⟨q, List.mem_of_mem_drop (List.mem_of_mem_filter hq), hiq⟩)
            rw [hx i hiR', hbase'_out i hiP]
          have hEvalD : ∀ x, IsExtension R' base' x → D.eval x = true := by
            intro x hx
            rw [DNF.eval_eq_true_iff]
            refine ⟨C, hCD, (Conjunction.eval_eq_true C x).2 fun l hl => ?_⟩
            cases hlv : l.val
            · have hnoTrue : ⟨l.var, true⟩ ∉ C.lits := fun ht =>
                hcons l.var ⟨ht, by cases l; simp_all⟩
              have hlF : ⟨l.var, false⟩ ∈ C.lits := by cases l; simp_all
              have hiR' : l.var ∉ setOfPairs R' := by
                intro hmem
                obtain ⟨q, hq, hiq⟩ := (mem_setOfPairs_iff R' l.var).1 hmem
                have hfilt := (List.mem_filter.mp hq).2
                simp only [decide_eq_true_eq] at hfilt
                rcases hiq with heq | heq
                · rw [heq] at hlF; exact hfilt.1 hlF
                · rw [heq] at hlF; exact hfilt.2 hlF
              rw [hx l.var hiR']
              by_cases hiP : l.var ∈ setOfPairs pairs
              · simp [base', hnoTrue, hiP]
              · rw [hbase'_out l.var hiP]
                simpa [hlv] using hbaseC l hl hiP
            · have hlT : ⟨l.var, true⟩ ∈ C.lits := by cases l; simp_all
              have hiR' : l.var ∉ setOfPairs R' := by
                intro hmem
                obtain ⟨q, hq, hiq⟩ := (mem_setOfPairs_iff R' l.var).1 hmem
                have hiR : l.var ∈ setOfPairs R :=
                  (mem_setOfPairs_iff R l.var).2 ⟨q, List.mem_of_mem_filter hq, hiq⟩
                have := hnoPosR l hl hiR
                rw [hlv] at this
                exact absurd this (by decide)
              rw [hx l.var hiR']
              simp [base', hlT]
          have hIH : R'.length + 1 ≤ 4 ^ (c - k) := by
            refine ih₁ (c - k) R' base' hVR' (fun x hx => ?_) (fun x hx => ?_)
            · have h1 := heval x (hExtSub x hx)
              simpa [PNPDTree.eval_node, hEvalD x hx] using h1
            · have h1 := hcost x (hExtSub x hx)
              simp only [PNPDTree.costOn_node, hEvalD x hx, ↓reduceIte] at h1
              omega
          have hR'ge : R.length ≤ R'.length + k :=
            le_trans (hVR.filter_len_ge C) (Nat.add_le_add_left (hD C hCD) _)
          have h4mul : 4 ^ k * 4 ^ (c - k) = 4 ^ c := by
            rw [← pow_add, Nat.add_sub_of_le hkc]
          have h4ck_pos : 1 ≤ 4 ^ (c - k) := Nat.one_le_pow _ 4 (by norm_num)
          have h2k : 2 * k + 1 ≤ 4 ^ k := two_mul_add_one_le_four_pow hk1
          have hprod : 2 * 4 ^ (c - k) + 2 * k - 1 ≤ 4 ^ k * 4 ^ (c - k) := by
            have h1 : (2 * k - 1) ≤ (4 ^ k - 2) * 1 := by omega
            have h2 : (4 ^ k - 2) * 1 ≤ (4 ^ k - 2) * 4 ^ (c - k) :=
              Nat.mul_le_mul_left _ h4ck_pos
            have h3 : 2 * 4 ^ (c - k) + (4 ^ k - 2) * 4 ^ (c - k) = 4 ^ k * 4 ^ (c - k) := by
              rw [← Nat.add_mul, Nat.add_sub_of_le (by omega)]
            omega
          omega
        · have hVL : ValidPairs n L base := by
            refine ⟨fun p hp => hV.pair_spec p (List.mem_of_mem_take hp), ?_,
              fun p hp => hV.base_below p (List.mem_of_mem_take hp)⟩
            have hpw := hV.increasing
            rw [← List.take_append_drop m pairs, List.pairwise_append] at hpw
            exact hpw.1
          have hExtSub : ∀ x, IsExtension L base x → IsExtension pairs base x := by
            intro x hx i hiP
            apply hx i
            intro hiL
            obtain ⟨p, hp, hip⟩ := (mem_setOfPairs_iff L i).1 hiL
            exact hiP ((mem_setOfPairs_iff pairs i).2 ⟨p, List.mem_of_mem_take hp, hip⟩)
          have hDisjLR : ∀ i, i ∈ setOfPairs R → i ∉ setOfPairs L := by
            intro i hiR hiL
            obtain ⟨p, hp, hip⟩ := (mem_setOfPairs_iff L i).1 hiL
            obtain ⟨q, hq, hiq⟩ := (mem_setOfPairs_iff R i).1 hiR
            have hlt := hV.lt_of_take_drop m hp hq
            have hp_le : i ≤ p.2 := by
              rcases hip with rfl | rfl
              · exact le_of_lt (hV.pair_spec p (List.mem_of_mem_take hp)).1
              · exact le_rfl
            have hq_ge : q.1 ≤ i := by
              rcases hiq with rfl | rfl
              · exact le_rfl
              · exact le_of_lt (hV.pair_spec q (List.mem_of_mem_drop hq)).1
            exact lt_irrefl _ (lt_of_le_of_lt hq_ge (lt_of_le_of_lt hp_le hlt))
          have hEvalD : ∀ x, IsExtension L base x → D.eval x = false := by
            intro x hx
            apply Bool.eq_false_iff.mpr
            intro htrue
            obtain ⟨C, hCD, hCx⟩ := (DNF.eval_eq_true_iff D x).1 htrue
            have hCx' := (Conjunction.eval_eq_true C x).1 hCx
            apply hgood
            refine ⟨C, hCD, ?_, ?_, ?_⟩
            · intro i ⟨ht, hf⟩
              have h1 := hCx' ⟨i, true⟩ ht
              have h2 := hCx' ⟨i, false⟩ hf
              rw [h1] at h2
              simp at h2
            · intro l hl hiP
              rw [← hExtSub x hx l.var hiP]
              exact hCx' l hl
            · intro l hl hiR
              have hiL : l.var ∉ setOfPairs L := hDisjLR l.var hiR
              have hiP : l.var ∈ setOfPairs pairs := by
                obtain ⟨q, hq, hiq⟩ := (mem_setOfPairs_iff R l.var).1 hiR
                exact (mem_setOfPairs_iff pairs l.var).2 ⟨q, List.mem_of_mem_drop hq, hiq⟩
              have h1 := hCx' l hl
              rw [hx l.var hiL, hV.base_false_of_mem hiP] at h1
              exact h1.symm
          have hIH : L.length + 1 ≤ 4 ^ (c - k) := by
            refine ih₀ (c - k) L base hVL (fun x hx => ?_) (fun x hx => ?_)
            · have h1 := heval x (hExtSub x hx)
              simpa [PNPDTree.eval_node, hEvalD x hx] using h1
            · have h1 := hcost x (hExtSub x hx)
              simp only [PNPDTree.costOn_node, hEvalD x hx, Bool.false_eq_true, ↓reduceIte] at h1
              omega
          have h4mul : 4 ^ k * 4 ^ (c - k) = 4 ^ c := by
            rw [← pow_add, Nat.add_sub_of_le hkc]
          have h2le : 2 ≤ 4 ^ k := by
            have := two_mul_add_one_le_four_pow hk1
            omega
          have hmul : 2 * 4 ^ (c - k) ≤ 4 ^ c := by
            calc
              2 * 4 ^ (c - k) ≤ 4 ^ k * 4 ^ (c - k) := Nat.mul_le_mul_right _ h2le
              _ = 4 ^ c := h4mul
          omega

/-- Theorem 8 (exponential form): `⌊n / 2⌋ + 1 ≤ 4 ^ P^{NPdt}(OMB_n)`. -/
theorem theorem8_pnpdt_oddMaxBit_lower_pow (n : ℕ) :
    n / 2 + 1 ≤ 4 ^ pnpdt (oddMaxBit n) := by
  obtain ⟨T, hTe, hTc⟩ := hasPNPDTreeOn_pnpdt (oddMaxBit n)
  let pairs : List (Fin n × Fin n) :=
    (List.finRange (n / 2)).map fun j =>
      (⟨2 * j.val, by omega⟩, ⟨2 * j.val + 1, by omega⟩)
  have hV : ValidPairs n pairs (fun _ => false) := by
    refine ⟨?_, ?_, fun _ _ _ h => by simp at h⟩
    · intro p hp
      rcases List.mem_map.mp hp with ⟨j, _, rfl⟩
      exact ⟨by change 2 * j.val < 2 * j.val + 1; omega, by dsimp; omega, by dsimp; omega⟩
    · rw [List.pairwise_map]
      refine List.Pairwise.imp (fun {a b} hab => ?_) (List.pairwise_lt_finRange (n / 2))
      change 2 * a.val + 1 < 2 * b.val
      have : a.val < b.val := hab
      omega
  have hlen : pairs.length = n / 2 := by simp [pairs]
  have hres := adversary_omb_lower T (pnpdt (oddMaxBit n)) pairs (fun _ => false) hV
    (fun x _ => hTe x (Set.mem_univ _))
    (fun x _ => le_trans (T.costOn_le_cost x) hTc)
  simpa [hlen] using hres

/-- Theorem 8 (asymptotic form): `P^{NPdt}(OMB_n) ≥ (1 / 4) · log₂ n` for all `n ≥ 2`. -/
theorem theorem8_pnpdt_oddMaxBit_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n → c * Real.logb 2 n ≤ (pnpdt (oddMaxBit n) : ℝ) := by
  refine ⟨1 / 4, by norm_num, fun n hn => ?_⟩
  set p := pnpdt (oddMaxBit n)
  have hpow := theorem8_pnpdt_oddMaxBit_lower_pow n
  have hsq : n ≤ (n / 2 + 1) ^ 2 := by
    set q := n / 2
    have hq : n ≤ 2 * q + 1 := by omega
    have hsq' : 2 * q + 1 ≤ (q + 1) ^ 2 := by nlinarith
    omega
  have hle : n ≤ 2 ^ (4 * p) := by
    calc
      n ≤ (n / 2 + 1) ^ 2 := hsq
      _ ≤ (4 ^ p) ^ 2 := Nat.pow_le_pow_left hpow 2
      _ = 2 ^ (4 * p) := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul]
        ring_nf
  have hleR : (n : ℝ) ≤ (2 : ℝ) ^ ((4 * p : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast hle
  have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog : Real.logb 2 (n : ℝ) ≤ ((4 * p : ℕ) : ℝ) :=
    (Real.logb_le_iff_le_rpow one_lt_two hnpos).2 hleR
  push_cast at hlog
  linarith

/-! ### Corollary 9: Tightness of Fact 4 (unconditional) and Fact 5 (under Conjecture 7) -/

/-- Direct rectangle decision list upper bound for the lifted odd-max-bit function:
`DL^cc(OMB_n ∘ IND_m^n) ≤ ⌈log₂ (n · m + 1)⌉`. -/
theorem dlcc_liftedFun_oddMaxBit_le (n m : ℕ) :
    dlcc (liftedFun (m := m) (oddMaxBit n)) ≤ Nat.clog 2 (n * m + 1) := by
  rw [dlcc_eq_dlccPartial]
  by_cases hn : n = 0
  · subst hn
    apply dlccPartial_le_of_hasRectangleDLOn
    rw [hasRectangleDLOn_iff]
    refine ⟨⟨fun _ => Rect.univ _ _, fun _ => false, fun x y => Rect.mem_univ x y⟩,
      fun x y _ => ?_⟩
    rw [RectangleDL.eval_eq_label_firstIdx]
    symm
    apply Bool.eq_false_iff.mpr
    intro h
    rw [liftedFun_apply, oddMaxBit_eq_true_iff] at h
    rcases h with ⟨i, -⟩
    exact Fin.elim0 i
  · by_cases hm : m = 0
    · subst hm
      apply dlccPartial_le_of_hasRectangleDLOn
      rw [hasRectangleDLOn_iff]
      refine ⟨⟨fun _ => Rect.univ _ _, fun _ => false, fun x y => Rect.mem_univ x y⟩,
        fun x y _ => ?_⟩
      exact Fin.elim0 (x ⟨0, Nat.pos_of_ne_zero hn⟩)
    · have hmpos : 0 < m := Nat.pos_of_ne_zero hm
      have hnpos : 0 < n := Nat.pos_of_ne_zero hn
      set k := Nat.clog 2 (n * m + 1)
      have hpow : n * m + 1 ≤ 2 ^ k := Nat.le_pow_clog Nat.one_lt_two (n * m + 1)
      let rectAt : ℕ → Rect (Fin n → Fin m) (Fin n → Fin m → Bool) := fun r =>
        if _hr : r < n * m then
          let i : Fin n :=
            ⟨n - 1 - r / m, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hnpos Nat.one_pos)⟩
          let a : Fin m := ⟨r % m, Nat.mod_lt r hmpos⟩
          ⟨{x | x i = a}, {y | y i a = true}⟩
        else Rect.univ _ _
      let labelAt : ℕ → Bool := fun r =>
        if r < n * m then decide ((n - 1 - r / m) % 2 = 0) else false
      have hlast : ∀ x y, (rectAt (2 ^ k - 1)).Mem x y := by
        intro x y
        have hnot : ¬(2 ^ k - 1 < n * m) := by omega
        simp [rectAt, hnot]
      let L : RectangleDL (Fin n → Fin m) (Fin n → Fin m → Bool) k :=
        ⟨fun i => rectAt i.val, fun i => labelAt i.val, hlast⟩
      apply dlccPartial_le_of_hasRectangleDLOn
      rw [hasRectangleDLOn_iff]
      refine ⟨L, fun x y _ => ?_⟩
      let z := Cslib.Communication.Lifting.ind x y
      set ones := Finset.univ.filter (fun i : Fin n => z i = true)
      by_cases hne : ones.Nonempty
      · let i₀ := ones.max' hne
        have hi₀_true : z i₀ = true := (Finset.mem_filter.mp (Finset.max'_mem ones hne)).2
        have hi₀_max : ∀ j : Fin n, i₀ < j → z j = false := by
          intro j hj
          by_contra hjt
          have hjt' : z j = true := by cases hz : z j <;> simp_all
          exact not_le_of_gt hj
            (Finset.le_max' ones j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjt'⟩))
        let r₀ : ℕ := (n - 1 - i₀.val) * m + (x i₀).val
        have hr₀_lt : r₀ < n * m := by
          have h1 : n - 1 - i₀.val < n := by omega
          have h2 : (x i₀).val < m := (x i₀).isLt
          have h3 : (n - 1 - i₀.val + 1) * m ≤ n * m := Nat.mul_le_mul_right m (by omega)
          have h4 : (n - 1 - i₀.val + 1) * m = (n - 1 - i₀.val) * m + m := by ring
          omega
        have hr₀_div : r₀ / m = n - 1 - i₀.val := by
          dsimp only [r₀]
          rw [mul_comm, Nat.mul_add_div hmpos, Nat.div_eq_of_lt (x i₀).isLt, add_zero]
        have hr₀_mod : r₀ % m = (x i₀).val := by
          dsimp only [r₀]
          rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (x i₀).isLt]
        have hr₀_pow : r₀ < 2 ^ k := by omega
        let idx : Fin (2 ^ k) := ⟨r₀, hr₀_pow⟩
        have hmem_idx : (L.rect idx).Mem x y := by
          simp only [L, rectAt, idx, hr₀_lt, dite_true, Rect.mem_iff, Set.mem_ofPred_eq]
          have hi_eq :
              (⟨n - 1 - r₀ / m,
                Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hnpos Nat.one_pos)⟩ : Fin n) =
              i₀ := by
            apply Fin.ext; dsimp; rw [hr₀_div]; omega
          have ha_eq : (⟨r₀ % m, Nat.mod_lt r₀ hmpos⟩ : Fin m) = x i₀ := by
            apply Fin.ext; exact hr₀_mod
          refine ⟨by rw [hi_eq, ha_eq], ?_⟩
          rw [hi_eq, ha_eq]
          exact hi₀_true
        have hprev : ∀ j : Fin (2 ^ k), j < idx → ¬(L.rect j).Mem x y := by
          intro j hj hjm
          have hj_lt : j.val < n * m := lt_trans hj hr₀_lt
          simp only [L, rectAt, hj_lt, dite_true, Rect.mem_iff, Set.mem_ofPred_eq] at hjm
          let ij : Fin n :=
            ⟨n - 1 - j.val / m,
              Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hnpos Nat.one_pos)⟩
          have hzij : z ij = true := by
            change y ij (x ij) = true
            rw [hjm.1]
            exact hjm.2
          have hij_le : ij ≤ i₀ :=
            Finset.le_max' ones ij (Finset.mem_filter.mpr ⟨Finset.mem_univ ij, hzij⟩)
          have hdiv_le : j.val / m ≤ r₀ / m := Nat.div_le_div_right (le_of_lt hj)
          have hdiv_eq : j.val / m = r₀ / m := by
            have : ij.val ≤ i₀.val := hij_le
            dsimp [ij] at this
            rw [hr₀_div] at hdiv_le ⊢
            omega
          have hij_eq : ij = i₀ := by
            apply Fin.ext; dsimp [ij]; rw [hdiv_eq, hr₀_div]; omega
          have hmod_lt : j.val % m < r₀ % m := by
            have h1 := Nat.div_add_mod j.val m
            have h2 := Nat.div_add_mod r₀ m
            have h3 : j.val < r₀ := hj
            rw [hdiv_eq] at h1
            omega
          have hmod_eq : (x i₀).val = j.val % m := by
            have := congrArg Fin.val hjm.1
            simpa [ij, hij_eq] using this
          rw [hr₀_mod] at hmod_lt
          omega
        have hfirst : L.firstIdx x y = idx := (L.firstIdx_eq_iff).2 ⟨hmem_idx, hprev⟩
        rw [RectangleDL.eval_eq_label_firstIdx, hfirst]
        simp only [L, labelAt, idx, hr₀_lt, ↓reduceIte, hr₀_div]
        have hsub : n - 1 - (n - 1 - i₀.val) = i₀.val := by omega
        rw [hsub]
        symm
        apply Bool.eq_iff_iff.mpr
        rw [liftedFun_apply, oddMaxBit_eq_true_iff, decide_eq_true_eq]
        constructor
        · rintro ⟨i, hzi, hmax, hpar⟩
          have hieq : i = i₀ := by
            apply le_antisymm
            · exact Finset.le_max' ones i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hzi⟩)
            · by_contra hlt
              have hbad : z i₀ = false := hmax i₀ (lt_of_not_ge hlt)
              rw [hi₀_true] at hbad
              simp at hbad
          rwa [← hieq]
        · intro hpar
          exact ⟨i₀, hi₀_true, hi₀_max, hpar⟩
      · have hzero : ∀ i : Fin n, z i = false := by
          intro i
          apply Bool.eq_false_iff.mpr
          intro ht
          exact hne ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ht⟩⟩
        let idx : Fin (2 ^ k) := ⟨n * m, by omega⟩
        have hfirst : L.firstIdx x y = idx := by
          rw [L.firstIdx_eq_iff]
          refine ⟨by simp [L, rectAt, idx], fun j hj hjm => ?_⟩
          have hj_lt : j.val < n * m := hj
          simp only [L, rectAt, hj_lt, dite_true, Rect.mem_iff, Set.mem_ofPred_eq] at hjm
          let ij : Fin n :=
            ⟨n - 1 - j.val / m,
              Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hnpos Nat.one_pos)⟩
          have hzij : z ij = true := by
            change y ij (x ij) = true
            rw [hjm.1]
            exact hjm.2
          rw [hzero ij] at hzij
          exact Bool.false_ne_true hzij
        rw [RectangleDL.eval_eq_label_firstIdx, hfirst]
        simp only [L, labelAt, idx, lt_self_iff_false, ↓reduceIte]
        symm
        apply Bool.eq_false_iff.mpr
        intro h
        rw [liftedFun_apply, oddMaxBit_eq_true_iff] at h
        rcases h with ⟨i, hi, -, -⟩
        change z i = true at hi
        rw [hzero i] at hi
        exact Bool.false_ne_true hi

/-- Corollary 9 (first part): the second inequality of Fact 4 is tight unconditionally,
witnessed by `OMB_n`. -/
theorem corollary9_fact4_tight :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n →
      ∃ f : (Fin n → Bool) → Bool,
        1 ≤ dldt f ∧ c * (dldt f : ℝ) ^ 2 * Real.logb 2 n ≤ (pnpdt f : ℝ) := by
  obtain ⟨c, hc, hlow⟩ := theorem8_pnpdt_oddMaxBit_lower
  refine ⟨c, hc, fun n hn => ⟨oddMaxBit n, ?_, ?_⟩⟩
  · rw [dldt_oddMaxBit_eq_one hn]
  · rw [dldt_oddMaxBit_eq_one hn]
    simpa using hlow n hn

/-- Corollary 9 (second part): assuming `Conjecture7`, the second inequality of Fact 5 is tight,
witnessed by `OMB_n ∘ IND_{n^d}^n` (which has `DL^{cc}(F) = Θ(log n)` and
`P^{NPcc}(F) = Ω(log² n) = Ω(DL^{cc}(F)²)`). -/
theorem corollary9_fact5_tight (hConj : Conjecture7) :
    ∃ (d : ℕ) (c c_dl : ℝ), 1 ≤ d ∧ 0 < c ∧ 0 < c_dl ∧ ∀ n : ℕ, 2 ≤ n →
      ∃ F : (Fin n → Fin (n ^ d)) → (Fin n → Fin (n ^ d) → Bool) → Bool,
        c_dl * Real.logb 2 n ≤ (dlcc F : ℝ) ∧
        c * (dlcc F : ℝ) ^ 2 ≤ (pnpcc F : ℝ) := by
  obtain ⟨d, c₁, _, hd, hc₁, _, hlift⟩ := hConj
  obtain ⟨c₀, hc₀, hlow⟩ := theorem8_pnpdt_oddMaxBit_lower
  let C : ℝ := (d + 3 : ℝ)
  have hCpos : 0 < C := by positivity
  refine ⟨d, c₁ * c₀ / C ^ 2, Real.sqrt (c₁ * c₀), hd, by positivity, by positivity,
    fun n hn => ?_⟩
  let F := liftedFun (m := n ^ d) (oddMaxBit n)
  have hlog_nonneg : 0 ≤ Real.logb 2 (n : ℝ) :=
    Real.logb_nonneg one_lt_two (by exact_mod_cast (by omega : 1 ≤ n))
  have hpnp_low : c₁ * c₀ * (Real.logb 2 (n : ℝ)) ^ 2 ≤ (pnpcc F : ℝ) := by
    have h1 := (hlift n hn (oddMaxBit n)).1
    have h2 := hlow n hn
    have h3 : c₁ * (c₀ * Real.logb 2 (n : ℝ)) * Real.logb 2 (n : ℝ) ≤
        c₁ * (pnpdt (oddMaxBit n) : ℝ) * Real.logb 2 (n : ℝ) := by
      apply mul_le_mul_of_nonneg_right _ hlog_nonneg
      exact mul_le_mul_of_nonneg_left h2 (le_of_lt hc₁)
    linarith [show c₁ * (c₀ * Real.logb 2 (n : ℝ)) * Real.logb 2 (n : ℝ) =
      c₁ * c₀ * (Real.logb 2 (n : ℝ)) ^ 2 by ring]
  refine ⟨F, ?_, ?_⟩
  · have hfact5 : (pnpcc F : ℝ) ≤ (dlcc F : ℝ) ^ 2 := by
      exact_mod_cast pnpcc_le_dlcc_sq F
    have hsq_le : (Real.sqrt (c₁ * c₀) * Real.logb 2 (n : ℝ)) ^ 2 ≤ (dlcc F : ℝ) ^ 2 := by
      calc
        (Real.sqrt (c₁ * c₀) * Real.logb 2 (n : ℝ)) ^ 2
            = (Real.sqrt (c₁ * c₀)) ^ 2 * (Real.logb 2 (n : ℝ)) ^ 2 := by ring
        _ = c₁ * c₀ * (Real.logb 2 (n : ℝ)) ^ 2 := by rw [Real.sq_sqrt (by positivity)]
        _ ≤ (pnpcc F : ℝ) := hpnp_low
        _ ≤ (dlcc F : ℝ) ^ 2 := hfact5
    have hsqrt := Real.sqrt_le_sqrt hsq_le
    rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (Nat.cast_nonneg _)] at hsqrt
  · have hdl_nat : dlcc F ≤ Nat.clog 2 (n * n ^ d + 1) := dlcc_liftedFun_oddMaxBit_le n (n ^ d)
    have hpow_le : n * n ^ d + 1 ≤ n ^ (d + 2) := by
      have hnd1 : 1 ≤ n ^ (d + 1) := Nat.one_le_pow _ _ (by omega)
      have hmul : n * n ^ d = n ^ (d + 1) := by rw [pow_succ']
      have h2le : 2 * n ^ (d + 1) ≤ n * n ^ (d + 1) := Nat.mul_le_mul_right _ hn
      have hpow2 : n * n ^ (d + 1) = n ^ (d + 2) := (pow_succ' n (d + 1)).symm
      omega
    have hge2 : 2 ≤ n * n ^ d + 1 := by
      have hpos : 1 ≤ n * n ^ d := Nat.mul_pos (by omega) (pow_pos (by omega) d)
      omega
    have hclog := clog_le_mul_logb_of_le_pow hn hge2 hpow_le
    have hdlR : (dlcc F : ℝ) ≤ C * Real.logb 2 (n : ℝ) := by
      calc
        (dlcc F : ℝ) ≤ (Nat.clog 2 (n * n ^ d + 1) : ℝ) := by exact_mod_cast hdl_nat
        _ ≤ ((d + 2 : ℕ) + 1 : ℝ) * Real.logb 2 (n : ℝ) := hclog
        _ = C * Real.logb 2 (n : ℝ) := by push_cast [C]; ring
    have hdl_sq : (dlcc F : ℝ) ^ 2 ≤ C ^ 2 * (Real.logb 2 (n : ℝ)) ^ 2 := by
      have hnonneg : (0 : ℝ) ≤ (dlcc F : ℝ) := Nat.cast_nonneg _
      calc
        (dlcc F : ℝ) ^ 2 ≤ (C * Real.logb 2 (n : ℝ)) ^ 2 :=
          pow_le_pow_left₀ hnonneg hdlR 2
        _ = C ^ 2 * (Real.logb 2 (n : ℝ)) ^ 2 := by ring
    have hdiv : c₁ * c₀ / C ^ 2 * (dlcc F : ℝ) ^ 2 ≤ c₁ * c₀ * (Real.logb 2 (n : ℝ)) ^ 2 := by
      have h1 : c₁ * c₀ / C ^ 2 * (dlcc F : ℝ) ^ 2 ≤
          c₁ * c₀ / C ^ 2 * (C ^ 2 * (Real.logb 2 (n : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_left hdl_sq (by positivity)
      have h2 : c₁ * c₀ / C ^ 2 * (C ^ 2 * (Real.logb 2 (n : ℝ)) ^ 2) =
          c₁ * c₀ * (Real.logb 2 (n : ℝ)) ^ 2 := by
        field_simp
      linarith
    exact le_trans hdiv hpnp_low

end Papers.lipics_ccc_2017_12
