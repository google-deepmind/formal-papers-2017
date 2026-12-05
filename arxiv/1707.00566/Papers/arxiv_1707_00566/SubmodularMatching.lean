module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Ferrari, Anna Scaglione, "An Active
   Sequential Xampling Detector for Spectrum Sensing", arXiv:1707.00566 (v2),
   https://arxiv.org/abs/1707.00566. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Combinatorial.Submodular
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Rat.Floor

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Submodular Group-Testing Test Selection and Greedy Approximation

This module formalizes the combinatorial test-selection optimization problem, exact penalty
equivalence, greedy algorithm, greedy approximation guarantee, optimal cardinality bound, and
discrepancy witnesses from Ferrari and Scaglione (*An Active Sequential Xampling Detector for
Spectrum Sensing*, `arXiv:1707.00566v2`, Sections 4.2.1–4.2.3 and Appendices B–C).

## Main declarations

* `testDeg`, `IsTestFeasible`, `isTestFeasible_iff_pairwiseDisjoint`: resource participation degree
  and disjointness feasibility of a collection of group tests.
* `hingeDegree`, `gtUtility`, `penalizedGtUtility`: the hinge degree penalty, sequential
  group-testing utility `U^{GT}(C) = (K - |C|) ∑_{c ∈ C} u_c`, and penalized objective.
* `isSubmodular_gtUtility`, `isSubmodular_penalizedGtUtility`,
  `exists_not_monotone_penalizedGtUtility`, `exists_penalty_equiv_constrained`: submodularity,
  non-monotonicity, and exact penalty equivalence of the penalized objective.
* `validGtExtensions`, `IsGtGreedyStep`, `IsGtGreedyRun`, `exists_isGtGreedyRun`: the greedy
  test-selection algorithm and existence of greedy runs.
* `approxAlpha`, `gtGreedy_approximation_factor`: the greedy approximation factor and its proof.
* `gtOptimal_card_le_half_add_one`, `exists_gtOptimal_card_le_half`: optimal test-count bounds.
* `erratum_eq893_optimal_card_ceil`, `erratum_eq1168_appendixC_algebra`: verified counterexamples
  to the stated ceiling bound in Section 4.2.3 and intermediate algebraic bound in Appendix C.

## Source correspondence

From `Active_Sequential_Sampling_DOUBLE.tex` (`arXiv:1707.00566v2`):

* Sections 4.2.1–4.2.2 (Eqs. (40)–(43), Lemma 2) and Appendix B:
  `testDeg`, `IsTestFeasible`, `hingeDegree`, `gtUtility`, `penalizedGtUtility`,
  `isSubmodular_penalizedGtUtility`, `exists_not_monotone_penalizedGtUtility`,
  `exists_penalty_equiv_constrained`.
* Section 4.2.3 (Algorithm 1, Eq. (44), Lemma 3) and Appendix C: `validGtExtensions`,
  `IsGtGreedyStep`, `IsGtGreedyRun`, `exists_isGtGreedyRun`, `approxAlpha`,
  `gtGreedy_approximation_factor`.

## Formalization notes

* Section 4.2.3 (after Eq. (45)) states that the optimal test count never
  exceeds `⌈(K - 1) / 2⌉`: `erratum_eq893_optimal_card_ceil` shows for `K = 5` and three uniform
  unit-utility singletons that `|\mathscr{C}^{OPT}| = 3 > 2 = ⌈(5 - 1)/2⌉` strictly attains the
  maximum utility `6` (though a minimum-cardinality maximizer always has size `≤ ⌊K / 2⌋`, proved
  in `exists_gtOptimal_card_le_half`).
* Appendix C (Eqs. (53)–(54)) asserts
  `(U_{OPT} - u_c)/(K - |C_{OPT}|) ≤ u_c ≤ U_G/(K - |C_G| - 1)` yields
  `U_{OPT} ≤ U_G (K - |C_{OPT}|)/(K - |C_G|)`: `erratum_eq1168_appendixC_algebra` provides a
  numerical counterexample at `K = 5`; the final Case A inequality `U(C_{OPT}) ≤ U(C_G)` still
  holds directly via `(K - |C_{OPT}|)(K - |C_{OPT}| + 1) ≤ (K - |C_G|)(K - |C_G| - 1)` whenever
  `|C_G| < |C_{OPT}|`.
-/

@[expose] public section

namespace Papers.arxiv_1707_00566

/-! ### Disjointness feasibility, hinge penalty, and utility functions -/

section Definitions

/-- Number of tests in `C` that include resource `i`. -/
def testDeg {ι : Type*} [DecidableEq ι] (C : Finset (Finset ι)) (i : ι) : ℕ :=
  (C.filter (fun c ↦ i ∈ c)).card

/-- Definitional formula for `testDeg`. -/
theorem testDeg_def {ι : Type*} [DecidableEq ι] (C : Finset (Finset ι)) (i : ι) :
    testDeg C i = (C.filter (fun c ↦ i ∈ c)).card := rfl

/-- Evaluation lemma for `testDeg`. -/
@[simp, grind =] theorem testDeg_apply {ι : Type*} [DecidableEq ι] (C : Finset (Finset ι))
    (i : ι) : testDeg C i = (C.filter (fun c ↦ i ∈ c)).card := rfl

/-- The empty test collection has degree `0` at every resource. -/
theorem testDeg_empty {ι : Type*} [DecidableEq ι] (i : ι) :
    testDeg (∅ : Finset (Finset ι)) i = 0 := by
  simp

/-- Removing a test `c` containing `i` decreases `testDeg` at `i` by `1`. -/
theorem testDeg_erase_of_mem {ι : Type*} [DecidableEq ι] {C : Finset (Finset ι)}
    {c : Finset ι} {i : ι} (hc : c ∈ C) (hi : i ∈ c) :
    testDeg (C.erase c) i + 1 = testDeg C i := by
  rw [testDeg_def, testDeg_def, Finset.filter_erase,
    Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨hc, hi⟩)]

/-- Removing a test `c` cannot increase `testDeg` at any resource `i`. -/
theorem testDeg_erase_le {ι : Type*} [DecidableEq ι] (C : Finset (Finset ι))
    (c : Finset ι) (i : ι) : testDeg (C.erase c) i ≤ testDeg C i := by
  rw [testDeg_def, testDeg_def, Finset.filter_erase]
  exact Finset.card_erase_le

/-- Modularity of `testDeg · i` on `Finset (Finset ι)`. -/
theorem testDeg_union_add_inter {ι : Type*} [DecidableEq ι] (A B : Finset (Finset ι)) (i : ι) :
    testDeg (A ∪ B) i + testDeg (A ∩ B) i = testDeg A i + testDeg B i := by
  have hinter : (A ∩ B).filter (fun c ↦ i ∈ c) =
      A.filter (fun c ↦ i ∈ c) ∩ B.filter (fun c ↦ i ∈ c) := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_inter]
    tauto
  rw [testDeg_def, testDeg_def, testDeg_def, testDeg_def, Finset.filter_union, hinter]
  exact Finset.card_union_add_card_inter _ _

/-- A collection `C` of group tests is feasible if each resource appears in at most one test. -/
def IsTestFeasible {ι : Type*} [DecidableEq ι] (C : Finset (Finset ι)) : Prop :=
  ∀ i : ι, testDeg C i ≤ 1

/-- Definitional equality for `IsTestFeasible`. -/
theorem isTestFeasible_def {ι : Type*} [DecidableEq ι] (C : Finset (Finset ι)) :
    IsTestFeasible C = ∀ i : ι, testDeg C i ≤ 1 := rfl

/-- Evaluation characterization for `IsTestFeasible`. -/
@[simp, grind =] theorem isTestFeasible_iff {ι : Type*} [DecidableEq ι]
    {C : Finset (Finset ι)} : IsTestFeasible C ↔ ∀ i : ι, testDeg C i ≤ 1 := Iff.rfl

/-- Feasibility of `C` is equivalent to pairwise disjointness of the tests in `C`. -/
theorem isTestFeasible_iff_pairwiseDisjoint {ι : Type*} [DecidableEq ι]
    {C : Finset (Finset ι)} :
    IsTestFeasible C ↔ (C : Set (Finset ι)).PairwiseDisjoint id := by
  constructor
  · intro hC c₁ hc₁ c₂ hc₂ hne
    change Disjoint c₁ c₂; rw [Finset.disjoint_left]; intro i hi₁ hi₂
    have hpair : {c₁, c₂} ⊆ C.filter (fun c ↦ i ∈ c) := fun c hc ↦ by
      rcases Finset.mem_insert.mp hc with rfl | hc'
      · exact Finset.mem_filter.mpr ⟨hc₁, hi₁⟩
      · rw [Finset.mem_singleton.mp hc']; exact Finset.mem_filter.mpr ⟨hc₂, hi₂⟩
    have htwo : 2 ≤ testDeg C i := by
      rw [testDeg_def, ← Finset.card_pair hne]; exact Finset.card_le_card hpair
    exact absurd (htwo.trans (hC i)) (by omega)
  · intro hpair i
    rw [testDeg_def, Finset.card_le_one]
    intro c₁ hc₁ c₂ hc₂; rw [Finset.mem_filter] at hc₁ hc₂
    by_contra hne
    exact Finset.disjoint_left.mp (hpair (Finset.mem_coe.mpr hc₁.1) (Finset.mem_coe.mpr hc₂.1) hne)
      hc₁.2 hc₂.2

/-- The empty test collection is feasible. -/
theorem isTestFeasible_empty {ι : Type*} [DecidableEq ι] :
    IsTestFeasible (∅ : Finset (Finset ι)) := by simp

/-- Every subset of a feasible test collection is feasible. -/
theorem IsTestFeasible.subset {ι : Type*} [DecidableEq ι] {C D : Finset (Finset ι)}
    (hD : IsTestFeasible D) (hCD : C ⊆ D) : IsTestFeasible C := by
  rw [isTestFeasible_iff_pairwiseDisjoint] at hD ⊢; exact hD.subset (Finset.coe_subset.mpr hCD)

/-- Inserting a test disjoint from all existing tests preserves feasibility. -/
theorem IsTestFeasible.insert {ι : Type*} [DecidableEq ι] {C : Finset (Finset ι)}
    (hC : IsTestFeasible C) {c : Finset ι} (hdisj : ∀ g ∈ C, Disjoint c g) :
    IsTestFeasible (insert c C) := by
  rw [isTestFeasible_iff_pairwiseDisjoint] at hC ⊢
  rw [Finset.coe_insert]; exact hC.insert fun g hg _ ↦ hdisj g hg

/-- Two distinct tests in a feasible collection are disjoint. -/
theorem IsTestFeasible.disjoint_of_mem_ne {ι : Type*} [DecidableEq ι] {C : Finset (Finset ι)}
    (hC : IsTestFeasible C) {c₁ c₂ : Finset ι} (hc₁ : c₁ ∈ C) (hc₂ : c₂ ∈ C) (hne : c₁ ≠ c₂) :
    Disjoint c₁ c₂ :=
  (isTestFeasible_iff_pairwiseDisjoint.mp hC) hc₁ hc₂ hne

/-- The degree-hinge penalty `Υ(n) = 0` for `n ≤ 1` and `n - 1` for `n ≥ 2`. -/
def hingeDegree (n : ℕ) : ℕ := if n ≤ 1 then 0 else n - 1

/-- Definitional formula for `hingeDegree`. -/
theorem hingeDegree_def (n : ℕ) : hingeDegree n = if n ≤ 1 then 0 else n - 1 := rfl

/-- Evaluation lemma for `hingeDegree`. -/
@[simp, grind =] theorem hingeDegree_apply (n : ℕ) :
    hingeDegree n = if n ≤ 1 then 0 else n - 1 := rfl

/-- `hingeDegree n` equals `n - 1` in `ℕ`. -/
theorem hingeDegree_eq_sub_one (n : ℕ) : hingeDegree n = n - 1 := by
  rw [hingeDegree_def]
  split_ifs <;> omega

/-- `hingeDegree` is monotone. -/
theorem monotone_hingeDegree : Monotone hingeDegree := fun a b hab ↦ by
  simp only [hingeDegree_eq_sub_one]
  omega

/-- Discrete convexity of `hingeDegree` on modular quadruples `b + c = a + d`. -/
private lemma hingeDegree_convex_quad {a b c d : ℕ} (hab : a ≤ b) (hac : a ≤ c)
    (hsum : b + c = a + d) : hingeDegree b + hingeDegree c ≤ hingeDegree d + hingeDegree a := by
  simp only [hingeDegree_eq_sub_one]
  omega

/-- The sequential group-testing utility `U^{GT}(C) = (K - |C|) * ∑ c ∈ C, u c`. -/
def gtUtility {ι : Type*} (K : ℝ) (u : Finset ι → ℝ) (C : Finset (Finset ι)) : ℝ :=
  (K - (C.card : ℝ)) * ∑ c ∈ C, u c

/-- Definitional formula for `gtUtility`. -/
theorem gtUtility_def {ι : Type*} (K : ℝ) (u : Finset ι → ℝ) (C : Finset (Finset ι)) :
    gtUtility K u C = (K - (C.card : ℝ)) * ∑ c ∈ C, u c := rfl

/-- Evaluation lemma for `gtUtility`. -/
@[simp, grind =] theorem gtUtility_apply {ι : Type*} (K : ℝ) (u : Finset ι → ℝ)
    (C : Finset (Finset ι)) : gtUtility K u C = (K - (C.card : ℝ)) * ∑ c ∈ C, u c := rfl

/-- `gtUtility` vanishes on the empty test collection. -/
theorem gtUtility_empty {ι : Type*} (K : ℝ) (u : Finset ι → ℝ) :
    gtUtility K u ∅ = 0 := by
  simp

/-- Closed-form marginal return of adjoining `c ∉ C` to `gtUtility K u`. -/
theorem marginalReturn_gtUtility_of_notMem {ι : Type*} [DecidableEq ι] (K : ℝ)
    (u : Finset ι → ℝ) {c : Finset ι} {C : Finset (Finset ι)} (hc : c ∉ C) :
    marginalReturn (gtUtility K u) c C =
      (K - (C.card : ℝ) - 1) * u c - ∑ g ∈ C, u g := by
  rw [marginalReturn_def, gtUtility_def, gtUtility_def, Finset.card_insert_of_notMem hc,
    Finset.sum_insert hc]
  push_cast
  ring

/-- The penalized group-testing objective
`U^{GT}(C) - M * ∑ i : ι, Υ(deg_C(i))`. -/
def penalizedGtUtility {ι : Type*} [Fintype ι] [DecidableEq ι] (K : ℝ)
    (u : Finset ι → ℝ) (M : ℝ) (C : Finset (Finset ι)) : ℝ :=
  gtUtility K u C - M * ∑ i : ι, (hingeDegree (testDeg C i) : ℝ)

/-- Definitional formula for `penalizedGtUtility`. -/
theorem penalizedGtUtility_def {ι : Type*} [Fintype ι] [DecidableEq ι] (K : ℝ)
    (u : Finset ι → ℝ) (M : ℝ) (C : Finset (Finset ι)) :
    penalizedGtUtility K u M C =
      gtUtility K u C - M * ∑ i : ι, (hingeDegree (testDeg C i) : ℝ) := rfl

/-- Evaluation lemma for `penalizedGtUtility`. -/
@[simp, grind =] theorem penalizedGtUtility_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (K : ℝ)
    (u : Finset ι → ℝ) (M : ℝ) (C : Finset (Finset ι)) :
    penalizedGtUtility K u M C =
      gtUtility K u C - M * ∑ i : ι, (hingeDegree (testDeg C i) : ℝ) := rfl

/-- On any feasible test collection, `penalizedGtUtility` coincides with `gtUtility`. -/
theorem penalizedGtUtility_eq_gtUtility_of_feasible {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : ℝ) (u : Finset ι → ℝ) (M : ℝ) {C : Finset (Finset ι)} (hC : IsTestFeasible C) :
    penalizedGtUtility K u M C = gtUtility K u C := by
  have hzero : ∀ i : ι, (hingeDegree (testDeg C i) : ℝ) = 0 := fun i ↦ by
    have hle : testDeg C i ≤ 1 := hC i
    rw [hingeDegree_def]; split_ifs; simp
  rw [penalizedGtUtility_def]; simp only [hzero, Finset.sum_const_zero, mul_zero, sub_zero]

end Definitions

/-! ### Submodularity, non-monotonicity, and exact penalty equivalence -/

section SubmodularityAndPenalty

/-- When test utilities are nonnegative, `gtUtility K u` is submodular for every `K : ℝ`. -/
theorem isSubmodular_gtUtility {ι : Type*} [DecidableEq ι] (K : ℝ)
    {u : Finset ι → ℝ} (hu : ∀ c, 0 ≤ u c) :
    TauCeti.IsSubmodular (gtUtility K u) := by
  rw [isSubmodular_iff_marginalReturn_antitone]; intro S T hST c hcT
  have hcS : c ∉ S := fun hcS ↦ hcT (hST hcS)
  rw [marginalReturn_gtUtility_of_notMem K u hcT, marginalReturn_gtUtility_of_notMem K u hcS]
  have hcard : (S.card : ℝ) ≤ (T.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hST)
  have hsum : ∑ g ∈ S, u g ≤ ∑ g ∈ T, u g :=
    Finset.sum_le_sum_of_subset_of_nonneg hST fun g _ _ ↦ hu g
  nlinarith [hu c]

/-- For each resource `i`, the negated hinge degree `-Υ(deg_C(i))` is submodular in `C`. -/
private lemma isSubmodular_neg_hingeDegree {ι : Type*} [DecidableEq ι] (i : ι) :
    TauCeti.IsSubmodular (fun C : Finset (Finset ι) ↦ -(hingeDegree (testDeg C i) : ℝ)) := by
  rw [TauCeti.isSubmodular_def]; intro A B
  have hmod : testDeg A i + testDeg B i = testDeg (A ∩ B) i + testDeg (A ∪ B) i :=
    (testDeg_union_add_inter A B i).symm.trans (add_comm _ _)
  have hleA : testDeg (A ∩ B) i ≤ testDeg A i := by
    rw [testDeg_def, testDeg_def]
    exact Finset.card_le_card (Finset.filter_subset_filter _ Finset.inter_subset_left)
  have hleB : testDeg (A ∩ B) i ≤ testDeg B i := by
    rw [testDeg_def, testDeg_def]
    exact Finset.card_le_card (Finset.filter_subset_filter _ Finset.inter_subset_right)
  have hquadR : (hingeDegree (testDeg A i) : ℝ) + (hingeDegree (testDeg B i) : ℝ) ≤
      (hingeDegree (testDeg (A ∪ B) i) : ℝ) + (hingeDegree (testDeg (A ∩ B) i) : ℝ) := by
    exact_mod_cast hingeDegree_convex_quad hleA hleB hmod
  change -(hingeDegree (testDeg (A ∪ B) i) : ℝ) + -(hingeDegree (testDeg (A ∩ B) i) : ℝ) ≤
    -(hingeDegree (testDeg A i) : ℝ) + -(hingeDegree (testDeg B i) : ℝ)
  linarith

/-- For nonnegative test utilities `u` and `M ≥ 0`, `penalizedGtUtility K u M` is submodular. -/
theorem isSubmodular_penalizedGtUtility {ι : Type*} [Fintype ι] [DecidableEq ι] (K : ℝ)
    {u : Finset ι → ℝ} (hu : ∀ c, 0 ≤ u c) {M : ℝ} (hM : 0 ≤ M) :
    TauCeti.IsSubmodular (penalizedGtUtility K u M) := by
  have hpen : TauCeti.IsSubmodular
      (fun C : Finset (Finset ι) ↦ -M * ∑ i : ι, (hingeDegree (testDeg C i) : ℝ)) := by
    have hsum : TauCeti.IsSubmodular
        (fun C : Finset (Finset ι) ↦ ∑ i : ι, -(hingeDegree (testDeg C i) : ℝ)) := by
      rw [TauCeti.isSubmodular_def]; intro A B
      simpa only [Finset.sum_add_distrib] using
        Finset.sum_le_sum fun i _ ↦ (isSubmodular_neg_hingeDegree i).apply A B
    convert hsum.smul hM using 1; ext C; simp [Finset.sum_neg_distrib]
  convert (isSubmodular_gtUtility K hu).add hpen using 1; ext C; rw [penalizedGtUtility_def]; ring

/-- `penalizedGtUtility` is in general non-monotone, even when `K = 1`, `u = 1`, and `M > 0`. -/
theorem exists_not_monotone_penalizedGtUtility :
    ∃ (K : ℝ) (u : Finset (Fin 1) → ℝ) (M : ℝ),
      (∀ c, 0 ≤ u c) ∧ 0 < M ∧ ¬ Monotone (penalizedGtUtility K u M) := by
  refine ⟨1, fun _ ↦ 1, 1, fun _ ↦ by norm_num, by norm_num, fun hmono ↦ ?_⟩
  let C₁ : Finset (Finset (Fin 1)) := {{(0 : Fin 1)}}
  let C₂ : Finset (Finset (Fin 1)) := {{(0 : Fin 1)}, ∅}
  have hmono' := hmono (show C₁ ⊆ C₂ by simp [C₁, C₂])
  have hfeas1 : IsTestFeasible C₁ := by rw [isTestFeasible_iff_pairwiseDisjoint]; simp [C₁]
  have hfeas2 : IsTestFeasible C₂ := by
    rw [isTestFeasible_iff_pairwiseDisjoint]; intro a ha b hb hne
    simp only [C₂, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hne
    · exact Finset.disjoint_empty_right _
    · exact Finset.disjoint_empty_left _
    · exact absurd rfl hne
  have hne0 : ({(0 : Fin 1)} : Finset (Fin 1)) ≠ ∅ := by simp
  have hval1 : penalizedGtUtility (1 : ℝ) (fun _ ↦ 1) 1 C₁ = 0 := by
    rw [penalizedGtUtility_eq_gtUtility_of_feasible _ _ _ hfeas1, gtUtility_def]; simp [C₁]
  have hval2 : penalizedGtUtility (1 : ℝ) (fun _ ↦ 1) 1 C₂ = -2 := by
    rw [penalizedGtUtility_eq_gtUtility_of_feasible _ _ _ hfeas2, gtUtility_def,
      Finset.card_pair hne0]
    simp [C₂, hne0]; norm_num
  linarith

/-- Removing a conflicting test from an infeasible collection strictly increases
`penalizedGtUtility` whenever `M > K * u c`. -/
private lemma penalizedGtUtility_lt_erase_of_not_feasible {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K M : ℝ} (hK : 0 ≤ K) {u : Finset ι → ℝ} {T0 C : Finset (Finset ι)}
    (hu : ∀ c ∈ T0, 0 ≤ u c) (hCT : C ⊆ T0) (hnf : ¬ IsTestFeasible C)
    (hM : ∀ c ∈ T0, K * u c < M) :
    ∃ c ∈ C, penalizedGtUtility K u M C < penalizedGtUtility K u M (C.erase c) := by
  rw [isTestFeasible_iff] at hnf; push Not at hnf
  obtain ⟨i₀, hi₀⟩ := hnf
  obtain ⟨c, hc_filt⟩ := Finset.card_pos.mp (by rw [← testDeg_def]; omega :
    0 < (C.filter (fun c ↦ i₀ ∈ c)).card)
  obtain ⟨hcC, hic⟩ := Finset.mem_filter.mp hc_filt
  refine ⟨c, hcC, ?_⟩
  have hcT : c ∈ T0 := hCT hcC
  have hMpos : 0 < M := lt_of_le_of_lt (mul_nonneg hK (hu c hcT)) (hM c hcT)
  have hdeg_drop :
      ∑ i : ι, (hingeDegree (testDeg (C.erase c) i) : ℝ) + 1 ≤
        ∑ i : ι, (hingeDegree (testDeg C i) : ℝ) := by
    have hi₀_drop : hingeDegree (testDeg (C.erase c) i₀) + 1 ≤ hingeDegree (testDeg C i₀) := by
      have hsucc := testDeg_erase_of_mem hcC hic; simp only [hingeDegree_eq_sub_one]; omega
    have hsum_nat :
        ∑ i : ι, hingeDegree (testDeg (C.erase c) i) + 1 ≤ ∑ i : ι, hingeDegree (testDeg C i) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
      have hrest := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ.erase i₀) ↦
        monotone_hingeDegree (testDeg_erase_le C c i)
      omega
    exact_mod_cast hsum_nat
  have hS_nonneg : 0 ≤ ∑ g ∈ C.erase c, u g :=
    Finset.sum_nonneg fun g hg ↦ hu g (hCT (Finset.erase_subset c C hg))
  have hut_diff : gtUtility K u C - gtUtility K u (C.erase c) ≤ K * u c := by
    have hmr := marginalReturn_gtUtility_of_notMem K u (Finset.notMem_erase c C)
    rw [marginalReturn_def, Finset.insert_erase hcC] at hmr
    rw [hmr]
    nlinarith [hu c hcT, show (0 : ℝ) ≤ ((C.erase c).card : ℝ) from Nat.cast_nonneg _]
  have hpen_diff : M * (∑ i : ι, (hingeDegree (testDeg C i) : ℝ) -
      ∑ i : ι, (hingeDegree (testDeg (C.erase c) i) : ℝ)) > K * u c := by
    calc
      K * u c < M := hM c hcT
      _ = M * 1 := (mul_one M).symm
      _ ≤ M * (∑ i : ι, (hingeDegree (testDeg C i) : ℝ) -
          ∑ i : ι, (hingeDegree (testDeg (C.erase c) i) : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith) hMpos.le
  rw [penalizedGtUtility_def, penalizedGtUtility_def]; linarith

/-- Any infeasible subset `C ⊆ T0` is strictly dominated in `penalizedGtUtility` by a feasible
subset `C_feas ⊆ C` when `M > K * u c` for all `c ∈ T0`. -/
private lemma exists_feasible_subset_lt_penalizedGtUtility {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K M : ℝ} (hK : 0 ≤ K) {u : Finset ι → ℝ} {T0 : Finset (Finset ι)}
    (hu : ∀ c ∈ T0, 0 ≤ u c) (hM : ∀ c ∈ T0, K * u c < M) :
    ∀ n : ℕ, ∀ C : Finset (Finset ι), C.card = n → C ⊆ T0 → ¬ IsTestFeasible C →
      ∃ C_feas ⊆ C, IsTestFeasible C_feas ∧
        penalizedGtUtility K u M C < penalizedGtUtility K u M C_feas := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro C hcard hCT hnf
    obtain ⟨c, hcC, hlt⟩ := penalizedGtUtility_lt_erase_of_not_feasible hK hu hCT hnf hM
    by_cases hfeas : IsTestFeasible (C.erase c)
    · exact ⟨C.erase c, Finset.erase_subset c C, hfeas, hlt⟩
    · obtain ⟨C_feas, hsub, hfeas', hlt'⟩ := ih (C.erase c).card
        (hcard ▸ Finset.card_erase_lt_of_mem hcC) (C.erase c) rfl
        ((Finset.erase_subset c C).trans hCT) hfeas
      exact ⟨C_feas, hsub.trans (Finset.erase_subset c C), hfeas', hlt.trans hlt'⟩

/-- **Exact Penalty Equivalence**: for any finite candidate collection `T0` with nonnegative
utilities and `K ≥ 0`, there exists `M_star > 0` such that for all `M > M_star`:
1. Every infeasible `C ⊆ T0` is strictly dominated by some feasible `C_feas ⊆ C`.
2. `C` maximizes `penalizedGtUtility K u M` over `T0.powerset` if and only if `C` is feasible,
   `C ∈ T0.powerset`, and `C` maximizes `gtUtility K u` over feasible subsets of `T0`. -/
theorem exists_penalty_equiv_constrained {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : ℝ) (hK : 0 ≤ K) (u : Finset ι → ℝ) (T0 : Finset (Finset ι))
    (hu : ∀ c ∈ T0, 0 ≤ u c) :
    ∃ M_star : ℝ, 0 < M_star ∧ ∀ M : ℝ, M_star < M →
      (∀ C ⊆ T0, ¬ IsTestFeasible C →
        ∃ C_feas ⊆ C, IsTestFeasible C_feas ∧
          penalizedGtUtility K u M C < penalizedGtUtility K u M C_feas) ∧
      (∀ C : Finset (Finset ι),
        (C ∈ T0.powerset ∧ ∀ C' ∈ T0.powerset,
            penalizedGtUtility K u M C' ≤ penalizedGtUtility K u M C) ↔
          (IsTestFeasible C ∧ C ∈ T0.powerset ∧
            ∀ C' ∈ T0.powerset, IsTestFeasible C' → gtUtility K u C' ≤ gtUtility K u C)) := by
  refine ⟨max (∑ c ∈ T0, K * u c) 1, by positivity, fun M hM ↦ ?_⟩
  have hM_bound : ∀ c ∈ T0, K * u c < M := fun c hc ↦
    lt_of_le_of_lt ((Finset.single_le_sum (fun g hg ↦ mul_nonneg hK (hu g hg)) hc).trans
      (le_max_left _ _)) hM
  have hdom : ∀ C ⊆ T0, ¬ IsTestFeasible C → ∃ C_feas ⊆ C, IsTestFeasible C_feas ∧
      penalizedGtUtility K u M C < penalizedGtUtility K u M C_feas :=
    fun C hCT hnf ↦ exists_feasible_subset_lt_penalizedGtUtility hK hu hM_bound C.card C rfl hCT hnf
  refine ⟨hdom, fun C ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨hC_mem, hC_max⟩
    have hCT := Finset.mem_powerset.mp hC_mem
    have hC_feas : IsTestFeasible C := by
      by_contra hnf
      obtain ⟨C_feas, hsub, _, hlt⟩ := hdom C hCT hnf
      exact absurd (lt_of_lt_of_le hlt (hC_max C_feas (Finset.mem_powerset.mpr (hsub.trans hCT))))
        (lt_irrefl _)
    refine ⟨hC_feas, hC_mem, fun C' hC'_mem hC'_feas ↦ ?_⟩
    rw [← penalizedGtUtility_eq_gtUtility_of_feasible K u M hC'_feas,
      ← penalizedGtUtility_eq_gtUtility_of_feasible K u M hC_feas]
    exact hC_max C' hC'_mem
  · rintro ⟨hC_feas, hC_mem, hC_max⟩
    refine ⟨hC_mem, fun C' hC'_mem ↦ ?_⟩
    by_cases hC'_feas : IsTestFeasible C'
    · rw [penalizedGtUtility_eq_gtUtility_of_feasible K u M hC'_feas,
        penalizedGtUtility_eq_gtUtility_of_feasible K u M hC_feas]
      exact hC_max C' hC'_mem hC'_feas
    · obtain ⟨C_feas, hsub, hfeas', hlt⟩ := hdom C' (Finset.mem_powerset.mp hC'_mem) hC'_feas
      calc
        penalizedGtUtility K u M C' ≤ penalizedGtUtility K u M C_feas := hlt.le
        _ = gtUtility K u C_feas := penalizedGtUtility_eq_gtUtility_of_feasible K u M hfeas'
        _ ≤ gtUtility K u C :=
          hC_max C_feas
            (Finset.mem_powerset.mpr (hsub.trans (Finset.mem_powerset.mp hC'_mem))) hfeas'
        _ = penalizedGtUtility K u M C :=
          (penalizedGtUtility_eq_gtUtility_of_feasible K u M hC_feas).symm

end SubmodularityAndPenalty

/-! ### Greedy test-selection algorithm and trace properties -/

section GreedyAlgorithm

/-- Candidate tests in `T0` that can validly extend `C`: not already in `C`, disjoint from
every test in `C`, and yielding strictly positive marginal return for `gtUtility K u`. -/
noncomputable def validGtExtensions {ι : Type*} [DecidableEq ι] (K : ℕ) (u : Finset ι → ℝ)
    (T0 C : Finset (Finset ι)) : Finset (Finset ι) :=
  T0.filter (fun c ↦
    c ∉ C ∧ (∀ g ∈ C, Disjoint c g) ∧ 0 < marginalReturn (gtUtility (K : ℝ) u) c C)

/-- Definitional equality for `validGtExtensions`. -/
theorem validGtExtensions_def {ι : Type*} [DecidableEq ι] (K : ℕ) (u : Finset ι → ℝ)
    (T0 C : Finset (Finset ι)) :
    validGtExtensions K u T0 C = T0.filter (fun c ↦
      c ∉ C ∧ (∀ g ∈ C, Disjoint c g) ∧ 0 < marginalReturn (gtUtility (K : ℝ) u) c C) := rfl

/-- Membership characterization for `validGtExtensions`. -/
@[simp, grind =] theorem mem_validGtExtensions {ι : Type*} [DecidableEq ι] {K : ℕ}
    {u : Finset ι → ℝ} {T0 C : Finset (Finset ι)} {c : Finset ι} :
    c ∈ validGtExtensions K u T0 C ↔
      c ∈ T0 ∧ c ∉ C ∧ (∀ g ∈ C, Disjoint c g) ∧
        0 < marginalReturn (gtUtility (K : ℝ) u) c C := by
  rw [validGtExtensions_def, Finset.mem_filter]

/-- Every valid extension belongs to the candidate set `T0`. -/
theorem validGtExtensions_subset {ι : Type*} [DecidableEq ι] (K : ℕ) (u : Finset ι → ℝ)
    (T0 C : Finset (Finset ι)) : validGtExtensions K u T0 C ⊆ T0 :=
  Finset.filter_subset _ T0

/-- A single greedy step adjoins a valid extension maximizing the marginal return. -/
def IsGtGreedyStep {ι : Type*} [DecidableEq ι] (K : ℕ) (u : Finset ι → ℝ)
    (T0 C C' : Finset (Finset ι)) : Prop :=
  ∃ c ∈ validGtExtensions K u T0 C,
    (∀ c' ∈ validGtExtensions K u T0 C,
      marginalReturn (gtUtility (K : ℝ) u) c' C ≤ marginalReturn (gtUtility (K : ℝ) u) c C) ∧
    C' = insert c C

/-- Definitional equality for `IsGtGreedyStep`. -/
theorem isGtGreedyStep_def {ι : Type*} [DecidableEq ι] (K : ℕ) (u : Finset ι → ℝ)
    (T0 C C' : Finset (Finset ι)) :
    IsGtGreedyStep K u T0 C C' =
      (∃ c ∈ validGtExtensions K u T0 C,
        (∀ c' ∈ validGtExtensions K u T0 C,
          marginalReturn (gtUtility (K : ℝ) u) c' C ≤
            marginalReturn (gtUtility (K : ℝ) u) c C) ∧
        C' = insert c C) := rfl

/-- Characterization of `IsGtGreedyStep`. -/
@[simp, grind =] theorem isGtGreedyStep_iff {ι : Type*} [DecidableEq ι] {K : ℕ}
    {u : Finset ι → ℝ} {T0 C C' : Finset (Finset ι)} :
    IsGtGreedyStep K u T0 C C' ↔
      ∃ c ∈ validGtExtensions K u T0 C,
        (∀ c' ∈ validGtExtensions K u T0 C,
          marginalReturn (gtUtility (K : ℝ) u) c' C ≤
            marginalReturn (gtUtility (K : ℝ) u) c C) ∧
        C' = insert c C := Iff.rfl

/-- Prefix states reachable from `∅` via finitely many greedy steps. -/
inductive IsGtGreedyPrefix {ι : Type*} [DecidableEq ι] (K : ℕ) (u : Finset ι → ℝ)
    (T0 : Finset (Finset ι)) : Finset (Finset ι) → Prop where
  | empty : IsGtGreedyPrefix K u T0 ∅
  | step {C C' : Finset (Finset ι)} :
      IsGtGreedyPrefix K u T0 C → IsGtGreedyStep K u T0 C C' → IsGtGreedyPrefix K u T0 C'

/-- A complete greedy run reaches a prefix `C` from `∅` at which no valid extension remains. -/
def IsGtGreedyRun {ι : Type*} [DecidableEq ι] (K : ℕ) (u : Finset ι → ℝ)
    (T0 C : Finset (Finset ι)) : Prop :=
  IsGtGreedyPrefix K u T0 C ∧ validGtExtensions K u T0 C = ∅

/-- Definitional equality for `IsGtGreedyRun`. -/
theorem isGtGreedyRun_def {ι : Type*} [DecidableEq ι] (K : ℕ) (u : Finset ι → ℝ)
    (T0 C : Finset (Finset ι)) :
    IsGtGreedyRun K u T0 C =
      (IsGtGreedyPrefix K u T0 C ∧ validGtExtensions K u T0 C = ∅) := rfl

/-- Characterization of `IsGtGreedyRun`. -/
@[simp, grind =] theorem isGtGreedyRun_iff {ι : Type*} [DecidableEq ι] {K : ℕ}
    {u : Finset ι → ℝ} {T0 C : Finset (Finset ι)} :
    IsGtGreedyRun K u T0 C ↔
      IsGtGreedyPrefix K u T0 C ∧ validGtExtensions K u T0 C = ∅ := Iff.rfl

/-- Every greedy prefix is a subset of `T0`. -/
theorem IsGtGreedyPrefix.subset {ι : Type*} [DecidableEq ι] {K : ℕ} {u : Finset ι → ℝ}
    {T0 C : Finset (Finset ι)} (hC : IsGtGreedyPrefix K u T0 C) : C ⊆ T0 := by
  induction hC with
  | empty => exact Finset.empty_subset T0
  | step _ hstep ih =>
    obtain ⟨c, hc, _, rfl⟩ := hstep; exact Finset.insert_subset (mem_validGtExtensions.mp hc).1 ih

/-- Every greedy prefix is feasible. -/
theorem IsGtGreedyPrefix.feasible {ι : Type*} [DecidableEq ι] {K : ℕ} {u : Finset ι → ℝ}
    {T0 C : Finset (Finset ι)} (hC : IsGtGreedyPrefix K u T0 C) : IsTestFeasible C := by
  induction hC with
  | empty => exact isTestFeasible_empty
  | step _ hstep ih =>
    obtain ⟨c, hc, _, rfl⟩ := hstep; exact ih.insert (mem_validGtExtensions.mp hc).2.2.1

/-- Every greedy prefix achieves nonnegative `gtUtility`. -/
theorem IsGtGreedyPrefix.gtUtility_nonneg {ι : Type*} [DecidableEq ι] {K : ℕ}
    {u : Finset ι → ℝ} {T0 C : Finset (Finset ι)} (hC : IsGtGreedyPrefix K u T0 C) :
    0 ≤ gtUtility (K : ℝ) u C := by
  induction hC with
  | empty => simp
  | step _ hstep ih =>
    obtain ⟨c, hc, _, rfl⟩ := hstep
    have hmr := (mem_validGtExtensions.mp hc).2.2.2; rw [marginalReturn_def] at hmr; linarith

/-- Starting from any greedy prefix `C`, there exists a terminal greedy run extending `C`. -/
private lemma exists_isGtGreedyRun_from {ι : Type*} [DecidableEq ι] (K : ℕ) (u : Finset ι → ℝ)
    (T0 : Finset (Finset ι)) :
    ∀ n : ℕ, ∀ C : Finset (Finset ι), (T0 \ C).card = n → IsGtGreedyPrefix K u T0 C →
      ∃ C_G : Finset (Finset ι), IsGtGreedyRun K u T0 C_G := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro C hn hpre
    by_cases hdone : validGtExtensions K u T0 C = ∅
    · exact ⟨C, hpre, hdone⟩
    · obtain ⟨c, hc, hmax⟩ := Finset.exists_max_image (validGtExtensions K u T0 C)
        (fun x ↦ marginalReturn (gtUtility (K : ℝ) u) x C)
        (Finset.nonempty_iff_ne_empty.mpr hdone)
      have hc_mem := mem_validGtExtensions.mp hc
      have hlt : (T0 \ insert c C).card < n := by
        rw [← hn]; refine Finset.card_lt_card ?_
        rw [Finset.ssubset_iff_of_subset
          (Finset.sdiff_subset_sdiff (Finset.Subset.refl T0) (Finset.subset_insert c C))]
        exact ⟨c, Finset.mem_sdiff.mpr ⟨hc_mem.1, hc_mem.2.1⟩, by simp⟩
      exact ih (T0 \ insert c C).card hlt (insert c C) rfl (hpre.step ⟨c, hc, hmax, rfl⟩)

/-- Existence of a greedy run for any parameters `K`, `u`, `T0`. -/
theorem exists_isGtGreedyRun {ι : Type*} [DecidableEq ι] (K : ℕ) (u : Finset ι → ℝ)
    (T0 : Finset (Finset ι)) : ∃ C_G : Finset (Finset ι), IsGtGreedyRun K u T0 C_G :=
  exists_isGtGreedyRun_from K u T0 (T0 \ ∅).card ∅ rfl IsGtGreedyPrefix.empty

/-- Ordered list trace of a greedy prefix. -/
private def IsGtGreedyTrace {ι : Type*} [DecidableEq ι] (K : ℕ) (u : Finset ι → ℝ)
    (T0 : Finset (Finset ι)) (gs : List (Finset ι)) : Prop :=
  gs.Nodup ∧ ∀ k (hk : k < gs.length),
    gs[k] ∈ validGtExtensions K u T0 (gs.take k).toFinset ∧
    ∀ c' ∈ validGtExtensions K u T0 (gs.take k).toFinset,
      marginalReturn (gtUtility (K : ℝ) u) c' (gs.take k).toFinset ≤
        marginalReturn (gtUtility (K : ℝ) u) gs[k] (gs.take k).toFinset

/-- Every greedy prefix admits an ordered trace `gs` with `gs.toFinset = C`. -/
private lemma exists_trace_of_isGtGreedyPrefix {ι : Type*} [DecidableEq ι] {K : ℕ}
    {u : Finset ι → ℝ} {T0 C : Finset (Finset ι)} (hC : IsGtGreedyPrefix K u T0 C) :
    ∃ gs : List (Finset ι), IsGtGreedyTrace K u T0 gs ∧ gs.toFinset = C := by
  induction hC with
  | empty => exact ⟨[], ⟨List.nodup_nil, fun k hk ↦ absurd hk (Nat.not_lt_zero k)⟩, rfl⟩
  | step _ hstep ih =>
    obtain ⟨gs, ⟨hnodup, htrace⟩, hfin⟩ := ih
    obtain ⟨c, hc, hmax, rfl⟩ := hstep
    have hc_not_mem : c ∉ gs := by
      simpa [← List.mem_toFinset, hfin] using (mem_validGtExtensions.mp hc).2.1
    refine ⟨gs ++ [c], ⟨hnodup.append (List.nodup_singleton c) (by simpa using hc_not_mem),
      fun k hk ↦ ?_⟩, by simp [hfin]⟩
    rw [List.length_append, List.length_singleton] at hk
    by_cases hk_lt : k < gs.length
    · simpa only [List.take_append_of_le_length hk_lt.le, List.getElem_append_left hk_lt] using
        htrace k hk_lt
    · have hk_eq : k = gs.length := by omega
      subst hk_eq
      simpa only [List.take_left, List.getElem_append_right (le_refl gs.length), Nat.sub_self,
        List.getElem_singleton, hfin] using ⟨hc, hmax⟩

/-- For a greedy trace with nonnegative utilities, each step satisfies `k + 1 < K`,
`0 < u gs[k]`, and `(gs.take k).toFinset.card = k`. -/
private lemma trace_step_bounds {ι : Type*} [DecidableEq ι] {K : ℕ} {u : Finset ι → ℝ}
    {T0 : Finset (Finset ι)} (hu : ∀ c ∈ T0, 0 ≤ u c) {gs : List (Finset ι)}
    (htr : IsGtGreedyTrace K u T0 gs) {k : ℕ} (hk : k < gs.length) :
    k + 1 < K ∧ 0 < u gs[k] ∧ (gs.take k).toFinset.card = k := by
  have hval := mem_validGtExtensions.mp (htr.2 k hk).1
  have hmr := hval.2.2.2
  rw [marginalReturn_gtUtility_of_notMem _ _ hval.2.1] at hmr
  have hcard : (gs.take k).toFinset.card = k := by
    rw [List.toFinset_card_of_nodup (htr.1.sublist (List.take_sublist k gs)),
      List.length_take_of_le hk.le]
  have hsum_nonneg : 0 ≤ ∑ g ∈ (gs.take k).toFinset, u g := by
    refine Finset.sum_nonneg fun g hg ↦ hu g ?_
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_of_mem_take (List.mem_toFinset.mp hg))
    exact (mem_validGtExtensions.mp (htr.2 i hi).1).1
  rw [hcard] at hmr
  have hpos_prod : 0 < ((K : ℝ) - (k : ℝ) - 1) * u gs[k] := by linarith
  have hpos_u : 0 < u gs[k] := by
    by_contra hle; push Not at hle
    rw [le_antisymm hle (hu gs[k] hval.1), mul_zero] at hpos_prod
    exact lt_irrefl 0 hpos_prod
  have hpos_K : 0 < (K : ℝ) - (k : ℝ) - 1 := by nlinarith
  exact ⟨by exact_mod_cast (by linarith : (k : ℝ) + 1 < (K : ℝ)), hpos_u, hcard⟩

/-- Any candidate test disjoint from the first `k` greedy tests has utility at most `u gs[k]`. -/
private lemma u_le_trace_getElem_of_disjoint {ι : Type*} [DecidableEq ι] {K : ℕ}
    {u : Finset ι → ℝ} {T0 : Finset (Finset ι)} (hu : ∀ c ∈ T0, 0 ≤ u c)
    {gs : List (Finset ι)} (htr : IsGtGreedyTrace K u T0 gs) {k : ℕ} (hk : k < gs.length)
    {c : Finset ι} (hcT : c ∈ T0) (hc_not : c ∉ (gs.take k).toFinset)
    (hdisj : ∀ g ∈ (gs.take k).toFinset, Disjoint c g) : u c ≤ u gs[k] := by
  obtain ⟨hk_lt_K, _, hcard⟩ := trace_step_bounds hu htr hk
  have hK_pos : 0 < (K : ℝ) - ((gs.take k).toFinset.card : ℝ) - 1 := by
    rw [hcard]
    have : (k : ℝ) + 1 < (K : ℝ) := by exact_mod_cast hk_lt_K
    linarith
  have hc_not_g : gs[k] ∉ (gs.take k).toFinset := (mem_validGtExtensions.mp (htr.2 k hk).1).2.1
  by_cases hmr_pos : 0 < marginalReturn (gtUtility (K : ℝ) u) c (gs.take k).toFinset
  · have hmax := (htr.2 k hk).2 c (mem_validGtExtensions.mpr ⟨hcT, hc_not, hdisj, hmr_pos⟩)
    rw [marginalReturn_gtUtility_of_notMem _ _ hc_not,
      marginalReturn_gtUtility_of_notMem _ _ hc_not_g] at hmax
    exact le_of_mul_le_mul_left (by linarith) hK_pos
  · push Not at hmr_pos
    have hgk_mr := (mem_validGtExtensions.mp (htr.2 k hk).1).2.2.2
    rw [marginalReturn_gtUtility_of_notMem _ _ hc_not] at hmr_pos
    rw [marginalReturn_gtUtility_of_notMem _ _ hc_not_g] at hgk_mr
    exact (lt_of_mul_lt_mul_left (by linarith :
      ((K : ℝ) - ((gs.take k).toFinset.card : ℝ) - 1) * u c <
        ((K : ℝ) - ((gs.take k).toFinset.card : ℝ) - 1) * u gs[k]) hK_pos.le).le

/-- Utilities along a greedy trace are nonincreasing: `j ≤ k → u gs[k] ≤ u gs[j]`. -/
private lemma trace_antitone_u {ι : Type*} [DecidableEq ι] {K : ℕ} {u : Finset ι → ℝ}
    {T0 : Finset (Finset ι)} (hu : ∀ c ∈ T0, 0 ≤ u c) {gs : List (Finset ι)}
    (htr : IsGtGreedyTrace K u T0 gs) {j k : ℕ} (hjk : j ≤ k) (hk : k < gs.length) :
    u gs[k] ≤ u gs[j] := by
  have hj : j < gs.length := lt_of_le_of_lt hjk hk
  have hk_val := mem_validGtExtensions.mp (htr.2 k hk).1
  have htake_sub : (gs.take j).toFinset ⊆ (gs.take k).toFinset := fun g hg ↦ by
    rw [List.mem_toFinset] at hg ⊢
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hg
    rw [List.length_take_of_le hj.le] at hi
    have heq : (gs.take j)[i]'(by rw [List.length_take]; omega) =
        (gs.take k)[i]'(by rw [List.length_take]; omega) := by simp
    rw [heq]; exact List.getElem_mem _
  exact u_le_trace_getElem_of_disjoint hu htr hj hk_val.1
    (fun hmem ↦ hk_val.2.1 (htake_sub hmem)) (fun g hg ↦ hk_val.2.2.1 g (htake_sub hg))

/-- For any greedy trace, `2 * gs.length ≤ K`. -/
private lemma two_mul_length_le_K_of_trace {ι : Type*} [DecidableEq ι] {K : ℕ}
    {u : Finset ι → ℝ} {T0 : Finset (Finset ι)} (hu : ∀ c ∈ T0, 0 ≤ u c)
    {gs : List (Finset ι)} (htr : IsGtGreedyTrace K u T0 gs) : 2 * gs.length ≤ K := by
  cases hm : gs.length with
  | zero => simp
  | succ m =>
    have hm_lt : m < gs.length := by omega
    have hval := mem_validGtExtensions.mp (htr.2 m hm_lt).1
    have hmr := hval.2.2.2
    rw [marginalReturn_gtUtility_of_notMem _ _ hval.2.1] at hmr
    obtain ⟨_, hu_pos, hcard⟩ := trace_step_bounds hu htr hm_lt
    let f : Fin m → Finset ι := fun i ↦ gs[i.val]'(by omega)
    have hinj : Function.Injective f := fun a b hab ↦ Fin.ext (htr.1.getElem_inj_iff.mp hab)
    have himg : (gs.take m).toFinset = Finset.univ.image f := by
      ext g; simp only [List.mem_toFinset, Finset.mem_image, Finset.mem_univ, true_and, f]
      constructor
      · intro hg
        obtain ⟨i, hi, hig⟩ := List.mem_iff_getElem.mp hg
        rw [List.length_take_of_le hm_lt.le] at hi
        exact ⟨⟨i, hi⟩, by simpa [List.getElem_take] using hig⟩
      · rintro ⟨i, rfl⟩
        have heq : gs[i.val] = (gs.take m)[i.val]'(by rw [List.length_take]; omega) := by simp
        rw [heq]; exact List.getElem_mem _
    have hsum_lb : (m : ℝ) * u gs[m] ≤ ∑ g ∈ (gs.take m).toFinset, u g := by
      rw [himg, Finset.sum_image (fun a _ b _ hab ↦ hinj hab)]
      calc
        (m : ℝ) * u gs[m] = ∑ _i : Fin m, u gs[m] := by simp
        _ ≤ ∑ i : Fin m, u (f i) :=
          Finset.sum_le_sum fun i _ ↦ trace_antitone_u hu htr i.isLt.le hm_lt
    rw [hcard] at hmr
    have hprod : 0 < ((K : ℝ) - 2 * (m : ℝ) - 1) * u gs[m] := by linarith
    have hK_real : (0 : ℝ) < (K : ℝ) - 2 * (m : ℝ) - 1 := by nlinarith
    have : 2 * m + 1 < K := by exact_mod_cast (by linarith : 2 * (m : ℝ) + 1 < (K : ℝ))
    omega

/-- Any subset `S` of a greedy prefix `C` satisfies `gtUtility K u S ≤ gtUtility K u C`. -/
private lemma gtUtility_subset_le_of_trace {ι : Type*} [DecidableEq ι] {K : ℕ}
    {u : Finset ι → ℝ} {T0 : Finset (Finset ι)} (hu : ∀ c ∈ T0, 0 ≤ u c)
    {gs : List (Finset ι)} (htr : IsGtGreedyTrace K u T0 gs)
    {S : Finset (Finset ι)} (hS : S ⊆ gs.toFinset) :
    gtUtility (K : ℝ) u S ≤ gtUtility (K : ℝ) u gs.toFinset := by
  have h2m : 2 * gs.length ≤ K := two_mul_length_le_K_of_trace hu htr
  let k := S.card
  have hk_le : k ≤ gs.length := by
    rw [← List.toFinset_card_of_nodup htr.1]; exact Finset.card_le_card hS
  have htake_mono : ∀ r ≤ gs.length,
      gtUtility (K : ℝ) u (gs.take r).toFinset ≤ gtUtility (K : ℝ) u gs.toFinset := by
    intro r hr
    have hstep_up : ∀ t, r ≤ t → t ≤ gs.length →
        gtUtility (K : ℝ) u (gs.take r).toFinset ≤ gtUtility (K : ℝ) u (gs.take t).toFinset := by
      intro t hrt ht
      induction t with
      | zero =>
        have hr0 : r = 0 := by omega
        subst hr0; exact le_rfl
      | succ t ih =>
        by_cases hrt' : r ≤ t
        · have ht_lt : t < gs.length := by omega
          have htake_succ : (gs.take (t + 1)).toFinset = insert gs[t] (gs.take t).toFinset := by
            rw [List.take_succ_eq_append_getElem ht_lt, List.toFinset_append,
              List.toFinset_cons, List.toFinset_nil]; simp
          have hmr := (mem_validGtExtensions.mp (htr.2 t ht_lt).1).2.2.2
          rw [marginalReturn_def, ← htake_succ] at hmr
          exact (ih hrt' ht_lt.le).trans (by linarith)
        · have hreq : r = t + 1 := by omega
          subst hreq; exact le_rfl
    simpa [List.take_length] using hstep_up gs.length hr le_rfl
  by_cases hk_eq : k = gs.length
  · rw [Finset.eq_of_subset_of_card_le hS (by rw [List.toFinset_card_of_nodup htr.1, ← hk_eq])]
  · have hk_lt : k < gs.length := lt_of_le_of_ne hk_le hk_eq
    let f : Fin gs.length → Finset ι := fun i ↦ gs[i.val]
    have hinj : Function.Injective f := fun a b hab ↦ Fin.ext (htr.1.getElem_inj_iff.mp hab)
    let J : Finset (Fin gs.length) := Finset.univ.filter (fun i ↦ f i ∈ S)
    let J₀ : Finset (Fin gs.length) := Finset.univ.filter (fun i ↦ i.val < k)
    have hS_img : S = J.image f := by
      ext c; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, J, f]
      constructor
      · intro hc
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp (hS hc))
        exact ⟨⟨i, hi⟩, hc, rfl⟩
      · rintro ⟨i, hiS, rfl⟩; exact hiS
    have hT_img : (gs.take k).toFinset = J₀.image f := by
      ext c; simp only [List.mem_toFinset, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and, J₀, f]
      constructor
      · intro hc
        obtain ⟨i, hi, hic⟩ := List.mem_iff_getElem.mp hc
        rw [List.length_take_of_le hk_le] at hi
        exact ⟨⟨i, lt_of_lt_of_le hi hk_le⟩, hi, by simpa [List.getElem_take] using hic⟩
      · rintro ⟨i, hik, rfl⟩
        have heq : gs[i.val] = (gs.take k)[i.val]'(by rw [List.length_take]; omega) := by simp
        rw [heq]; exact List.getElem_mem _
    have hk_card_eq : (gs.take k).toFinset.card = k := by
      rw [List.toFinset_card_of_nodup (htr.1.sublist (List.take_sublist k gs)),
        List.length_take_of_le hk_le]
    have hJ_card : J.card = k := by
      rw [show k = S.card from rfl, hS_img, Finset.card_image_of_injective J hinj]
    have hJ₀_card : J₀.card = k := by
      have hc1 := hk_card_eq; rw [hT_img, Finset.card_image_of_injective J₀ hinj] at hc1; exact hc1
    have hdiff_card : (J \ J₀).card = (J₀ \ J).card := by
      have h1 := Finset.card_sdiff_add_card_inter J J₀
      have h2 := Finset.card_sdiff_add_card_inter J₀ J
      rw [Finset.inter_comm] at h2; omega
    have hsum_le : ∑ c ∈ S, u c ≤ ∑ c ∈ (gs.take k).toFinset, u c := by
      rw [hS_img, hT_img, Finset.sum_image (fun a _ b _ hab ↦ hinj hab),
        Finset.sum_image (fun a _ b _ hab ↦ hinj hab)]
      have hsplit_J : ∑ i ∈ J \ J₀, u (f i) + ∑ i ∈ J ∩ J₀, u (f i) = ∑ i ∈ J, u (f i) := by
        rw [← show J \ (J ∩ J₀) = J \ J₀ by ext; simp]
        exact Finset.sum_sdiff (Finset.inter_subset_left (s₁ := J) (s₂ := J₀))
      have hsplit_J₀ :
          ∑ i ∈ J₀ \ J, u (f i) + ∑ i ∈ J ∩ J₀, u (f i) = ∑ i ∈ J₀, u (f i) := by
        rw [← show J₀ \ (J ∩ J₀) = J₀ \ J by ext; simp]
        exact Finset.sum_sdiff (Finset.inter_subset_right (s₁ := J) (s₂ := J₀))
      have hsdiff_le : ∑ i ∈ J \ J₀, u (f i) ≤ ∑ i ∈ J₀ \ J, u (f i) := by
        calc
          ∑ i ∈ J \ J₀, u (f i) ≤ ∑ _i ∈ J \ J₀, u gs[k] := Finset.sum_le_sum fun i hi ↦
            trace_antitone_u hu htr (Nat.le_of_not_lt fun hlt ↦
              (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)) i.isLt
          _ = ((J \ J₀).card : ℝ) * u gs[k] := by simp
          _ = ((J₀ \ J).card : ℝ) * u gs[k] := by rw [hdiff_card]
          _ = ∑ _i ∈ J₀ \ J, u gs[k] := by simp
          _ ≤ ∑ i ∈ J₀ \ J, u (f i) := Finset.sum_le_sum fun i hi ↦
            trace_antitone_u hu htr
              ((Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).2).le hk_lt
      linarith
    have hK_nonneg : 0 ≤ (K : ℝ) - (k : ℝ) :=
      sub_nonneg.mpr (Nat.cast_le.mpr (by omega : k ≤ K))
    have hutil_le : gtUtility (K : ℝ) u S ≤ gtUtility (K : ℝ) u (gs.take k).toFinset := by
      rw [gtUtility_def, gtUtility_def, hk_card_eq]
      exact mul_le_mul_of_nonneg_left hsum_le hK_nonneg
    exact hutil_le.trans (htake_mono k hk_le)

/-- Approximation factor `α(K, L_eff) = (min(L_eff, K/2))⁻¹ * (K - 1) / (K - min(L_eff, K/2))`
for the greedy test-selection algorithm. -/
noncomputable def approxAlpha (K L_eff : ℕ) : ℝ :=
  let m := min (L_eff : ℝ) ((K : ℝ) / 2)
  m⁻¹ * (((K : ℝ) - 1) / ((K : ℝ) - m))

/-- Definitional formula for `approxAlpha`. -/
theorem approxAlpha_def (K L_eff : ℕ) :
    approxAlpha K L_eff =
      let m := min (L_eff : ℝ) ((K : ℝ) / 2)
      m⁻¹ * (((K : ℝ) - 1) / ((K : ℝ) - m)) := rfl

/-- Evaluation lemma for `approxAlpha`. -/
@[simp, grind =] theorem approxAlpha_apply (K L_eff : ℕ) :
    approxAlpha K L_eff =
      (min (L_eff : ℝ) ((K : ℝ) / 2))⁻¹ *
        (((K : ℝ) - 1) / ((K : ℝ) - min (L_eff : ℝ) ((K : ℝ) / 2))) := rfl

/-- For `K ≥ 2`, `approxAlpha K L_eff` is nonnegative. -/
theorem approxAlpha_nonneg {K : ℕ} (hK : 2 ≤ K) (L_eff : ℕ) : 0 ≤ approxAlpha K L_eff := by
  rw [approxAlpha_def]; dsimp only
  have hm_nonneg : 0 ≤ min (L_eff : ℝ) ((K : ℝ) / 2) :=
    le_min (Nat.cast_nonneg L_eff) (by positivity)
  have hm_le : min (L_eff : ℝ) ((K : ℝ) / 2) ≤ (K : ℝ) / 2 := min_le_right _ _
  have hK_real : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hKm : 0 ≤ (K : ℝ) - min (L_eff : ℝ) ((K : ℝ) / 2) := by linarith
  have hK1 : 0 ≤ (K : ℝ) - 1 := by linarith
  positivity

/-- For `K ≥ 2` and `1 ≤ L_eff`, `approxAlpha K L_eff ≤ 1`. -/
theorem approxAlpha_le_one {K L_eff : ℕ} (hK : 2 ≤ K) (hL : 1 ≤ L_eff) :
    approxAlpha K L_eff ≤ 1 := by
  rw [approxAlpha_def]; dsimp only
  set m := min (L_eff : ℝ) ((K : ℝ) / 2)
  have hK_real : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hm_ge_one : 1 ≤ m := le_min (by exact_mod_cast hL) (by linarith)
  have hm_le_half : m ≤ (K : ℝ) / 2 := min_le_right _ _
  have hrew : m⁻¹ * (((K : ℝ) - 1) / ((K : ℝ) - m)) = ((K : ℝ) - 1) / (m * ((K : ℝ) - m)) := by
    rw [inv_mul_eq_div, div_div, mul_comm ((K : ℝ) - m) m]
  rw [hrew, div_le_one (mul_pos (by linarith) (by linarith))]
  linarith [mul_nonneg (show 0 ≤ m - 1 by linarith) (show 0 ≤ (K : ℝ) - 1 - m by linarith)]

/-- Earliest element in a list `gs` that fails to be disjoint from `c`, defaulting to `g₀`. -/
private noncomputable def firstIntersect {ι : Type*} (c g₀ : Finset ι) :
    List (Finset ι) → Finset ι
  | [] => g₀
  | g :: gs => by
    classical
    exact if ¬ Disjoint c g then g else firstIntersect c g₀ gs

private lemma firstIntersect_spec {ι : Type*} (c g₀ : Finset ι) :
    ∀ gs : List (Finset ι), (∃ g ∈ gs, ¬ Disjoint c g) →
      ∃ k : ℕ, ∃ hk : k < gs.length,
        firstIntersect c g₀ gs = gs[k] ∧ ¬ Disjoint c gs[k] ∧
          ∀ j < k, ∀ hj : j < gs.length, Disjoint c (gs[j]'hj)
  | [], ⟨_, hmem, _⟩ => by simp at hmem
  | g :: gs, hex => by
    classical
    by_cases hnd : ¬ Disjoint c g
    · refine ⟨0, Nat.zero_lt_succ _, by simp [firstIntersect, hnd], hnd,
        fun j hj _ ↦ absurd hj (Nat.not_lt_zero j)⟩
    · have hex' : ∃ g' ∈ gs, ¬ Disjoint c g' := by
        obtain ⟨g', hg', hnd'⟩ := hex
        rcases List.mem_cons.mp hg' with rfl | hg''
        · exact absurd hnd' hnd
        · exact ⟨g', hg'', hnd'⟩
      obtain ⟨k, hk, heq, hnd_k, hmin⟩ := firstIntersect_spec c g₀ gs hex'
      refine ⟨k + 1, Nat.succ_lt_succ hk, by simp [firstIntersect, hnd, heq], hnd_k,
        fun j hj hj_len ↦ ?_⟩
      cases j with
      | zero => exact not_not.mp hnd
      | succ j' => exact hmin j' (Nat.lt_of_succ_lt_succ hj) (Nat.lt_of_succ_lt_succ hj_len)

/-- Pure arithmetic core for Case B of `gtGreedy_approximation_factor`. -/
private lemma gtGreedy_caseB_arith {K L_eff k₁ d c_opt : ℕ} {S_G S_OPT : ℝ}
    (hK : 2 ≤ K) (hL : 1 ≤ L_eff) (hk1 : 1 ≤ k₁)
    (hd1 : 1 ≤ d) (hdL : d ≤ L_eff) (hc_lt : c_opt < K) (hcard_ge : k₁ + d - 1 ≤ c_opt)
    (hS_G : 0 ≤ S_G) (hS_OPT : 0 ≤ S_OPT) (hS_le : S_OPT ≤ (d : ℝ) * S_G) :
    approxAlpha K L_eff * (((K : ℝ) - (c_opt : ℝ)) * S_OPT) ≤ ((K : ℝ) - (k₁ : ℝ)) * S_G := by
  set m : ℝ := min (L_eff : ℝ) ((K : ℝ) / 2)
  have hK2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hL1 : (1 : ℝ) ≤ (L_eff : ℝ) := by exact_mod_cast hL
  have hm_pos : 0 < m := by linarith [le_min hL1 (by linarith : (1 : ℝ) ≤ (K : ℝ) / 2)]
  have hm_Km_pos : 0 < (K : ℝ) - m := by linarith [min_le_right (L_eff : ℝ) ((K : ℝ) / 2)]
  have hm_prod_pos : 0 < m * ((K : ℝ) - m) := mul_pos hm_pos hm_Km_pos
  have hd_quad : (d : ℝ) * ((K : ℝ) - (d : ℝ)) ≤ m * ((K : ℝ) - m) := by
    have hdL_R : (d : ℝ) ≤ (L_eff : ℝ) := by exact_mod_cast hdL
    by_cases hb : (L_eff : ℝ) ≤ (K : ℝ) / 2
    · dsimp only [m]; rw [min_eq_left hb]
      linarith [mul_nonneg (show 0 ≤ (L_eff : ℝ) - d by linarith)
        (show 0 ≤ (K : ℝ) - L_eff - d by linarith)]
    · push Not at hb; dsimp only [m]; rw [min_eq_right hb.le]
      linarith [sq_nonneg ((K : ℝ) / 2 - (d : ℝ))]
  have hk1_R : (1 : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast hk1
  have hd_R : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
  have hc_R : (k₁ : ℝ) + (d : ℝ) - 1 ≤ (c_opt : ℝ) := by
    have : (k₁ : ℝ) + (d : ℝ) ≤ (c_opt : ℝ) + 1 := by exact_mod_cast (by omega : k₁ + d ≤ c_opt + 1)
    linarith
  have hK_OPT_le : (K : ℝ) - (c_opt : ℝ) ≤ (K : ℝ) - (k₁ : ℝ) - (d : ℝ) + 1 := by linarith
  have hK_OPT_nonneg : 0 ≤ (K : ℝ) - (c_opt : ℝ) :=
    by linarith [show (c_opt : ℝ) < (K : ℝ) by exact_mod_cast hc_lt]
  have hK_k1_nonneg : 0 ≤ (K : ℝ) - (k₁ : ℝ) := by
    have : (k₁ : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : k₁ ≤ K)
    linarith
  have hcross : ((K : ℝ) - 1) * ((K : ℝ) - (k₁ : ℝ) - (d : ℝ) + 1) ≤
      ((K : ℝ) - (k₁ : ℝ)) * ((K : ℝ) - (d : ℝ)) := by
    linarith [mul_nonneg (show 0 ≤ (k₁ : ℝ) - 1 by linarith) (show 0 ≤ (d : ℝ) - 1 by linarith)]
  have hnum_le : ((K : ℝ) - 1) * (((K : ℝ) - (c_opt : ℝ)) * S_OPT) ≤
      (m * ((K : ℝ) - m)) * (((K : ℝ) - (k₁ : ℝ)) * S_G) := by
    calc
      ((K : ℝ) - 1) * (((K : ℝ) - (c_opt : ℝ)) * S_OPT)
          ≤ ((K : ℝ) - 1) * (((K : ℝ) - (k₁ : ℝ) - (d : ℝ) + 1) * ((d : ℝ) * S_G)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hK_OPT_le hS_le hS_OPT (by linarith)) (by linarith)
      _ = (((K : ℝ) - 1) * ((K : ℝ) - (k₁ : ℝ) - (d : ℝ) + 1)) * ((d : ℝ) * S_G) := by ring
      _ ≤ (((K : ℝ) - (k₁ : ℝ)) * ((K : ℝ) - (d : ℝ))) * ((d : ℝ) * S_G) :=
        mul_le_mul_of_nonneg_right hcross (mul_nonneg (by linarith) hS_G)
      _ = ((d : ℝ) * ((K : ℝ) - (d : ℝ))) * (((K : ℝ) - (k₁ : ℝ)) * S_G) := by ring
      _ ≤ (m * ((K : ℝ) - m)) * (((K : ℝ) - (k₁ : ℝ)) * S_G) :=
        mul_le_mul_of_nonneg_right hd_quad (mul_nonneg hK_k1_nonneg hS_G)
  have halpha_eq : approxAlpha K L_eff = ((K : ℝ) - 1) / (m * ((K : ℝ) - m)) := by
    rw [approxAlpha_def]; dsimp only; rw [inv_mul_eq_div, div_div, mul_comm ((K : ℝ) - m) m]
  calc
    approxAlpha K L_eff * (((K : ℝ) - (c_opt : ℝ)) * S_OPT)
        = (((K : ℝ) - 1) * (((K : ℝ) - (c_opt : ℝ)) * S_OPT)) / (m * ((K : ℝ) - m)) := by
      rw [halpha_eq, div_mul_eq_mul_div]
    _ ≤ ((m * ((K : ℝ) - m)) * (((K : ℝ) - (k₁ : ℝ)) * S_G)) / (m * ((K : ℝ) - m)) :=
      div_le_div_of_nonneg_right hnum_le hm_prod_pos.le
    _ = ((K : ℝ) - (k₁ : ℝ)) * S_G := mul_div_cancel_left₀ _ hm_prod_pos.ne'

/-- **Greedy Approximation Factor**: for `K ≥ 2`, a finite candidate family `T0` of nonempty
tests with nonnegative utilities, any terminal greedy run `C_G`, and any optimal feasible
`C_OPT ⊆ T0`, `gtUtility K u C_G ≥ approxAlpha K (C_G.sup Finset.card) * gtUtility K u C_OPT`. -/
theorem gtGreedy_approximation_factor {ι : Type*} [DecidableEq ι] {K : ℕ} (hK : 2 ≤ K)
    {u : Finset ι → ℝ} {T0 C_G C_OPT : Finset (Finset ι)}
    (hT0_ne : ∀ c ∈ T0, c.Nonempty) (hu : ∀ c ∈ T0, 0 ≤ u c)
    (hG : IsGtGreedyRun K u T0 C_G)
    (hOPT_sub : C_OPT ⊆ T0) (hOPT_feas : IsTestFeasible C_OPT)
    (hOPT_max : ∀ C' ⊆ T0, IsTestFeasible C' →
      gtUtility (K : ℝ) u C' ≤ gtUtility (K : ℝ) u C_OPT) :
    approxAlpha K (C_G.sup Finset.card) * gtUtility (K : ℝ) u C_OPT ≤
      gtUtility (K : ℝ) u C_G := by
  classical
  by_cases hOPT_nonpos : gtUtility (K : ℝ) u C_OPT ≤ 0
  · exact (mul_nonpos_of_nonneg_of_nonpos (approxAlpha_nonneg hK _) hOPT_nonpos).trans
      hG.1.gtUtility_nonneg
  push Not at hOPT_nonpos
  have hOPT_sum_nonneg : 0 ≤ ∑ c ∈ C_OPT, u c :=
    Finset.sum_nonneg fun c hc ↦ hu c (hOPT_sub hc)
  have hOPT_sum_pos : 0 < ∑ c ∈ C_OPT, u c := by
    by_contra hle; push Not at hle
    rw [gtUtility_def, le_antisymm hle hOPT_sum_nonneg, mul_zero] at hOPT_nonpos
    exact lt_irrefl 0 hOPT_nonpos
  have hOPT_ne : C_OPT.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hOPT_sum_pos; exact lt_irrefl 0 hOPT_sum_pos
  have hOPT_lt_K : C_OPT.card < K := by
    have hKdiff_pos : 0 < (K : ℝ) - (C_OPT.card : ℝ) := by
      by_contra hle; push Not at hle
      have hprod : gtUtility (K : ℝ) u C_OPT ≤ 0 := by
        rw [gtUtility_def]; exact mul_nonpos_of_nonpos_of_nonneg hle hOPT_sum_nonneg
      linarith
    exact_mod_cast (by linarith : (C_OPT.card : ℝ) < (K : ℝ))
  obtain ⟨gs, htr, hgs_fin⟩ := exists_trace_of_isGtGreedyPrefix hG.1
  have hCG_ne : C_G.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hex_pos : ∃ c ∈ C_OPT, 0 < u c := by
      by_contra hno; push Not at hno; linarith [Finset.sum_nonpos hno]
    obtain ⟨c, hcOPT, hcu_pos⟩ := hex_pos
    have hK_real : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    have hmr_pos : 0 < marginalReturn (gtUtility (K : ℝ) u) c C_G := by
      rw [hemp, marginalReturn_gtUtility_of_notMem _ _ (Finset.notMem_empty c)]
      simp only [Finset.card_empty, Nat.cast_zero, sub_zero, Finset.sum_empty]; nlinarith
    have hc_valid : c ∈ validGtExtensions K u T0 C_G := mem_validGtExtensions.mpr
      ⟨hOPT_sub hcOPT, by rw [hemp]; exact Finset.notMem_empty c,
        fun g hg ↦ by rw [hemp] at hg; exact absurd hg (Finset.notMem_empty g), hmr_pos⟩
    rw [hG.2] at hc_valid; exact absurd hc_valid (Finset.notMem_empty c)
  have hLeff_pos : 1 ≤ C_G.sup Finset.card := by
    obtain ⟨g₀, hg₀⟩ := hCG_ne
    exact (Nat.succ_le_of_lt (Finset.card_pos.mpr (hT0_ne g₀ (hG.1.subset hg₀)))).trans
      (Finset.le_sup (f := Finset.card) hg₀)
  have halpha_le_one : approxAlpha K (C_G.sup Finset.card) ≤ 1 := approxAlpha_le_one hK hLeff_pos
  let I : Finset (Finset ι) := C_OPT.filter (fun c ↦ ∀ g ∈ C_G, Disjoint c g)
  let M : Finset (Finset ι) := C_OPT.filter (fun c ↦ ∃ g ∈ C_G, ¬ Disjoint c g)
  have hMI_union : M ∪ I = C_OPT := by
    ext c; simp only [Finset.mem_union, Finset.mem_filter, I, M]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hc; by_cases h : ∀ g ∈ C_G, Disjoint c g
      · exact Or.inr ⟨hc, h⟩
      · push Not at h; exact Or.inl ⟨hc, h⟩
  have hMI_disj : Disjoint M I := by
    rw [Finset.disjoint_left]; intro c hcM hcI
    obtain ⟨g, hg, hnd⟩ := (Finset.mem_filter.mp hcM).2
    exact hnd ((Finset.mem_filter.mp hcI).2 g hg)
  by_cases hCaseA : I.Nonempty ∧ C_G.card < C_OPT.card
  · obtain ⟨c, hcI⟩ := hCaseA.1
    have hCG_lt_OPT := hCaseA.2
    obtain ⟨hcOPT, hdisj_G⟩ := Finset.mem_filter.mp hcI
    have hcT : c ∈ T0 := hOPT_sub hcOPT
    have hc_not_G : c ∉ C_G := fun hmem ↦ by
      have hself := hdisj_G c hmem; rw [Finset.disjoint_self_iff_empty] at hself
      exact (hT0_ne c hcT).ne_empty hself
    have hmr_G_nonpos : marginalReturn (gtUtility (K : ℝ) u) c C_G ≤ 0 := by
      by_contra hpos; push Not at hpos
      have hc_val := mem_validGtExtensions.mpr ⟨hcT, hc_not_G, hdisj_G, hpos⟩
      rw [hG.2] at hc_val; exact absurd hc_val (Finset.notMem_empty c)
    rw [marginalReturn_gtUtility_of_notMem _ _ hc_not_G] at hmr_G_nonpos
    have hOPT_erase_le := hOPT_max (C_OPT.erase c)
      ((Finset.erase_subset c C_OPT).trans hOPT_sub)
      (hOPT_feas.subset (Finset.erase_subset c C_OPT))
    have hmr_OPT : 0 ≤ marginalReturn (gtUtility (K : ℝ) u) c (C_OPT.erase c) := by
      rw [marginalReturn_def, Finset.insert_erase hcOPT]; linarith
    rw [marginalReturn_gtUtility_of_notMem _ _ (Finset.notMem_erase c C_OPT)] at hmr_OPT
    have hcard_erase : ((C_OPT.erase c).card : ℝ) = (C_OPT.card : ℝ) - 1 := by
      have : ((C_OPT.erase c).card : ℝ) + 1 = (C_OPT.card : ℝ) := by
        exact_mod_cast Finset.card_erase_add_one hcOPT
      linarith
    have hsum_erase : ∑ g ∈ C_OPT.erase c, u g = (∑ g ∈ C_OPT, u g) - u c := by
      rw [← Finset.add_sum_erase C_OPT u hcOPT]; ring
    rw [hcard_erase, hsum_erase] at hmr_OPT
    have hK_OPT_pos : 0 ≤ (K : ℝ) - (C_OPT.card : ℝ) :=
      by linarith [show (C_OPT.card : ℝ) ≤ (K : ℝ) by exact_mod_cast hOPT_lt_K.le]
    have hK_diff1 : (K : ℝ) - (C_OPT.card : ℝ) ≤ (K : ℝ) - (C_G.card : ℝ) - 1 :=
      by linarith [show (C_G.card : ℝ) + 1 ≤ (C_OPT.card : ℝ) by exact_mod_cast hCG_lt_OPT]
    have hU_OPT_le_G : gtUtility (K : ℝ) u C_OPT ≤ gtUtility (K : ℝ) u C_G := by
      rw [gtUtility_def, gtUtility_def]
      have h1 := mul_le_mul hK_diff1 (by linarith : (K : ℝ) - C_OPT.card + 1 ≤ K - C_G.card)
        (by linarith) (by linarith)
      calc
        ((K : ℝ) - (C_OPT.card : ℝ)) * ∑ g ∈ C_OPT, u g
            ≤ ((K : ℝ) - (C_OPT.card : ℝ)) * (((K : ℝ) - (C_OPT.card : ℝ) + 1) * u c) :=
          mul_le_mul_of_nonneg_left (by linarith) hK_OPT_pos
        _ = (((K : ℝ) - (C_OPT.card : ℝ)) * ((K : ℝ) - (C_OPT.card : ℝ) + 1)) * u c := by ring
        _ ≤ (((K : ℝ) - (C_G.card : ℝ) - 1) * ((K : ℝ) - (C_G.card : ℝ))) * u c :=
          mul_le_mul_of_nonneg_right h1 (hu c hcT)
        _ = ((K : ℝ) - (C_G.card : ℝ)) * (((K : ℝ) - (C_G.card : ℝ) - 1) * u c) := by ring
        _ ≤ ((K : ℝ) - (C_G.card : ℝ)) * ∑ g ∈ C_G, u g :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    calc
      approxAlpha K (C_G.sup Finset.card) * gtUtility (K : ℝ) u C_OPT
          ≤ 1 * gtUtility (K : ℝ) u C_OPT :=
        mul_le_mul_of_nonneg_right halpha_le_one hOPT_nonpos.le
      _ ≤ gtUtility (K : ℝ) u C_G := by simpa using hU_OPT_le_G
  · have hCaseB : I = ∅ ∨ C_OPT.card ≤ C_G.card := by
      by_contra hnot; push Not at hnot; exact hCaseA ⟨hnot.1, hnot.2⟩
    obtain ⟨g₀, hg₀⟩ := hCG_ne
    let phi : Finset ι → Finset ι := fun c ↦ firstIntersect c g₀ gs
    have hphi_spec : ∀ c ∈ M, ∃ k : ℕ, ∃ hk : k < gs.length, phi c = gs[k] ∧
        ¬ Disjoint c gs[k] ∧ ∀ j < k, ∀ hj : j < gs.length, Disjoint c (gs[j]'hj) :=
      fun c hcM ↦ by
        obtain ⟨g, hgG, hnd⟩ := (Finset.mem_filter.mp hcM).2
        rw [← hgs_fin, List.mem_toFinset] at hgG
        exact firstIntersect_spec c g₀ gs ⟨g, hgG, hnd⟩
    have hphi_mem : ∀ c ∈ M, phi c ∈ C_G := fun c hcM ↦ by
      obtain ⟨k, hk, heq, _, _⟩ := hphi_spec c hcM
      rw [heq, ← hgs_fin, List.mem_toFinset]; exact List.getElem_mem hk
    have hphi_nd : ∀ c ∈ M, ¬ Disjoint c (phi c) := fun c hcM ↦ by
      obtain ⟨k, _, heq, hnd, _⟩ := hphi_spec c hcM; rwa [heq]
    have hphi_u_le : ∀ c ∈ M, u c ≤ u (phi c) := fun c hcM ↦ by
      obtain ⟨k, hk, heq, _, hmin⟩ := hphi_spec c hcM; rw [heq]
      have hcT : c ∈ T0 := hOPT_sub (Finset.mem_filter.mp hcM).1
      have hdisj_pre : ∀ g ∈ (gs.take k).toFinset, Disjoint c g := fun g hg ↦ by
        obtain ⟨j, hj, hig⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hg)
        rw [List.length_take_of_le hk.le] at hj
        rw [show g = gs[j] by simpa [List.getElem_take] using hig.symm]
        exact hmin j hj (lt_trans hj hk)
      have hc_not_pre : c ∉ (gs.take k).toFinset := fun hmem ↦ by
        have hself := hdisj_pre c hmem; rw [Finset.disjoint_self_iff_empty] at hself
        exact (hT0_ne c hcT).ne_empty hself
      exact u_le_trace_getElem_of_disjoint hu htr hk hcT hc_not_pre hdisj_pre
    let M_G : Finset (Finset ι) := M.image phi
    have hMG_sub : M_G ⊆ C_G := fun g hg ↦ by
      obtain ⟨c, hcM, rfl⟩ := Finset.mem_image.mp hg; exact hphi_mem c hcM
    have hI_le_sdiff : I.card ≤ (C_G \ M_G).card := by
      rcases hCaseB with hI_empty | hcard_le
      · rw [hI_empty, Finset.card_empty]; exact Nat.zero_le _
      · have := Finset.card_sdiff_add_card_inter C_G M_G
        rw [Finset.inter_eq_right.mpr hMG_sub] at this
        have : C_OPT.card = M.card + I.card := by
          rw [← hMI_union, Finset.card_union_of_disjoint hMI_disj]
        have : M_G.card ≤ M.card := Finset.card_image_le
        omega
    obtain ⟨S_I, hSI_sub, hSI_card⟩ := Finset.exists_subset_card_eq hI_le_sdiff
    have heqv : I ≃ S_I := Fintype.equivOfCardEq (by simp [hSI_card])
    let psi : Finset ι → Finset ι := fun c ↦ if h : c ∈ I then (heqv ⟨c, h⟩).1 else g₀
    have hpsi_mem : ∀ c ∈ I, psi c ∈ C_G \ M_G := fun c hcI ↦ by
      dsimp only [psi]; split_ifs; exact hSI_sub (heqv ⟨c, hcI⟩).2
    have hpsi_inj : Set.InjOn psi I := fun a ha b hb hab ↦ by
      have ha' := Finset.mem_coe.mp ha; have hb' := Finset.mem_coe.mp hb
      dsimp only [psi] at hab; split_ifs at hab
      exact congrArg Subtype.val (heqv.injective (Subtype.ext hab))
    have hpsi_u_le : ∀ c ∈ I, u c ≤ u (psi c) := fun c hcI ↦ by
      have hg_G : psi c ∈ C_G := (Finset.mem_sdiff.mp (hpsi_mem c hcI)).1
      rw [← hgs_fin, List.mem_toFinset] at hg_G
      obtain ⟨k, hk, hgk⟩ := List.mem_iff_getElem.mp hg_G; rw [← hgk]
      have hcT : c ∈ T0 := hOPT_sub (Finset.mem_filter.mp hcI).1
      have hdisj_all : ∀ g ∈ C_G, Disjoint c g := (Finset.mem_filter.mp hcI).2
      have htake_sub : (gs.take k).toFinset ⊆ C_G := fun g hg ↦ by
        rw [← hgs_fin, List.mem_toFinset]; exact List.mem_of_mem_take (List.mem_toFinset.mp hg)
      have hc_not_pre : c ∉ (gs.take k).toFinset := fun hmem ↦ by
        have hself := hdisj_all c (htake_sub hmem); rw [Finset.disjoint_self_iff_empty] at hself
        exact (hT0_ne c hcT).ne_empty hself
      exact u_le_trace_getElem_of_disjoint hu htr hk hcT hc_not_pre
        fun g hg ↦ hdisj_all g (htake_sub hg)
    let I_G : Finset (Finset ι) := I.image psi
    have hIG_sub : I_G ⊆ C_G \ M_G := fun g hg ↦ by
      obtain ⟨c, hcI, rfl⟩ := Finset.mem_image.mp hg; exact hpsi_mem c hcI
    have hMI_G_disj : Disjoint M_G I_G := Finset.disjoint_left.mpr fun g hgM hgI ↦
      (Finset.mem_sdiff.mp (hIG_sub hgI)).2 hgM
    let C_hat : Finset (Finset ι) := M_G ∪ I_G
    have hChat_sub : C_hat ⊆ C_G := Finset.union_subset hMG_sub (hIG_sub.trans Finset.sdiff_subset)
    have hChat_ne : C_hat.Nonempty := by
      rcases hOPT_ne with ⟨c, hcOPT⟩; rw [← hMI_union, Finset.mem_union] at hcOPT
      rcases hcOPT with hcM | hcI
      · exact ⟨phi c, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hcM)⟩
      · exact ⟨psi c, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hcI)⟩
    let degG : Finset ι → ℕ := fun g ↦
      if g ∈ M_G then (M.filter (fun c ↦ phi c = g)).card else 1
    have hdegG_pos : ∀ g ∈ C_hat, 1 ≤ degG g := fun g _ ↦ by
      dsimp only [degG]; split_ifs with hgM
      · obtain ⟨c, hcM, rfl⟩ := Finset.mem_image.mp hgM
        exact Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨hcM, rfl⟩⟩
      · exact le_rfl
    have hdegG_le_Leff : ∀ g ∈ C_hat, degG g ≤ C_G.sup Finset.card := fun g hg ↦ by
      dsimp only [degG]; split_ifs with hgM
      · have hg_ne : g.Nonempty := hT0_ne g (hG.1.subset (hChat_sub hg))
        let witness : Finset ι → ι := fun c ↦
          if h : (c ∩ g).Nonempty then h.choose else hg_ne.choose
        have hw_spec : ∀ c ∈ M.filter (fun c ↦ phi c = g), witness c ∈ c ∩ g := fun c hc ↦ by
          have hcf := Finset.mem_filter.mp hc
          have hnd := hphi_nd c hcf.1; rw [hcf.2, Finset.not_disjoint_iff] at hnd
          have hne : (c ∩ g).Nonempty := ⟨hnd.choose, Finset.mem_inter.mpr hnd.choose_spec⟩
          dsimp only [witness]; split_ifs; exact hne.choose_spec
        have hw_inj : Set.InjOn witness (M.filter (fun c ↦ phi c = g)) := by
          intro c₁ hc₁ c₂ hc₂ heq; by_contra hne
          have hdisj := hOPT_feas.disjoint_of_mem_ne
            (Finset.mem_filter.mp (Finset.mem_filter.mp hc₁).1).1
            (Finset.mem_filter.mp (Finset.mem_filter.mp hc₂).1).1 hne
          have hw1 := (Finset.mem_inter.mp (hw_spec c₁ hc₁)).1
          have hw2 := (Finset.mem_inter.mp (hw_spec c₂ hc₂)).1
          rw [← heq] at hw2; exact Finset.disjoint_left.mp hdisj hw1 hw2
        exact (Finset.card_le_card_of_injOn witness
          (fun c hc ↦ (Finset.mem_inter.mp (hw_spec c hc)).2) hw_inj).trans
          (Finset.le_sup (f := Finset.card) (hChat_sub hg))
      · exact hLeff_pos
    let d : ℕ := C_hat.sup degG
    obtain ⟨g_max, hg_max_mem, hg_max_eq⟩ := Finset.exists_mem_eq_sup C_hat hChat_ne degG
    have hd_ge_one : 1 ≤ d := by
      change 1 ≤ C_hat.sup degG; rw [hg_max_eq]; exact hdegG_pos g_max hg_max_mem
    have hOPT_card_ge : C_hat.card + d - 1 ≤ C_OPT.card := by
      have hcard_M : M.card = ∑ g ∈ M_G, (M.filter (fun c ↦ phi c = g)).card := by
        rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to
          (s := M) (t := M_G) (g := phi) (f := fun _ ↦ (1 : ℕ))
          (fun c hc ↦ Finset.mem_image_of_mem phi hc)]
        exact Finset.sum_congr rfl fun g _ ↦ (Finset.card_eq_sum_ones _).symm
      have hOPT_sum_deg : C_OPT.card = ∑ g ∈ C_hat, degG g := by
        rw [← hMI_union, Finset.card_union_of_disjoint hMI_disj, hcard_M,
          (Finset.card_image_of_injOn hpsi_inj).symm, Finset.sum_union hMI_G_disj]
        rw [Finset.sum_congr rfl (fun g hg ↦ by dsimp only [degG]; split_ifs; rfl :
          ∀ g ∈ M_G, (M.filter (fun c ↦ phi c = g)).card = degG g),
          Finset.card_eq_sum_ones, Finset.sum_congr rfl (fun g hg ↦ by
            have := (Finset.mem_sdiff.mp (hIG_sub hg)).2; dsimp only [degG]; split_ifs; rfl :
            ∀ g ∈ I_G, (1 : ℕ) = degG g)]
      have hd_eq : d = degG g_max := hg_max_eq
      rw [hOPT_sum_deg, ← Finset.add_sum_erase C_hat degG hg_max_mem, hd_eq]
      have hrest : C_hat.card - 1 ≤ ∑ g ∈ C_hat.erase g_max, degG g := by
        calc
          C_hat.card - 1 = (C_hat.erase g_max).card := (Finset.card_erase_of_mem hg_max_mem).symm
          _ = ∑ _g ∈ C_hat.erase g_max, 1 := by simp
          _ ≤ ∑ g ∈ C_hat.erase g_max, degG g :=
            Finset.sum_le_sum fun g hg ↦ hdegG_pos g (Finset.erase_subset _ _ hg)
      omega
    have hsum_OPT_le : ∑ c ∈ C_OPT, u c ≤ (d : ℝ) * ∑ g ∈ C_hat, u g := by
      rw [← hMI_union, Finset.sum_union hMI_disj, Finset.sum_union hMI_G_disj]
      have hsum_M : ∑ c ∈ M, u c ≤ (d : ℝ) * ∑ g ∈ M_G, u g := by
        calc
          ∑ c ∈ M, u c ≤ ∑ c ∈ M, u (phi c) := Finset.sum_le_sum hphi_u_le
          _ = ∑ g ∈ M_G, ∑ c ∈ M.filter (fun c ↦ phi c = g), u (phi c) :=
            (Finset.sum_fiberwise_of_maps_to (fun c hc ↦ Finset.mem_image_of_mem phi hc) _).symm
          _ = ∑ g ∈ M_G, ((M.filter (fun c ↦ phi c = g)).card : ℝ) * u g :=
            Finset.sum_congr rfl fun g _ ↦ by
              rw [Finset.sum_congr rfl (fun c hc ↦ by rw [(Finset.mem_filter.mp hc).2]),
                Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ g ∈ M_G, (d : ℝ) * u g := Finset.sum_le_sum fun g hg ↦ by
            have hle_deg : (M.filter (fun c ↦ phi c = g)).card ≤ d := by
              rw [show (M.filter (fun c ↦ phi c = g)).card = degG g by
                dsimp only [degG]; split_ifs; rfl]
              exact Finset.le_sup (f := degG) (Finset.mem_union_left _ hg)
            exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle_deg)
              (hu g (hG.1.subset (hMG_sub hg)))
          _ = (d : ℝ) * ∑ g ∈ M_G, u g := (Finset.mul_sum _ _ _).symm
      have hsum_I : ∑ c ∈ I, u c ≤ (d : ℝ) * ∑ g ∈ I_G, u g := by
        have hu_IG_nonneg : 0 ≤ ∑ g ∈ I_G, u g :=
          Finset.sum_nonneg fun g hg ↦ hu g (hG.1.subset (hChat_sub (Finset.mem_union_right _ hg)))
        calc
          ∑ c ∈ I, u c ≤ ∑ c ∈ I, u (psi c) := Finset.sum_le_sum hpsi_u_le
          _ = 1 * ∑ g ∈ I_G, u g := by rw [← Finset.sum_image hpsi_inj, one_mul]
          _ ≤ (d : ℝ) * ∑ g ∈ I_G, u g :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hd_ge_one) hu_IG_nonneg
      linarith
    have hChat_sum_nonneg : 0 ≤ ∑ g ∈ C_hat, u g :=
      Finset.sum_nonneg fun g hg ↦ hu g (hG.1.subset (hChat_sub hg))
    have harith := gtGreedy_caseB_arith hK hLeff_pos (Finset.card_pos.mpr hChat_ne)
      hd_ge_one (Finset.sup_le hdegG_le_Leff) hOPT_lt_K hOPT_card_ge
      hChat_sum_nonneg hOPT_sum_nonneg hsum_OPT_le
    rw [← gtUtility_def, ← gtUtility_def] at harith
    refine harith.trans ?_
    rw [← hgs_fin]
    exact gtUtility_subset_le_of_trace hu htr (by rwa [hgs_fin])

end GreedyAlgorithm

/-! ### Optimal solution cardinality bound and formalization note witnesses -/

section OptimalCardinalityAndErrata

/-- Shared deletion-gain helper for optimal feasible collections with positive utility. -/
private lemma gtOptimal_card_bound_aux {ι : Type*} [DecidableEq ι] {K : ℕ}
    {u : Finset ι → ℝ} {T0 C_OPT : Finset (Finset ι)} (hu : ∀ c ∈ T0, 0 ≤ u c)
    (hOPT_sub : C_OPT ⊆ T0) (hOPT_pos : 0 < gtUtility (K : ℝ) u C_OPT) :
    0 < ∑ c ∈ C_OPT, u c ∧ C_OPT.card < K ∧
      ∀ c ∈ C_OPT, ((C_OPT.erase c).card : ℝ) = (C_OPT.card : ℝ) - 1 ∧
        ∑ g ∈ C_OPT.erase c, u g = (∑ g ∈ C_OPT, u g) - u c := by
  have hsum_nonneg : 0 ≤ ∑ c ∈ C_OPT, u c := Finset.sum_nonneg fun c hc ↦ hu c (hOPT_sub hc)
  have hsum_pos : 0 < ∑ c ∈ C_OPT, u c := by
    by_contra hle; push Not at hle
    rw [gtUtility_def, le_antisymm hle hsum_nonneg, mul_zero] at hOPT_pos
    exact lt_irrefl 0 hOPT_pos
  have hlt_K : C_OPT.card < K := by
    have hdiff : 0 < (K : ℝ) - (C_OPT.card : ℝ) := by
      by_contra hle; push Not at hle
      have hprod : gtUtility (K : ℝ) u C_OPT ≤ 0 := by
        rw [gtUtility_def]; exact mul_nonpos_of_nonpos_of_nonneg hle hsum_nonneg
      linarith
    exact_mod_cast (by linarith : (C_OPT.card : ℝ) < (K : ℝ))
  refine ⟨hsum_pos, hlt_K, fun c hc ↦ ⟨?_, ?_⟩⟩
  · have : ((C_OPT.erase c).card : ℝ) + 1 = (C_OPT.card : ℝ) := by
      exact_mod_cast Finset.card_erase_add_one hc
    linarith
  · rw [← Finset.add_sum_erase C_OPT u hc]; ring

/-- Every optimal feasible collection `C_OPT` with `gtUtility K u C_OPT > 0` satisfies
`|C_OPT| ≤ (K + 1) / 2` (tight when an extra zero-utility test is included). -/
theorem gtOptimal_card_le_half_add_one {ι : Type*} [DecidableEq ι] {K : ℕ}
    {u : Finset ι → ℝ} {T0 C_OPT : Finset (Finset ι)} (hu : ∀ c ∈ T0, 0 ≤ u c)
    (hOPT_sub : C_OPT ⊆ T0) (hOPT_feas : IsTestFeasible C_OPT)
    (hOPT_max : ∀ C' ⊆ T0, IsTestFeasible C' →
      gtUtility (K : ℝ) u C' ≤ gtUtility (K : ℝ) u C_OPT)
    (hOPT_pos : 0 < gtUtility (K : ℝ) u C_OPT) :
    C_OPT.card ≤ (K + 1) / 2 := by
  obtain ⟨hsum_pos, _, h_erase⟩ := gtOptimal_card_bound_aux hu hOPT_sub hOPT_pos
  have hle : ∀ c ∈ C_OPT, ∑ g ∈ C_OPT, u g ≤ ((K : ℝ) - (C_OPT.card : ℝ) + 1) * u c :=
    fun c hc ↦ by
      have hmax := hOPT_max (C_OPT.erase c) ((Finset.erase_subset c C_OPT).trans hOPT_sub)
        (hOPT_feas.subset (Finset.erase_subset c C_OPT))
      have hmr : 0 ≤ marginalReturn (gtUtility (K : ℝ) u) c (C_OPT.erase c) := by
        rw [marginalReturn_def, Finset.insert_erase hc]; linarith
      rw [marginalReturn_gtUtility_of_notMem _ _ (Finset.notMem_erase c C_OPT),
        (h_erase c hc).1, (h_erase c hc).2] at hmr
      linarith
  have hsum_le : (C_OPT.card : ℝ) * ∑ g ∈ C_OPT, u g ≤
      ((K : ℝ) - (C_OPT.card : ℝ) + 1) * ∑ c ∈ C_OPT, u c := by
    calc
      (C_OPT.card : ℝ) * ∑ g ∈ C_OPT, u g
          = ∑ _c ∈ C_OPT, ∑ g ∈ C_OPT, u g := by simp
      _ ≤ ∑ c ∈ C_OPT, ((K : ℝ) - (C_OPT.card : ℝ) + 1) * u c := Finset.sum_le_sum hle
      _ = ((K : ℝ) - (C_OPT.card : ℝ) + 1) * ∑ c ∈ C_OPT, u c := (Finset.mul_sum _ _ _).symm
  have hR : (C_OPT.card : ℝ) ≤ (K : ℝ) - (C_OPT.card : ℝ) + 1 :=
    le_of_mul_le_mul_right hsum_le hsum_pos
  have hN : 2 * C_OPT.card ≤ K + 1 := by exact_mod_cast (by linarith : 2 * (C_OPT.card : ℝ) ≤ K + 1)
  omega

/-- There always exists a minimum-cardinality optimal feasible test collection `C_OPT ⊆ T0`
satisfying `|C_OPT| ≤ K / 2` and `|C_OPT| ≤ ⌈(K - 1) / 2⌉`. -/
theorem exists_gtOptimal_card_le_half {ι : Type*} [DecidableEq ι] {K : ℕ}
    (u : Finset ι → ℝ) (T0 : Finset (Finset ι)) (hu : ∀ c ∈ T0, 0 ≤ u c) :
    ∃ C_OPT ⊆ T0, IsTestFeasible C_OPT ∧
      (∀ C' ⊆ T0, IsTestFeasible C' → gtUtility (K : ℝ) u C' ≤ gtUtility (K : ℝ) u C_OPT) ∧
      C_OPT.card ≤ K / 2 ∧ C_OPT.card ≤ Nat.ceil (((K : ℚ) - 1) / 2) := by
  classical
  let F : Finset (Finset (Finset ι)) := T0.powerset.filter IsTestFeasible
  have h_emp_F : ∅ ∈ F :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), isTestFeasible_empty⟩
  obtain ⟨C₀, hC₀_F, hC₀_max⟩ := Finset.exists_max_image F (gtUtility (K : ℝ) u) ⟨∅, h_emp_F⟩
  let v := gtUtility (K : ℝ) u C₀
  let M : Finset (Finset (Finset ι)) := F.filter (fun C ↦ gtUtility (K : ℝ) u C = v)
  obtain ⟨C_OPT, hOPT_M, hOPT_min⟩ :=
    Finset.exists_min_image M Finset.card ⟨C₀, Finset.mem_filter.mpr ⟨hC₀_F, rfl⟩⟩
  have hOPT_F : C_OPT ∈ F := (Finset.mem_filter.mp hOPT_M).1
  have hOPT_sub : C_OPT ⊆ T0 := Finset.mem_powerset.mp (Finset.mem_filter.mp hOPT_F).1
  have hOPT_feas : IsTestFeasible C_OPT := (Finset.mem_filter.mp hOPT_F).2
  have hOPT_eq_v : gtUtility (K : ℝ) u C_OPT = v := (Finset.mem_filter.mp hOPT_M).2
  have hOPT_max : ∀ C' ⊆ T0, IsTestFeasible C' →
      gtUtility (K : ℝ) u C' ≤ gtUtility (K : ℝ) u C_OPT := fun C' hsub hfeas ↦ by
    rw [hOPT_eq_v]; exact hC₀_max C' (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, hfeas⟩)
  have hcard_half : C_OPT.card ≤ K / 2 := by
    by_cases hv_pos : 0 < gtUtility (K : ℝ) u C_OPT
    · obtain ⟨hsum_pos, _, h_erase⟩ := gtOptimal_card_bound_aux hu hOPT_sub hv_pos
      have hne : C_OPT.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h ↦ by
        rw [h, Finset.sum_empty] at hsum_pos; exact lt_irrefl 0 hsum_pos
      have hlt : ∀ c ∈ C_OPT, ∑ g ∈ C_OPT, u g < ((K : ℝ) - (C_OPT.card : ℝ) + 1) * u c :=
        fun c hc ↦ by
          have her_F : C_OPT.erase c ∈ F := Finset.mem_filter.mpr
            ⟨Finset.mem_powerset.mpr ((Finset.erase_subset c C_OPT).trans hOPT_sub),
              hOPT_feas.subset (Finset.erase_subset c C_OPT)⟩
          have her_not_M : C_OPT.erase c ∉ M := fun hmem ↦ by
            have := hOPT_min (C_OPT.erase c) hmem
            have := Finset.card_lt_card (Finset.erase_ssubset hc); omega
          have hlt_u : gtUtility (K : ℝ) u (C_OPT.erase c) < gtUtility (K : ℝ) u C_OPT :=
            lt_of_le_of_ne (hOPT_max _ ((Finset.erase_subset c C_OPT).trans hOPT_sub)
              (hOPT_feas.subset (Finset.erase_subset c C_OPT)))
              (by rw [hOPT_eq_v]; exact fun heq ↦ her_not_M (Finset.mem_filter.mpr ⟨her_F, heq⟩))
          have hmr : 0 < marginalReturn (gtUtility (K : ℝ) u) c (C_OPT.erase c) := by
            rw [marginalReturn_def, Finset.insert_erase hc]; linarith
          rw [marginalReturn_gtUtility_of_notMem _ _ (Finset.notMem_erase c C_OPT),
            (h_erase c hc).1, (h_erase c hc).2] at hmr
          linarith
      have hsum_lt : (C_OPT.card : ℝ) * ∑ g ∈ C_OPT, u g <
          ((K : ℝ) - (C_OPT.card : ℝ) + 1) * ∑ c ∈ C_OPT, u c := by
        calc
          (C_OPT.card : ℝ) * ∑ g ∈ C_OPT, u g = ∑ _c ∈ C_OPT, ∑ g ∈ C_OPT, u g := by simp
          _ < ∑ c ∈ C_OPT, ((K : ℝ) - (C_OPT.card : ℝ) + 1) * u c :=
            Finset.sum_lt_sum_of_nonempty hne hlt
          _ = ((K : ℝ) - (C_OPT.card : ℝ) + 1) * ∑ c ∈ C_OPT, u c := (Finset.mul_sum _ _ _).symm
      have hR := lt_of_mul_lt_mul_right hsum_lt hsum_pos.le
      have hN : 2 * C_OPT.card < K + 1 := by
        exact_mod_cast (by linarith : 2 * (C_OPT.card : ℝ) < K + 1)
      omega
    · push Not at hv_pos
      have h0_le : (0 : ℝ) ≤ v := by simpa [v] using hC₀_max ∅ h_emp_F
      have hv0 : v = 0 := le_antisymm (hOPT_eq_v ▸ hv_pos) h0_le
      have h_emp_M : ∅ ∈ M := Finset.mem_filter.mpr ⟨h_emp_F, by simp [hv0]⟩
      have hcard0 : C_OPT.card = 0 := Nat.eq_zero_of_le_zero (by simpa using hOPT_min ∅ h_emp_M)
      omega
  have hcard_ceil : C_OPT.card ≤ Nat.ceil (((K : ℚ) - 1) / 2) := by
    by_cases hc0 : C_OPT.card = 0
    · rw [hc0]; exact Nat.zero_le _
    · have hc1 : 1 ≤ C_OPT.card := Nat.pos_of_ne_zero hc0
      have hlt_q : ((C_OPT.card - 1 : ℕ) : ℚ) < ((K : ℚ) - 1) / 2 := by
        have hq : 2 * (C_OPT.card : ℚ) ≤ (K : ℚ) := by
          exact_mod_cast (by omega : 2 * C_OPT.card ≤ K)
        rw [Nat.cast_sub hc1, Nat.cast_one]; linarith
      have := Nat.lt_ceil.mpr hlt_q
      omega
  exact ⟨C_OPT, hOPT_sub, hOPT_feas, hOPT_max, hcard_half, hcard_ceil⟩

/-- Counterexample to the unrestricted ceiling bound `|C_OPT| ≤ ⌈(K - 1)/2⌉` when a non-minimal
optimal collection is chosen: for `K = 5` and three disjoint singletons of utility `1`,
`C_OPT = {{0}, {1}, {2}}` is optimal with utility `6` yet satisfies
`|C_OPT| = 3 > ⌈(5 - 1)/2⌉ = 2`. -/
theorem erratum_eq893_optimal_card_ceil :
    ∃ (T0 C_OPT : Finset (Finset (Fin 3))) (u : Finset (Fin 3) → ℝ),
      (∀ c ∈ T0, c.Nonempty ∧ 0 ≤ u c) ∧ C_OPT ⊆ T0 ∧ IsTestFeasible C_OPT ∧
      (∀ C' ⊆ T0, IsTestFeasible C' → gtUtility (5 : ℝ) u C' ≤ gtUtility (5 : ℝ) u C_OPT) ∧
      gtUtility (5 : ℝ) u C_OPT = 6 ∧ Nat.ceil (((5 : ℚ) - 1) / 2) < C_OPT.card := by
  let T0 : Finset (Finset (Fin 3)) := {({0} : Finset (Fin 3)), {1}, {2}}
  let u : Finset (Fin 3) → ℝ := fun _ ↦ 1
  have hT0_card : T0.card = 3 := by decide
  have hutil_T0 : gtUtility (5 : ℝ) u T0 = 6 := by
    rw [gtUtility_def]; simp [u, hT0_card]; norm_num
  refine ⟨T0, T0, u, ?_, Finset.Subset.rfl, ?_, ?_, hutil_T0, ?_⟩
  · intro c hc; simp only [T0, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl <;> simp [u]
  · rw [isTestFeasible_iff_pairwiseDisjoint]; intro a ha b hb hne
    simp only [T0, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      first | exact absurd rfl hne | decide
  · intro C' hC' _
    have hcard_le : C'.card ≤ 3 := (Finset.card_le_card hC').trans_eq hT0_card
    rw [hutil_T0, gtUtility_def]
    simp only [u, Finset.sum_const, nsmul_eq_mul, mul_one]
    rcases (by omega : C'.card = 0 ∨ C'.card = 1 ∨ C'.card = 2 ∨ C'.card = 3) with
      h | h | h | h <;> rw [h] <;> norm_num
  · rw [show ((5 : ℚ) - 1) / 2 = (2 : ℕ) by norm_num, Nat.ceil_natCast, hT0_card]; omega

/-- Counterexample to the isolated-test step from
`(U_OPT - u c) / (K - |C_OPT|) ≤ u c ≤ U_G / (K - |C_G| - 1)` to
`U_OPT ≤ U_G (K - |C_OPT|) / (K - |C_G|)`: on `C_G = {{0, 1}}`, `C_OPT = {{0, 1}, {2}}`,
`K = 5`, and `c = {2}`, the antecedent holds (`1 ≤ 1 ≤ 1`) yet `U_OPT = 4 > 9/4`. -/
theorem erratum_eq1168_appendixC_algebra :
    ∃ (T0 C_G C_OPT : Finset (Finset (Fin 3))) (u : Finset (Fin 3) → ℝ) (c : Finset (Fin 3)),
      (∀ g ∈ T0, g.Nonempty ∧ 0 ≤ u g) ∧ IsGtGreedyRun 5 u T0 C_G ∧
      C_OPT ⊆ T0 ∧ IsTestFeasible C_OPT ∧
      (∀ C' ⊆ T0, IsTestFeasible C' → gtUtility (5 : ℝ) u C' ≤ gtUtility (5 : ℝ) u C_OPT) ∧
      c ∈ C_OPT ∧ (∀ g ∈ C_G, Disjoint c g) ∧
      ((∑ g ∈ C_OPT, u g - u c) / ((5 : ℝ) - (C_OPT.card : ℝ)) ≤ u c ∧
        u c ≤ (∑ g ∈ C_G, u g) / ((5 : ℝ) - (C_G.card : ℝ) - 1)) ∧
      ¬ (∑ g ∈ C_OPT, u g ≤
        (∑ g ∈ C_G, u g) * (((5 : ℝ) - (C_OPT.card : ℝ)) / ((5 : ℝ) - (C_G.card : ℝ)))) := by
  let a : Finset (Fin 3) := {0, 1}
  let b : Finset (Fin 3) := {2}
  let T0 : Finset (Finset (Fin 3)) := {a, b}
  let u : Finset (Fin 3) → ℝ := fun x ↦ if x = a then 3 else 1
  have hab : a ≠ b := by decide
  have hdisj : Disjoint a b := by decide
  have hua : u a = 3 := by simp [u]
  have hub : u b = 1 := by simp [u, hab.symm]
  refine ⟨T0, {a}, T0, u, b, ?_, ?_, Finset.Subset.rfl, ?_, ?_,
    Finset.mem_insert_of_mem (Finset.mem_singleton_self b), ?_, ?_, ?_⟩
  · intro g hg; rcases Finset.mem_insert.mp hg with rfl | hb'
    · exact ⟨by decide, by rw [hua]; norm_num⟩
    · rw [Finset.mem_singleton.mp hb']; exact ⟨by decide, by rw [hub]; norm_num⟩
  · refine ⟨IsGtGreedyPrefix.empty.step ⟨a, ?_, ?_, by simp⟩, ?_⟩
    · rw [mem_validGtExtensions, marginalReturn_gtUtility_of_notMem _ _ (Finset.notMem_empty a)]
      refine ⟨Finset.mem_insert_self a {b}, Finset.notMem_empty a,
        fun _ hg ↦ absurd hg (Finset.notMem_empty _), ?_⟩
      simp [hua]
    · intro c' hc'
      rw [marginalReturn_gtUtility_of_notMem _ _ (Finset.notMem_empty c'),
        marginalReturn_gtUtility_of_notMem _ _ (Finset.notMem_empty a)]
      simp only [Finset.card_empty, Nat.cast_zero, sub_zero, Finset.sum_empty]
      rcases Finset.mem_insert.mp (mem_validGtExtensions.mp hc').1 with rfl | hb'
      · exact le_rfl
      · rw [Finset.mem_singleton.mp hb', hua, hub]; norm_num
    · ext x; simp only [Finset.notMem_empty, iff_false, mem_validGtExtensions]
      rintro ⟨hxT, hx_not, _, hmr⟩
      rcases Finset.mem_insert.mp hxT with rfl | hb'
      · exact hx_not (Finset.mem_singleton_self a)
      · rw [Finset.mem_singleton.mp hb'] at hmr hx_not
        rw [marginalReturn_gtUtility_of_notMem _ _ hx_not] at hmr
        simp [hua, hub] at hmr; linarith
  · rw [isTestFeasible_iff_pairwiseDisjoint]; intro x hx y hy hne
    simp only [T0, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hne
    · exact hdisj
    · exact hdisj.symm
    · exact absurd rfl hne
  · intro C' hC' _
    have hutil_T0 : gtUtility (5 : ℝ) u T0 = 12 := by
      rw [gtUtility_def, Finset.card_pair hab, Finset.sum_pair hab, hua, hub]; norm_num
    rw [hutil_T0, gtUtility_def]
    by_cases ha_in : a ∈ C' <;> by_cases hb_in : b ∈ C'
    · have : C' = T0 := Finset.Subset.antisymm hC' fun x hx ↦ by
        rcases Finset.mem_insert.mp hx with rfl | hb'
        · exact ha_in
        · exact Finset.mem_singleton.mp hb' ▸ hb_in
      rw [this, Finset.card_pair hab, Finset.sum_pair hab, hua, hub]; norm_num
    · have : C' = {a} := Finset.Subset.antisymm (fun x hx ↦ by
        rcases Finset.mem_insert.mp (hC' hx) with rfl | hb'
        · exact Finset.mem_singleton_self _
        · exact absurd (Finset.mem_singleton.mp hb' ▸ hx) hb_in)
        (Finset.singleton_subset_iff.mpr ha_in)
      rw [this]; simp [hua]; norm_num
    · have : C' = {b} := Finset.Subset.antisymm (fun x hx ↦ by
        rcases Finset.mem_insert.mp (hC' hx) with rfl | hb'
        · exact absurd hx ha_in
        · exact hb') (Finset.singleton_subset_iff.mpr hb_in)
      rw [this]; simp [hub]; norm_num
    · have : C' = ∅ := Finset.eq_empty_of_forall_notMem fun x hx ↦ by
        rcases Finset.mem_insert.mp (hC' hx) with rfl | hb'
        · exact ha_in hx
        · exact hb_in (Finset.mem_singleton.mp hb' ▸ hx)
      rw [this]; simp
  · intro g hg; rw [Finset.mem_singleton.mp hg]; exact hdisj.symm
  · rw [Finset.card_pair hab, Finset.sum_pair hab]; simp [hua, hub]; norm_num
  · rw [Finset.card_pair hab, Finset.sum_pair hab]; simp [hua, hub]; norm_num

end OptimalCardinalityAndErrata

end Papers.arxiv_1707_00566
