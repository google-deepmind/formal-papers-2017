module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Fabio Bagagiolo and Rosario Maggistro,
"Hybrid thermostatic approximations of junctions for some optimal control problems on networks",
arXiv:1710.07160 (v1), https://arxiv.org/abs/1710.07160. Original paper copyright (c) 2017 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1710_07160.ThermostatDefs
public import Papers.arxiv_1710_07160.JunctionViscosity

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Threefold Switching Weights, Boundary Limits, Auxiliary Test Functions, and Pairwise Domination

This module formalizes the threefold junction switching weights, uniform and non-uniform junction
convexification sets and infima, boundary behavior of minimizing sequences, constant-velocity
auxiliary test functions, and pairwise-versus-cyclic optimality relations of Bagagiolo and
Maggistro (`arXiv:1710.07160v3`) under standard Lean axioms:

1. **Threefold weights (`\label{musogliefisse}`), `A_0`, `u_{1,2,3}(0)` (`\label{s15}`), and
   boundary limits (`\label{Remarkcontrolli}`)**: `threefoldWeight`, `threefoldA0`, `threefoldU123`,
   positivity and simplex properties, zero-velocity collapse to state-constraint bounds, boundary
   limit inequality for minimizing sequences (`remark_4_2_minimizing_seq`), and strict-negative
   minimizer attainment on compact control spaces (`exists_strict_minimizer_threefoldU123`).
2. **Threefold auxiliary function `threefoldBarVal` (`\label{vbarracasotre}`,
   `\label{condsoprasoluzionevbarra}`)**: closed-form and integral representations, smoothness and
   exact derivatives, Kirchhoff derivative-sum cancellation (`sum_deriv_threefoldBarVal_zero`,
   `isKirchhoffTestFun_threefoldBarVal`), exact constant-coefficient ODE identity, and approximate
   supersolution bound on `[0, r]`.
3. **Non-uniform convexification sets and pairwise domination**: speed-proportion pairwise
   convexification (`threefoldPairA0`, `threefoldPairWeight`, `threefoldPairVal`,
   `threefoldSpeedU0`), literal free-weight non-uniform convexification (`ThreefoldNonUnifMode`,
   `threefoldFreeBarA`, `threefoldNonUnifFreeU0`), pairwise convex domination
   `threefoldU123_ge_min_pairVal`, and equal branch running costs under three-branch optimality
   (`remark_4_11_eq_costs_of_all_branch_opt`).

## Main declarations

* `threefoldWeight`, `threefoldA0`, `threefoldU123`, `stateConstraintValIci_le_of_zero_vel`,
  `threefoldWeight_cost_ge_stateConstraint_of_zero`, `threefoldU123_eq_inf_strict`,
  `threefoldU123_eq_inf_strict_of_lt_stateConstraint`, `remark_4_2_minimizing_seq`,
  `exists_strict_minimizer_threefoldU123`
* `threefoldBarVal`, `threefoldBarVal_eq_integral`, `hasDerivAt_threefoldBarVal`,
  `deriv_threefoldBarVal`, `contDiff_threefoldBarVal`, `sum_deriv_threefoldBarVal_zero`,
  `isKirchhoffTestFun_threefoldBarVal`, `threefoldBarVal_ode_eq_zero`,
  `threefoldBarVal_supersol_approx`
* `threefoldPairA0`, `threefoldPairWeight`, `threefoldPairVal`, `threefoldPairVal_symm`,
  `threefoldPairVal_eq_twofoldConvexVal_reflect`, `threefoldSpeedU0`, `ThreefoldNonUnifMode`,
  `threefoldFreeBarA`, `threefoldNonUnifFreeU0`, `threefoldNonUnifFreeU0_eq_freeBarA_inf`,
  `threefoldNonUnifFreeU0_le_threefoldSpeedU0`, `threefoldU123_ge_min_pairVal`,
  `threefoldSpeedU0_eq_min_pairVal`, `remark_4_11_eq_costs_of_all_branch_opt`

## Source correspondence

* `\label{musogliefisse}`, `\label{s15}`, `\label{Remarkcontrolli}`:
  `threefoldWeight`, `threefoldA0`, `threefoldU123`, `remark_4_2_minimizing_seq`.
* `\label{vbarracasotre}`, `\label{condsoprasoluzionevbarra}`, `\label{vbarracasotrederivabile}`:
  `threefoldBarVal`, `threefoldBarVal_eq_integral`, `threefoldBarVal_supersol_approx`,
  `isKirchhoffTestFun_threefoldBarVal`.
* `\label{funzionevaloresogliemobili}`, `\label{defVstarinzero}`, `\label{limitesogliemobili}`:
  `threefoldPairVal`, `threefoldPairVal_eq_twofoldConvexVal_reflect`, `threefoldSpeedU0`,
  `threefoldFreeBarA`, `threefoldNonUnifFreeU0`, `threefoldU123_ge_min_pairVal`,
  `remark_4_11_eq_costs_of_all_branch_opt`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_1710_07160

private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> simp

/-! ### Section 1: Threefold Weights, `A_0`, `u_{1,2,3}(0)`, and Boundary Minimizing Sequences -/

section ThreefoldWeightsAndA0

variable {A : Type*}

/-- Threefold cyclic switching weight `μ_i` at the junction. -/
def threefoldWeight (f : Fin 3 → ℝ → A → ℝ) (a : Fin 3 → A) (i : Fin 3) : ℝ :=
  let v : Fin 3 → ℝ := fun j ↦ f j 0 (a j)
  let den := v 1 * v 2 + v 0 * v 2 + v 0 * v 1
  if i = 0 then (v 1 * v 2) / den
  else if i = 1 then (v 0 * v 2) / den
  else (v 0 * v 1) / den

theorem threefoldWeight_def (f : Fin 3 → ℝ → A → ℝ) (a : Fin 3 → A) (i : Fin 3) :
    threefoldWeight f a i =
      let v : Fin 3 → ℝ := fun j ↦ f j 0 (a j)
      let den := v 1 * v 2 + v 0 * v 2 + v 0 * v 1
      if i = 0 then (v 1 * v 2) / den
      else if i = 1 then (v 0 * v 2) / den
      else (v 0 * v 1) / den := by
  rw [threefoldWeight]

@[simp, grind =]
theorem threefoldWeight_zero (f : Fin 3 → ℝ → A → ℝ) (a : Fin 3 → A) :
    threefoldWeight f a 0 = (f 1 0 (a 1) * f 2 0 (a 2)) /
      (f 1 0 (a 1) * f 2 0 (a 2) + f 0 0 (a 0) * f 2 0 (a 2) + f 0 0 (a 0) * f 1 0 (a 1)) := by
  rw [threefoldWeight_def]; simp

@[simp, grind =]
theorem threefoldWeight_one (f : Fin 3 → ℝ → A → ℝ) (a : Fin 3 → A) :
    threefoldWeight f a 1 = (f 0 0 (a 0) * f 2 0 (a 2)) /
      (f 1 0 (a 1) * f 2 0 (a 2) + f 0 0 (a 0) * f 2 0 (a 2) + f 0 0 (a 0) * f 1 0 (a 1)) := by
  rw [threefoldWeight_def]; simp

@[simp, grind =]
theorem threefoldWeight_two (f : Fin 3 → ℝ → A → ℝ) (a : Fin 3 → A) :
    threefoldWeight f a 2 = (f 0 0 (a 0) * f 1 0 (a 1)) /
      (f 1 0 (a 1) * f 2 0 (a 2) + f 0 0 (a 0) * f 2 0 (a 2) + f 0 0 (a 0) * f 1 0 (a 1)) := by
  rw [threefoldWeight_def]; simp

/-- Admissible threefold junction control set `A_0`: triples `a : Fin 3 → A` with `f i 0 (a i) ≤ 0`
for all `i` and at most one `f i 0 (a i)` equal to `0`. -/
def threefoldA0 (f : Fin 3 → ℝ → A → ℝ) : Set (Fin 3 → A) :=
  {a | (∀ i, f i 0 (a i) ≤ 0) ∧ ∀ i j, i ≠ j → f i 0 (a i) < 0 ∨ f j 0 (a j) < 0}

theorem threefoldA0_def (f : Fin 3 → ℝ → A → ℝ) :
    threefoldA0 f =
      {a | (∀ i, f i 0 (a i) ≤ 0) ∧ ∀ i j, i ≠ j → f i 0 (a i) < 0 ∨ f j 0 (a j) < 0} := by
  rw [threefoldA0]

@[grind =]
theorem mem_threefoldA0_iff {f : Fin 3 → ℝ → A → ℝ} {a : Fin 3 → A} :
    a ∈ threefoldA0 f ↔
      (∀ i, f i 0 (a i) ≤ 0) ∧ ∀ i j, i ≠ j → f i 0 (a i) < 0 ∨ f j 0 (a j) < 0 := by
  rw [threefoldA0_def]; rfl

/-- Nonemptiness of `threefoldA0 f` under branch controllability on all three branches. -/
theorem nonempty_threefoldA0 {f : Fin 3 → ℝ → A → ℝ}
    (hctrl : ∀ i, IsBranchControllable (f i)) : (threefoldA0 f).Nonempty := by
  choose a_neg _ hneg _ using fun i ↦ isBranchControllable_iff.mp (hctrl i)
  exact ⟨a_neg, mem_threefoldA0_iff.mpr ⟨fun i ↦ (hneg i).le, fun i _ _ ↦ Or.inl (hneg i)⟩⟩

/-- Strict positivity of the denominator of `threefoldWeight f a` for every `a ∈ threefoldA0 f`. -/
theorem threefoldWeight_den_pos {f : Fin 3 → ℝ → A → ℝ} {a : Fin 3 → A}
    (ha : a ∈ threefoldA0 f) :
    0 < f 1 0 (a 1) * f 2 0 (a 2) + f 0 0 (a 0) * f 2 0 (a 2) + f 0 0 (a 0) * f 1 0 (a 1) := by
  rcases mem_threefoldA0_iff.mp ha with ⟨hle, hpair⟩
  have h01 : 0 ≤ f 0 0 (a 0) * f 1 0 (a 1) := mul_nonneg_of_nonpos_of_nonpos (hle 0) (hle 1)
  have h02 : 0 ≤ f 0 0 (a 0) * f 2 0 (a 2) := mul_nonneg_of_nonpos_of_nonpos (hle 0) (hle 2)
  have h12 : 0 ≤ f 1 0 (a 1) * f 2 0 (a 2) := mul_nonneg_of_nonpos_of_nonpos (hle 1) (hle 2)
  rcases hpair 0 1 (by decide) with h0 | h1
  · rcases hpair 1 2 (by decide) with h1' | h2
    · linarith [mul_pos_of_neg_of_neg h0 h1']
    · linarith [mul_pos_of_neg_of_neg h0 h2]
  · rcases hpair 0 2 (by decide) with h0' | h2
    · linarith [mul_pos_of_neg_of_neg h0' h1]
    · linarith [mul_pos_of_neg_of_neg h1 h2]

/-- Nonnegativity of `threefoldWeight f a i` for `a ∈ threefoldA0 f`. -/
theorem threefoldWeight_nonneg {f : Fin 3 → ℝ → A → ℝ} {a : Fin 3 → A}
    (ha : a ∈ threefoldA0 f) (i : Fin 3) : 0 ≤ threefoldWeight f a i := by
  have hden := (threefoldWeight_den_pos ha).le
  have hle := (mem_threefoldA0_iff.mp ha).1
  rcases fin3_cases i with rfl | rfl | rfl
  · rw [threefoldWeight_zero]
    exact div_nonneg (mul_nonneg_of_nonpos_of_nonpos (hle 1) (hle 2)) hden
  · rw [threefoldWeight_one]
    exact div_nonneg (mul_nonneg_of_nonpos_of_nonpos (hle 0) (hle 2)) hden
  · rw [threefoldWeight_two]
    exact div_nonneg (mul_nonneg_of_nonpos_of_nonpos (hle 0) (hle 1)) hden

/-- The three weights `threefoldWeight f a` sum to `1` for every `a ∈ threefoldA0 f`. -/
theorem sum_threefoldWeight_eq_one {f : Fin 3 → ℝ → A → ℝ} {a : Fin 3 → A}
    (ha : a ∈ threefoldA0 f) :
    threefoldWeight f a 0 + threefoldWeight f a 1 + threefoldWeight f a 2 = 1 := by
  have hden := (threefoldWeight_den_pos ha).ne'
  rw [threefoldWeight_zero, threefoldWeight_one, threefoldWeight_two, ← add_div, ← add_div]
  exact div_self hden

/-- Each weight `threefoldWeight f a i` lies in `[0, 1]` for `a ∈ threefoldA0 f`. -/
theorem threefoldWeight_le_one {f : Fin 3 → ℝ → A → ℝ} {a : Fin 3 → A}
    (ha : a ∈ threefoldA0 f) (i : Fin 3) : threefoldWeight f a i ≤ 1 := by
  have hsum := sum_threefoldWeight_eq_one ha
  have h0 := threefoldWeight_nonneg ha 0
  have h1 := threefoldWeight_nonneg ha 1
  have h2 := threefoldWeight_nonneg ha 2
  rcases fin3_cases i with rfl | rfl | rfl <;> linarith

/-- When `a ∈ threefoldA0 f` has `f i 0 (a i) = 0`, `threefoldWeight f a i = 1` and the other two
weights vanish. -/
theorem threefoldWeight_eq_one_of_zero {f : Fin 3 → ℝ → A → ℝ} {a : Fin 3 → A}
    (ha : a ∈ threefoldA0 f) {i : Fin 3} (hi : f i 0 (a i) = 0) :
    threefoldWeight f a i = 1 ∧ ∀ j : Fin 3, j ≠ i → threefoldWeight f a j = 0 := by
  have hden := (threefoldWeight_den_pos ha).ne'
  rcases fin3_cases i with rfl | rfl | rfl
  · refine ⟨?_, fun j hj ↦ ?_⟩
    · rw [threefoldWeight_zero, hi]
      simp only [hi, zero_mul, add_zero] at hden ⊢; exact div_self hden
    · rcases fin3_cases j with rfl | rfl | rfl
      · exact (hj rfl).elim
      · simp [threefoldWeight_one, hi]
      · simp [threefoldWeight_two, hi]
  · refine ⟨?_, fun j hj ↦ ?_⟩
    · rw [threefoldWeight_one, hi]
      simp only [hi, zero_mul, mul_zero, zero_add, add_zero] at hden ⊢; exact div_self hden
    · rcases fin3_cases j with rfl | rfl | rfl
      · simp [threefoldWeight_zero, hi]
      · exact (hj rfl).elim
      · simp [threefoldWeight_two, hi]
  · refine ⟨?_, fun j hj ↦ ?_⟩
    · rw [threefoldWeight_two, hi]
      simp only [hi, mul_zero, zero_add] at hden ⊢; exact div_self hden
    · rcases fin3_cases j with rfl | rfl | rfl
      · simp [threefoldWeight_zero, hi]
      · simp [threefoldWeight_one, hi]
      · exact (hj rfl).elim

/-- Inverse-speed ratio representation of `threefoldWeight` when all three velocities at `0` are
strictly negative. -/
theorem threefoldWeight_eq_inv_ratio {f : Fin 3 → ℝ → A → ℝ} {a : Fin 3 → A}
    (hneg : ∀ i, f i 0 (a i) < 0) (i : Fin 3) :
    threefoldWeight f a i = (1 / (-f i 0 (a i))) /
      (1 / (-f 0 0 (a 0)) + 1 / (-f 1 0 (a 1)) + 1 / (-f 2 0 (a 2))) := by
  set v0 := -f 0 0 (a 0)
  set v1 := -f 1 0 (a 1)
  set v2 := -f 2 0 (a 2)
  have hv0 : 0 < v0 := neg_pos.mpr (hneg 0)
  have hv1 : 0 < v1 := neg_pos.mpr (hneg 1)
  have hv2 : 0 < v2 := neg_pos.mpr (hneg 2)
  have hf0 : f 0 0 (a 0) = -v0 := by dsimp only [v0]; ring
  have hf1 : f 1 0 (a 1) = -v1 := by dsimp only [v1]; ring
  have hf2 : f 2 0 (a 2) = -v2 := by dsimp only [v2]; ring
  have hden : 0 < v1 * v2 + v0 * v2 + v0 * v1 := by positivity
  have hsum : 0 < 1 / v0 + 1 / v1 + 1 / v2 := by positivity
  rcases fin3_cases i with rfl | rfl | rfl
  · rw [threefoldWeight_zero, hf0, hf1, hf2]
    field_simp [hv0.ne', hv1.ne', hv2.ne', hden.ne', hsum.ne']
  · rw [threefoldWeight_one, hf0, hf1, hf2]
    field_simp [hv0.ne', hv1.ne', hv2.ne', hden.ne', hsum.ne']
  · rw [threefoldWeight_two, hf0, hf1, hf2]
    field_simp [hv0.ne', hv1.ne', hv2.ne', hden.ne', hsum.ne']

/-- Threefold junction stationary value `u_{1,2,3}(0)`. -/
def threefoldU123 (lam : ℝ) (f ℓ : Fin 3 → ℝ → A → ℝ) : ℝ :=
  (1 / lam) * sInf {c : ℝ | ∃ a ∈ threefoldA0 f,
    c = ∑ i : Fin 3, threefoldWeight f a i * ℓ i 0 (a i)}

theorem threefoldU123_def (lam : ℝ) (f ℓ : Fin 3 → ℝ → A → ℝ) :
    threefoldU123 lam f ℓ = (1 / lam) * sInf {c : ℝ | ∃ a ∈ threefoldA0 f,
      c = ∑ i : Fin 3, threefoldWeight f a i * ℓ i 0 (a i)} := by
  rw [threefoldU123]

private lemma bddBelow_threefoldCostSet [TopologicalSpace A] {f ℓ : Fin 3 → ℝ → A → ℝ}
    (hℓ : ∀ i, IsBranchCost (ℓ i)) :
    BddBelow {c : ℝ | ∃ a ∈ threefoldA0 f,
      c = ∑ i : Fin 3, threefoldWeight f a i * ℓ i 0 (a i)} := by
  refine ⟨0, ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (threefoldWeight_nonneg ha i) ((hℓ i).nonneg 0 (a i))

/-- Upper bound on `threefoldU123` by any admissible control triple `a ∈ threefoldA0 f`. -/
theorem threefoldU123_le [TopologicalSpace A] {lam : ℝ} (hlam : 0 < lam)
    {f ℓ : Fin 3 → ℝ → A → ℝ} (hℓ : ∀ i, IsBranchCost (ℓ i))
    {a : Fin 3 → A} (ha : a ∈ threefoldA0 f) :
    threefoldU123 lam f ℓ ≤ (1 / lam) * ∑ i : Fin 3, threefoldWeight f a i * ℓ i 0 (a i) := by
  rw [threefoldU123_def]
  exact mul_le_mul_of_nonneg_left (csInf_le (bddBelow_threefoldCostSet hℓ) ⟨a, ha, rfl⟩)
    (by positivity)

/-- Lower bound on `threefoldU123` from a uniform lower bound across `threefoldA0 f`. -/
theorem le_threefoldU123 {lam C : ℝ} (hlam : 0 < lam) {f ℓ : Fin 3 → ℝ → A → ℝ}
    (hne : (threefoldA0 f).Nonempty)
    (hC : ∀ a ∈ threefoldA0 f,
      C ≤ (1 / lam) * ∑ i : Fin 3, threefoldWeight f a i * ℓ i 0 (a i)) :
    C ≤ threefoldU123 lam f ℓ := by
  rcases hne with ⟨a₀, ha₀⟩
  rw [threefoldU123_def, one_div, ← div_eq_inv_mul, le_div_iff₀ hlam]
  refine le_csInf ⟨_, a₀, ha₀, rfl⟩ ?_
  rintro _ ⟨a, ha, rfl⟩
  have h1 := mul_le_mul_of_nonneg_left (hC a ha) hlam.le
  rw [← mul_assoc, mul_one_div_cancel hlam.ne', one_mul] at h1
  linarith

/-- Nonnegativity of `threefoldU123 lam f ℓ` for `0 < lam` and nonnegative branch costs. -/
theorem threefoldU123_nonneg [TopologicalSpace A] {lam : ℝ} (hlam : 0 < lam)
    {f ℓ : Fin 3 → ℝ → A → ℝ} (hℓ : ∀ i, IsBranchCost (ℓ i)) :
    0 ≤ threefoldU123 lam f ℓ := by
  rw [threefoldU123_def]
  refine mul_nonneg (by positivity) (Real.sInf_nonneg ?_)
  rintro _ ⟨a, ha, rfl⟩
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (threefoldWeight_nonneg ha i) ((hℓ i).nonneg 0 (a i))

/-- Stationary zero-velocity control bound: if `f 0 a = 0`, then holding constant control `a` stays
at `0` and shows `stateConstraintValIci lam f ℓ hf 0 0 ≤ (1 / lam) * ℓ 0 a`. -/
theorem stateConstraintValIci_le_of_zero_vel [TopologicalSpace A] [MeasurableSpace A]
    [OpensMeasurableSpace A] {lam : ℝ} (hlam : 0 < lam) {f ℓ : ℝ → A → ℝ}
    (hf : IsBranchDynamics f) (hℓ : IsBranchCost ℓ) {a : A} (ha0 : f 0 a = 0) :
    stateConstraintValIci lam f ℓ hf 0 0 ≤ (1 / lam) * ℓ 0 a := by
  have hadm : ∀ t ≥ 0, (0 : ℝ) ≤ branchTraj f hf (fun _ ↦ a) measurable_const 0 t :=
    fun t ht ↦ by rw [branchTraj_const_of_zero hf ha0 ht]
  have hcost : discountedCost lam (fun t ↦ ℓ (branchTraj f hf (fun _ ↦ a) measurable_const 0 t) a) =
      (1 / lam) * ℓ 0 a := by
    rw [one_div, inv_mul_eq_div, ← discountedCost_const hlam (ℓ 0 a),
      discountedCost_def, discountedCost_def]
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
      rw [branchTraj_const_of_zero hf ha0 ht.le]
  rw [← hcost, stateConstraintValIci_def]
  exact csInf_le ⟨0, by
      rintro _ ⟨_, _, _, rfl⟩; exact discountedCost_nonneg fun _ _ ↦ hℓ.nonneg _ _⟩
    ⟨fun _ ↦ a, measurable_const, hadm, rfl⟩

/-- When `a ∈ threefoldA0 f` has `f i 0 (a i) = 0`, its weighted junction cost equals
`(1 / lam) * ℓ i 0 (a i)` and is bounded below by `stateConstraintValIci` on branch `i`. -/
theorem threefoldWeight_cost_ge_stateConstraint_of_zero [TopologicalSpace A] [MeasurableSpace A]
    [OpensMeasurableSpace A] {lam : ℝ} (hlam : 0 < lam) {f ℓ : Fin 3 → ℝ → A → ℝ}
    (hf : ∀ j, IsBranchDynamics (f j)) (hℓ : ∀ j, IsBranchCost (ℓ j))
    {a : Fin 3 → A} (ha : a ∈ threefoldA0 f) {i : Fin 3} (hi : f i 0 (a i) = 0) :
    (1 / lam) * (∑ j : Fin 3, threefoldWeight f a j * ℓ j 0 (a j)) = (1 / lam) * ℓ i 0 (a i) ∧
      stateConstraintValIci lam (f i) (ℓ i) (hf i) 0 0 ≤
        (1 / lam) * ∑ j : Fin 3, threefoldWeight f a j * ℓ j 0 (a j) := by
  rcases threefoldWeight_eq_one_of_zero ha hi with ⟨hw1, hw0⟩
  have hsum : (∑ j : Fin 3, threefoldWeight f a j * ℓ j 0 (a j)) = ℓ i 0 (a i) := by
    rw [Finset.sum_eq_single i]
    · rw [hw1, one_mul]
    · intro j _ hji; rw [hw0 j hji, zero_mul]
    · intro hnot; exact (hnot (Finset.mem_univ i)).elim
  exact ⟨by rw [hsum], hsum ▸ stateConstraintValIci_le_of_zero_vel hlam (hf i) (hℓ i) hi⟩

/-- Whenever zero-velocity branch costs are uniformly separated above `lam * threefoldU123 lam f ℓ`,
`threefoldU123 lam f ℓ` coincides with the infimum over strictly negative velocity triples. -/
theorem threefoldU123_eq_inf_strict [TopologicalSpace A] {lam : ℝ} (hlam : 0 < lam)
    {f ℓ : Fin 3 → ℝ → A → ℝ} (hℓ : ∀ i, IsBranchCost (ℓ i))
    (hctrl : ∀ i, IsBranchControllable (f i))
    (hzero : ∃ δ > 0, ∀ (i : Fin 3) (b : A), f i 0 b = 0 →
      lam * threefoldU123 lam f ℓ + δ ≤ ℓ i 0 b) :
    threefoldU123 lam f ℓ = (1 / lam) * sInf {c : ℝ | ∃ a : Fin 3 → A,
      (∀ i, f i 0 (a i) < 0) ∧ c = ∑ i : Fin 3, threefoldWeight f a i * ℓ i 0 (a i)} := by
  let S_all := {c : ℝ | ∃ a ∈ threefoldA0 f,
    c = ∑ i : Fin 3, threefoldWeight f a i * ℓ i 0 (a i)}
  let S_str := {c : ℝ | ∃ a : Fin 3 → A,
    (∀ i, f i 0 (a i) < 0) ∧ c = ∑ i : Fin 3, threefoldWeight f a i * ℓ i 0 (a i)}
  have hsub : S_str ⊆ S_all := by
    rintro _ ⟨a, hneg, rfl⟩
    exact ⟨a, mem_threefoldA0_iff.mpr ⟨fun i ↦ (hneg i).le, fun i _ _ ↦ Or.inl (hneg i)⟩, rfl⟩
  choose a_neg _ hneg _ using fun i ↦ isBranchControllable_iff.mp (hctrl i)
  have hne_str : S_str.Nonempty := ⟨_, a_neg, hneg, rfl⟩
  have hbdd_all : BddBelow S_all := bddBelow_threefoldCostSet (f := f) hℓ
  have hlam_u : lam * threefoldU123 lam f ℓ = sInf S_all := by
    rw [threefoldU123_def, ← mul_assoc, mul_one_div_cancel hlam.ne', one_mul]
  rcases hzero with ⟨δ, hδ, hzero⟩
  rw [threefoldU123_def]
  congr 1
  refine le_antisymm (csInf_le_csInf hbdd_all hne_str hsub) ?_
  by_contra! hlt
  have hlt' : sInf S_all < min (sInf S_str) (sInf S_all + δ) := lt_min hlt (by linarith)
  rcases exists_lt_of_csInf_lt (hne_str.mono hsub) hlt' with ⟨_, ⟨a, ha, rfl⟩, hc⟩
  by_cases hall : ∀ i, f i 0 (a i) < 0
  · exact not_le_of_gt (hc.trans_le (min_le_left _ _))
      (csInf_le (hbdd_all.mono hsub) ⟨a, hall, rfl⟩)
  · push Not at hall
    rcases hall with ⟨i, hi_ge⟩
    have hi0 : f i 0 (a i) = 0 := le_antisymm ((mem_threefoldA0_iff.mp ha).1 i) hi_ge
    rcases threefoldWeight_eq_one_of_zero ha hi0 with ⟨hw1, hw0⟩
    have hsum : (∑ j : Fin 3, threefoldWeight f a j * ℓ j 0 (a j)) = ℓ i 0 (a i) := by
      rw [Finset.sum_eq_single i]
      · rw [hw1, one_mul]
      · intro j _ hji; rw [hw0 j hji, zero_mul]
      · intro hnot; exact (hnot (Finset.mem_univ i)).elim
    have hbound : sInf S_all + δ ≤ ℓ i 0 (a i) := hlam_u ▸ hzero i (a i) hi0
    linarith [hc.trans_le (min_le_right _ _)]

/-- When `threefoldU123 lam f ℓ` is strictly smaller than all three state-constraint values at `0`,
it coincides with the infimum over strictly negative velocity triples. -/
theorem threefoldU123_eq_inf_strict_of_lt_stateConstraint [TopologicalSpace A] [MeasurableSpace A]
    [OpensMeasurableSpace A] {lam : ℝ} (hlam : 0 < lam) {f ℓ : Fin 3 → ℝ → A → ℝ}
    (hf : ∀ i, IsBranchDynamics (f i)) (hℓ : ∀ i, IsBranchCost (ℓ i))
    (hctrl : ∀ i, IsBranchControllable (f i))
    (hlt : ∀ i : Fin 3, threefoldU123 lam f ℓ < stateConstraintValIci lam (f i) (ℓ i) (hf i) 0 0) :
    threefoldU123 lam f ℓ = (1 / lam) * sInf {c : ℝ | ∃ a : Fin 3 → A,
      (∀ i, f i 0 (a i) < 0) ∧ c = ∑ i : Fin 3, threefoldWeight f a i * ℓ i 0 (a i)} := by
  set M := min (stateConstraintValIci lam (f 0) (ℓ 0) (hf 0) 0 0)
    (min (stateConstraintValIci lam (f 1) (ℓ 1) (hf 1) 0 0)
      (stateConstraintValIci lam (f 2) (ℓ 2) (hf 2) 0 0))
  have hM_gt : threefoldU123 lam f ℓ < M := lt_min (hlt 0) (lt_min (hlt 1) (hlt 2))
  refine threefoldU123_eq_inf_strict hlam hℓ hctrl ⟨lam * (M - threefoldU123 lam f ℓ),
    mul_pos hlam (sub_pos.mpr hM_gt), fun i b hb0 ↦ ?_⟩
  have hMi : M ≤ stateConstraintValIci lam (f i) (ℓ i) (hf i) 0 0 := by
    rcases fin3_cases i with rfl | rfl | rfl
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  have hsc := stateConstraintValIci_le_of_zero_vel hlam (hf i) (hℓ i) hb0
  have hmul := mul_le_mul_of_nonneg_left (hMi.trans hsc) hlam.le
  rw [← mul_assoc, mul_one_div_cancel hlam.ne', one_mul] at hmul
  linarith

private lemma threefoldWeight_eq_div_of_ne (f : Fin 3 → ℝ → A → ℝ) (a : Fin 3 → A)
    {i j m : Fin 3} (hij : i ≠ j) (him : i ≠ m) (hjm : j ≠ m) :
    threefoldWeight f a m = (f i 0 (a i) * f j 0 (a j)) /
      (f i 0 (a i) * f m 0 (a m) + f j 0 (a j) * f m 0 (a m) + f i 0 (a i) * f j 0 (a j)) := by
  rcases fin3_cases i with rfl | rfl | rfl <;>
  rcases fin3_cases j with rfl | rfl | rfl <;>
  rcases fin3_cases m with rfl | rfl | rfl <;>
    first
    | exact (hij rfl).elim
    | exact (him rfl).elim
    | exact (hjm rfl).elim
    | (rw [threefoldWeight_zero]; congr 1 <;> ring)
    | (rw [threefoldWeight_one]; congr 1 <;> ring)
    | (rw [threefoldWeight_two]; congr 1 <;> ring)

private lemma remark_4_2_filter [TopologicalSpace A] {ι : Type*} {l : Filter ι} [l.NeBot]
    {f ℓ : Fin 3 → ℝ → A → ℝ} (hf : ∀ i, IsBranchDynamics (f i)) (hℓ : ∀ i, IsBranchCost (ℓ i))
    {a_net : ι → Fin 3 → A} {a_bar : Fin 3 → A}
    (hmem : ∀ k, a_net k ∈ threefoldA0 f)
    (htend : Tendsto a_net l (𝓝 a_bar)) (hnot : a_bar ∉ threefoldA0 f) :
    (∃ i j : Fin 3, i ≠ j ∧ f i 0 (a_bar i) = 0 ∧ f j 0 (a_bar j) = 0) ∧
      ∀ L : ℝ, Tendsto (fun k ↦ ∑ i : Fin 3, threefoldWeight f (a_net k) i * ℓ i 0 (a_net k i))
          l (𝓝 L) → ∃ i : Fin 3, f i 0 (a_bar i) = 0 ∧ ℓ i 0 (a_bar i) ≤ L := by
  have htend_i : ∀ i : Fin 3, Tendsto (fun k ↦ a_net k i) l (𝓝 (a_bar i)) :=
    fun i ↦ (continuous_apply i).continuousAt.tendsto.comp htend
  have hv_tend : ∀ i : Fin 3, Tendsto (fun k ↦ f i 0 (a_net k i)) l (𝓝 (f i 0 (a_bar i))) :=
    fun i ↦ ((hf i).continuous_right 0).continuousAt.tendsto.comp (htend_i i)
  have hℓ_tend : ∀ i : Fin 3, Tendsto (fun k ↦ ℓ i 0 (a_net k i)) l (𝓝 (ℓ i 0 (a_bar i))) :=
    fun i ↦ ((hℓ i).continuous_right 0).continuousAt.tendsto.comp (htend_i i)
  have hle_bar : ∀ i : Fin 3, f i 0 (a_bar i) ≤ 0 := fun i ↦
    le_of_tendsto (hv_tend i) (Eventually.of_forall fun k ↦ (mem_threefoldA0_iff.mp (hmem k)).1 i)
  have htwo_zero : ∃ i j : Fin 3, i ≠ j ∧ f i 0 (a_bar i) = 0 ∧ f j 0 (a_bar j) = 0 := by
    rw [mem_threefoldA0_iff] at hnot
    push Not at hnot
    rcases hnot hle_bar with ⟨i, j, hij, hi_nn, hj_nn⟩
    exact ⟨i, j, hij, le_antisymm (hle_bar i) hi_nn, le_antisymm (hle_bar j) hj_nn⟩
  refine ⟨htwo_zero, fun L hL ↦ ?_⟩
  have hweight_zero_of_neg : ∀ (i j m : Fin 3), i ≠ j → i ≠ m → j ≠ m →
      f i 0 (a_bar i) = 0 → f j 0 (a_bar j) = 0 → f m 0 (a_bar m) < 0 →
      Tendsto (fun k ↦ threefoldWeight f (a_net k) m) l (𝓝 0) := by
    intro i j m hij him hjm hi0 hj0 hm_neg
    have hvi : Tendsto (fun k ↦ f i 0 (a_net k i)) l (𝓝 0) := by
      have h := hv_tend i; rwa [hi0] at h
    have hvj : Tendsto (fun k ↦ f j 0 (a_net k j)) l (𝓝 0) := by
      have h := hv_tend j; rwa [hj0] at h
    have hev_m : ∀ᶠ k in l, f m 0 (a_net k m) < f m 0 (a_bar m) / 2 :=
      (hv_tend m).eventually (gt_mem_nhds (by linarith))
    have hlim_ratio : Tendsto (fun k ↦ (|f i 0 (a_net k i)| + |f j 0 (a_net k j)|) /
        (-f m 0 (a_bar m) / 2)) l (𝓝 0) := by
      have h0 : Tendsto (fun k ↦ |f i 0 (a_net k i)| + |f j 0 (a_net k j)|) l (𝓝 0) := by
        simpa using (hvi.abs).add (hvj.abs)
      simpa using h0.div_const (-f m 0 (a_bar m) / 2)
    refine squeeze_zero' (Eventually.of_forall fun k ↦ threefoldWeight_nonneg (hmem k) m) ?_
      hlim_ratio
    filter_upwards [hev_m] with k hmk
    have hlek := (mem_threefoldA0_iff.mp (hmem k)).1
    have hdenk := threefoldWeight_den_pos (hmem k)
    have h_abs_i : |f i 0 (a_net k i)| = -f i 0 (a_net k i) := abs_of_nonpos (hlek i)
    have h_abs_j : |f j 0 (a_net k j)| = -f j 0 (a_net k j) := abs_of_nonpos (hlek j)
    rw [threefoldWeight_eq_div_of_ne f (a_net k) hij him hjm, h_abs_i, h_abs_j]
    set x := -f i 0 (a_net k i)
    set y := -f j 0 (a_net k j)
    set z := -f m 0 (a_net k m)
    set c := -f m 0 (a_bar m) / 2
    have hx : 0 ≤ x := neg_nonneg.mpr (hlek i)
    have hy : 0 ≤ y := neg_nonneg.mpr (hlek j)
    have hc : 0 < c := by dsimp only [c]; linarith
    have hz : c < z := by dsimp only [c, z]; linarith
    have hnum_rw : f i 0 (a_net k i) * f j 0 (a_net k j) = x * y := by dsimp only [x, y]; ring
    have hden_rw : f i 0 (a_net k i) * f m 0 (a_net k m) + f j 0 (a_net k j) * f m 0 (a_net k m) +
        f i 0 (a_net k i) * f j 0 (a_net k j) = (x + y) * z + x * y := by dsimp only [x, y, z]; ring
    rw [hden_rw, hnum_rw]
    have hden_pos' : 0 < (x + y) * z + x * y := by
      rw [← hden_rw]
      rcases fin3_cases i with rfl | rfl | rfl <;>
      rcases fin3_cases j with rfl | rfl | rfl <;>
      rcases fin3_cases m with rfl | rfl | rfl <;>
        first | exact (hij rfl).elim | exact (him rfl).elim | exact (hjm rfl).elim | linarith
    rw [div_le_div_iff₀ hden_pos' hc]
    have hxy_le : x * y * c ≤ (x + y) * ((x + y) * z) := by
      have h1 : x * y ≤ (x + y) * (x + y) := by nlinarith
      nlinarith [mul_nonneg (add_nonneg hx hy) (add_nonneg hx hy)]
    nlinarith [mul_nonneg (add_nonneg hx hy) (mul_nonneg hx hy)]
  by_cases hall0 : ∀ i : Fin 3, f i 0 (a_bar i) = 0
  · set m := min (ℓ 0 0 (a_bar 0)) (min (ℓ 1 0 (a_bar 1)) (ℓ 2 0 (a_bar 2)))
    have h_low : Tendsto (fun k ↦ min (ℓ 0 0 (a_net k 0))
        (min (ℓ 1 0 (a_net k 1)) (ℓ 2 0 (a_net k 2)))) l (𝓝 m) :=
      (hℓ_tend 0).min ((hℓ_tend 1).min (hℓ_tend 2))
    have hm_le : m ≤ L := le_of_tendsto_of_tendsto h_low hL (Eventually.of_forall fun k ↦ by
      dsimp only; rw [Fin.sum_univ_three]
      have hw0 := threefoldWeight_nonneg (hmem k) 0
      have hw1 := threefoldWeight_nonneg (hmem k) 1
      have hw2 := threefoldWeight_nonneg (hmem k) 2
      have hsum := sum_threefoldWeight_eq_one (hmem k)
      set mk := min (ℓ 0 0 (a_net k 0)) (min (ℓ 1 0 (a_net k 1)) (ℓ 2 0 (a_net k 2)))
      have h0 : mk ≤ ℓ 0 0 (a_net k 0) := min_le_left _ _
      have h1 : mk ≤ ℓ 1 0 (a_net k 1) := (min_le_right _ _).trans (min_le_left _ _)
      have h2 : mk ≤ ℓ 2 0 (a_net k 2) := (min_le_right _ _).trans (min_le_right _ _)
      calc mk = (threefoldWeight f (a_net k) 0 + threefoldWeight f (a_net k) 1 +
            threefoldWeight f (a_net k) 2) * mk := by rw [hsum, one_mul]
        _ ≤ threefoldWeight f (a_net k) 0 * ℓ 0 0 (a_net k 0) +
            threefoldWeight f (a_net k) 1 * ℓ 1 0 (a_net k 1) +
            threefoldWeight f (a_net k) 2 * ℓ 2 0 (a_net k 2) := by nlinarith)
    rcases min_cases (ℓ 0 0 (a_bar 0)) (min (ℓ 1 0 (a_bar 1)) (ℓ 2 0 (a_bar 2))) with
      ⟨hm0, _⟩ | ⟨hm12, _⟩
    · exact ⟨0, hall0 0, hm0 ▸ hm_le⟩
    · rcases min_cases (ℓ 1 0 (a_bar 1)) (ℓ 2 0 (a_bar 2)) with ⟨hm1, _⟩ | ⟨hm2, _⟩
      · exact ⟨1, hall0 1, hm1 ▸ hm12 ▸ hm_le⟩
      · exact ⟨2, hall0 2, hm2 ▸ hm12 ▸ hm_le⟩
  · push Not at hall0
    rcases hall0 with ⟨m, hm_ne⟩
    have hm_neg : f m 0 (a_bar m) < 0 := lt_of_le_of_ne (hle_bar m) hm_ne
    rcases htwo_zero with ⟨i, j, hij, hi0, hj0⟩
    have him : i ≠ m := fun h ↦ hm_ne (h ▸ hi0)
    have hjm : j ≠ m := fun h ↦ hm_ne (h ▸ hj0)
    have hwm_zero := hweight_zero_of_neg i j m hij him hjm hi0 hj0 hm_neg
    have hw_sum_ij : ∀ k, threefoldWeight f (a_net k) i + threefoldWeight f (a_net k) j =
        1 - threefoldWeight f (a_net k) m := fun k ↦ by
      have hsum := sum_threefoldWeight_eq_one (hmem k)
      rcases fin3_cases i with rfl | rfl | rfl <;>
      rcases fin3_cases j with rfl | rfl | rfl <;>
      rcases fin3_cases m with rfl | rfl | rfl <;>
        first | exact (hij rfl).elim | exact (him rfl).elim | exact (hjm rfl).elim | linarith
    have hsum_split : ∀ k, (∑ r : Fin 3, threefoldWeight f (a_net k) r * ℓ r 0 (a_net k r)) =
        threefoldWeight f (a_net k) i * ℓ i 0 (a_net k i) +
        threefoldWeight f (a_net k) j * ℓ j 0 (a_net k j) +
        threefoldWeight f (a_net k) m * ℓ m 0 (a_net k m) := fun k ↦ by
      rw [Fin.sum_univ_three]
      rcases fin3_cases i with rfl | rfl | rfl <;>
      rcases fin3_cases j with rfl | rfl | rfl <;>
      rcases fin3_cases m with rfl | rfl | rfl <;>
        first | exact (hij rfl).elim | exact (him rfl).elim | exact (hjm rfl).elim | ring
    have hlow_tend : Tendsto (fun k ↦ (1 - threefoldWeight f (a_net k) m) *
        min (ℓ i 0 (a_net k i)) (ℓ j 0 (a_net k j))) l
        (𝓝 (min (ℓ i 0 (a_bar i)) (ℓ j 0 (a_bar j)))) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hwm_zero).mul
        ((hℓ_tend i).min (hℓ_tend j))
    have hmin_le : min (ℓ i 0 (a_bar i)) (ℓ j 0 (a_bar j)) ≤ L :=
      le_of_tendsto_of_tendsto hlow_tend hL (Eventually.of_forall fun k ↦ by
        dsimp only; rw [hsum_split k, ← hw_sum_ij k]
        have hwi := threefoldWeight_nonneg (hmem k) i
        have hwj := threefoldWeight_nonneg (hmem k) j
        have hwm := threefoldWeight_nonneg (hmem k) m
        have hℓm := (hℓ m).nonneg 0 (a_net k m)
        nlinarith [min_le_left (ℓ i 0 (a_net k i)) (ℓ j 0 (a_net k j)),
          min_le_right (ℓ i 0 (a_net k i)) (ℓ j 0 (a_net k j))])
    rcases min_cases (ℓ i 0 (a_bar i)) (ℓ j 0 (a_bar j)) with ⟨heq, _⟩ | ⟨heq, _⟩
    · exact ⟨i, hi0, heq ▸ hmin_le⟩
    · exact ⟨j, hj0, heq ▸ hmin_le⟩

/-- If a sequence `a_seq k ∈ threefoldA0 f` converges to a boundary limit `a_bar ∉ threefoldA0 f`,
then at least two branch velocities vanish at `a_bar`, and any limit `L` of the weighted running
costs is bounded below by `ℓ i 0 (a_bar i)` for some branch `i` with `f i 0 (a_bar i) = 0`. -/
theorem remark_4_2_minimizing_seq [TopologicalSpace A] {f ℓ : Fin 3 → ℝ → A → ℝ}
    (hf : ∀ i, IsBranchDynamics (f i)) (hℓ : ∀ i, IsBranchCost (ℓ i))
    {a_seq : ℕ → Fin 3 → A} {a_bar : Fin 3 → A}
    (hmem : ∀ k, a_seq k ∈ threefoldA0 f)
    (htend : Tendsto a_seq atTop (𝓝 a_bar)) (hnot : a_bar ∉ threefoldA0 f) :
    (∃ i j : Fin 3, i ≠ j ∧ f i 0 (a_bar i) = 0 ∧ f j 0 (a_bar j) = 0) ∧
      ∀ L : ℝ, Tendsto (fun k ↦ ∑ i : Fin 3, threefoldWeight f (a_seq k) i * ℓ i 0 (a_seq k i))
          atTop (𝓝 L) → ∃ i : Fin 3, f i 0 (a_bar i) = 0 ∧ ℓ i 0 (a_bar i) ≤ L :=
  remark_4_2_filter hf hℓ hmem htend hnot

/-- On a compact control space `A`, if every zero-velocity control on every branch has running cost
strictly above `lam * threefoldU123 lam f ℓ`, then `threefoldU123 lam f ℓ` is attained at a strictly
negative velocity triple `a : Fin 3 → A`. -/
theorem exists_strict_minimizer_threefoldU123 [TopologicalSpace A] [CompactSpace A]
    {lam : ℝ} (hlam : 0 < lam) {f ℓ : Fin 3 → ℝ → A → ℝ}
    (hf : ∀ i, IsBranchDynamics (f i)) (hℓ : ∀ i, IsBranchCost (ℓ i))
    (hctrl : ∀ i, IsBranchControllable (f i))
    (hzero : ∀ (i : Fin 3) (b : A), f i 0 b = 0 → lam * threefoldU123 lam f ℓ < ℓ i 0 b) :
    ∃ a : Fin 3 → A, (∀ i, f i 0 (a i) < 0) ∧
      threefoldU123 lam f ℓ = (1 / lam) * ∑ i : Fin 3, threefoldWeight f a i * ℓ i 0 (a i) := by
  let S := {c : ℝ | ∃ a ∈ threefoldA0 f,
    c = ∑ i : Fin 3, threefoldWeight f a i * ℓ i 0 (a i)}
  have hne : S.Nonempty := by
    rcases nonempty_threefoldA0 hctrl with ⟨a₀, ha₀⟩; exact ⟨_, a₀, ha₀, rfl⟩
  have hbdd : BddBelow S := bddBelow_threefoldCostSet hℓ
  have hlam_u : lam * threefoldU123 lam f ℓ = sInf S := by
    rw [threefoldU123_def, ← mul_assoc, mul_one_div_cancel hlam.ne', one_mul]
  have hex : ∀ n : ℕ, ∃ a ∈ threefoldA0 f,
      (∑ i : Fin 3, threefoldWeight f a i * ℓ i 0 (a i)) < sInf S + 1 / ((n : ℝ) + 1) := fun n ↦ by
    have hlt : sInf S < sInf S + 1 / ((n : ℝ) + 1) := by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    rcases exists_lt_of_csInf_lt hne hlt with ⟨_, ⟨a, ha, rfl⟩, hc⟩
    exact ⟨a, ha, hc⟩
  choose a_seq ha_seq hcost_lt using hex
  have hcost_tend_atTop : Tendsto
      (fun k ↦ ∑ i : Fin 3, threefoldWeight f (a_seq k) i * ℓ i 0 (a_seq k i))
      atTop (𝓝 (sInf S)) := by
    have hhi : Tendsto (fun k : ℕ ↦ sInf S + 1 / ((k : ℝ) + 1)) atTop (𝓝 (sInf S)) := by
      have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.add h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hhi
      (fun k ↦ csInf_le hbdd ⟨a_seq k, ha_seq k, rfl⟩)
      (fun k ↦ (hcost_lt k).le)
  rcases (isCompact_univ : IsCompact (univ : Set (Fin 3 → A))).exists_clusterPt
      (f := Filter.map a_seq atTop)
      (Filter.le_principal_iff.mpr Filter.univ_mem) with
    ⟨a_bar, _, hclust⟩
  let l : Filter ℕ := Filter.comap a_seq (𝓝 a_bar) ⊓ atTop
  have hl_neBot : l.NeBot := Filter.neBot_inf_comap_iff_map'.mpr hclust.neBot
  have hsub_tend : Tendsto a_seq l (𝓝 a_bar) :=
    Filter.tendsto_comap.mono_left inf_le_left
  have hb_cost_tend : Tendsto
      (fun k ↦ ∑ i : Fin 3, threefoldWeight f (a_seq k) i * ℓ i 0 (a_seq k i))
      l (𝓝 (sInf S)) :=
    hcost_tend_atTop.mono_left inf_le_right
  have hbar_mem : a_bar ∈ threefoldA0 f := by
    by_contra hnot
    rcases (@remark_4_2_filter A _ ℕ l hl_neBot f ℓ hf hℓ a_seq a_bar
        ha_seq hsub_tend hnot).2 (sInf S) hb_cost_tend with ⟨i, hi0, hle⟩
    linarith [hzero i (a_bar i) hi0, hlam_u]
  have hcont_w : ∀ i : Fin 3,
      Tendsto (fun k ↦ threefoldWeight f (a_seq k) i) l (𝓝 (threefoldWeight f a_bar i)) := by
    have hv : ∀ j : Fin 3, Tendsto (fun k ↦ f j 0 (a_seq k j)) l (𝓝 (f j 0 (a_bar j))) :=
      fun j ↦ ((hf j).continuous_right 0).continuousAt.tendsto.comp
        ((continuous_apply j).continuousAt.tendsto.comp hsub_tend)
    have hden_ne := (threefoldWeight_den_pos hbar_mem).ne'
    have hden_t : Tendsto (fun k ↦ f 1 0 (a_seq k 1) * f 2 0 (a_seq k 2) +
        f 0 0 (a_seq k 0) * f 2 0 (a_seq k 2) + f 0 0 (a_seq k 0) * f 1 0 (a_seq k 1))
        l (𝓝 (f 1 0 (a_bar 1) * f 2 0 (a_bar 2) + f 0 0 (a_bar 0) * f 2 0 (a_bar 2) +
          f 0 0 (a_bar 0) * f 1 0 (a_bar 1))) :=
      (((hv 1).mul (hv 2)).add ((hv 0).mul (hv 2))).add ((hv 0).mul (hv 1))
    intro i; rcases fin3_cases i with rfl | rfl | rfl
    · rw [threefoldWeight_zero]
      exact (((hv 1).mul (hv 2)).div hden_t hden_ne).congr
        fun k ↦ (threefoldWeight_zero f (a_seq k)).symm
    · rw [threefoldWeight_one]
      exact (((hv 0).mul (hv 2)).div hden_t hden_ne).congr
        fun k ↦ (threefoldWeight_one f (a_seq k)).symm
    · rw [threefoldWeight_two]
      exact (((hv 0).mul (hv 1)).div hden_t hden_ne).congr
        fun k ↦ (threefoldWeight_two f (a_seq k)).symm
  have hcost_bar : (∑ i : Fin 3, threefoldWeight f a_bar i * ℓ i 0 (a_bar i)) = sInf S := by
    have hterm : ∀ i : Fin 3, Tendsto (fun k ↦ threefoldWeight f (a_seq k) i * ℓ i 0 (a_seq k i))
        l (𝓝 (threefoldWeight f a_bar i * ℓ i 0 (a_bar i))) := fun i ↦
      (hcont_w i).mul (((hℓ i).continuous_right 0).continuousAt.tendsto.comp
        ((continuous_apply i).continuousAt.tendsto.comp hsub_tend))
    have ht : Tendsto (fun k ↦ ∑ i : Fin 3, threefoldWeight f (a_seq k) i * ℓ i 0 (a_seq k i))
        l (𝓝 (∑ i : Fin 3, threefoldWeight f a_bar i * ℓ i 0 (a_bar i))) := by
      rw [Fin.sum_univ_three]
      exact (((hterm 0).add (hterm 1)).add (hterm 2)).congr fun k ↦ (Fin.sum_univ_three _).symm
    exact @tendsto_nhds_unique _ _ _ _ _ _ _ _ hl_neBot ht hb_cost_tend
  have hstrict : ∀ i : Fin 3, f i 0 (a_bar i) < 0 := fun i ↦ by
    refine lt_of_le_of_ne ((mem_threefoldA0_iff.mp hbar_mem).1 i) fun hi0 ↦ ?_
    rcases threefoldWeight_eq_one_of_zero hbar_mem hi0 with ⟨hw1, hw0⟩
    have hsum : (∑ j : Fin 3, threefoldWeight f a_bar j * ℓ j 0 (a_bar j)) = ℓ i 0 (a_bar i) := by
      rw [Finset.sum_eq_single i]
      · rw [hw1, one_mul]
      · intro j _ hji; rw [hw0 j hji, zero_mul]
      · intro hnot; exact (hnot (Finset.mem_univ i)).elim
    linarith [hzero i (a_bar i) hi0, hlam_u, hcost_bar, hsum]
  exact ⟨a_bar, hstrict, by rw [threefoldU123_def, hcost_bar]⟩

end ThreefoldWeightsAndA0

/-! ### Section 2: Threefold Auxiliary Function `threefoldBarVal` -/

section ThreefoldBarVal

variable {A : Type*}

/-- Constant-velocity threefold auxiliary function `\bar{V}(x, i)`: explicit integral evaluation
along the branch-`i` trajectory with constant velocity `f i 0 (a i)` and constant running cost
`ℓ i 0 (a i)` hitting `0` with terminal value `u₀`. -/
def threefoldBarVal (lam : ℝ) (f ℓ : Fin 3 → ℝ → A → ℝ) (a : Fin 3 → A) (u₀ : ℝ)
    (i : Fin 3) (x : ℝ) : ℝ :=
  ((1 - Real.exp (-lam * x / (-f i 0 (a i)))) / lam) * ℓ i 0 (a i) +
    Real.exp (-lam * x / (-f i 0 (a i))) * u₀

theorem threefoldBarVal_def (lam : ℝ) (f ℓ : Fin 3 → ℝ → A → ℝ) (a : Fin 3 → A) (u₀ : ℝ)
    (i : Fin 3) (x : ℝ) :
    threefoldBarVal lam f ℓ a u₀ i x =
      ((1 - Real.exp (-lam * x / (-f i 0 (a i)))) / lam) * ℓ i 0 (a i) +
        Real.exp (-lam * x / (-f i 0 (a i))) * u₀ := by
  rw [threefoldBarVal]

@[simp, grind =]
theorem threefoldBarVal_zero (lam : ℝ) (f ℓ : Fin 3 → ℝ → A → ℝ) (a : Fin 3 → A) (u₀ : ℝ)
    (i : Fin 3) : threefoldBarVal lam f ℓ a u₀ i 0 = u₀ := by
  simp [threefoldBarVal_def]

/-- Exact integral representation of `threefoldBarVal` for `0 < lam`. -/
theorem threefoldBarVal_eq_integral {lam : ℝ} (hlam : 0 < lam)
    (f ℓ : Fin 3 → ℝ → A → ℝ) (a : Fin 3 → A) (u₀ : ℝ) (i : Fin 3) (x : ℝ) :
    threefoldBarVal lam f ℓ a u₀ i x =
      (∫ t in (0 : ℝ)..(x / (-f i 0 (a i))), Real.exp (-lam * t) * ℓ i 0 (a i)) +
        Real.exp (-lam * x / (-f i 0 (a i))) * u₀ := by
  set T := x / (-f i 0 (a i))
  have harg : -lam * x / (-f i 0 (a i)) = -lam * T := by dsimp only [T]; ring
  rw [threefoldBarVal_def, harg]
  congr 1
  have hd : ∀ t ∈ uIcc (0 : ℝ) T,
      HasDerivAt (fun s ↦ (-Real.exp (-lam * s) / lam) * ℓ i 0 (a i))
        (Real.exp (-lam * t) * ℓ i 0 (a i)) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun s ↦ (-Real.exp (-lam * s) / lam) * ℓ i 0 (a i))
        (-(Real.exp (-lam * t) * (-lam)) / lam * ℓ i 0 (a i)) t := by
      simpa using ((((hasDerivAt_id t).const_mul (-lam)).exp.neg).div_const lam).mul_const
        (ℓ i 0 (a i))
    have hval : -(Real.exp (-lam * t) * (-lam)) / lam * ℓ i 0 (a i) =
        Real.exp (-lam * t) * ℓ i 0 (a i) := by
      field_simp [hlam.ne']
    rwa [hval] at h1
  have hint : IntervalIntegrable (fun s ↦ Real.exp (-lam * s) * ℓ i 0 (a i)) volume 0 T :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      continuous_const).intervalIntegrable 0 T
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  simp only [mul_zero, Real.exp_zero]; field_simp [hlam.ne']; ring

/-- Exact `HasDerivAt` formula for `threefoldBarVal lam f ℓ a u₀ i` at every `x : ℝ`. -/
theorem hasDerivAt_threefoldBarVal {lam : ℝ} (hlam : 0 < lam)
    (f ℓ : Fin 3 → ℝ → A → ℝ) (a : Fin 3 → A) (u₀ : ℝ) {i : Fin 3}
    (hf_neg : f i 0 (a i) < 0) (x : ℝ) :
    HasDerivAt (threefoldBarVal lam f ℓ a u₀ i)
      (((ℓ i 0 (a i) - lam * u₀) / (-f i 0 (a i))) *
        Real.exp (-lam * x / (-f i 0 (a i)))) x := by
  set v := -f i 0 (a i)
  have hv : 0 < v := neg_pos.mpr hf_neg
  have hlin : HasDerivAt (fun y : ℝ ↦ -lam * y / v) (-lam / v) x := by
    simpa using (((hasDerivAt_id x).const_mul (-lam)).div_const v)
  have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (-lam * y / v))
      (Real.exp (-lam * x / v) * (-lam / v)) x := hlin.exp
  have h1 : HasDerivAt (fun y : ℝ ↦ ((1 - Real.exp (-lam * y / v)) / lam) * ℓ i 0 (a i) +
      Real.exp (-lam * y / v) * u₀)
      ((-(Real.exp (-lam * x / v) * (-lam / v)) / lam) * ℓ i 0 (a i) +
        (Real.exp (-lam * x / v) * (-lam / v)) * u₀) x :=
    (((hexp.const_sub 1).div_const lam).mul_const (ℓ i 0 (a i))).add (hexp.mul_const u₀)
  have heq : threefoldBarVal lam f ℓ a u₀ i =
      fun y ↦ ((1 - Real.exp (-lam * y / v)) / lam) * ℓ i 0 (a i) +
        Real.exp (-lam * y / v) * u₀ :=
    funext fun y ↦ threefoldBarVal_def lam f ℓ a u₀ i y
  rw [heq]
  have hval : (-(Real.exp (-lam * x / v) * (-lam / v)) / lam) * ℓ i 0 (a i) +
      (Real.exp (-lam * x / v) * (-lam / v)) * u₀ =
      ((ℓ i 0 (a i) - lam * u₀) / v) * Real.exp (-lam * x / v) := by
    field_simp [hlam.ne', hv.ne']; ring
  rwa [hval] at h1

/-- Closed-form `deriv` formula for `threefoldBarVal lam f ℓ a u₀ i` at every `x : ℝ`. -/
theorem deriv_threefoldBarVal {lam : ℝ} (hlam : 0 < lam)
    (f ℓ : Fin 3 → ℝ → A → ℝ) (a : Fin 3 → A) (u₀ : ℝ) {i : Fin 3}
    (hf_neg : f i 0 (a i) < 0) (x : ℝ) :
    deriv (threefoldBarVal lam f ℓ a u₀ i) x =
      ((ℓ i 0 (a i) - lam * u₀) / (-f i 0 (a i))) *
        Real.exp (-lam * x / (-f i 0 (a i))) :=
  (hasDerivAt_threefoldBarVal hlam f ℓ a u₀ hf_neg x).deriv

/-- Smoothness (`C^1`) of `threefoldBarVal lam f ℓ a u₀ i` on `ℝ`. -/
theorem contDiff_threefoldBarVal (lam : ℝ) (f ℓ : Fin 3 → ℝ → A → ℝ) (a : Fin 3 → A) (u₀ : ℝ)
    (i : Fin 3) : ContDiff ℝ 1 (threefoldBarVal lam f ℓ a u₀ i) := by
  have heq : threefoldBarVal lam f ℓ a u₀ i = fun x ↦
      ((1 - Real.exp (-lam * x / (-f i 0 (a i)))) / lam) * ℓ i 0 (a i) +
        Real.exp (-lam * x / (-f i 0 (a i))) * u₀ :=
    funext fun x ↦ threefoldBarVal_def lam f ℓ a u₀ i x
  rw [heq]
  have hcd_exp : ContDiff ℝ 1 (fun x : ℝ ↦ Real.exp (-lam * x / (-f i 0 (a i)))) :=
    Real.contDiff_exp.comp ((contDiff_const.mul contDiff_id).div_const _)
  exact (((contDiff_const.sub hcd_exp).div_const lam).mul contDiff_const).add
    (hcd_exp.mul contDiff_const)

/-- Exact Kirchhoff derivative-sum cancellation at `0` for `threefoldBarVal` when `u₀` equals the
weighted cost `(1 / lam) * ∑ i, threefoldWeight f a i * ℓ i 0 (a i)`. -/
theorem sum_deriv_threefoldBarVal_zero {lam : ℝ} (hlam : 0 < lam)
    {f ℓ : Fin 3 → ℝ → A → ℝ} {a : Fin 3 → A} {u₀ : ℝ}
    (hneg : ∀ i, f i 0 (a i) < 0)
    (hu₀ : lam * u₀ = ∑ i : Fin 3, threefoldWeight f a i * ℓ i 0 (a i)) :
    deriv (threefoldBarVal lam f ℓ a u₀ 0) 0 + deriv (threefoldBarVal lam f ℓ a u₀ 1) 0 +
      deriv (threefoldBarVal lam f ℓ a u₀ 2) 0 = 0 := by
  rw [deriv_threefoldBarVal hlam f ℓ a u₀ (hneg 0) 0,
    deriv_threefoldBarVal hlam f ℓ a u₀ (hneg 1) 0,
    deriv_threefoldBarVal hlam f ℓ a u₀ (hneg 2) 0]
  simp only [mul_zero, zero_div, Real.exp_zero, mul_one]
  rw [Fin.sum_univ_three, threefoldWeight_eq_inv_ratio hneg 0, threefoldWeight_eq_inv_ratio hneg 1,
    threefoldWeight_eq_inv_ratio hneg 2] at hu₀
  set v0 := -f 0 0 (a 0)
  set v1 := -f 1 0 (a 1)
  set v2 := -f 2 0 (a 2)
  have hv0 : 0 < v0 := neg_pos.mpr (hneg 0)
  have hv1 : 0 < v1 := neg_pos.mpr (hneg 1)
  have hv2 : 0 < v2 := neg_pos.mpr (hneg 2)
  have hS : 0 < 1 / v0 + 1 / v1 + 1 / v2 := by positivity
  have hmul : (1 / v0 + 1 / v1 + 1 / v2) * (lam * u₀) =
      ℓ 0 0 (a 0) / v0 + ℓ 1 0 (a 1) / v1 + ℓ 2 0 (a 2) / v2 := by
    rw [hu₀]; field_simp [hv0.ne', hv1.ne', hv2.ne', hS.ne']
  have hsplit : (ℓ 0 0 (a 0) - lam * u₀) / v0 + (ℓ 1 0 (a 1) - lam * u₀) / v1 +
      (ℓ 2 0 (a 2) - lam * u₀) / v2 =
      (ℓ 0 0 (a 0) / v0 + ℓ 1 0 (a 1) / v1 + ℓ 2 0 (a 2) / v2) -
        (1 / v0 + 1 / v1 + 1 / v2) * (lam * u₀) := by
    field_simp [hv0.ne', hv1.ne', hv2.ne']; ring
  linarith

/-- Gluing the three branches of `threefoldBarVal` on `ThreeStar` yields an admissible Kirchhoff
test function. -/
theorem isKirchhoffTestFun_threefoldBarVal {lam : ℝ} (hlam : 0 < lam)
    {f ℓ : Fin 3 → ℝ → A → ℝ} {a : Fin 3 → A} {u₀ : ℝ}
    (hneg : ∀ i, f i 0 (a i) < 0)
    (hu₀ : lam * u₀ = ∑ i : Fin 3, threefoldWeight f a i * ℓ i 0 (a i)) :
    IsKirchhoffTestFun (mkThreeStarFun (fun i x ↦ threefoldBarVal lam f ℓ a u₀ i x)) := by
  have hg01 : threefoldBarVal lam f ℓ a u₀ 0 0 = threefoldBarVal lam f ℓ a u₀ 1 0 := by simp
  have hg12 : threefoldBarVal lam f ℓ a u₀ 1 0 = threefoldBarVal lam f ℓ a u₀ 2 0 := by simp
  have hcd : ∀ i, ContDiff ℝ 1 (threefoldBarVal lam f ℓ a u₀ i) :=
    fun i ↦ contDiff_threefoldBarVal lam f ℓ a u₀ i
  have htf : IsThreefoldTestFun (mkThreeStarFun (fun i x ↦ threefoldBarVal lam f ℓ a u₀ i x)) :=
    isThreefoldTestFun_mkThreeStarFun hg01 hg12 hcd
  have hderiv : ∀ i : Fin 3,
      branchRightDeriv (mkThreeStarFun (fun j x ↦ threefoldBarVal lam f ℓ a u₀ j x)) i 0 =
        deriv (threefoldBarVal lam f ℓ a u₀ i) 0 := fun i ↦
    branchRightDeriv_eq_deriv (hcd i)
      (fun _ hx ↦ mkThreeStarFun_branchPt_of_nonneg hg01 hg12 i hx) 0 le_rfl
  rw [isKirchhoffTestFun_iff]
  exact ⟨htf, by
    rw [hderiv 0, hderiv 1, hderiv 2]
    exact sum_deriv_threefoldBarVal_zero hlam hneg hu₀⟩

/-- Exact constant-coefficient ODE identity satisfied by `threefoldBarVal` for all `x : ℝ`. -/
theorem threefoldBarVal_ode_eq_zero {lam : ℝ} (hlam : 0 < lam)
    (f ℓ : Fin 3 → ℝ → A → ℝ) (a : Fin 3 → A) (u₀ : ℝ) {i : Fin 3}
    (hf_neg : f i 0 (a i) < 0) (x : ℝ) :
    lam * threefoldBarVal lam f ℓ a u₀ i x -
      f i 0 (a i) * deriv (threefoldBarVal lam f ℓ a u₀ i) x - ℓ i 0 (a i) = 0 := by
  rw [threefoldBarVal_def, deriv_threefoldBarVal hlam f ℓ a u₀ hf_neg x]
  set v := -f i 0 (a i)
  have hv : 0 < v := neg_pos.mpr hf_neg
  have hf_eq : f i 0 (a i) = -v := by dsimp only [v]; ring
  rw [hf_eq]
  field_simp [hlam.ne', hv.ne']; ring

/-- Approximate supersolution bound for `threefoldBarVal` on `[0, r]`, both for the fixed control
`a i` and for `branchHamiltonian`. -/
theorem threefoldBarVal_supersol_approx [TopologicalSpace A] {lam : ℝ} (hlam : 0 < lam)
    {f ℓ : Fin 3 → ℝ → A → ℝ} (hf : ∀ i, IsBranchDynamics (f i)) (hℓ : ∀ i, IsBranchCost (ℓ i))
    {a : Fin 3 → A} (hneg : ∀ i, f i 0 (a i) < 0) (u₀ : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ r > 0, ∀ i : Fin 3, ∀ x ∈ Set.Icc 0 r,
      -η ≤ lam * threefoldBarVal lam f ℓ a u₀ i x -
          f i x (a i) * deriv (threefoldBarVal lam f ℓ a u₀ i) x - ℓ i x (a i) ∧
      -η ≤ lam * threefoldBarVal lam f ℓ a u₀ i x +
          branchHamiltonian (f i) (ℓ i) x (deriv (threefoldBarVal lam f ℓ a u₀ i) x) := by
  let err : Fin 3 → ℝ → ℝ := fun i x ↦
    -(f i x (a i) - f i 0 (a i)) * deriv (threefoldBarVal lam f ℓ a u₀ i) x -
      (ℓ i x (a i) - ℓ i 0 (a i))
  have herr_cont : ∀ i : Fin 3, Continuous (err i) := fun i ↦ by
    have hfc : Continuous (fun x ↦ f i x (a i)) :=
      (hf i).continuous_uncurry.comp (continuous_id.prodMk continuous_const)
    have hℓc : Continuous (fun x ↦ ℓ i x (a i)) :=
      (hℓ i).continuous_uncurry.comp (continuous_id.prodMk continuous_const)
    have hdc : Continuous (deriv (threefoldBarVal lam f ℓ a u₀ i)) :=
      (contDiff_threefoldBarVal lam f ℓ a u₀ i).continuous_deriv_one
    exact ((hfc.sub continuous_const).neg.mul hdc).sub (hℓc.sub continuous_const)
  have herr_zero : ∀ i : Fin 3, err i 0 = 0 := fun i ↦ by simp [err]
  have hr_i : ∀ i : Fin 3, ∃ r > 0, ∀ x ∈ Set.Icc 0 r, -η ≤ err i x := fun i ↦ by
    have ht : Tendsto (err i) (𝓝 0) (𝓝 0) := by
      have h := ((herr_cont i).continuousAt (x := 0)).tendsto
      rwa [herr_zero i] at h
    rcases Metric.tendsto_nhds_nhds.mp ht η hη with ⟨r, hr, hball⟩
    refine ⟨r / 2, by linarith, fun x hx ↦ ?_⟩
    have hd : dist x 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hx.1]; linarith [hx.2]
    have hlt := hball hd
    rw [Real.dist_eq, sub_zero] at hlt
    linarith [(abs_lt.mp hlt).1]
  choose ri hri_pos hri using hr_i
  refine ⟨min (ri 0) (min (ri 1) (ri 2)), lt_min (hri_pos 0) (lt_min (hri_pos 1) (hri_pos 2)),
    fun i x hx ↦ ?_⟩
  have hxi : x ∈ Set.Icc 0 (ri i) := ⟨hx.1, hx.2.trans (by
    rcases fin3_cases i with rfl | rfl | rfl
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _))⟩
  have hode := threefoldBarVal_ode_eq_zero hlam f ℓ a u₀ (hneg i) x
  have h1 : -η ≤ lam * threefoldBarVal lam f ℓ a u₀ i x -
      f i x (a i) * deriv (threefoldBarVal lam f ℓ a u₀ i) x - ℓ i x (a i) := by
    have hident : lam * threefoldBarVal lam f ℓ a u₀ i x -
        f i x (a i) * deriv (threefoldBarVal lam f ℓ a u₀ i) x - ℓ i x (a i) =
        (lam * threefoldBarVal lam f ℓ a u₀ i x -
          f i 0 (a i) * deriv (threefoldBarVal lam f ℓ a u₀ i) x - ℓ i 0 (a i)) + err i x := by
      dsimp only [err]; ring
    rw [hident, hode, zero_add]
    exact hri i x hxi
  have hH := le_branchHamiltonian (hf i) (hℓ i) x (deriv (threefoldBarVal lam f ℓ a u₀ i) x) (a i)
  exact ⟨h1, by linarith⟩

end ThreefoldBarVal

/-! ### Section 3: Non-Uniform Convexification Sets and Pairwise Domination -/

section NonUniformConvexification

variable {A : Type*}

/-- Admissible control pairs for pairwise speed-proportion convexification between branches `i` and
`j`: `f i 0 p.1 ≤ 0`, `f j 0 p.2 ≤ 0`, with at least one strictly negative. -/
def threefoldPairA0 (f : Fin 3 → ℝ → A → ℝ) (i j : Fin 3) : Set (A × A) :=
  {p | f i 0 p.1 ≤ 0 ∧ f j 0 p.2 ≤ 0 ∧ (f i 0 p.1 < 0 ∨ f j 0 p.2 < 0)}

theorem threefoldPairA0_def (f : Fin 3 → ℝ → A → ℝ) (i j : Fin 3) :
    threefoldPairA0 f i j =
      {p | f i 0 p.1 ≤ 0 ∧ f j 0 p.2 ≤ 0 ∧ (f i 0 p.1 < 0 ∨ f j 0 p.2 < 0)} := by
  rw [threefoldPairA0]

@[grind =]
theorem mem_threefoldPairA0_iff {f : Fin 3 → ℝ → A → ℝ} {i j : Fin 3} {p : A × A} :
    p ∈ threefoldPairA0 f i j ↔
      f i 0 p.1 ≤ 0 ∧ f j 0 p.2 ≤ 0 ∧ (f i 0 p.1 < 0 ∨ f j 0 p.2 < 0) := by
  rw [threefoldPairA0_def]; rfl

/-- Speed-proportion weight on branch `i` when switching between branches `i` and `j`. -/
def threefoldPairWeight (f : Fin 3 → ℝ → A → ℝ) (i j : Fin 3) (aᵢ aⱼ : A) : ℝ :=
  (-f j 0 aⱼ) / (-f i 0 aᵢ + -f j 0 aⱼ)

theorem threefoldPairWeight_def (f : Fin 3 → ℝ → A → ℝ) (i j : Fin 3) (aᵢ aⱼ : A) :
    threefoldPairWeight f i j aᵢ aⱼ = (-f j 0 aⱼ) / (-f i 0 aᵢ + -f j 0 aⱼ) := by
  rw [threefoldPairWeight]

/-- Nonnegativity of `threefoldPairWeight` for admissible pairs `p ∈ threefoldPairA0 f i j`. -/
theorem threefoldPairWeight_nonneg {f : Fin 3 → ℝ → A → ℝ} {i j : Fin 3} {p : A × A}
    (hp : p ∈ threefoldPairA0 f i j) : 0 ≤ threefoldPairWeight f i j p.1 p.2 := by
  rcases mem_threefoldPairA0_iff.mp hp with ⟨h1, h2, hlt⟩
  rw [threefoldPairWeight_def]
  exact div_nonneg (by linarith) (by rcases hlt with h | h <;> linarith)

/-- Upper bound `threefoldPairWeight f i j p.1 p.2 ≤ 1` for `p ∈ threefoldPairA0 f i j`. -/
theorem threefoldPairWeight_le_one {f : Fin 3 → ℝ → A → ℝ} {i j : Fin 3} {p : A × A}
    (hp : p ∈ threefoldPairA0 f i j) : threefoldPairWeight f i j p.1 p.2 ≤ 1 := by
  rcases mem_threefoldPairA0_iff.mp hp with ⟨h1, h2, hlt⟩
  have hden : 0 < -f i 0 p.1 + -f j 0 p.2 := by rcases hlt with h | h <;> linarith
  rw [threefoldPairWeight_def, div_le_one hden]; linarith

/-- Complementary symmetry `1 - threefoldPairWeight f i j p.1 p.2 =
threefoldPairWeight f j i p.2 p.1` for `p ∈ threefoldPairA0 f i j`. -/
theorem one_sub_threefoldPairWeight {f : Fin 3 → ℝ → A → ℝ} {i j : Fin 3} {p : A × A}
    (hp : p ∈ threefoldPairA0 f i j) :
    1 - threefoldPairWeight f i j p.1 p.2 = threefoldPairWeight f j i p.2 p.1 := by
  rcases mem_threefoldPairA0_iff.mp hp with ⟨h1, h2, hlt⟩
  have hden_pos : 0 < -f i 0 p.1 + -f j 0 p.2 := by rcases hlt with h | h <;> linarith
  have hden'_pos : 0 < -f j 0 p.2 + -f i 0 p.1 := by linarith
  rw [threefoldPairWeight_def, threefoldPairWeight_def]
  field_simp [hden_pos.ne', hden'_pos.ne']; ring

/-- Pairwise speed-proportion junction value `u_{i,j}(0)` between branches `i` and `j`. -/
def threefoldPairVal (lam : ℝ) (f ℓ : Fin 3 → ℝ → A → ℝ) (i j : Fin 3) : ℝ :=
  (1 / lam) * sInf {c : ℝ | ∃ p ∈ threefoldPairA0 f i j,
    c = threefoldPairWeight f i j p.1 p.2 * ℓ i 0 p.1 +
      (1 - threefoldPairWeight f i j p.1 p.2) * ℓ j 0 p.2}

theorem threefoldPairVal_def (lam : ℝ) (f ℓ : Fin 3 → ℝ → A → ℝ) (i j : Fin 3) :
    threefoldPairVal lam f ℓ i j = (1 / lam) * sInf {c : ℝ | ∃ p ∈ threefoldPairA0 f i j,
      c = threefoldPairWeight f i j p.1 p.2 * ℓ i 0 p.1 +
        (1 - threefoldPairWeight f i j p.1 p.2) * ℓ j 0 p.2} := by
  rw [threefoldPairVal]

private lemma bddBelow_threefoldPairCostSet [TopologicalSpace A] {f ℓ : Fin 3 → ℝ → A → ℝ}
    (hℓ : ∀ k, IsBranchCost (ℓ k)) (i j : Fin 3) :
    BddBelow {c : ℝ | ∃ p ∈ threefoldPairA0 f i j,
      c = threefoldPairWeight f i j p.1 p.2 * ℓ i 0 p.1 +
        (1 - threefoldPairWeight f i j p.1 p.2) * ℓ j 0 p.2} := by
  refine ⟨0, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  exact add_nonneg (mul_nonneg (threefoldPairWeight_nonneg hp) ((hℓ i).nonneg 0 p.1))
    (mul_nonneg (sub_nonneg.mpr (threefoldPairWeight_le_one hp)) ((hℓ j).nonneg 0 p.2))

/-- Upper bound on `threefoldPairVal lam f ℓ i j` by any admissible pair
`p ∈ threefoldPairA0 f i j`. -/
theorem threefoldPairVal_le [TopologicalSpace A] {lam : ℝ} (hlam : 0 < lam)
    {f ℓ : Fin 3 → ℝ → A → ℝ} (hℓ : ∀ k, IsBranchCost (ℓ k)) {i j : Fin 3}
    {p : A × A} (hp : p ∈ threefoldPairA0 f i j) :
    threefoldPairVal lam f ℓ i j ≤ (1 / lam) *
      (threefoldPairWeight f i j p.1 p.2 * ℓ i 0 p.1 +
        (1 - threefoldPairWeight f i j p.1 p.2) * ℓ j 0 p.2) := by
  rw [threefoldPairVal_def]
  exact mul_le_mul_of_nonneg_left
    (csInf_le (bddBelow_threefoldPairCostSet hℓ i j) ⟨p, hp, rfl⟩) (by positivity)

/-- Symmetry of `threefoldPairVal` in the branch indices `(i, j)`. -/
theorem threefoldPairVal_symm (lam : ℝ) (f ℓ : Fin 3 → ℝ → A → ℝ) (i j : Fin 3) :
    threefoldPairVal lam f ℓ i j = threefoldPairVal lam f ℓ j i := by
  rw [threefoldPairVal_def, threefoldPairVal_def]
  congr 1; congr 1; ext c
  constructor
  · rintro ⟨⟨a₁, a₂⟩, hp, rfl⟩
    have hp' : (a₂, a₁) ∈ threefoldPairA0 f j i := by
      rcases mem_threefoldPairA0_iff.mp hp with ⟨h1, h2, hlt⟩
      exact mem_threefoldPairA0_iff.mpr ⟨h2, h1, hlt.symm⟩
    refine ⟨(a₂, a₁), hp', ?_⟩
    rw [one_sub_threefoldPairWeight hp, one_sub_threefoldPairWeight hp']; ring
  · rintro ⟨⟨a₂, a₁⟩, hp', rfl⟩
    have hp : (a₁, a₂) ∈ threefoldPairA0 f i j := by
      rcases mem_threefoldPairA0_iff.mp hp' with ⟨h2, h1, hlt⟩
      exact mem_threefoldPairA0_iff.mpr ⟨h1, h2, hlt.symm⟩
    refine ⟨(a₁, a₂), hp, ?_⟩
    rw [one_sub_threefoldPairWeight hp, one_sub_threefoldPairWeight hp']; ring

/-- Connection between `threefoldPairVal lam f ℓ i j` and the twofold junction convexification
infimum for branch `i` paired with the reflected branch `j` (`(x, a) ↦ -f j (-x) a`). -/
theorem threefoldPairVal_eq_twofoldConvexVal_reflect [TopologicalSpace A] (lam : ℝ)
    {f ℓ : Fin 3 → ℝ → A → ℝ} (hℓ : ∀ k, IsBranchCost (ℓ k))
    (hctrl : ∀ k, IsBranchControllable (f k)) (i j : Fin 3) :
    threefoldPairVal lam f ℓ i j = (1 / lam) * sInf {c : ℝ | ∃ z : ℝ × A × A,
      (z.1 ∈ Set.Icc 0 1 ∧ z.1 * (-f j 0 z.2.1) + (1 - z.1) * f i 0 z.2.2 = 0 ∧
        f i 0 z.2.2 ≤ 0 ∧ 0 ≤ -f j 0 z.2.1) ∧
      c = z.1 * ℓ j 0 z.2.1 + (1 - z.1) * ℓ i 0 z.2.2} := by
  let S_pair := {c : ℝ | ∃ p ∈ threefoldPairA0 f i j,
    c = threefoldPairWeight f i j p.1 p.2 * ℓ i 0 p.1 +
      (1 - threefoldPairWeight f i j p.1 p.2) * ℓ j 0 p.2}
  let S_two := {c : ℝ | ∃ z : ℝ × A × A,
    (z.1 ∈ Set.Icc 0 1 ∧ z.1 * (-f j 0 z.2.1) + (1 - z.1) * f i 0 z.2.2 = 0 ∧
      f i 0 z.2.2 ≤ 0 ∧ 0 ≤ -f j 0 z.2.1) ∧
    c = z.1 * ℓ j 0 z.2.1 + (1 - z.1) * ℓ i 0 z.2.2}
  have hsub : S_pair ⊆ S_two := by
    rintro _ ⟨⟨aᵢ, aⱼ⟩, hp, rfl⟩
    rcases mem_threefoldPairA0_iff.mp hp with ⟨hi, hj, hlt⟩
    set w := threefoldPairWeight f i j aᵢ aⱼ
    have hw_nn : 0 ≤ w := threefoldPairWeight_nonneg hp
    have hw_le : w ≤ 1 := threefoldPairWeight_le_one hp
    have hden : -f i 0 aᵢ + -f j 0 aⱼ ≠ 0 := by
      have : 0 < -f i 0 aᵢ + -f j 0 aⱼ := by rcases hlt with h | h <;> linarith
      exact this.ne'
    refine ⟨(1 - w, aⱼ, aᵢ), ⟨⟨by linarith, by linarith⟩, ?_, hi, by linarith⟩, by ring⟩
    dsimp only [w]; rw [threefoldPairWeight_def]; field_simp [hden]; ring
  rcases isBranchControllable_iff.mp (hctrl i) with ⟨ai_neg, _, hai_neg, _⟩
  rcases isBranchControllable_iff.mp (hctrl j) with ⟨aj_neg, _, haj_neg, _⟩
  have hne_pair : S_pair.Nonempty :=
    ⟨_, (ai_neg, aj_neg), mem_threefoldPairA0_iff.mpr ⟨hai_neg.le, haj_neg.le, Or.inl hai_neg⟩, rfl⟩
  have hbdd_two : BddBelow S_two := by
    refine ⟨0, ?_⟩
    rintro _ ⟨z, ⟨hμ, _, _, _⟩, rfl⟩
    exact add_nonneg (mul_nonneg hμ.1 ((hℓ j).nonneg 0 z.2.1))
      (mul_nonneg (sub_nonneg.mpr hμ.2) ((hℓ i).nonneg 0 z.2.2))
  rw [threefoldPairVal_def]
  congr 1
  refine le_antisymm ?_ (csInf_le_csInf hbdd_two hne_pair hsub)
  refine le_csInf (hne_pair.mono hsub) ?_
  rintro _ ⟨⟨μ, aⱼ, aᵢ⟩, ⟨⟨hμ0, hμ1⟩, hbal, hi, hj⟩, rfl⟩
  have hj' : f j 0 aⱼ ≤ 0 := by linarith
  by_cases hzero : f i 0 aᵢ = 0 ∧ f j 0 aⱼ = 0
  · have hp1 : (aᵢ, aj_neg) ∈ threefoldPairA0 f i j :=
      mem_threefoldPairA0_iff.mpr ⟨hi, haj_neg.le, Or.inr haj_neg⟩
    have hp2 : (ai_neg, aⱼ) ∈ threefoldPairA0 f i j :=
      mem_threefoldPairA0_iff.mpr ⟨hai_neg.le, hj', Or.inl hai_neg⟩
    have hw1 : threefoldPairWeight f i j aᵢ aj_neg = 1 := by
      rw [threefoldPairWeight_def, hzero.1]; simp [(neg_pos.mpr haj_neg).ne']
    have hw2 : threefoldPairWeight f i j ai_neg aⱼ = 0 := by
      rw [threefoldPairWeight_def, hzero.2]; simp
    have hle1 : sInf S_pair ≤ ℓ i 0 aᵢ := by
      have h : sInf S_pair ≤ threefoldPairWeight f i j aᵢ aj_neg * ℓ i 0 aᵢ +
          (1 - threefoldPairWeight f i j aᵢ aj_neg) * ℓ j 0 aj_neg :=
        csInf_le (bddBelow_threefoldPairCostSet hℓ i j) ⟨(aᵢ, aj_neg), hp1, rfl⟩
      rw [hw1, one_mul, sub_self, zero_mul, add_zero] at h
      exact h
    have hle2 : sInf S_pair ≤ ℓ j 0 aⱼ := by
      have h : sInf S_pair ≤ threefoldPairWeight f i j ai_neg aⱼ * ℓ i 0 ai_neg +
          (1 - threefoldPairWeight f i j ai_neg aⱼ) * ℓ j 0 aⱼ :=
        csInf_le (bddBelow_threefoldPairCostSet hℓ i j) ⟨(ai_neg, aⱼ), hp2, rfl⟩
      rw [hw2, zero_mul, sub_zero, one_mul, zero_add] at h
      exact h
    calc sInf S_pair = μ * sInf S_pair + (1 - μ) * sInf S_pair := by ring
      _ ≤ μ * ℓ j 0 aⱼ + (1 - μ) * ℓ i 0 aᵢ :=
          add_le_add (mul_le_mul_of_nonneg_left hle2 hμ0)
            (mul_le_mul_of_nonneg_left hle1 (sub_nonneg.mpr hμ1))
  · have hlt : f i 0 aᵢ < 0 ∨ f j 0 aⱼ < 0 := by
      by_contra hnot; push Not at hnot
      exact hzero ⟨le_antisymm hi hnot.1, le_antisymm hj' hnot.2⟩
    have hp : (aᵢ, aⱼ) ∈ threefoldPairA0 f i j := mem_threefoldPairA0_iff.mpr ⟨hi, hj', hlt⟩
    have hden : 0 < -f i 0 aᵢ + -f j 0 aⱼ := by rcases hlt with h | h <;> linarith
    have hμ_eq : μ = 1 - threefoldPairWeight f i j aᵢ aⱼ := by
      rw [threefoldPairWeight_def]
      have : μ * (-f i 0 aᵢ + -f j 0 aⱼ) = -f i 0 aᵢ := by linarith
      field_simp [hden.ne']; linarith
    have hc_eq : μ * ℓ j 0 aⱼ + (1 - μ) * ℓ i 0 aᵢ =
        threefoldPairWeight f i j aᵢ aⱼ * ℓ i 0 aᵢ +
          (1 - threefoldPairWeight f i j aᵢ aⱼ) * ℓ j 0 aⱼ := by
      rw [hμ_eq]; ring
    rw [hc_eq]
    exact csInf_le (bddBelow_threefoldPairCostSet hℓ i j) ⟨(aᵢ, aⱼ), hp, rfl⟩

/-- Minimum over the four speed-proportion switching regimes `(0,1), (0,2), (1,2), (0,1,2)`. -/
def threefoldSpeedU0 (lam : ℝ) (f ℓ : Fin 3 → ℝ → A → ℝ) : ℝ :=
  min (threefoldPairVal lam f ℓ 0 1)
    (min (threefoldPairVal lam f ℓ 0 2)
      (min (threefoldPairVal lam f ℓ 1 2) (threefoldU123 lam f ℓ)))

theorem threefoldSpeedU0_def (lam : ℝ) (f ℓ : Fin 3 → ℝ → A → ℝ) :
    threefoldSpeedU0 lam f ℓ =
      min (threefoldPairVal lam f ℓ 0 1)
        (min (threefoldPairVal lam f ℓ 0 2)
          (min (threefoldPairVal lam f ℓ 1 2) (threefoldU123 lam f ℓ))) := by
  rw [threefoldSpeedU0]

/-- Switching mode tag in the non-uniform junction control set `\overline{A}`. -/
inductive ThreefoldNonUnifMode : Type
  /-- Pairwise switching between branches `0` and `1`. -/
  | pair01
  /-- Pairwise switching between branches `0` and `2`. -/
  | pair02
  /-- Pairwise switching between branches `1` and `2`. -/
  | pair12
  /-- Cyclic switching across all three branches `0, 1, 2`. -/
  | all3
  deriving DecidableEq

/-- Non-uniform junction control set `\overline{A}`: tuples `(a, σ, μ)` where `σ = pair ij` imposes
`μ i + μ j = 1`, `f i 0 (a i) ≤ 0`, `f j 0 (a j) ≤ 0`, and `μ k = 0` on the remaining index, while
`σ = all3` imposes `a ∈ threefoldA0 f` and `μ = threefoldWeight f a`. -/
def threefoldFreeBarA (f : Fin 3 → ℝ → A → ℝ) :
    Set ((Fin 3 → A) × ThreefoldNonUnifMode × (Fin 3 → ℝ)) :=
  {z | (∀ i, z.2.2 i ∈ Set.Icc 0 1) ∧
    match z.2.1 with
    | .pair01 => z.2.2 0 + z.2.2 1 = 1 ∧ z.2.2 2 = 0 ∧ f 0 0 (z.1 0) ≤ 0 ∧ f 1 0 (z.1 1) ≤ 0
    | .pair02 => z.2.2 0 + z.2.2 2 = 1 ∧ z.2.2 1 = 0 ∧ f 0 0 (z.1 0) ≤ 0 ∧ f 2 0 (z.1 2) ≤ 0
    | .pair12 => z.2.2 1 + z.2.2 2 = 1 ∧ z.2.2 0 = 0 ∧ f 1 0 (z.1 1) ≤ 0 ∧ f 2 0 (z.1 2) ≤ 0
    | .all3 => z.1 ∈ threefoldA0 f ∧ ∀ i, z.2.2 i = threefoldWeight f z.1 i}

theorem threefoldFreeBarA_def (f : Fin 3 → ℝ → A → ℝ) :
    threefoldFreeBarA f =
      {z | (∀ i, z.2.2 i ∈ Set.Icc 0 1) ∧
        match z.2.1 with
        | .pair01 => z.2.2 0 + z.2.2 1 = 1 ∧ z.2.2 2 = 0 ∧ f 0 0 (z.1 0) ≤ 0 ∧ f 1 0 (z.1 1) ≤ 0
        | .pair02 => z.2.2 0 + z.2.2 2 = 1 ∧ z.2.2 1 = 0 ∧ f 0 0 (z.1 0) ≤ 0 ∧ f 2 0 (z.1 2) ≤ 0
        | .pair12 => z.2.2 1 + z.2.2 2 = 1 ∧ z.2.2 0 = 0 ∧ f 1 0 (z.1 1) ≤ 0 ∧ f 2 0 (z.1 2) ≤ 0
        | .all3 => z.1 ∈ threefoldA0 f ∧ ∀ i, z.2.2 i = threefoldWeight f z.1 i} := by
  ext z; rfl

/-- Free-weight non-uniform junction stationary value `u_0(0)`. -/
def threefoldNonUnifFreeU0 (lam : ℝ) (f ℓ : Fin 3 → ℝ → A → ℝ) : ℝ :=
  (1 / lam) * sInf {c : ℝ | ∃ (i : Fin 3) (a : A), f i 0 a ≤ 0 ∧ c = ℓ i 0 a}

theorem threefoldNonUnifFreeU0_def (lam : ℝ) (f ℓ : Fin 3 → ℝ → A → ℝ) :
    threefoldNonUnifFreeU0 lam f ℓ =
      (1 / lam) * sInf {c : ℝ | ∃ (i : Fin 3) (a : A), f i 0 a ≤ 0 ∧ c = ℓ i 0 a} := by
  rw [threefoldNonUnifFreeU0]

/-- Equality between `threefoldNonUnifFreeU0` and the literal infimum of `∑ i, μ i * ℓ i 0 (a i)`
over `\overline{A}` (`threefoldFreeBarA f`). -/
theorem threefoldNonUnifFreeU0_eq_freeBarA_inf [TopologicalSpace A] (lam : ℝ)
    {f ℓ : Fin 3 → ℝ → A → ℝ} (hℓ : ∀ i, IsBranchCost (ℓ i))
    (hctrl : ∀ i, IsBranchControllable (f i)) :
    threefoldNonUnifFreeU0 lam f ℓ = (1 / lam) * sInf {c : ℝ |
      ∃ z ∈ threefoldFreeBarA f, c = ∑ i : Fin 3, z.2.2 i * ℓ i 0 (z.1 i)} := by
  let S_free := {c : ℝ | ∃ (i : Fin 3) (a : A), f i 0 a ≤ 0 ∧ c = ℓ i 0 a}
  let S_bar := {c : ℝ | ∃ z ∈ threefoldFreeBarA f, c = ∑ i : Fin 3, z.2.2 i * ℓ i 0 (z.1 i)}
  choose a_neg _ hneg _ using fun i ↦ isBranchControllable_iff.mp (hctrl i)
  have hne_free : S_free.Nonempty := ⟨ℓ 0 0 (a_neg 0), 0, a_neg 0, (hneg 0).le, rfl⟩
  have hbdd_free : BddBelow S_free := ⟨0, by rintro _ ⟨i, a, _, rfl⟩; exact (hℓ i).nonneg 0 a⟩
  have hbdd_bar : BddBelow S_bar := by
    refine ⟨0, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    rw [threefoldFreeBarA_def] at hz
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hz.1 i).1 ((hℓ i).nonneg 0 (z.1 i))
  have hsub : S_free ⊆ S_bar := by
    rintro _ ⟨i, a, ha, rfl⟩
    let a' : Fin 3 → A := fun k ↦ if k = i then a else a_neg k
    have ha'_le : ∀ k, f k 0 (a' k) ≤ 0 := fun k ↦ by
      by_cases hk : k = i
      · subst hk; simpa [a'] using ha
      · simpa [a', hk] using (hneg k).le
    rcases fin3_cases i with rfl | rfl | rfl
    · refine ⟨(a', .pair01, ![1, 0, 0]), ?_, ?_⟩
      · rw [threefoldFreeBarA_def]
        exact ⟨fun k ↦ by fin_cases k <;> simp, by norm_num, rfl, ha'_le 0, ha'_le 1⟩
      · rw [Fin.sum_univ_three]; simp [a']
    · refine ⟨(a', .pair01, ![0, 1, 0]), ?_, ?_⟩
      · rw [threefoldFreeBarA_def]
        exact ⟨fun k ↦ by fin_cases k <;> simp, by norm_num, rfl, ha'_le 0, ha'_le 1⟩
      · rw [Fin.sum_univ_three]; simp [a']
    · refine ⟨(a', .pair02, ![0, 0, 1]), ?_, ?_⟩
      · rw [threefoldFreeBarA_def]
        exact ⟨fun k ↦ by fin_cases k <;> simp, by norm_num, rfl, ha'_le 0, ha'_le 2⟩
      · rw [Fin.sum_univ_three]; simp [a']
  rw [threefoldNonUnifFreeU0_def]
  congr 1
  refine le_antisymm ?_ (csInf_le_csInf hbdd_bar hne_free hsub)
  refine le_csInf (hne_free.mono hsub) ?_
  rintro _ ⟨⟨a, σ, μ⟩, hz, rfl⟩
  rw [threefoldFreeBarA_def] at hz
  rcases hz with ⟨hμ, hmode⟩
  dsimp only at hμ hmode ⊢
  rw [Fin.sum_univ_three]
  change sInf S_free ≤ μ 0 * ℓ 0 0 (a 0) + μ 1 * ℓ 1 0 (a 1) + μ 2 * ℓ 2 0 (a 2)
  cases σ with
  | pair01 =>
    rcases hmode with ⟨hsum, hμ2, h0, h1⟩
    have hl0 : sInf S_free ≤ ℓ 0 0 (a 0) := csInf_le hbdd_free ⟨0, a 0, h0, rfl⟩
    have hl1 : sInf S_free ≤ ℓ 1 0 (a 1) := csInf_le hbdd_free ⟨1, a 1, h1, rfl⟩
    rw [hμ2, zero_mul, add_zero]
    calc sInf S_free = (μ 0 + μ 1) * sInf S_free := by rw [hsum, one_mul]
      _ = μ 0 * sInf S_free + μ 1 * sInf S_free := add_mul _ _ _
      _ ≤ μ 0 * ℓ 0 0 (a 0) + μ 1 * ℓ 1 0 (a 1) :=
          add_le_add (mul_le_mul_of_nonneg_left hl0 (hμ 0).1)
            (mul_le_mul_of_nonneg_left hl1 (hμ 1).1)
  | pair02 =>
    rcases hmode with ⟨hsum, hμ1, h0, h2⟩
    have hl0 : sInf S_free ≤ ℓ 0 0 (a 0) := csInf_le hbdd_free ⟨0, a 0, h0, rfl⟩
    have hl2 : sInf S_free ≤ ℓ 2 0 (a 2) := csInf_le hbdd_free ⟨2, a 2, h2, rfl⟩
    rw [hμ1, zero_mul, add_zero]
    calc sInf S_free = (μ 0 + μ 2) * sInf S_free := by rw [hsum, one_mul]
      _ = μ 0 * sInf S_free + μ 2 * sInf S_free := add_mul _ _ _
      _ ≤ μ 0 * ℓ 0 0 (a 0) + μ 2 * ℓ 2 0 (a 2) :=
          add_le_add (mul_le_mul_of_nonneg_left hl0 (hμ 0).1)
            (mul_le_mul_of_nonneg_left hl2 (hμ 2).1)
  | pair12 =>
    rcases hmode with ⟨hsum, hμ0, h1, h2⟩
    have hl1 : sInf S_free ≤ ℓ 1 0 (a 1) := csInf_le hbdd_free ⟨1, a 1, h1, rfl⟩
    have hl2 : sInf S_free ≤ ℓ 2 0 (a 2) := csInf_le hbdd_free ⟨2, a 2, h2, rfl⟩
    rw [hμ0, zero_mul, zero_add]
    calc sInf S_free = (μ 1 + μ 2) * sInf S_free := by rw [hsum, one_mul]
      _ = μ 1 * sInf S_free + μ 2 * sInf S_free := add_mul _ _ _
      _ ≤ μ 1 * ℓ 1 0 (a 1) + μ 2 * ℓ 2 0 (a 2) :=
          add_le_add (mul_le_mul_of_nonneg_left hl1 (hμ 1).1)
            (mul_le_mul_of_nonneg_left hl2 (hμ 2).1)
  | all3 =>
    rcases hmode with ⟨ha0, hμw⟩
    have hle := (mem_threefoldA0_iff.mp ha0).1
    have hl0 : sInf S_free ≤ ℓ 0 0 (a 0) := csInf_le hbdd_free ⟨0, a 0, hle 0, rfl⟩
    have hl1 : sInf S_free ≤ ℓ 1 0 (a 1) := csInf_le hbdd_free ⟨1, a 1, hle 1, rfl⟩
    have hl2 : sInf S_free ≤ ℓ 2 0 (a 2) := csInf_le hbdd_free ⟨2, a 2, hle 2, rfl⟩
    rw [hμw 0, hμw 1, hμw 2]
    have hw0 := threefoldWeight_nonneg ha0 0
    have hw1 := threefoldWeight_nonneg ha0 1
    have hw2 := threefoldWeight_nonneg ha0 2
    have hsum := sum_threefoldWeight_eq_one ha0
    calc sInf S_free
        = (threefoldWeight f a 0 + threefoldWeight f a 1 + threefoldWeight f a 2) *
            sInf S_free := by rw [hsum, one_mul]
      _ = threefoldWeight f a 0 * sInf S_free + threefoldWeight f a 1 * sInf S_free +
            threefoldWeight f a 2 * sInf S_free := by ring
      _ ≤ threefoldWeight f a 0 * ℓ 0 0 (a 0) + threefoldWeight f a 1 * ℓ 1 0 (a 1) +
            threefoldWeight f a 2 * ℓ 2 0 (a 2) :=
          add_le_add
            (add_le_add (mul_le_mul_of_nonneg_left hl0 hw0) (mul_le_mul_of_nonneg_left hl1 hw1))
            (mul_le_mul_of_nonneg_left hl2 hw2)

private lemma pairWeight_mul_inv_sum {f ℓ : Fin 3 → ℝ → A → ℝ} {a : Fin 3 → A} {i j : Fin 3}
    (hi : f i 0 (a i) < 0) (hj : f j 0 (a j) < 0) :
    (threefoldPairWeight f i j (a i) (a j) * ℓ i 0 (a i) +
      (1 - threefoldPairWeight f i j (a i) (a j)) * ℓ j 0 (a j)) *
        (1 / (-f i 0 (a i)) + 1 / (-f j 0 (a j))) =
      (1 / (-f i 0 (a i))) * ℓ i 0 (a i) + (1 / (-f j 0 (a j))) * ℓ j 0 (a j) := by
  rw [threefoldPairWeight_def]
  set vi := -f i 0 (a i)
  set vj := -f j 0 (a j)
  have hvi : 0 < vi := neg_pos.mpr hi
  have hvj : 0 < vj := neg_pos.mpr hj
  field_simp [hvi.ne', hvj.ne', (add_pos hvi hvj).ne']; ring

private lemma threefoldWeight_sum_mul_inv_sum {f ℓ : Fin 3 → ℝ → A → ℝ} {a : Fin 3 → A}
    (hneg : ∀ i, f i 0 (a i) < 0) :
    (∑ i : Fin 3, threefoldWeight f a i * ℓ i 0 (a i)) *
        (1 / (-f 0 0 (a 0)) + 1 / (-f 1 0 (a 1)) + 1 / (-f 2 0 (a 2))) =
      (1 / (-f 0 0 (a 0))) * ℓ 0 0 (a 0) + (1 / (-f 1 0 (a 1))) * ℓ 1 0 (a 1) +
        (1 / (-f 2 0 (a 2))) * ℓ 2 0 (a 2) := by
  rw [Fin.sum_univ_three, threefoldWeight_eq_inv_ratio hneg 0,
    threefoldWeight_eq_inv_ratio hneg 1, threefoldWeight_eq_inv_ratio hneg 2]
  set t0 := 1 / (-f 0 0 (a 0))
  set t1 := 1 / (-f 1 0 (a 1))
  set t2 := 1 / (-f 2 0 (a 2))
  have ht0 : 0 < t0 := div_pos one_pos (neg_pos.mpr (hneg 0))
  have ht1 : 0 < t1 := div_pos one_pos (neg_pos.mpr (hneg 1))
  have ht2 : 0 < t2 := div_pos one_pos (neg_pos.mpr (hneg 2))
  have hS : 0 < t0 + t1 + t2 := by linarith
  field_simp [hS.ne']

/-- Pairwise speed-proportion convexification dominates the threefold cyclic value:
`min (u_{0,1}, u_{0,2}, u_{1,2}) ≤ u_{1,2,3}(0)`. -/
theorem threefoldU123_ge_min_pairVal [TopologicalSpace A] {lam : ℝ} (hlam : 0 < lam)
    {f ℓ : Fin 3 → ℝ → A → ℝ} (hℓ : ∀ i, IsBranchCost (ℓ i))
    (hctrl : ∀ i, IsBranchControllable (f i)) :
    min (threefoldPairVal lam f ℓ 0 1)
        (min (threefoldPairVal lam f ℓ 0 2) (threefoldPairVal lam f ℓ 1 2)) ≤
      threefoldU123 lam f ℓ := by
  set m := min (threefoldPairVal lam f ℓ 0 1)
    (min (threefoldPairVal lam f ℓ 0 2) (threefoldPairVal lam f ℓ 1 2))
  have hm01 : m ≤ threefoldPairVal lam f ℓ 0 1 := min_le_left _ _
  have hm02 : m ≤ threefoldPairVal lam f ℓ 0 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hm12 : m ≤ threefoldPairVal lam f ℓ 1 2 := (min_le_right _ _).trans (min_le_right _ _)
  refine le_threefoldU123 hlam (nonempty_threefoldA0 hctrl) fun a ha ↦ ?_
  by_cases hall : ∀ i : Fin 3, f i 0 (a i) < 0
  · have hp01 : (a 0, a 1) ∈ threefoldPairA0 f 0 1 :=
      mem_threefoldPairA0_iff.mpr ⟨(hall 0).le, (hall 1).le, Or.inl (hall 0)⟩
    have hp02 : (a 0, a 2) ∈ threefoldPairA0 f 0 2 :=
      mem_threefoldPairA0_iff.mpr ⟨(hall 0).le, (hall 2).le, Or.inl (hall 0)⟩
    have hp12 : (a 1, a 2) ∈ threefoldPairA0 f 1 2 :=
      mem_threefoldPairA0_iff.mpr ⟨(hall 1).le, (hall 2).le, Or.inl (hall 1)⟩
    set t0 := 1 / (-f 0 0 (a 0))
    set t1 := 1 / (-f 1 0 (a 1))
    set t2 := 1 / (-f 2 0 (a 2))
    have ht0 : 0 < t0 := div_pos one_pos (neg_pos.mpr (hall 0))
    have ht1 : 0 < t1 := div_pos one_pos (neg_pos.mpr (hall 1))
    have ht2 : 0 < t2 := div_pos one_pos (neg_pos.mpr (hall 2))
    have hpair_mul : ∀ {i j : Fin 3} (hp : (a i, a j) ∈ threefoldPairA0 f i j),
        m ≤ threefoldPairVal lam f ℓ i j →
        m * (1 / (-f i 0 (a i)) + 1 / (-f j 0 (a j))) ≤
          (1 / lam) * ((1 / (-f i 0 (a i))) * ℓ i 0 (a i) +
            (1 / (-f j 0 (a j))) * ℓ j 0 (a j)) := by
      intro i j hp hmij
      have hle := hmij.trans (threefoldPairVal_le hlam hℓ hp)
      have hti : 0 < 1 / (-f i 0 (a i)) := div_pos one_pos (neg_pos.mpr (hall i))
      have htj : 0 < 1 / (-f j 0 (a j)) := div_pos one_pos (neg_pos.mpr (hall j))
      have hmul := mul_le_mul_of_nonneg_right hle (add_pos hti htj).le
      rw [mul_assoc, pairWeight_mul_inv_sum (hall i) (hall j)] at hmul
      exact hmul
    have h01 := hpair_mul hp01 hm01
    have h02 := hpair_mul hp02 hm02
    have h12 := hpair_mul hp12 hm12
    have hS : 0 < t0 + t1 + t2 := by linarith
    have h1 : m * (t0 + t1 + t2) ≤
        (1 / lam) * (t0 * ℓ 0 0 (a 0) + t1 * ℓ 1 0 (a 1) + t2 * ℓ 2 0 (a 2)) := by
      dsimp only [t0, t1, t2] at *; linarith
    have h2 := threefoldWeight_sum_mul_inv_sum (ℓ := ℓ) hall
    have h3 : m * (t0 + t1 + t2) ≤
        ((1 / lam) * ∑ i : Fin 3, threefoldWeight f a i * ℓ i 0 (a i)) * (t0 + t1 + t2) := by
      rw [mul_assoc, h2]; exact h1
    exact le_of_mul_le_mul_right h3 hS
  · push Not at hall
    rcases hall with ⟨i, hi_ge⟩
    have hi0 : f i 0 (a i) = 0 := le_antisymm ((mem_threefoldA0_iff.mp ha).1 i) hi_ge
    rcases threefoldWeight_eq_one_of_zero ha hi0 with ⟨hw1, hw0⟩
    have hsum_eq : (∑ k : Fin 3, threefoldWeight f a k * ℓ k 0 (a k)) = ℓ i 0 (a i) := by
      rw [Finset.sum_eq_single i]
      · rw [hw1, one_mul]
      · intro k _ hki; rw [hw0 k hki, zero_mul]
      · intro hnot; exact (hnot (Finset.mem_univ i)).elim
    rw [hsum_eq]
    have hpair_zero : ∀ {j : Fin 3}, j ≠ i →
        threefoldPairVal lam f ℓ i j ≤ (1 / lam) * ℓ i 0 (a i) := fun {j} hji ↦ by
      have hj_neg : f j 0 (a j) < 0 := by
        rcases (mem_threefoldA0_iff.mp ha).2 i j hji.symm with h | h
        · linarith
        · exact h
      have hp : (a i, a j) ∈ threefoldPairA0 f i j :=
        mem_threefoldPairA0_iff.mpr ⟨hi0.le, hj_neg.le, Or.inr hj_neg⟩
      have hw : threefoldPairWeight f i j (a i) (a j) = 1 := by
        rw [threefoldPairWeight_def, hi0]; simp [(neg_pos.mpr hj_neg).ne']
      simpa [hw] using threefoldPairVal_le hlam hℓ hp
    rcases fin3_cases i with rfl | rfl | rfl
    · exact hm01.trans (hpair_zero (j := 1) (by decide))
    · exact hm01.trans ((threefoldPairVal_symm lam f ℓ 0 1).symm ▸ hpair_zero (j := 0) (by decide))
    · exact hm02.trans ((threefoldPairVal_symm lam f ℓ 0 2).symm ▸ hpair_zero (j := 0) (by decide))

/-- Consequence of `threefoldU123_ge_min_pairVal`: `threefoldSpeedU0` equals the minimum of the
three pairwise speed-proportion values. -/
theorem threefoldSpeedU0_eq_min_pairVal [TopologicalSpace A] {lam : ℝ} (hlam : 0 < lam)
    {f ℓ : Fin 3 → ℝ → A → ℝ} (hℓ : ∀ i, IsBranchCost (ℓ i))
    (hctrl : ∀ i, IsBranchControllable (f i)) :
    threefoldSpeedU0 lam f ℓ =
      min (threefoldPairVal lam f ℓ 0 1)
        (min (threefoldPairVal lam f ℓ 0 2) (threefoldPairVal lam f ℓ 1 2)) := by
  have hge := threefoldU123_ge_min_pairVal hlam hℓ hctrl
  rw [threefoldSpeedU0_def]
  have h1 : min (threefoldPairVal lam f ℓ 0 1)
      (min (threefoldPairVal lam f ℓ 0 2)
        (min (threefoldPairVal lam f ℓ 1 2) (threefoldU123 lam f ℓ))) =
      min (min (threefoldPairVal lam f ℓ 0 1)
        (min (threefoldPairVal lam f ℓ 0 2) (threefoldPairVal lam f ℓ 1 2)))
        (threefoldU123 lam f ℓ) := by
    simp only [min_assoc]
  rw [h1, min_eq_left hge]

/-- Free-weight non-uniform convexification is bounded above by the speed-proportion value
`threefoldSpeedU0`. -/
theorem threefoldNonUnifFreeU0_le_threefoldSpeedU0 [TopologicalSpace A] {lam : ℝ} (hlam : 0 < lam)
    {f ℓ : Fin 3 → ℝ → A → ℝ} (hℓ : ∀ i, IsBranchCost (ℓ i))
    (hctrl : ∀ i, IsBranchControllable (f i)) :
    threefoldNonUnifFreeU0 lam f ℓ ≤ threefoldSpeedU0 lam f ℓ := by
  rw [threefoldSpeedU0_eq_min_pairVal hlam hℓ hctrl]
  let S_free := {c : ℝ | ∃ (i : Fin 3) (a : A), f i 0 a ≤ 0 ∧ c = ℓ i 0 a}
  have hbdd_free : BddBelow S_free := ⟨0, by rintro _ ⟨i, a, _, rfl⟩; exact (hℓ i).nonneg 0 a⟩
  have hpair_ge : ∀ i j : Fin 3, threefoldNonUnifFreeU0 lam f ℓ ≤ threefoldPairVal lam f ℓ i j := by
    intro i j
    rcases isBranchControllable_iff.mp (hctrl i) with ⟨ai, _, hai, _⟩
    rcases isBranchControllable_iff.mp (hctrl j) with ⟨aj, _, haj, _⟩
    have hne : {c : ℝ | ∃ p ∈ threefoldPairA0 f i j,
        c = threefoldPairWeight f i j p.1 p.2 * ℓ i 0 p.1 +
          (1 - threefoldPairWeight f i j p.1 p.2) * ℓ j 0 p.2}.Nonempty :=
      ⟨_, (ai, aj), mem_threefoldPairA0_iff.mpr ⟨hai.le, haj.le, Or.inl hai⟩, rfl⟩
    rw [threefoldNonUnifFreeU0_def, threefoldPairVal_def]
    refine mul_le_mul_of_nonneg_left (le_csInf hne ?_) (by positivity)
    rintro _ ⟨p, hp, rfl⟩
    rcases mem_threefoldPairA0_iff.mp hp with ⟨h1, h2, _⟩
    have hle1 : sInf S_free ≤ ℓ i 0 p.1 := csInf_le hbdd_free ⟨i, p.1, h1, rfl⟩
    have hle2 : sInf S_free ≤ ℓ j 0 p.2 := csInf_le hbdd_free ⟨j, p.2, h2, rfl⟩
    have hw0 := threefoldPairWeight_nonneg hp
    have hw1 := threefoldPairWeight_le_one hp
    nlinarith
  exact le_min (hpair_ge 0 1) (le_min (hpair_ge 0 2) (hpair_ge 1 2))

/-- If a strictly negative velocity triple `a : Fin 3 → A` has threefold weighted cost no greater
than the minimum of the three pairwise speed-proportion values, then all three branch running costs
`ℓ i 0 (a i)` are equal. -/
theorem remark_4_11_eq_costs_of_all_branch_opt [TopologicalSpace A] {lam : ℝ} (hlam : 0 < lam)
    {f ℓ : Fin 3 → ℝ → A → ℝ} (hℓ : ∀ i, IsBranchCost (ℓ i))
    {a : Fin 3 → A} (hneg : ∀ i, f i 0 (a i) < 0)
    (hopt : (1 / lam) * (∑ i : Fin 3, threefoldWeight f a i * ℓ i 0 (a i)) ≤
      min (threefoldPairVal lam f ℓ 0 1)
        (min (threefoldPairVal lam f ℓ 0 2) (threefoldPairVal lam f ℓ 1 2))) :
    ∀ i j : Fin 3, ℓ i 0 (a i) = ℓ j 0 (a j) := by
  set t0 := 1 / (-f 0 0 (a 0))
  set t1 := 1 / (-f 1 0 (a 1))
  set t2 := 1 / (-f 2 0 (a 2))
  have ht0 : 0 < t0 := div_pos one_pos (neg_pos.mpr (hneg 0))
  have ht1 : 0 < t1 := div_pos one_pos (neg_pos.mpr (hneg 1))
  have ht2 : 0 < t2 := div_pos one_pos (neg_pos.mpr (hneg 2))
  set C := ∑ i : Fin 3, threefoldWeight f a i * ℓ i 0 (a i)
  have hC_eq : C * (t0 + t1 + t2) = t0 * ℓ 0 0 (a 0) + t1 * ℓ 1 0 (a 1) + t2 * ℓ 2 0 (a 2) :=
    threefoldWeight_sum_mul_inv_sum (ℓ := ℓ) hneg
  have hpair_le : ∀ {i j : Fin 3},
      (1 / lam) * C ≤ threefoldPairVal lam f ℓ i j →
      C * (1 / (-f i 0 (a i)) + 1 / (-f j 0 (a j))) ≤
        (1 / (-f i 0 (a i))) * ℓ i 0 (a i) + (1 / (-f j 0 (a j))) * ℓ j 0 (a j) := by
    intro i j hle_ij
    have hp : (a i, a j) ∈ threefoldPairA0 f i j :=
      mem_threefoldPairA0_iff.mpr ⟨(hneg i).le, (hneg j).le, Or.inl (hneg i)⟩
    have h1 := hle_ij.trans (threefoldPairVal_le hlam hℓ hp)
    have h2 : C ≤ threefoldPairWeight f i j (a i) (a j) * ℓ i 0 (a i) +
        (1 - threefoldPairWeight f i j (a i) (a j)) * ℓ j 0 (a j) := by
      have hm := mul_le_mul_of_nonneg_left h1 hlam.le
      rw [← mul_assoc, mul_one_div_cancel hlam.ne', one_mul,
        ← mul_assoc, mul_one_div_cancel hlam.ne', one_mul] at hm
      exact hm
    have hti : 0 < 1 / (-f i 0 (a i)) := div_pos one_pos (neg_pos.mpr (hneg i))
    have htj : 0 < 1 / (-f j 0 (a j)) := div_pos one_pos (neg_pos.mpr (hneg j))
    have hmul := mul_le_mul_of_nonneg_right h2 (add_pos hti htj).le
    rwa [pairWeight_mul_inv_sum (hneg i) (hneg j)] at hmul
  have h01 : C * (t0 + t1) ≤ t0 * ℓ 0 0 (a 0) + t1 * ℓ 1 0 (a 1) :=
    hpair_le (hopt.trans (min_le_left _ _))
  have h02 : C * (t0 + t2) ≤ t0 * ℓ 0 0 (a 0) + t2 * ℓ 2 0 (a 2) :=
    hpair_le (hopt.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have h12 : C * (t1 + t2) ≤ t1 * ℓ 1 0 (a 1) + t2 * ℓ 2 0 (a 2) :=
    hpair_le (hopt.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have heq01 : C * (t0 + t1) = t0 * ℓ 0 0 (a 0) + t1 * ℓ 1 0 (a 1) := by linarith
  have heq02 : C * (t0 + t2) = t0 * ℓ 0 0 (a 0) + t2 * ℓ 2 0 (a 2) := by linarith
  have heq12 : C * (t1 + t2) = t1 * ℓ 1 0 (a 1) + t2 * ℓ 2 0 (a 2) := by linarith
  have hl0 : ℓ 0 0 (a 0) = C := by
    have : t0 * ℓ 0 0 (a 0) = t0 * C := by linarith
    exact mul_left_cancel₀ ht0.ne' this
  have hl1 : ℓ 1 0 (a 1) = C := by
    have : t1 * ℓ 1 0 (a 1) = t1 * C := by linarith
    exact mul_left_cancel₀ ht1.ne' this
  have hl2 : ℓ 2 0 (a 2) = C := by
    have : t2 * ℓ 2 0 (a 2) = t2 * C := by linarith
    exact mul_left_cancel₀ ht2.ne' this
  intro i j
  rcases fin3_cases i with rfl | rfl | rfl <;>
  rcases fin3_cases j with rfl | rfl | rfl <;> simp [hl0, hl1, hl2]

end NonUniformConvexification

end Papers.arxiv_1710_07160
