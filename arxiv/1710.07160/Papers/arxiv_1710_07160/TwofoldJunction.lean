module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Fabio Bagagiolo and Rosario Maggistro,
"Hybrid thermostatic approximations of junctions for some optimal control problems on networks",
arXiv:1710.07160 (v3), https://arxiv.org/abs/1710.07160. Original paper copyright (c) 2019 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1710_07160.Defs
public import Papers.arxiv_1710_07160.ThermostatDefs
public import Papers.arxiv_1710_07160.SingleBranchBounds
public import Papers.arxiv_1710_07160.SingleBranchDPP
public import Papers.arxiv_1710_07160.SingleBranchHJB
public import Papers.arxiv_1710_07160.TwoThermostatHJB
public import Papers.arxiv_1710_07160.SwitchingAsymptotics
public import Papers.arxiv_1710_07160.ViscosityHJB
public import Papers.arxiv_1710_07160.ViscosityComparison
public import Papers.arxiv_1710_07160.JunctionViscosity

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Section 3: Twofold Junction Limit, Ishii Viscosity Solution, and Maximal Subsolution

This module formalizes Section 3 of Bagagiolo and Maggistro (`arXiv:1710.07160v3`) under standard
Lean axioms:

1. **Limit value function and Theorem 3.1 (`\label{th:2junction}`, `\label{eq:Sistema2junction}`)**:
   definition of the twofold junction limit value function `twofoldLimitVal`, uniform convergence,
   continuity, boundedness, exact junction datum, branch HJB equations, and uniqueness under
   branch controllability (`theorem_3_1_controllable`), together with the non-switching Case (i)
   limit (`theorem_3_1_case_i`) and a counterexample
   (`theorem_3_1_continuous_extension_counterexample`) showing that continuous extension across
   `0` can fail without controllability.
2. **Theorem 3.2 (`\label{thm:ishii}`, `\label{eq:HJBproblem}`)**: `twofoldLimitVal` is an
   Ishii-sense viscosity solution (`IsTwofoldJunctionSol`) of the twofold junction HJB problem
   (`theorem_3_3_twofold_ishii_sol`).
3. **Theorem 3.4 (`\label{Confronto}`)**: `twofoldLimitVal` is the maximal bounded continuous
   viscosity subsolution of the twofold junction HJB problem (`theorem_3_5_maximal_subsol`).
4. **Non-vacuity witness**: an explicit nontrivial Section 3 instance on `Set.Icc (-1 : ℝ) 1`
   satisfying all standing assumptions and Theorems 3.1, 3.2, and 3.4
   (`twofold_intended_domain_witness`).

## Main declarations

* `twofoldLimitVal`, `twofoldLimitVal_def`, `twofoldLimitVal_of_nonneg`,
  `twofoldLimitVal_of_neg`, `twofoldLimitVal_zero`, `twofoldLimitVal_of_nonpos`
* `theorem_3_1_controllable`, `theorem_3_1_case_i`,
  `theorem_3_1_continuous_extension_counterexample`
* `theorem_3_3_twofold_ishii_sol`
* `theorem_3_5_maximal_subsol`
* `twofold_intended_domain_witness`

## Source correspondence

* Theorem 3.1 (`\label{th:2junction}`, `\label{eq:Sistema2junction}`, `\label{eq:date}`,
  `\label{eq:A0}`): `twofoldLimitVal`, `theorem_3_1_controllable`, `theorem_3_1_case_i`.
* Theorem 3.2 (`\label{thm:ishii}`, `\label{eq:HJBproblem}`): `theorem_3_3_twofold_ishii_sol`.
* Theorem 3.4 (`\label{Confronto}`): `theorem_3_5_maximal_subsol`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_1710_07160

/-! ### Section 1: Twofold Limit Value Function and Constant-Control Near-Junction Closeness -/

section TwofoldLimitDef

variable {A : Type*} [TopologicalSpace A] [MeasurableSpace A] [OpensMeasurableSpace A]

/-- Twofold junction limit value function `\tilde{V}` (`\label{th:2junction}`,
`\label{eq:Sistema2junction}`), given on `[0, ∞)` and `(-∞, 0]` by the single-branch exit-time
value functions with junction datum
`min (twofoldConvexVal lam f₁ f₂ ℓ₁ ℓ₂) (min V_{sc(-1)}(0) V_{sc(1)}(0))`. -/
def twofoldLimitVal (lam : ℝ) (f₁ f₂ ℓ₁ ℓ₂ : ℝ → A → ℝ)
    (hf₁ : IsBranchDynamics f₁) (hf₂ : IsBranchDynamics f₂) (x : ℝ) : ℝ :=
  let g₀ := min (twofoldConvexVal lam f₁ f₂ ℓ₁ ℓ₂)
    (min (stateConstraintValIic lam f₂ ℓ₂ hf₂ 0 0) (stateConstraintValIci lam f₁ ℓ₁ hf₁ 0 0))
  if 0 ≤ x then exitValIci lam f₁ ℓ₁ hf₁ 0 g₀ x
  else exitValIic lam f₂ ℓ₂ hf₂ 0 g₀ x

/-- Definitional unfolding of `twofoldLimitVal`. -/
theorem twofoldLimitVal_def (lam : ℝ) (f₁ f₂ ℓ₁ ℓ₂ : ℝ → A → ℝ)
    (hf₁ : IsBranchDynamics f₁) (hf₂ : IsBranchDynamics f₂) (x : ℝ) :
    twofoldLimitVal lam f₁ f₂ ℓ₁ ℓ₂ hf₁ hf₂ x =
      let g₀ := min (twofoldConvexVal lam f₁ f₂ ℓ₁ ℓ₂)
        (min (stateConstraintValIic lam f₂ ℓ₂ hf₂ 0 0) (stateConstraintValIci lam f₁ ℓ₁ hf₁ 0 0))
      if 0 ≤ x then exitValIci lam f₁ ℓ₁ hf₁ 0 g₀ x
      else exitValIic lam f₂ ℓ₂ hf₂ 0 g₀ x := by
  rw [twofoldLimitVal]

/-- On `[0, ∞)`, `twofoldLimitVal` equals the branch-`+1` exit-time value function. -/
theorem twofoldLimitVal_of_nonneg (lam : ℝ) (f₁ f₂ ℓ₁ ℓ₂ : ℝ → A → ℝ)
    (hf₁ : IsBranchDynamics f₁) (hf₂ : IsBranchDynamics f₂) {x : ℝ} (hx : 0 ≤ x) :
    twofoldLimitVal lam f₁ f₂ ℓ₁ ℓ₂ hf₁ hf₂ x =
      exitValIci lam f₁ ℓ₁ hf₁ 0
        (min (twofoldConvexVal lam f₁ f₂ ℓ₁ ℓ₂)
          (min (stateConstraintValIic lam f₂ ℓ₂ hf₂ 0 0)
            (stateConstraintValIci lam f₁ ℓ₁ hf₁ 0 0))) x := by
  rw [twofoldLimitVal_def, ite_eq_left_iff.mpr fun h ↦ (h hx).elim]

/-- On `(-∞, 0)`, `twofoldLimitVal` equals the branch-`-1` exit-time value function. -/
theorem twofoldLimitVal_of_neg (lam : ℝ) (f₁ f₂ ℓ₁ ℓ₂ : ℝ → A → ℝ)
    (hf₁ : IsBranchDynamics f₁) (hf₂ : IsBranchDynamics f₂) {x : ℝ} (hx : x < 0) :
    twofoldLimitVal lam f₁ f₂ ℓ₁ ℓ₂ hf₁ hf₂ x =
      exitValIic lam f₂ ℓ₂ hf₂ 0
        (min (twofoldConvexVal lam f₁ f₂ ℓ₁ ℓ₂)
          (min (stateConstraintValIic lam f₂ ℓ₂ hf₂ 0 0)
            (stateConstraintValIci lam f₁ ℓ₁ hf₁ 0 0))) x := by
  rw [twofoldLimitVal_def, ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hx h).elim]

/-- Value of `twofoldLimitVal` at the junction `x = 0` under outward controllability on branch
`+1`. -/
theorem twofoldLimitVal_zero {lam : ℝ} (hlam : 0 < lam)
    {f₁ f₂ ℓ₁ ℓ₂ : ℝ → A → ℝ} (hf₁ : IsBranchDynamics f₁) (hf₂ : IsBranchDynamics f₂)
    (hℓ₁ : IsBranchCost ℓ₁) (hout₁ : ∃ a : A, f₁ 0 a < 0) :
    twofoldLimitVal lam f₁ f₂ ℓ₁ ℓ₂ hf₁ hf₂ 0 =
      min (twofoldConvexVal lam f₁ f₂ ℓ₁ ℓ₂)
        (min (stateConstraintValIic lam f₂ ℓ₂ hf₂ 0 0)
          (stateConstraintValIci lam f₁ ℓ₁ hf₁ 0 0)) := by
  rw [twofoldLimitVal_of_nonneg lam f₁ f₂ ℓ₁ ℓ₂ hf₁ hf₂ le_rfl]
  exact exitValIci_at_boundary_eq_of_le_stateConstraint hlam hf₁ hℓ₁ hout₁
    ((min_le_right _ _).trans (min_le_right _ _))

/-- On `(-∞, 0]`, `twofoldLimitVal` agrees with the branch-`-1` exit-time value function whenever
both branches admit outward controls at `0`. -/
theorem twofoldLimitVal_of_nonpos {lam : ℝ} (hlam : 0 < lam)
    {f₁ f₂ ℓ₁ ℓ₂ : ℝ → A → ℝ} (hf₁ : IsBranchDynamics f₁) (hf₂ : IsBranchDynamics f₂)
    (hℓ₁ : IsBranchCost ℓ₁) (hℓ₂ : IsBranchCost ℓ₂)
    (hout₁ : ∃ a : A, f₁ 0 a < 0) (hout₂ : ∃ a : A, 0 < f₂ 0 a) {x : ℝ} (hx : x ≤ 0) :
    twofoldLimitVal lam f₁ f₂ ℓ₁ ℓ₂ hf₁ hf₂ x =
      exitValIic lam f₂ ℓ₂ hf₂ 0
        (min (twofoldConvexVal lam f₁ f₂ ℓ₁ ℓ₂)
          (min (stateConstraintValIic lam f₂ ℓ₂ hf₂ 0 0)
            (stateConstraintValIci lam f₁ ℓ₁ hf₁ 0 0))) x := by
  rcases eq_or_lt_of_le hx with rfl | hlt
  · rw [twofoldLimitVal_zero hlam hf₁ hf₂ hℓ₁ hout₁]
    exact (exitValIic_at_boundary_eq_of_le_stateConstraint hlam hf₂ hℓ₂ hout₂
      ((min_le_right _ _).trans (min_le_left _ _))).symm
  · exact twofoldLimitVal_of_neg lam f₁ f₂ ℓ₁ ℓ₂ hf₁ hf₂ hlt

private lemma branchTraj_extendRight0_const_of_nonpos {f : ℝ → A → ℝ} (hf : IsBranchDynamics f)
    {a₀ : A} {x₀ T : ℝ} (hT : 0 ≤ T) (hx₀ : x₀ ≤ 0) (hxT : x₀ + f 0 a₀ * T ≤ 0) :
    ∀ t ∈ Icc 0 T,
      branchTraj (extendRight0 f) hf.extendRight0 (fun _ ↦ a₀) measurable_const x₀ t =
        x₀ + f 0 a₀ * t := by
  let z : ℝ → ℝ := fun t ↦ x₀ + f 0 a₀ * t
  have hz_le : ∀ s ∈ Icc 0 T, z s ≤ 0 := fun s hs ↦ by
    dsimp only [z]
    rcases le_total 0 (f 0 a₀) with h0 | h0
    · nlinarith [hs.2]
    · nlinarith [hs.1]
  have hz_cont : ContinuousOn z (Icc 0 T) :=
    (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
  refine fun t ht ↦ (eqOn_branchTraj_Icc_of_eq_add_intervalIntegral hf.extendRight0
    measurable_const hT hz_cont (fun r hr ↦ ?_) ht).symm
  have hint : (∫ s in (0 : ℝ)..r, extendRight0 f (z s) a₀) = f 0 a₀ * r := by
    have hcongr : (∫ s in (0 : ℝ)..r, extendRight0 f (z s) a₀) = ∫ _ in (0 : ℝ)..r, f 0 a₀ :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le hr.1] at hs
        rw [extendRight0_of_nonpos f (hz_le s ⟨hs.1, hs.2.trans hr.2⟩)]
    rw [hcongr, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
  rw [hint]

private lemma intervalIntegral_exp_extendRight0_cost_le {lam M T : ℝ} (hlam : 0 < lam)
    {f ℓ : ℝ → A → ℝ} (hf : IsBranchDynamics f) (hℓ : IsBranchCost ℓ)
    (hM : ∀ x a, ℓ x a ≤ M) (a₀ : A) (x₀ : ℝ) (hT : 0 ≤ T) :
    (∫ t in (0 : ℝ)..T, Real.exp (-lam * t) *
      extendRight0 ℓ (branchTraj (extendRight0 f) hf.extendRight0 (fun _ ↦ a₀)
        measurable_const x₀ t) a₀) ≤ T * M := by
  have hint : IntegrableOn (fun t ↦ Real.exp (-lam * t) *
      extendRight0 ℓ (branchTraj (extendRight0 f) hf.extendRight0 (fun _ ↦ a₀)
        measurable_const x₀ t) a₀) (Ioi 0) := by
    refine integrableOn_exp_neg_mul_of_bdd (M := M) hlam
      ((hℓ.extendRight0.continuous_uncurry.measurable.comp
        ((continuous_branchTraj hf.extendRight0 measurable_const x₀).measurable.prodMk
          measurable_const)).aestronglyMeasurable) fun t _ ↦ ?_
    rw [abs_of_nonneg (hℓ.extendRight0.nonneg _ _), extendRight0_apply]
    exact hM _ _
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
    (hint.mono_set Ioc_subset_Ioi_self)
  have hle := intervalIntegral.integral_mono_on hT hi
    (intervalIntegrable_const (μ := volume) (c := M)) fun t ht ↦
      (mul_le_of_le_one_left (hℓ.extendRight0.nonneg _ _)
        (Real.exp_le_one_iff.mpr (by nlinarith [ht.1]))).trans (by
          rw [extendRight0_apply]; exact hM _ _)
  rwa [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle

private lemma abs_exitValIci_ext_sub_zero_le {lam M : ℝ} (hlam : 0 < lam)
    {f ℓ : ℝ → A → ℝ} (hf : IsBranchDynamics f) (hℓ : IsBranchCost ℓ)
    (hM0 : 0 ≤ M) (hM : ∀ x a, ℓ x a ≤ M) (hctrl : IsBranchControllable f) :
    ∃ C ≥ 0, ∀ ε > 0, ∀ g ≥ 0, ∀ x ∈ Icc (-ε) 0,
      |exitValIci lam (extendRight0 f) (extendRight0 ℓ) hf.extendRight0 (-ε) g x -
        exitValIci lam (extendRight0 f) (extendRight0 ℓ) hf.extendRight0 (-ε) g 0| ≤ C * ε := by
  rcases isBranchControllable_iff.mp hctrl with ⟨a_neg, a_pos, hneg, hpos⟩
  have hv_neg : 0 < -f 0 a_neg := neg_pos.mpr hneg
  set C := M * max (1 / f 0 a_pos) (1 / (-f 0 a_neg))
  refine ⟨C, by positivity, fun ε hε g hg x hx ↦ ?_⟩
  let U := exitValIci lam (extendRight0 f) (extendRight0 ℓ) hf.extendRight0 (-ε) g
  have hU_nn : ∀ y, 0 ≤ U y := fun y ↦ exitValIci_nonneg hf.extendRight0 hℓ.extendRight0 hg
  have h1 : U x - U 0 ≤ C * ε := by
    set T := (-x) / f 0 a_pos
    have hT0 : 0 ≤ T := div_nonneg (by linarith [hx.2]) hpos.le
    have hxT : x + f 0 a_pos * T = 0 := by dsimp only [T]; field_simp [hpos.ne']; ring
    have htr := branchTraj_extendRight0_const_of_nonpos hf hT0 hx.2 hxT.le
    have hτ : (T : WithTop ℝ) ≤ firstExitIci (-ε)
        (branchTraj (extendRight0 f) hf.extendRight0 (fun _ ↦ a_pos) measurable_const x) :=
      coe_le_firstExitIci_iff_Ico.mpr fun s hs ↦ by
        rw [htr s ⟨hs.1, hs.2.le⟩]; nlinarith [hs.1, hx.1]
    have hdpp := exitValIci_le_dpp (a := -ε) (g := g) (x₀ := x) hlam hf.extendRight0
      hℓ.extendRight0 hT0 (fun _ ↦ a_pos) measurable_const
    dsimp only at hdpp; simp only [hτ, ↓reduceIte, htr T ⟨hT0, le_rfl⟩, hxT] at hdpp
    have hint := intervalIntegral_exp_extendRight0_cost_le hlam hf hℓ hM a_pos x hT0
    have hexp := mul_le_of_le_one_left (hU_nn 0)
      (Real.exp_le_one_iff.mpr (by nlinarith : -lam * T ≤ 0))
    have hTM : T * M ≤ C * ε := by
      have hT_le : T ≤ ε * (1 / f 0 a_pos) := by
        dsimp only [T]; rw [mul_one_div]; exact div_le_div_of_nonneg_right (by linarith [hx.1])
          hpos.le
      calc T * M ≤ (ε * (1 / f 0 a_pos)) * M := mul_le_mul_of_nonneg_right hT_le hM0
        _ = M * (1 / f 0 a_pos) * ε := by ring
        _ ≤ M * max (1 / f 0 a_pos) (1 / (-f 0 a_neg)) * ε :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left _ _) hM0) hε.le
    linarith
  have h2 : U 0 - U x ≤ C * ε := by
    set T := (-x) / (-f 0 a_neg)
    have hT0 : 0 ≤ T := div_nonneg (by linarith [hx.2]) hv_neg.le
    have hxT : 0 + f 0 a_neg * T = x := by dsimp only [T]; field_simp [hneg.ne]; ring
    have htr := branchTraj_extendRight0_const_of_nonpos hf hT0 le_rfl (hxT.symm ▸ hx.2)
    have hτ : (T : WithTop ℝ) ≤ firstExitIci (-ε)
        (branchTraj (extendRight0 f) hf.extendRight0 (fun _ ↦ a_neg) measurable_const 0) :=
      coe_le_firstExitIci_iff_Ico.mpr fun s hs ↦ by
        rw [htr s ⟨hs.1, hs.2.le⟩]; nlinarith [hs.2, hx.1, hxT]
    have hdpp := exitValIci_le_dpp (a := -ε) (g := g) (x₀ := 0) hlam hf.extendRight0
      hℓ.extendRight0 hT0 (fun _ ↦ a_neg) measurable_const
    dsimp only at hdpp; simp only [hτ, ↓reduceIte, htr T ⟨hT0, le_rfl⟩, hxT] at hdpp
    have hint := intervalIntegral_exp_extendRight0_cost_le hlam hf hℓ hM a_neg 0 hT0
    have hexp := mul_le_of_le_one_left (hU_nn x)
      (Real.exp_le_one_iff.mpr (by nlinarith : -lam * T ≤ 0))
    have hTM : T * M ≤ C * ε := by
      have hT_le : T ≤ ε * (1 / (-f 0 a_neg)) := by
        dsimp only [T]; rw [mul_one_div]
        exact div_le_div_of_nonneg_right (by linarith [hx.1]) hv_neg.le
      calc T * M ≤ (ε * (1 / (-f 0 a_neg))) * M := mul_le_mul_of_nonneg_right hT_le hM0
        _ = M * (1 / (-f 0 a_neg)) * ε := by ring
        _ ≤ M * max (1 / f 0 a_pos) (1 / (-f 0 a_neg)) * ε :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right _ _) hM0) hε.le
    linarith
  exact abs_le.mpr ⟨by linarith, h1⟩

private lemma abs_stateConstraintValIci_ext_sub_zero_le {lam M : ℝ} (hlam : 0 < lam)
    {f ℓ : ℝ → A → ℝ} (hf : IsBranchDynamics f) (hℓ : IsBranchCost ℓ)
    (hM0 : 0 ≤ M) (hM : ∀ x a, ℓ x a ≤ M) (hctrl : IsBranchControllable f) :
    ∃ C ≥ 0, ∀ ε > 0, ∀ x ∈ Icc (-ε) 0,
      |stateConstraintValIci lam (extendRight0 f) (extendRight0 ℓ) hf.extendRight0 (-ε) x -
        stateConstraintValIci lam (extendRight0 f) (extendRight0 ℓ) hf.extendRight0 (-ε) 0| ≤
        C * ε := by
  rcases isBranchControllable_iff.mp hctrl with ⟨a_neg, a_pos, hneg, hpos⟩
  have hv_neg : 0 < -f 0 a_neg := neg_pos.mpr hneg
  set C := M * max (1 / f 0 a_pos) (1 / (-f 0 a_neg))
  refine ⟨C, by positivity, fun ε hε x hx ↦ ?_⟩
  let U := stateConstraintValIci lam (extendRight0 f) (extendRight0 ℓ) hf.extendRight0 (-ε)
  have ha_in : ∃ u : A, 0 ≤ extendRight0 f (-ε) u :=
    ⟨a_pos, by rw [extendRight0_of_nonpos f (neg_nonpos.mpr hε.le)]; exact hpos.le⟩
  have hU_nn : ∀ y, 0 ≤ U y := fun y ↦ stateConstraintValIci_nonneg hf.extendRight0 hℓ.extendRight0
  have h1 : U x - U 0 ≤ C * ε := by
    set T := (-x) / f 0 a_pos
    have hT0 : 0 ≤ T := div_nonneg (by linarith [hx.2]) hpos.le
    have hxT : x + f 0 a_pos * T = 0 := by dsimp only [T]; field_simp [hpos.ne']; ring
    have htr := branchTraj_extendRight0_const_of_nonpos hf hT0 hx.2 hxT.le
    have hstay : ∀ s ∈ Icc 0 T, -ε ≤ branchTraj (extendRight0 f) hf.extendRight0
        (fun _ ↦ a_pos) measurable_const x s := fun s hs ↦ by
      rw [htr s hs]; nlinarith [hs.1, hx.1]
    have hdpp := stateConstraintValIci_le_dpp (a := -ε) (x₀ := x) hlam hf.extendRight0
      hℓ.extendRight0 ha_in hT0 (fun _ ↦ a_pos) measurable_const hstay
    rw [htr T ⟨hT0, le_rfl⟩, hxT] at hdpp
    have hint := intervalIntegral_exp_extendRight0_cost_le hlam hf hℓ hM a_pos x hT0
    have hexp := mul_le_of_le_one_left (hU_nn 0)
      (Real.exp_le_one_iff.mpr (by nlinarith : -lam * T ≤ 0))
    have hTM : T * M ≤ C * ε := by
      have hT_le : T ≤ ε * (1 / f 0 a_pos) := by
        dsimp only [T]; rw [mul_one_div]
        exact div_le_div_of_nonneg_right (by linarith [hx.1]) hpos.le
      calc T * M ≤ (ε * (1 / f 0 a_pos)) * M := mul_le_mul_of_nonneg_right hT_le hM0
        _ = M * (1 / f 0 a_pos) * ε := by ring
        _ ≤ M * max (1 / f 0 a_pos) (1 / (-f 0 a_neg)) * ε :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left _ _) hM0) hε.le
    linarith
  have h2 : U 0 - U x ≤ C * ε := by
    set T := (-x) / (-f 0 a_neg)
    have hT0 : 0 ≤ T := div_nonneg (by linarith [hx.2]) hv_neg.le
    have hxT : 0 + f 0 a_neg * T = x := by dsimp only [T]; field_simp [hneg.ne]; ring
    have htr := branchTraj_extendRight0_const_of_nonpos hf hT0 le_rfl (hxT.symm ▸ hx.2)
    have hstay : ∀ s ∈ Icc 0 T, -ε ≤ branchTraj (extendRight0 f) hf.extendRight0
        (fun _ ↦ a_neg) measurable_const 0 s := fun s hs ↦ by
      rw [htr s hs]; nlinarith [hs.2, hx.1, hxT]
    have hdpp := stateConstraintValIci_le_dpp (a := -ε) (x₀ := 0) hlam hf.extendRight0
      hℓ.extendRight0 ha_in hT0 (fun _ ↦ a_neg) measurable_const hstay
    rw [htr T ⟨hT0, le_rfl⟩, hxT] at hdpp
    have hint := intervalIntegral_exp_extendRight0_cost_le hlam hf hℓ hM a_neg 0 hT0
    have hexp := mul_le_of_le_one_left (hU_nn x)
      (Real.exp_le_one_iff.mpr (by nlinarith : -lam * T ≤ 0))
    have hTM : T * M ≤ C * ε := by
      have hT_le : T ≤ ε * (1 / (-f 0 a_neg)) := by
        dsimp only [T]; rw [mul_one_div]
        exact div_le_div_of_nonneg_right (by linarith [hx.1]) hv_neg.le
      calc T * M ≤ (ε * (1 / (-f 0 a_neg))) * M := mul_le_mul_of_nonneg_right hT_le hM0
        _ = M * (1 / (-f 0 a_neg)) * ε := by ring
        _ ≤ M * max (1 / f 0 a_pos) (1 / (-f 0 a_neg)) * ε :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right _ _) hM0) hε.le
    linarith
  exact abs_le.mpr ⟨by linarith, h1⟩

private lemma stateConstraintValIci_le_of_zero_vel {lam : ℝ} (hlam : 0 < lam)
    {f ℓ : ℝ → A → ℝ} (hf : IsBranchDynamics f) (hℓ : IsBranchCost ℓ)
    {a : A} (ha0 : f 0 a = 0) :
    stateConstraintValIci lam f ℓ hf 0 0 ≤ ℓ 0 a / lam := by
  have hadm : ∀ t ≥ 0, (0 : ℝ) ≤ branchTraj f hf (fun _ ↦ a) measurable_const 0 t :=
    fun t ht ↦ by rw [branchTraj_const_of_zero hf ha0 ht]
  refine (stateConstraintValIci_le_of_admissible hf hℓ (fun _ ↦ a) measurable_const hadm).trans_eq
    ?_
  rw [← discountedCost_const hlam (ℓ 0 a), discountedCost_def, discountedCost_def]
  exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
    rw [branchTraj_const_of_zero hf ha0 ht.le]

private lemma stateConstraintValIic_le_of_zero_vel {lam : ℝ} (hlam : 0 < lam)
    {f ℓ : ℝ → A → ℝ} (hf : IsBranchDynamics f) (hℓ : IsBranchCost ℓ)
    {a : A} (ha0 : f 0 a = 0) :
    stateConstraintValIic lam f ℓ hf 0 0 ≤ ℓ 0 a / lam := by
  rw [stateConstraintValIic_eq_reflect, neg_zero]
  simpa only [neg_zero] using stateConstraintValIci_le_of_zero_vel (a := a) hlam hf.reflect
    hℓ.reflect (by simp only [neg_zero, neg_eq_zero]; exact ha0)

private lemma isBoundedOn_mono {s t : Set ℝ} {u : ℝ → ℝ} (hu : IsBoundedOn t u) (h : s ⊆ t) :
    IsBoundedOn s u := by
  rcases isBoundedOn_iff.mp hu with ⟨B, hB, hle⟩
  exact isBoundedOn_iff.mpr ⟨B, hB, fun x hx ↦ hle x (h hx)⟩

end TwofoldLimitDef

/-! ### Section 2: Theorem 3.1 (Controllable Convergence, Case (i), and Erratum 1 Counterexample) -/

section Theorem31

variable {A : Type*} [TopologicalSpace A] [MeasurableSpace A] [OpensMeasurableSpace A]

omit [MeasurableSpace A] [OpensMeasurableSpace A] in
private lemma sum_inf_slopes_pos_of_lt_convex {lam c' : ℝ} (hlam : 0 < lam)
    {f₁ f₂ ℓ₁ ℓ₂ : ℝ → A → ℝ} (hf₁ : IsBranchDynamics f₁) (hf₂ : IsBranchDynamics f₂)
    (hℓ₁ : IsBranchCost ℓ₁) (hℓ₂ : IsBranchCost ℓ₂)
    (hctrl₁ : IsBranchControllable f₁) (hctrl₂ : IsBranchControllable f₂)
    (hc' : c' < twofoldConvexVal lam f₁ f₂ ℓ₁ ℓ₂) :
    0 < sInf {r : ℝ | ∃ a : A, f₁ 0 a < 0 ∧ r = (ℓ₁ 0 a - lam * c') / (-f₁ 0 a)} +
      sInf {r : ℝ | ∃ a : A, 0 < f₂ 0 a ∧ r = (ℓ₂ 0 a - lam * c') / (f₂ 0 a)} := by
  set S₁ := {r : ℝ | ∃ a : A, f₁ 0 a < 0 ∧ r = (ℓ₁ 0 a - lam * c') / (-f₁ 0 a)}
  set S₂ := {r : ℝ | ∃ a : A, 0 < f₂ 0 a ∧ r = (ℓ₂ 0 a - lam * c') / (f₂ 0 a)}
  rcases isBranchControllable_iff.mp hctrl₁ with ⟨a₁_neg, _, h₁_neg, _⟩
  rcases isBranchControllable_iff.mp hctrl₂ with ⟨_, a₂_pos, _, h₂_pos⟩
  have hS₁_ne : S₁.Nonempty := ⟨_, a₁_neg, h₁_neg, rfl⟩
  have hS₂_ne : S₂.Nonempty := ⟨_, a₂_pos, h₂_pos, rfl⟩
  set δ := (1 / hf₁.bound + 1 / hf₂.bound) * (lam * (twofoldConvexVal lam f₁ f₂ ℓ₁ ℓ₂ - c'))
  have hδ : 0 < δ := mul_pos (add_pos (div_pos one_pos hf₁.bound_pos)
    (div_pos one_pos hf₂.bound_pos)) (mul_pos hlam (sub_pos.mpr hc'))
  have hpair : ∀ r₁ ∈ S₁, ∀ r₂ ∈ S₂, δ ≤ r₁ + r₂ := by
    rintro _ ⟨a₁, ha₁, rfl⟩ _ ⟨a₂, ha₂, rfl⟩
    set v₁ := -f₁ 0 a₁; set v₂ := f₂ 0 a₂
    have hv₁ : 0 < v₁ := neg_pos.mpr ha₁; have hv₂ : 0 < v₂ := ha₂
    set μ := v₁ / (v₁ + v₂)
    have hμ_mem : (μ, a₂, a₁) ∈ twofoldA0 f₁ f₂ := by
      refine mem_twofoldA0_iff.mpr ⟨⟨by positivity, (div_le_one (by linarith)).mpr (by linarith)⟩,
        ?_, ha₁.le, ha₂.le⟩
      dsimp only [μ, v₁, v₂]; field_simp [(by linarith : -f₁ 0 a₁ + f₂ 0 a₂ ≠ 0)]; ring
    have hconv := twofoldConvexVal_le hlam hℓ₁ hℓ₂ hμ_mem
    have hcost_ge : lam * (twofoldConvexVal lam f₁ f₂ ℓ₁ ℓ₂ - c') ≤
        μ * ℓ₂ 0 a₂ + (1 - μ) * ℓ₁ 0 a₁ - lam * c' := by
      have h1 := mul_le_mul_of_nonneg_left hconv hlam.le
      rw [← mul_assoc, mul_one_div_cancel hlam.ne', one_mul] at h1; linarith
    have hsum_eq : (ℓ₁ 0 a₁ - lam * c') / v₁ + (ℓ₂ 0 a₂ - lam * c') / v₂ =
        (1 / v₁ + 1 / v₂) * (μ * ℓ₂ 0 a₂ + (1 - μ) * ℓ₁ 0 a₁ - lam * c') := by
      dsimp only [μ]; field_simp [hv₁.ne', hv₂.ne', (add_pos hv₁ hv₂).ne']; ring
    have hv₁_le : v₁ ≤ hf₁.bound := by
      have h := hf₁.abs_le_bound 0 a₁; rw [abs_of_neg ha₁] at h; exact h
    have hv₂_le : v₂ ≤ hf₂.bound := by
      have h := hf₂.abs_le_bound 0 a₂; rw [abs_of_pos ha₂] at h; exact h
    have hfac : 1 / hf₁.bound + 1 / hf₂.bound ≤ 1 / v₁ + 1 / v₂ :=
      add_le_add (one_div_le_one_div_of_le hv₁ hv₁_le) (one_div_le_one_div_of_le hv₂ hv₂_le)
    rw [hsum_eq]
    exact (mul_le_mul_of_nonneg_right hfac (mul_nonneg hlam.le (sub_pos.mpr hc').le)).trans
      (mul_le_mul_of_nonneg_left hcost_ge (by positivity))
  have h1 : ∀ r₂ ∈ S₂, δ - sInf S₁ ≤ r₂ := fun r₂ hr₂ ↦ by
    have := le_csInf hS₁_ne fun r₁ hr₁ ↦ show δ - r₂ ≤ r₁ by linarith [hpair r₁ hr₁ r₂ hr₂]
    linarith
  have h2 : δ - sInf S₁ ≤ sInf S₂ := le_csInf hS₂_ne h1
  linarith

private lemma twoThermostatVal_ext_zero_tendsto [CompactSpace A] {lam : ℝ} (hlam : 0 < lam)
    {f₁ f₂ ℓ₁ ℓ₂ : ℝ → A → ℝ} (hf₁ : IsBranchDynamics f₁) (hf₂ : IsBranchDynamics f₂)
    (hℓ₁ : IsBranchCost ℓ₁) (hℓ₂ : IsBranchCost ℓ₂)
    (hctrl₁ : IsBranchControllable f₁) (hctrl₂ : IsBranchControllable f₂) :
    let g₀ := min (twofoldConvexVal lam f₁ f₂ ℓ₁ ℓ₂)
      (min (stateConstraintValIic lam f₂ ℓ₂ hf₂ 0 0) (stateConstraintValIci lam f₁ ℓ₁ hf₁ 0 0))
    Tendsto (fun ε ↦ twoThermostatVal lam ε (extendRight0 f₁) (extendLeft0 f₂)
        (extendRight0 ℓ₁) (extendLeft0 ℓ₂) hf₁.extendRight0 hf₂.extendLeft0 true 0)
        (𝓝[>] 0) (𝓝 g₀) ∧
      Tendsto (fun ε ↦ twoThermostatVal lam ε (extendRight0 f₁) (extendLeft0 f₂)
        (extendRight0 ℓ₁) (extendLeft0 ℓ₂) hf₁.extendRight0 hf₂.extendLeft0 false 0)
        (𝓝[>] 0) (𝓝 g₀) := by
  intro g₀
  let V₁ : ℝ → ℝ → ℝ := fun ε ↦ twoThermostatVal lam ε (extendRight0 f₁) (extendLeft0 f₂)
    (extendRight0 ℓ₁) (extendLeft0 ℓ₂) hf₁.extendRight0 hf₂.extendLeft0 true
  let V₂ : ℝ → ℝ → ℝ := fun ε ↦ twoThermostatVal lam ε (extendRight0 f₁) (extendLeft0 f₂)
    (extendRight0 ℓ₁) (extendLeft0 ℓ₂) hf₁.extendRight0 hf₂.extendLeft0 false
  rcases isBranchControllable_iff.mp hctrl₁ with ⟨a₁_neg, a₁_pos, h₁_neg, h₁_pos⟩
  rcases isBranchControllable_iff.mp hctrl₂ with ⟨a₂_neg, a₂_pos, h₂_neg, h₂_pos⟩
  rcases twoThermostatVal_ext_boundary_closeness hlam hf₁ hf₂ hℓ₁ hℓ₂ hctrl₁ hctrl₂ with
    ⟨C, hC0, ε_cl, hε_cl, hcl⟩
  have hboth : ∀ η > 0, ∃ ε_tot > 0, ∀ ε ∈ Ioo 0 ε_tot,
      |V₁ ε 0 - g₀| < η ∧ |V₂ ε 0 - g₀| < η := by
    intro η hη
    set ε_c := min ε_cl (η / (4 * (C + 1)))
    have hε_c : 0 < ε_c := lt_min hε_cl (by positivity)
    have hCε : ∀ ε ∈ Ioo 0 ε_c, C * ε < η / 4 := fun ε hε ↦ by
      have hlt : ε < η / (4 * (C + 1)) := hε.2.trans_le (min_le_right _ _)
      have h1 := (lt_div_iff₀ (by positivity : 0 < 4 * (C + 1))).mp hlt
      nlinarith [hε.1]
    have hup : ∃ ε_u > 0, ∀ ε ∈ Ioo 0 ε_u, V₁ ε 0 < g₀ + η ∧ V₂ ε 0 < g₀ + η := by
      have hne : (twofoldA0 f₁ f₂).Nonempty :=
        nonempty_twofoldA0 ⟨a₁_neg, a₂_pos, h₁_neg.le, h₂_pos.le⟩
      rcases exists_mem_twofoldA0_eq lam hf₁ hf₂ hℓ₁ hℓ₂ hne with ⟨⟨μ, a₂, a₁⟩, hz, hconv_eq⟩
      rcases mem_twofoldA0_iff.mp hz with ⟨hμ, hbal, hf1_le, hf2_ge⟩
      have hsc_bd : ∀ ε ∈ Ioo 0 ε_c,
          V₁ ε 0 < min (stateConstraintValIic lam f₂ ℓ₂ hf₂ 0 0)
            (stateConstraintValIci lam f₁ ℓ₁ hf₁ 0 0) + η ∧
          V₂ ε 0 < min (stateConstraintValIic lam f₂ ℓ₂ hf₂ 0 0)
            (stateConstraintValIci lam f₁ ℓ₁ hf₁ 0 0) + η := fun ε hε ↦ by
        have h1 := twoThermostatVal_ext_le_stateConstraintIci (x := 0) hlam hε.1 hf₁ hf₂ hℓ₁ hℓ₂
          ⟨a₁_pos, h₁_pos.le⟩ le_rfl
        have h2 := twoThermostatVal_ext_le_stateConstraintIic (x := 0) hlam hε.1 hf₁ hf₂ hℓ₁ hℓ₂
          ⟨a₂_neg, h₂_neg.le⟩ le_rfl
        have hc0 := (hcl ε ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩).2.1
        have hCe := hCε ε hε
        dsimp only [V₁, V₂]
        rw [min_add]
        exact ⟨lt_min (by linarith [(abs_le.mp hc0).2]) (by linarith),
          lt_min (by linarith) (by linarith [(abs_le.mp hc0).1])⟩
      by_cases h1lt : f₁ 0 a₁ < 0
      · by_cases h2gt : 0 < f₂ 0 a₂
        · have hμ_eq : μ = (-f₁ 0 a₁) / (f₂ 0 a₂ - f₁ 0 a₁) := by
            dsimp only at hbal
            exact (eq_div_iff (by linarith : f₂ 0 a₂ - f₁ 0 a₁ ≠ 0)).mpr (by linarith)
          rcases twoThermostatVal_ext_le_switching_asymp hlam hf₁ hf₂ hℓ₁ hℓ₂ hctrl₁ hctrl₂
              h1lt h2gt (show 0 < η / 4 by positivity) with ⟨ε_sw, hε_sw, hsw⟩
          refine ⟨min ε_c ε_sw, lt_min hε_c hε_sw, fun ε hε ↦ ?_⟩
          have hsc := hsc_bd ε ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩
          have hsw' := hsw ε ⟨hε.1, hε.2.trans_le (min_le_right _ _)⟩
          have hconv_div : (μ * ℓ₂ 0 a₂ + (1 - μ) * ℓ₁ 0 a₁) / lam =
              twofoldConvexVal lam f₁ f₂ ℓ₁ ℓ₂ := by rw [hconv_eq]; ring
          rw [← hμ_eq, hconv_div] at hsw'
          have hcl' := hcl ε ⟨hε.1, (hε.2.trans_le (min_le_left _ _)).trans_le (min_le_left _ _)⟩
          have hCe := hCε ε ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩
          have hV1_lt : V₁ ε 0 < twofoldConvexVal lam f₁ f₂ ℓ₁ ℓ₂ + η := by
            linarith [(abs_le.mp hcl'.2.2.1).2]
          have hV2_lt : V₂ ε 0 < twofoldConvexVal lam f₁ f₂ ℓ₁ ℓ₂ + η := by
            linarith [(abs_le.mp hcl'.2.1).1, (abs_le.mp hcl'.2.2.1).2]
          exact ⟨by dsimp only [g₀]; rw [min_add]; exact lt_min hV1_lt hsc.1,
            by dsimp only [g₀]; rw [min_add]; exact lt_min hV2_lt hsc.2⟩
        · have hf2_eq : f₂ 0 a₂ = 0 := le_antisymm (not_lt.mp h2gt) hf2_ge
          have hμ1 : μ = 1 := by
            dsimp only at hbal; rw [hf2_eq, mul_zero, zero_add] at hbal
            rcases mul_eq_zero.mp hbal with h | h
            · linarith
            · exact absurd h h1lt.ne
          have hg₀_eq : g₀ = min (stateConstraintValIic lam f₂ ℓ₂ hf₂ 0 0)
              (stateConstraintValIci lam f₁ ℓ₁ hf₁ 0 0) := by
            refine min_eq_right ((min_le_left _ _).trans ?_)
            have hsc2 := stateConstraintValIic_le_of_zero_vel hlam hf₂ hℓ₂ hf2_eq
            rw [hconv_eq, hμ1]; simpa [div_eq_inv_mul] using hsc2
          exact ⟨ε_c, hε_c, fun ε hε ↦ hg₀_eq ▸ hsc_bd ε hε⟩
      · have hf1_eq : f₁ 0 a₁ = 0 := le_antisymm hf1_le (not_lt.mp h1lt)
        have hsc1 := stateConstraintValIci_le_of_zero_vel hlam hf₁ hℓ₁ hf1_eq
        have hg₀_eq : g₀ = min (stateConstraintValIic lam f₂ ℓ₂ hf₂ 0 0)
            (stateConstraintValIci lam f₁ ℓ₁ hf₁ 0 0) := by
          refine min_eq_right ?_
          by_cases h2gt : 0 < f₂ 0 a₂
          · have hμ0 : μ = 0 := by
              dsimp only at hbal; rw [hf1_eq, mul_zero, add_zero] at hbal
              exact (mul_eq_zero.mp hbal).resolve_right h2gt.ne'
            rw [hconv_eq, hμ0]
            exact (min_le_right _ _).trans (by simpa [div_eq_inv_mul] using hsc1)
          · have hf2_eq : f₂ 0 a₂ = 0 := le_antisymm (not_lt.mp h2gt) hf2_ge
            have hsc2 := stateConstraintValIic_le_of_zero_vel hlam hf₂ hℓ₂ hf2_eq
            have hmin_le : min (stateConstraintValIic lam f₂ ℓ₂ hf₂ 0 0)
                (stateConstraintValIci lam f₁ ℓ₁ hf₁ 0 0) ≤
                μ * (ℓ₂ 0 a₂ / lam) + (1 - μ) * (ℓ₁ 0 a₁ / lam) := by
              have h1 := (min_le_left _ (stateConstraintValIci lam f₁ ℓ₁ hf₁ 0 0)).trans hsc2
              have h2 := (min_le_right (stateConstraintValIic lam f₂ ℓ₂ hf₂ 0 0) _).trans hsc1
              have h1m := mul_le_mul_of_nonneg_left h1 hμ.1
              have h2m := mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hμ.2)
              linarith
            refine hmin_le.trans_eq ?_; rw [hconv_eq]; ring
        exact ⟨ε_c, hε_c, fun ε hε ↦ hg₀_eq ▸ hsc_bd ε hε⟩
    set c₀ := g₀ - η / 2
    set c' := g₀ - η / 4
    have hc₀ : c₀ < c' := by dsimp only [c₀, c']; linarith
    have hc'_lt : c' < g₀ := by dsimp only [c']; linarith
    have hsum_pos := sum_inf_slopes_pos_of_lt_convex hlam hf₁ hf₂ hℓ₁ hℓ₂ hctrl₁ hctrl₂
      (hc'_lt.trans_le (min_le_left _ _))
    rcases twoThermostatVal_ext_ge_of_sum_slopes_pos hlam hf₁ hf₂ hℓ₁ hℓ₂ hctrl₁ hctrl₂ hc₀
        (hc'_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
        (hc'_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))) hsum_pos with
      ⟨ε_lo, hε_lo, hlo⟩
    rcases hup with ⟨ε_u, hε_u, hup⟩
    refine ⟨min ε_c (min ε_u ε_lo), lt_min hε_c (lt_min hε_u hε_lo), fun ε hε ↦ ?_⟩
    have hεc : ε ∈ Ioo 0 ε_c := ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩
    have hεu : ε ∈ Ioo 0 ε_u := ⟨hε.1, hε.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
    have hεl : ε ∈ Ioo 0 ε_lo := ⟨hε.1, hε.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
    rcases hup ε hεu with ⟨hV1_up, hV2_up⟩
    have hcl' := hcl ε ⟨hε.1, hεc.2.trans_le (min_le_left _ _)⟩
    have hCe := hCε ε hεc
    have hlo_both : g₀ - η < V₁ ε 0 ∧ g₀ - η < V₂ ε 0 := by
      rcases hlo ε hεl with h1 | h2
      · have hV1_gt : g₀ - 3 * η / 4 < V₁ ε 0 := by
          dsimp only [c₀] at h1; linarith [(abs_le.mp hcl'.2.2.1).1]
        exact ⟨by linarith, by linarith [(abs_le.mp hcl'.2.1).2]⟩
      · have hV2_gt : g₀ - 3 * η / 4 < V₂ ε 0 := by
          dsimp only [c₀] at h2; linarith [(abs_le.mp hcl'.2.2.2).1]
        exact ⟨by linarith [(abs_le.mp hcl'.2.1).1], by linarith⟩
    exact ⟨abs_lt.mpr ⟨by linarith [hlo_both.1], by linarith⟩,
      abs_lt.mpr ⟨by linarith [hlo_both.2], by linarith⟩⟩
  refine ⟨Metric.tendsto_nhds.mpr fun η hη ↦ ?_, Metric.tendsto_nhds.mpr fun η hη ↦ ?_⟩
  · rcases hboth η hη with ⟨ε₀, hε₀, h⟩
    exact eventually_of_mem (Ioo_mem_nhdsGT hε₀) fun ε hε ↦ by
      rw [Real.dist_eq]; exact (h ε hε).1
  · rcases hboth η hη with ⟨ε₀, hε₀, h⟩
    exact eventually_of_mem (Ioo_mem_nhdsGT hε₀) fun ε hε ↦ by
      rw [Real.dist_eq]; exact (h ε hε).2

private lemma isViscositySolOn_ext_true_Ioi {lam ε : ℝ} (hlam : 0 < lam) (hε : 0 < ε)
    {f₁ f₂ ℓ₁ ℓ₂ : ℝ → A → ℝ} (hf₁ : IsBranchDynamics f₁) (hf₂ : IsBranchDynamics f₂)
    (hℓ₁ : IsBranchCost ℓ₁) (hℓ₂ : IsBranchCost ℓ₂)
    (hctrl₁ : IsBranchControllable f₁) (hctrl₂ : IsBranchControllable f₂) :
    IsViscositySolOn lam (branchHamiltonian f₁ ℓ₁) (Set.Ioi 0)
      (twoThermostatVal lam ε (extendRight0 f₁) (extendLeft0 f₂) (extendRight0 ℓ₁) (extendLeft0 ℓ₂)
        hf₁.extendRight0 hf₂.extendLeft0 true) := by
  have hex := (twoThermostatVal_ext_isExitSol hlam hε hf₁ hf₂ hℓ₁ hℓ₂ hctrl₁ hctrl₂).2.2.2.2.1
  rw [isExitViscositySolIci_iff, isExitViscositySubsolIci_iff,
    isExitViscositySupersolIci_iff] at hex
  have hsub_ioi : Set.Ioi (0 : ℝ) ⊆ Set.Ioi (-ε) := fun x hx ↦ show -ε < x by
    have : (0 : ℝ) < x := hx; linarith
  have hsub := hex.1.2.1.mono_open hsub_ioi isOpen_Ioi
  have hsup := hex.2.2.1.mono_open hsub_ioi isOpen_Ioi
  refine isViscositySolOn_iff.mpr ⟨isViscositySubsolOn_iff.mpr ⟨hsub.continuousOn,
      fun x₀ hx₀ φ hφ hm ↦ ?_⟩,
    isViscositySupersolOn_iff.mpr ⟨hsup.continuousOn, fun x₀ hx₀ φ hφ hm ↦ ?_⟩⟩
  · have h := hsub.subsol_ineq hx₀ hφ hm
    rwa [branchHamiltonian_extendRight0_of_nonneg f₁ ℓ₁ (le_of_lt hx₀)] at h
  · have h := hsup.supersol_ineq hx₀ hφ hm
    rwa [branchHamiltonian_extendRight0_of_nonneg f₁ ℓ₁ (le_of_lt hx₀)] at h

private lemma isViscositySolOn_ext_false_Iio {lam ε : ℝ} (hlam : 0 < lam) (hε : 0 < ε)
    {f₁ f₂ ℓ₁ ℓ₂ : ℝ → A → ℝ} (hf₁ : IsBranchDynamics f₁) (hf₂ : IsBranchDynamics f₂)
    (hℓ₁ : IsBranchCost ℓ₁) (hℓ₂ : IsBranchCost ℓ₂)
    (hctrl₁ : IsBranchControllable f₁) (hctrl₂ : IsBranchControllable f₂) :
    IsViscositySolOn lam (branchHamiltonian f₂ ℓ₂) (Set.Iio 0)
      (twoThermostatVal lam ε (extendRight0 f₁) (extendLeft0 f₂) (extendRight0 ℓ₁) (extendLeft0 ℓ₂)
        hf₁.extendRight0 hf₂.extendLeft0 false) := by
  have hex := (twoThermostatVal_ext_isExitSol hlam hε hf₁ hf₂ hℓ₁ hℓ₂ hctrl₁ hctrl₂).2.2.2.2.2
  rw [isExitViscositySolIic_iff, isExitViscositySubsolIic_iff,
    isExitViscositySupersolIic_iff] at hex
  have hsub_iio : Set.Iio (0 : ℝ) ⊆ Set.Iio ε := fun x hx ↦ show x < ε by
    have : x < (0 : ℝ) := hx; linarith
  have hsub := hex.1.2.1.mono_open hsub_iio isOpen_Iio
  have hsup := hex.2.2.1.mono_open hsub_iio isOpen_Iio
  refine isViscositySolOn_iff.mpr ⟨isViscositySubsolOn_iff.mpr ⟨hsub.continuousOn,
      fun x₀ hx₀ φ hφ hm ↦ ?_⟩,
    isViscositySupersolOn_iff.mpr ⟨hsup.continuousOn, fun x₀ hx₀ φ hφ hm ↦ ?_⟩⟩
  · have h := hsub.subsol_ineq hx₀ hφ hm
    rwa [branchHamiltonian_extendLeft0_of_nonpos f₂ ℓ₂ (le_of_lt hx₀)] at h
  · have h := hsup.supersol_ineq hx₀ hφ hm
    rwa [branchHamiltonian_extendLeft0_of_nonpos f₂ ℓ₂ (le_of_lt hx₀)] at h

/-- **Theorem 3.1 (Controllable Case, `\label{th:2junction}`, `\label{eq:Sistema2junction}`)**:
Under compact `A`, `0 < lam`, standing branch dynamics and running costs, and controllability on
both branches at `0`, `twofoldLimitVal` is bounded, continuous on `ℝ`, takes the exact junction
value `min (twofoldConvexVal lam f₁ f₂ ℓ₁ ℓ₂) (min V_{sc(-1)}(0) V_{sc(1)}(0))` at `0`, is the
unique bounded continuous viscosity solution of the two half-line HJB equations with that junction
datum, and is the uniform limit as `ε → 0⁺` of `\tilde{V}_ε` on `ℝ \ {0}` as well as of
`V_ε(·, true)` on `[0, ∞)` and `V_ε(·, false)` on `(-∞, 0]`. -/
theorem theorem_3_1_controllable [CompactSpace A] {lam : ℝ} (hlam : 0 < lam)
    {f₁ f₂ ℓ₁ ℓ₂ : ℝ → A → ℝ} (hf₁ : IsBranchDynamics f₁) (hf₂ : IsBranchDynamics f₂)
    (hℓ₁ : IsBranchCost ℓ₁) (hℓ₂ : IsBranchCost ℓ₂)
    (hctrl₁ : IsBranchControllable f₁) (hctrl₂ : IsBranchControllable f₂) :
    let V := twofoldLimitVal lam f₁ f₂ ℓ₁ ℓ₂ hf₁ hf₂
    let g₀ := min (twofoldConvexVal lam f₁ f₂ ℓ₁ ℓ₂)
      (min (stateConstraintValIic lam f₂ ℓ₂ hf₂ 0 0) (stateConstraintValIci lam f₁ ℓ₁ hf₁ 0 0))
    Continuous V ∧ IsBoundedOn Set.univ V ∧ V 0 = g₀ ∧
      IsViscositySolOn lam (branchHamiltonian f₁ ℓ₁) (Set.Ioi 0) V ∧
      IsViscositySolOn lam (branchHamiltonian f₂ ℓ₂) (Set.Iio 0) V ∧
      (∀ U : ℝ → ℝ, Continuous U → IsBoundedOn Set.univ U → U 0 = g₀ →
        IsViscositySolOn lam (branchHamiltonian f₁ ℓ₁) (Set.Ioi 0) U →
        IsViscositySolOn lam (branchHamiltonian f₂ ℓ₂) (Set.Iio 0) U →
        ∀ x : ℝ, U x = V x) ∧
      TendstoUniformlyOn (fun ε x ↦ tildeThermostatVal lam ε f₁ f₂ ℓ₁ ℓ₂ hf₁ hf₂ x)
        V (𝓝[>] 0) ({0}ᶜ) ∧
      TendstoUniformlyOn
        (fun ε x ↦ twoThermostatVal lam ε (extendRight0 f₁) (extendLeft0 f₂)
          (extendRight0 ℓ₁) (extendLeft0 ℓ₂) hf₁.extendRight0 hf₂.extendLeft0 true x)
        V (𝓝[>] 0) (Set.Ici 0) ∧
      TendstoUniformlyOn
        (fun ε x ↦ twoThermostatVal lam ε (extendRight0 f₁) (extendLeft0 f₂)
          (extendRight0 ℓ₁) (extendLeft0 ℓ₂) hf₁.extendRight0 hf₂.extendLeft0 false x)
        V (𝓝[>] 0) (Set.Iic 0) := by
  intro V g₀
  have hc₁0 : IsControllableAt f₁ 0 := isControllableAt_zero_iff.mpr hctrl₁
  have hc₂0 : IsControllableAt f₂ 0 := isControllableAt_zero_iff.mpr hctrl₂
  have hV_Ici : Set.EqOn V (exitValIci lam f₁ ℓ₁ hf₁ 0 g₀) (Set.Ici 0) :=
    fun x hx ↦ twofoldLimitVal_of_nonneg lam f₁ f₂ ℓ₁ ℓ₂ hf₁ hf₂ hx
  have hV_Iic : Set.EqOn V (exitValIic lam f₂ ℓ₂ hf₂ 0 g₀) (Set.Iic 0) :=
    fun x hx ↦ twofoldLimitVal_of_nonpos hlam hf₁ hf₂ hℓ₁ hℓ₂
      (isControllableAt_iff.mp hc₁0).1 (isControllableAt_iff.mp hc₂0).2 hx
  have hV0 : V 0 = g₀ := twofoldLimitVal_zero hlam hf₁ hf₂ hℓ₁ (isControllableAt_iff.mp hc₁0).1
  have hcont_Ici : ContinuousOn V (Set.Ici 0) :=
    (continuousOn_exitValIci hlam hf₁ hℓ₁ hc₁0).congr hV_Ici
  have hcont_Iic : ContinuousOn V (Set.Iic 0) :=
    (continuousOn_exitValIic hlam hf₂ hℓ₂ hc₂0).congr hV_Iic
  have hV_cont : Continuous V := by
    rw [← continuousOn_univ, show (Set.univ : Set ℝ) = Set.Iic 0 ∪ Set.Ici 0 by ext x; simp]
    exact hcont_Iic.union_of_isClosed hcont_Ici isClosed_Iic isClosed_Ici
  have hbdd_Ici : IsBoundedOn (Set.Ici 0) V := by
    rcases isBoundedOn_iff.mp (isBoundedOn_exitValIci (lam := lam) (a := 0) (g := g₀)
      hlam hf₁ hℓ₁) with ⟨B, hB, hle⟩
    exact isBoundedOn_iff.mpr ⟨B, hB, fun x hx ↦ by rw [hV_Ici hx]; exact hle x hx⟩
  have hbdd_Iic : IsBoundedOn (Set.Iic 0) V := by
    rcases isBoundedOn_iff.mp (isBoundedOn_exitValIic (lam := lam) (b := 0) (g := g₀)
      hlam hf₂ hℓ₂) with ⟨B, hB, hle⟩
    exact isBoundedOn_iff.mpr ⟨B, hB, fun x hx ↦ by rw [hV_Iic hx]; exact hle x hx⟩
  have hV_bdd : IsBoundedOn Set.univ V := by
    rcases isBoundedOn_iff.mp hbdd_Ici with ⟨B₁, hB₁, h1⟩
    rcases isBoundedOn_iff.mp hbdd_Iic with ⟨B₂, _, h2⟩
    refine isBoundedOn_iff.mpr ⟨max B₁ B₂, hB₁.trans (le_max_left _ _), fun x _ ↦ ?_⟩
    rcases le_total 0 x with hx | hx
    · exact (h1 x hx).trans (le_max_left _ _)
    · exact (h2 x hx).trans (le_max_right _ _)
  have hsol₁ : IsViscositySolOn lam (branchHamiltonian f₁ ℓ₁) (Set.Ioi 0) V := by
    have h := isExitViscositySolIci_exitValIci (g := g₀) hlam hf₁ hℓ₁ hc₁0
    rw [isExitViscositySolIci_iff, isExitViscositySubsolIci_iff,
      isExitViscositySupersolIci_iff] at h
    exact isViscositySolOn_iff.mpr
      ⟨h.1.2.1.congr (hV_Ici.symm.mono Ioi_subset_Ici_self),
       h.2.2.1.congr (hV_Ici.symm.mono Ioi_subset_Ici_self)⟩
  have hsol₂ : IsViscositySolOn lam (branchHamiltonian f₂ ℓ₂) (Set.Iio 0) V := by
    have h := isExitViscositySolIic_exitValIic (g := g₀) hlam hf₂ hℓ₂ hc₂0
    rw [isExitViscositySolIic_iff, isExitViscositySubsolIic_iff,
      isExitViscositySupersolIic_iff] at h
    exact isViscositySolOn_iff.mpr
      ⟨h.1.2.1.congr (hV_Iic.symm.mono Iio_subset_Iic_self),
       h.2.2.1.congr (hV_Iic.symm.mono Iio_subset_Iic_self)⟩
  have hH₁ := isRegularHamiltonian1D_branchHamiltonian hf₁ hℓ₁
  have hH₂ := isRegularHamiltonian1D_branchHamiltonian hf₂ hℓ₂
  have huniq : ∀ U : ℝ → ℝ, Continuous U → IsBoundedOn Set.univ U → U 0 = g₀ →
      IsViscositySolOn lam (branchHamiltonian f₁ ℓ₁) (Set.Ioi 0) U →
      IsViscositySolOn lam (branchHamiltonian f₂ ℓ₂) (Set.Iio 0) U → ∀ x : ℝ, U x = V x := by
    intro U hUc hUb hU0 hUs₁ hUs₂ x
    rcases le_total 0 x with hx | hx
    · exact eqOn_Ici_of_isViscositySolOn hlam hH₁ hUc.continuousOn hcont_Ici
        (isBoundedOn_mono hUb (subset_univ _)) hbdd_Ici hUs₁ hsol₁ (hU0.trans hV0.symm) hx
    · exact eqOn_Iic_of_isViscositySolOn hlam hH₂ hUc.continuousOn hcont_Iic
        (isBoundedOn_mono hUb (subset_univ _)) hbdd_Iic hUs₂ hsol₂ (hU0.trans hV0.symm) hx
  rcases twoThermostatVal_ext_zero_tendsto hlam hf₁ hf₂ hℓ₁ hℓ₂ hctrl₁ hctrl₂ with ⟨ht₁, ht₂⟩
  change Tendsto _ _ (𝓝 g₀) at ht₁ ht₂
  rw [← hV0] at ht₁ ht₂
  have hunif₁ : TendstoUniformlyOn
      (fun ε x ↦ twoThermostatVal lam ε (extendRight0 f₁) (extendLeft0 f₂)
        (extendRight0 ℓ₁) (extendLeft0 ℓ₂) hf₁.extendRight0 hf₂.extendLeft0 true x)
      V (𝓝[>] 0) (Set.Ici 0) := by
    rw [Metric.tendstoUniformlyOn_iff]; intro η hη
    filter_upwards [Metric.tendsto_nhds.mp ht₁ η hη, self_mem_nhdsWithin] with ε hε0
      (hε : 0 < ε) x (hx : 0 ≤ x)
    have hst := twoThermostatVal_ext_isExitSol hlam hε hf₁ hf₂ hℓ₁ hℓ₂ hctrl₁ hctrl₂
    have hsub_le : Set.Ici (0 : ℝ) ⊆ Set.Ici (-ε) := fun y (hy : 0 ≤ y) ↦ by
      change -ε ≤ y; linarith
    have hcomp := abs_sub_le_abs_sub_Ici hlam hH₁
      (hst.2.2.1.mono hsub_le) hcont_Ici (isBoundedOn_mono hst.1 hsub_le) hbdd_Ici
      (isViscositySolOn_ext_true_Ioi hlam hε hf₁ hf₂ hℓ₁ hℓ₂ hctrl₁ hctrl₂) hsol₁ x hx
    rw [Real.dist_eq] at hε0 ⊢; rw [abs_sub_comm]; exact hcomp.trans_lt hε0
  have hunif₂ : TendstoUniformlyOn
      (fun ε x ↦ twoThermostatVal lam ε (extendRight0 f₁) (extendLeft0 f₂)
        (extendRight0 ℓ₁) (extendLeft0 ℓ₂) hf₁.extendRight0 hf₂.extendLeft0 false x)
      V (𝓝[>] 0) (Set.Iic 0) := by
    rw [Metric.tendstoUniformlyOn_iff]; intro η hη
    filter_upwards [Metric.tendsto_nhds.mp ht₂ η hη, self_mem_nhdsWithin] with ε hε0
      (hε : 0 < ε) x (hx : x ≤ 0)
    have hst := twoThermostatVal_ext_isExitSol hlam hε hf₁ hf₂ hℓ₁ hℓ₂ hctrl₁ hctrl₂
    have hsub_le : Set.Iic (0 : ℝ) ⊆ Set.Iic ε := fun y (hy : y ≤ 0) ↦ by
      change y ≤ ε; linarith
    have hcomp := abs_sub_le_abs_sub_Iic hlam hH₂
      (hst.2.2.2.1.mono hsub_le) hcont_Iic (isBoundedOn_mono hst.2.1 hsub_le) hbdd_Iic
      (isViscositySolOn_ext_false_Iio hlam hε hf₁ hf₂ hℓ₁ hℓ₂ hctrl₁ hctrl₂) hsol₂ x hx
    rw [Real.dist_eq] at hε0 ⊢; rw [abs_sub_comm]; exact hcomp.trans_lt hε0
  have hunif_tilde : TendstoUniformlyOn (fun ε x ↦ tildeThermostatVal lam ε f₁ f₂ ℓ₁ ℓ₂ hf₁ hf₂ x)
      V (𝓝[>] 0) ({0}ᶜ) := by
    rw [Metric.tendstoUniformlyOn_iff]; intro η hη
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif₁ η hη,
      Metric.tendstoUniformlyOn_iff.mp hunif₂ η hη] with ε h1 h2 x hx
    rcases lt_or_gt_of_ne (mem_compl_singleton_iff.mp hx) with hlt | hgt
    · rw [tildeThermostatVal_of_neg lam ε f₁ f₂ ℓ₁ ℓ₂ hf₁ hf₂ hlt]; exact h2 x hlt.le
    · rw [tildeThermostatVal_of_nonneg lam ε f₁ f₂ ℓ₁ ℓ₂ hf₁ hf₂ hgt.le]; exact h1 x hgt.le
  exact ⟨hV_cont, hV_bdd, hV0, hsol₁, hsol₂, huniq, hunif_tilde, hunif₁, hunif₂⟩

/-- **Theorem 3.1, Case (i) (`\label{th:2junction}`)**: when all controls on branch `-1` point
inward at `0` (`∀ a, f₂ 0 a ≤ 0`) and branch `+1` is controllable at `0`, `V_ε(·, false)`
converges uniformly (in fact identically) on `(-∞, 0]` to `V_{sc(-1)}` and `V_ε(·, true)`
converges uniformly on `[0, ∞)` to the exit-time viscosity solution on `[0, ∞)` with boundary
datum `V_{sc(-1)}(0)`. -/
theorem theorem_3_1_case_i {lam : ℝ} (hlam : 0 < lam)
    {f₁ f₂ ℓ₁ ℓ₂ : ℝ → A → ℝ} (hf₁ : IsBranchDynamics f₁) (hf₂ : IsBranchDynamics f₂)
    (hℓ₁ : IsBranchCost ℓ₁) (hℓ₂ : IsBranchCost ℓ₂)
    (hctrl₁ : IsBranchControllable f₁) (hnonpos : ∀ a : A, f₂ 0 a ≤ 0) :
    let W₂ := stateConstraintValIic lam f₂ ℓ₂ hf₂ 0
    let W₁ := exitValIci lam f₁ ℓ₁ hf₁ 0 (W₂ 0)
    ContinuousOn W₂ (Set.Iic 0) ∧ ContinuousOn W₁ (Set.Ici 0) ∧
      IsExitViscositySolIci lam (branchHamiltonian f₁ ℓ₁) 0 (W₂ 0) W₁ ∧
      TendstoUniformlyOn
        (fun ε x ↦ twoThermostatVal lam ε (extendRight0 f₁) (extendLeft0 f₂)
          (extendRight0 ℓ₁) (extendLeft0 ℓ₂) hf₁.extendRight0 hf₂.extendLeft0 false x)
        W₂ (𝓝[>] 0) (Set.Iic 0) ∧
      TendstoUniformlyOn
        (fun ε x ↦ twoThermostatVal lam ε (extendRight0 f₁) (extendLeft0 f₂)
          (extendRight0 ℓ₁) (extendLeft0 ℓ₂) hf₁.extendRight0 hf₂.extendLeft0 true x)
        W₁ (𝓝[>] 0) (Set.Ici 0) ∧
      TendstoUniformlyOn (fun ε x ↦ tildeThermostatVal lam ε f₁ f₂ ℓ₁ ℓ₂ hf₁ hf₂ x)
        (fun x ↦ if 0 ≤ x then W₁ x else W₂ x) (𝓝[>] 0) ({0}ᶜ) := by
  intro W₂ W₁
  have _ : Nonempty A := hctrl₁.nonempty
  have hc₁0 : IsControllableAt f₁ 0 := isControllableAt_zero_iff.mpr hctrl₁
  have hW₂_cont : ContinuousOn W₂ (Set.Iic 0) :=
    continuousOn_stateConstraintValIic_of_forall_nonpos hlam hf₂ hℓ₂ hnonpos
  have hW₁_cont : ContinuousOn W₁ (Set.Ici 0) := continuousOn_exitValIci hlam hf₁ hℓ₁ hc₁0
  have hW₁_exit : IsExitViscositySolIci lam (branchHamiltonian f₁ ℓ₁) 0 (W₂ 0) W₁ :=
    isExitViscositySolIci_exitValIci hlam hf₁ hℓ₁ hc₁0
  have hV₂_eq : ∀ ε > 0, ∀ x ≤ 0,
      twoThermostatVal lam ε (extendRight0 f₁) (extendLeft0 f₂) (extendRight0 ℓ₁) (extendLeft0 ℓ₂)
        hf₁.extendRight0 hf₂.extendLeft0 false x = W₂ x := fun ε hε x hx ↦ by
    have h1 := twoThermostatVal_eq_stateConstraintIic_of_forall_nonpos hlam hε hf₁.extendRight0
      hf₂.extendLeft0 hℓ₁.extendRight0 hℓ₂.extendLeft0
      (fun a ↦ by rw [extendLeft0_of_nonneg f₂ hε.le]; exact hnonpos a) x (by linarith)
    rw [h1]
    exact stateConstraintValIic_ext_eq_of_forall_nonpos hf₂ hnonpos hε.le hx
  have hunif₂ : TendstoUniformlyOn
      (fun ε x ↦ twoThermostatVal lam ε (extendRight0 f₁) (extendLeft0 f₂)
        (extendRight0 ℓ₁) (extendLeft0 ℓ₂) hf₁.extendRight0 hf₂.extendLeft0 false x)
      W₂ (𝓝[>] 0) (Set.Iic 0) := by
    rw [Metric.tendstoUniformlyOn_iff]; intro η hη
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε) x (hx : x ≤ 0)
    rw [hV₂_eq ε hε x hx, dist_self]; exact hη
  have hW₁_0 : W₁ 0 = min (W₂ 0) (stateConstraintValIci lam f₁ ℓ₁ hf₁ 0 0) := by
    rcases le_total (W₂ 0) (stateConstraintValIci lam f₁ ℓ₁ hf₁ 0 0) with hle | hle
    · rw [min_eq_left hle]
      exact exitValIci_at_boundary_eq_of_le_stateConstraint hlam hf₁ hℓ₁
        (isControllableAt_iff.mp hc₁0).1 hle
    · rw [min_eq_right hle]
      exact exitValIci_eq_stateConstraintValIci_of_ge hlam hf₁ hℓ₁
        ⟨(isControllableAt_iff.mp hc₁0).2.choose,
          (isControllableAt_iff.mp hc₁0).2.choose_spec.le⟩ hle 0 le_rfl
  rcases hℓ₁.exists_bound with ⟨M₁, hM₁0, hM₁⟩
  rcases abs_exitValIci_ext_sub_zero_le hlam hf₁ hℓ₁ hM₁0 hM₁ hctrl₁ with ⟨C_ex, hC_ex0, hC_ex⟩
  rcases abs_stateConstraintValIci_ext_sub_zero_le hlam hf₁ hℓ₁ hM₁0 hM₁ hctrl₁ with
    ⟨C_sc, hC_sc0, hC_sc⟩
  have ht_W₂ : Tendsto (fun ε : ℝ ↦ W₂ (-ε)) (𝓝[>] 0) (𝓝 (W₂ 0)) := by
    have hneg0 : Tendsto (fun ε : ℝ ↦ -ε) (𝓝[>] 0) (𝓝 0) := by
      simpa only [neg_zero] using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    have hneg : Tendsto (fun ε : ℝ ↦ -ε) (𝓝[>] 0) (𝓝[Set.Iic 0] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨hneg0, eventually_of_mem self_mem_nhdsWithin fun ε
        (hε : 0 < ε) ↦ show -ε ≤ 0 by linarith⟩
    exact (hW₂_cont.continuousWithinAt le_rfl).tendsto.comp hneg
  have ht_sc0 : Tendsto (fun ε : ℝ ↦ stateConstraintValIci lam (extendRight0 f₁) (extendRight0 ℓ₁)
      hf₁.extendRight0 (-ε) 0) (𝓝[>] 0) (𝓝 (stateConstraintValIci lam f₁ ℓ₁ hf₁ 0 0)) :=
    (tendstoUniformlyOn_stateConstraintValIci_ext hlam hf₁ hℓ₁
      (isControllableAt_iff.mp hc₁0).2).tendsto_at le_rfl
  have ht_sc_neg : Tendsto (fun ε : ℝ ↦ stateConstraintValIci lam (extendRight0 f₁)
      (extendRight0 ℓ₁) hf₁.extendRight0 (-ε) (-ε)) (𝓝[>] 0)
      (𝓝 (stateConstraintValIci lam f₁ ℓ₁ hf₁ 0 0)) := by
    rw [Metric.tendsto_nhds]; intro η hη
    have hεC : ∀ᶠ ε : ℝ in 𝓝[>] 0, C_sc * ε < η / 2 :=
      eventually_of_mem (Ioo_mem_nhdsGT (show 0 < η / (2 * (C_sc + 1)) by positivity))
        fun ε hε ↦ by
        have h1 := (lt_div_iff₀ (by positivity : 0 < 2 * (C_sc + 1))).mp hε.2
        nlinarith [hε.1]
    filter_upwards [Metric.tendsto_nhds.mp ht_sc0 (η / 2) (by positivity), hεC,
      self_mem_nhdsWithin] with ε h1 h2 (hε : 0 < ε)
    have h3 := hC_sc ε hε (-ε) ⟨le_rfl, by linarith⟩
    rw [Real.dist_eq] at h1 ⊢
    exact (abs_sub_le _ _ _).trans_lt (by linarith)
  have ht_V₁_0 : Tendsto (fun ε : ℝ ↦ twoThermostatVal lam ε (extendRight0 f₁) (extendLeft0 f₂)
      (extendRight0 ℓ₁) (extendLeft0 ℓ₂) hf₁.extendRight0 hf₂.extendLeft0 true 0)
      (𝓝[>] 0) (𝓝 (W₁ 0)) := by
    rw [hW₁_0, Metric.tendsto_nhds]; intro η hη
    have hmin_t := ht_W₂.min ht_sc_neg
    have hεC : ∀ᶠ ε : ℝ in 𝓝[>] 0, C_ex * ε < η / 2 :=
      eventually_of_mem (Ioo_mem_nhdsGT (show 0 < η / (2 * (C_ex + 1)) by positivity)) fun ε hε ↦ by
        have h1 := (lt_div_iff₀ (by positivity : 0 < 2 * (C_ex + 1))).mp hε.2
        nlinarith [hε.1]
    filter_upwards [Metric.tendsto_nhds.mp hmin_t (η / 2) (by positivity), hεC,
      self_mem_nhdsWithin] with ε h1 h2 (hε : 0 < ε)
    have hV₁_ex := twoThermostatVal_eq_exitValIci_of_forall_nonpos hlam hε hf₁.extendRight0
      hf₂.extendLeft0 hℓ₁.extendRight0 hℓ₂.extendLeft0
      (fun a ↦ by rw [extendLeft0_of_nonneg f₂ hε.le]; exact hnonpos a)
    have hsc2_eq : stateConstraintValIic lam (extendLeft0 f₂) (extendLeft0 ℓ₂) hf₂.extendLeft0
        ε (-ε) = W₂ (-ε) :=
      stateConstraintValIic_ext_eq_of_forall_nonpos hf₂ hnonpos hε.le (by linarith)
    have hV₁_0_eq : twoThermostatVal lam ε (extendRight0 f₁) (extendLeft0 f₂)
        (extendRight0 ℓ₁) (extendLeft0 ℓ₂) hf₁.extendRight0 hf₂.extendLeft0 true 0 =
        exitValIci lam (extendRight0 f₁) (extendRight0 ℓ₁) hf₁.extendRight0 (-ε) (W₂ (-ε)) 0 := by
      rw [hV₁_ex 0 (by linarith), hsc2_eq]
    have hV₁_neg_eq : exitValIci lam (extendRight0 f₁) (extendRight0 ℓ₁) hf₁.extendRight0
        (-ε) (W₂ (-ε)) (-ε) = min (W₂ (-ε)) (stateConstraintValIci lam (extendRight0 f₁)
          (extendRight0 ℓ₁) hf₁.extendRight0 (-ε) (-ε)) := by
      have hcε := IsControllableAt.extendRight0 hctrl₁ (neg_nonpos.mpr hε.le)
      rcases le_total (W₂ (-ε)) (stateConstraintValIci lam (extendRight0 f₁) (extendRight0 ℓ₁)
          hf₁.extendRight0 (-ε) (-ε)) with hle | hle
      · rw [min_eq_left hle]
        exact exitValIci_at_boundary_eq_of_le_stateConstraint hlam hf₁.extendRight0 hℓ₁.extendRight0
          (isControllableAt_iff.mp hcε).1 hle
      · rw [min_eq_right hle]
        exact exitValIci_eq_stateConstraintValIci_of_ge hlam hf₁.extendRight0 hℓ₁.extendRight0
          ⟨(isControllableAt_iff.mp hcε).2.choose,
            (isControllableAt_iff.mp hcε).2.choose_spec.le⟩ hle (-ε) le_rfl
    have hcl0 := hC_ex ε hε (W₂ (-ε)) (stateConstraintValIic_nonneg hf₂ hℓ₂) (-ε)
      ⟨le_rfl, by linarith⟩
    rw [hV₁_0_eq]
    rw [Real.dist_eq] at h1 ⊢
    rw [abs_sub_comm] at hcl0
    rw [hV₁_neg_eq] at hcl0
    exact (abs_sub_le _ _ _).trans_lt (by linarith)
  have hunif₁ : TendstoUniformlyOn
      (fun ε x ↦ twoThermostatVal lam ε (extendRight0 f₁) (extendLeft0 f₂)
        (extendRight0 ℓ₁) (extendLeft0 ℓ₂) hf₁.extendRight0 hf₂.extendLeft0 true x)
      W₁ (𝓝[>] 0) (Set.Ici 0) := by
    have hH₁ := isRegularHamiltonian1D_branchHamiltonian hf₁ hℓ₁
    have hW₁_sol : IsViscositySolOn lam (branchHamiltonian f₁ ℓ₁) (Set.Ioi 0) W₁ := by
      rw [isExitViscositySolIci_iff, isExitViscositySubsolIci_iff,
        isExitViscositySupersolIci_iff] at hW₁_exit
      exact isViscositySolOn_iff.mpr ⟨hW₁_exit.1.2.1, hW₁_exit.2.2.1⟩
    have hW₁_bdd : IsBoundedOn (Set.Ici 0) W₁ := isBoundedOn_exitValIci hlam hf₁ hℓ₁
    rw [Metric.tendstoUniformlyOn_iff]; intro η hη
    filter_upwards [Metric.tendsto_nhds.mp ht_V₁_0 η hη, self_mem_nhdsWithin] with ε hε0
      (hε : 0 < ε) x (hx : 0 ≤ x)
    have hV₁_ex : Set.EqOn
        (twoThermostatVal lam ε (extendRight0 f₁) (extendLeft0 f₂) (extendRight0 ℓ₁)
          (extendLeft0 ℓ₂) hf₁.extendRight0 hf₂.extendLeft0 true)
        (exitValIci lam (extendRight0 f₁) (extendRight0 ℓ₁) hf₁.extendRight0 (-ε)
          (stateConstraintValIic lam (extendLeft0 f₂) (extendLeft0 ℓ₂) hf₂.extendLeft0 ε (-ε)))
        (Set.Ici (-ε)) := fun y hy ↦
      twoThermostatVal_eq_exitValIci_of_forall_nonpos hlam hε hf₁.extendRight0 hf₂.extendLeft0
        hℓ₁.extendRight0 hℓ₂.extendLeft0
        (fun a ↦ by rw [extendLeft0_of_nonneg f₂ hε.le]; exact hnonpos a) y hy
    have hex_sol := isExitViscositySolIci_exitValIci (a := -ε)
      (g := stateConstraintValIic lam (extendLeft0 f₂) (extendLeft0 ℓ₂) hf₂.extendLeft0 ε (-ε))
      hlam hf₁.extendRight0 hℓ₁.extendRight0
      (IsControllableAt.extendRight0 (a := -ε) hctrl₁ (by linarith))
    rw [isExitViscositySolIci_iff, isExitViscositySubsolIci_iff,
      isExitViscositySupersolIci_iff] at hex_sol
    have hsub_ci : Set.Ici (0 : ℝ) ⊆ Set.Ici (-ε) := fun y (hy : 0 ≤ y) ↦ by
      change -ε ≤ y; linarith
    have hsub_oi : Set.Ioi (0 : ℝ) ⊆ Set.Ioi (-ε) := fun y (hy : 0 < y) ↦ by
      change -ε < y; linarith
    have hV₁_cont : ContinuousOn (twoThermostatVal lam ε (extendRight0 f₁) (extendLeft0 f₂)
        (extendRight0 ℓ₁) (extendLeft0 ℓ₂) hf₁.extendRight0 hf₂.extendLeft0 true) (Set.Ici 0) :=
      (hex_sol.1.1.congr hV₁_ex).mono hsub_ci
    have hV₁_bdd : IsBoundedOn (Set.Ici 0) (twoThermostatVal lam ε (extendRight0 f₁)
        (extendLeft0 f₂) (extendRight0 ℓ₁) (extendLeft0 ℓ₂)
        hf₁.extendRight0 hf₂.extendLeft0 true) :=
      isBoundedOn_mono (isBoundedOn_twoThermostatVal_true hlam hε hf₁.extendRight0 hf₂.extendLeft0
        hℓ₁.extendRight0 hℓ₂.extendLeft0) hsub_ci
    have hV₁_sol : IsViscositySolOn lam (branchHamiltonian f₁ ℓ₁) (Set.Ioi 0)
        (twoThermostatVal lam ε (extendRight0 f₁) (extendLeft0 f₂) (extendRight0 ℓ₁)
          (extendLeft0 ℓ₂) hf₁.extendRight0 hf₂.extendLeft0 true) := by
      have hsub := (hex_sol.1.2.1.mono_open hsub_oi isOpen_Ioi).congr
        (hV₁_ex.symm.mono (Ioi_subset_Ici_self.trans hsub_ci))
      have hsup := (hex_sol.2.2.1.mono_open hsub_oi isOpen_Ioi).congr
        (hV₁_ex.symm.mono (Ioi_subset_Ici_self.trans hsub_ci))
      refine isViscositySolOn_iff.mpr ⟨isViscositySubsolOn_iff.mpr ⟨hsub.continuousOn,
          fun x₀ hx₀ φ hφ hm ↦ ?_⟩,
        isViscositySupersolOn_iff.mpr ⟨hsup.continuousOn, fun x₀ hx₀ φ hφ hm ↦ ?_⟩⟩
      · have h := hsub.subsol_ineq hx₀ hφ hm
        rwa [branchHamiltonian_extendRight0_of_nonneg f₁ ℓ₁ (le_of_lt hx₀)] at h
      · have h := hsup.supersol_ineq hx₀ hφ hm
        rwa [branchHamiltonian_extendRight0_of_nonneg f₁ ℓ₁ (le_of_lt hx₀)] at h
    have hcomp := abs_sub_le_abs_sub_Ici hlam hH₁ hV₁_cont hW₁_cont hV₁_bdd hW₁_bdd
      hV₁_sol hW₁_sol x hx
    rw [Real.dist_eq] at hε0 ⊢; rw [abs_sub_comm]; exact hcomp.trans_lt hε0
  have hunif_tilde : TendstoUniformlyOn (fun ε x ↦ tildeThermostatVal lam ε f₁ f₂ ℓ₁ ℓ₂ hf₁ hf₂ x)
      (fun x ↦ if 0 ≤ x then W₁ x else W₂ x) (𝓝[>] 0) ({0}ᶜ) := by
    rw [Metric.tendstoUniformlyOn_iff]; intro η hη
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif₁ η hη,
      Metric.tendstoUniformlyOn_iff.mp hunif₂ η hη] with ε h1 h2 x hx
    rcases lt_or_gt_of_ne (mem_compl_singleton_iff.mp hx) with hlt | hgt
    · rw [tildeThermostatVal_of_neg lam ε f₁ f₂ ℓ₁ ℓ₂ hf₁ hf₂ hlt,
        ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hlt h).elim]
      exact h2 x hlt.le
    · rw [tildeThermostatVal_of_nonneg lam ε f₁ f₂ ℓ₁ ℓ₂ hf₁ hf₂ hgt.le,
        ite_eq_left_iff.mpr fun h ↦ (h hgt.le).elim]
      exact h1 x hgt.le
  exact ⟨hW₂_cont, hW₁_cont, hW₁_exit, hunif₂, hunif₁, hunif_tilde⟩

/-- **Erratum 1 Counterexample (`\label{th:2junction}`)**: with `A = Unit`, `lam = 1`, `f₁ ≡ 1`,
`f₂ ≡ -1`, `ℓ₁ ≡ 1`, and `ℓ₂ ≡ 2`, the standing regularity hypotheses `(4)` (`\label{eq:Lip}`) and
`(8)` (`\label{eq:LLip}`) hold (without controllability `(5)`, `\label{eq:Controllability}`), yet
for every `ε > 0` we have `\tilde{V}_ε(x) = 1` for `x > 0` and `\tilde{V}_ε(x) = 2` for `x < 0`,
so the uniform limit on `ℝ \ {0}` admits no continuous extension to `x = 0`. -/
theorem theorem_3_1_continuous_extension_counterexample :
    let f₁ : ℝ → Unit → ℝ := fun _ _ ↦ 1
    let f₂ : ℝ → Unit → ℝ := fun _ _ ↦ -1
    let ℓ₁ : ℝ → Unit → ℝ := fun _ _ ↦ 1
    let ℓ₂ : ℝ → Unit → ℝ := fun _ _ ↦ 2
    ∃ (hf₁ : IsBranchDynamics f₁) (hf₂ : IsBranchDynamics f₂),
      IsBranchCost ℓ₁ ∧ IsBranchCost ℓ₂ ∧
      (∀ ε > 0, (∀ x > 0, tildeThermostatVal 1 ε f₁ f₂ ℓ₁ ℓ₂ hf₁ hf₂ x = 1) ∧
        (∀ x < 0, tildeThermostatVal 1 ε f₁ f₂ ℓ₁ ℓ₂ hf₁ hf₂ x = 2)) ∧
      TendstoUniformlyOn (fun ε x ↦ tildeThermostatVal 1 ε f₁ f₂ ℓ₁ ℓ₂ hf₁ hf₂ x)
        (fun x ↦ if 0 < x then 1 else 2) (𝓝[>] 0) ({0}ᶜ) ∧
      ¬ ∃ V : ℝ → ℝ, Continuous V ∧ (∀ x > 0, V x = 1) ∧ (∀ x < 0, V x = 2) := by
  intro f₁ f₂ ℓ₁ ℓ₂
  have hf₁ : IsBranchDynamics f₁ := isBranchDynamics_iff.mpr
    ⟨continuous_const, ⟨1, one_pos, fun _ _ ↦ by norm_num [f₁]⟩,
      ⟨1, one_pos, fun _ _ _ ↦ by simp [f₁]⟩⟩
  have hf₂ : IsBranchDynamics f₂ := isBranchDynamics_iff.mpr
    ⟨continuous_const, ⟨1, one_pos, fun _ _ ↦ by norm_num [f₂]⟩,
      ⟨1, one_pos, fun _ _ _ ↦ by simp [f₂]⟩⟩
  have hℓ₁ : IsBranchCost ℓ₁ := isBranchCost_iff.mpr
    ⟨continuous_const, fun _ _ ↦ by norm_num [ℓ₁], ⟨1, by norm_num, fun _ _ ↦ le_rfl⟩,
      ⟨fun _ ↦ 0, continuousOn_const, monotoneOn_const, rfl, fun _ _ _ ↦ by simp [ℓ₁]⟩⟩
  have hℓ₂ : IsBranchCost ℓ₂ := isBranchCost_iff.mpr
    ⟨continuous_const, fun _ _ ↦ by norm_num [ℓ₂], ⟨2, by norm_num, fun _ _ ↦ le_rfl⟩,
      ⟨fun _ ↦ 0, continuousOn_const, monotoneOn_const, rfl, fun _ _ _ ↦ by simp [ℓ₂]⟩⟩
  have hval : ∀ ε > 0, (∀ x > 0, tildeThermostatVal 1 ε f₁ f₂ ℓ₁ ℓ₂ hf₁ hf₂ x = 1) ∧
      (∀ x < 0, tildeThermostatVal 1 ε f₁ f₂ ℓ₁ ℓ₂ hf₁ hf₂ x = 2) := by
    intro ε hε
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · rw [tildeThermostatVal_of_nonneg 1 ε f₁ f₂ ℓ₁ ℓ₂ hf₁ hf₂ hx.le, twoThermostatVal_def]
      have hset : {J : ℝ | ∃ (α : ℝ → Unit) (hα : Measurable α),
          J = discountedCost 1 (twoThermRunningCost ε (extendRight0 f₁) (extendLeft0 f₂)
            (extendRight0 ℓ₁) (extendLeft0 ℓ₂) hf₁.extendRight0 hf₂.extendLeft0 α hα true x)} =
          {1} := by
        ext J; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
        refine ⟨fun ⟨α, hα, hJ⟩ ↦ ?_, fun hJ ↦ ⟨fun _ ↦ (), measurable_const, ?_⟩⟩
        · have htop : firstExitIci (-ε) (branchTraj (extendRight0 f₁) hf₁.extendRight0 α hα x) =
              ⊤ := firstExitIci_eq_top_of_forall_nonneg hf₁.extendRight0
                (fun _ ↦ by rw [extendRight0_apply]; norm_num [f₁]) (by linarith) α hα
          have hsp := twoThermRunningCost_discountedCost_split (lam := 1) one_pos hε
            (extendRight0 f₁) (extendLeft0 f₂) (extendRight0 ℓ₁) (extendLeft0 ℓ₂)
            hf₁.extendRight0 hf₂.extendLeft0 hℓ₁.extendRight0 hℓ₂.extendLeft0 α hα true x
          rw [twoThermEpoch_one] at hsp; simp only [↓reduceIte, htop] at hsp
          rw [hJ, hsp]; simp [extendRight0_apply, ℓ₁]
        · have htop : firstExitIci (-ε) (branchTraj (extendRight0 f₁) hf₁.extendRight0
              (fun _ ↦ ()) measurable_const x) = ⊤ :=
            firstExitIci_eq_top_of_forall_nonneg hf₁.extendRight0
              (fun _ ↦ by rw [extendRight0_apply]; norm_num [f₁]) (by linarith) _ measurable_const
          have hsp := twoThermRunningCost_discountedCost_split (lam := 1) one_pos hε
            (extendRight0 f₁) (extendLeft0 f₂) (extendRight0 ℓ₁) (extendLeft0 ℓ₂)
            hf₁.extendRight0 hf₂.extendLeft0 hℓ₁.extendRight0 hℓ₂.extendLeft0
            (fun _ ↦ ()) measurable_const true x
          rw [twoThermEpoch_one] at hsp; simp only [↓reduceIte, htop] at hsp
          rw [hJ, hsp]; simp [extendRight0_apply, ℓ₁]
      rw [hset, csInf_singleton]
    · rw [tildeThermostatVal_of_neg 1 ε f₁ f₂ ℓ₁ ℓ₂ hf₁ hf₂ hx, twoThermostatVal_def]
      have hset : {J : ℝ | ∃ (α : ℝ → Unit) (hα : Measurable α),
          J = discountedCost 1 (twoThermRunningCost ε (extendRight0 f₁) (extendLeft0 f₂)
            (extendRight0 ℓ₁) (extendLeft0 ℓ₂) hf₁.extendRight0 hf₂.extendLeft0 α hα false x)} =
          {2} := by
        ext J; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
        refine ⟨fun ⟨α, hα, hJ⟩ ↦ ?_, fun hJ ↦ ⟨fun _ ↦ (), measurable_const, ?_⟩⟩
        · have htop : firstExitIic ε (branchTraj (extendLeft0 f₂) hf₂.extendLeft0 α hα x) = ⊤ :=
            firstExitIic_eq_top_of_forall_nonpos hf₂.extendLeft0
              (fun _ ↦ by rw [extendLeft0_apply]; norm_num [f₂]) (by linarith) α hα
          have hsp := twoThermRunningCost_discountedCost_split (lam := 1) one_pos hε
            (extendRight0 f₁) (extendLeft0 f₂) (extendRight0 ℓ₁) (extendLeft0 ℓ₂)
            hf₁.extendRight0 hf₂.extendLeft0 hℓ₁.extendRight0 hℓ₂.extendLeft0 α hα false x
          rw [twoThermEpoch_one] at hsp
          simp only [Bool.false_eq_true, ↓reduceIte, htop] at hsp
          rw [hJ, hsp]; simp [extendLeft0_apply, ℓ₂]
        · have htop : firstExitIic ε (branchTraj (extendLeft0 f₂) hf₂.extendLeft0
              (fun _ ↦ ()) measurable_const x) = ⊤ :=
            firstExitIic_eq_top_of_forall_nonpos hf₂.extendLeft0
              (fun _ ↦ by rw [extendLeft0_apply]; norm_num [f₂]) (by linarith) _ measurable_const
          have hsp := twoThermRunningCost_discountedCost_split (lam := 1) one_pos hε
            (extendRight0 f₁) (extendLeft0 f₂) (extendRight0 ℓ₁) (extendLeft0 ℓ₂)
            hf₁.extendRight0 hf₂.extendLeft0 hℓ₁.extendRight0 hℓ₂.extendLeft0
            (fun _ ↦ ()) measurable_const false x
          rw [twoThermEpoch_one] at hsp
          simp only [Bool.false_eq_true, ↓reduceIte, htop] at hsp
          rw [hJ, hsp]; simp [extendLeft0_apply, ℓ₂]
      rw [hset, csInf_singleton]
  have hunif : TendstoUniformlyOn (fun ε x ↦ tildeThermostatVal 1 ε f₁ f₂ ℓ₁ ℓ₂ hf₁ hf₂ x)
      (fun x ↦ if 0 < x then 1 else 2) (𝓝[>] 0) ({0}ᶜ) := by
    rw [Metric.tendstoUniformlyOn_iff]; intro η hη
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε) x hx
    rcases lt_or_gt_of_ne (mem_compl_singleton_iff.mp hx) with hlt | hgt
    · rw [(hval ε hε).2 x hlt, ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr hlt.le h).elim, dist_self]
      exact hη
    · rw [(hval ε hε).1 x hgt, ite_eq_left_iff.mpr fun h ↦ (h hgt).elim, dist_self]; exact hη
  refine ⟨hf₁, hf₂, hℓ₁, hℓ₂, hval, hunif, ?_⟩
  rintro ⟨V, hVc, hVpos, hVneg⟩
  rcases Metric.continuousAt_iff.mp hVc.continuousAt (1 / 2) (by norm_num) with ⟨δ, hδ, hball⟩
  have h1 := hball (show dist (δ / 2) 0 < δ by
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith)
  have h2 := hball (show dist (-(δ / 2)) 0 < δ by
    rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos (by positivity)]; linarith)
  rw [hVpos (δ / 2) (by positivity), Real.dist_eq] at h1
  rw [hVneg (-(δ / 2)) (by linarith), Real.dist_eq] at h2
  linarith [(abs_lt.mp h1).1, (abs_lt.mp h2).2]

end Theorem31

/-! ### Section 3: Theorem 3.3 (Twofold Ishii Viscosity Solution) -/

section Theorem33

variable {A : Type*} [TopologicalSpace A] [MeasurableSpace A] [OpensMeasurableSpace A]

/-- **Theorem 3.3 (`\label{thm:ishii}`, `\label{eq:HJBproblem}`)**: under compact `A`, `0 < lam`,
standing branch dynamics and running costs, and controllability on both branches at `0`,
`twofoldLimitVal` is a viscosity solution (`IsTwofoldJunctionSol`) of the twofold junction HJB
problem on `ℝ`. -/
theorem theorem_3_3_twofold_ishii_sol [CompactSpace A] {lam : ℝ} (hlam : 0 < lam)
    {f₁ f₂ ℓ₁ ℓ₂ : ℝ → A → ℝ} (hf₁ : IsBranchDynamics f₁) (hf₂ : IsBranchDynamics f₂)
    (hℓ₁ : IsBranchCost ℓ₁) (hℓ₂ : IsBranchCost ℓ₂)
    (hctrl₁ : IsBranchControllable f₁) (hctrl₂ : IsBranchControllable f₂) :
    IsTwofoldJunctionSol lam (branchHamiltonian f₁ ℓ₁) (branchHamiltonian f₂ ℓ₂)
      (twofoldLimitVal lam f₁ f₂ ℓ₁ ℓ₂ hf₁ hf₂) := by
  let V := twofoldLimitVal lam f₁ f₂ ℓ₁ ℓ₂ hf₁ hf₂
  let V₁ : ℝ → ℝ → ℝ := fun ε ↦ twoThermostatVal lam ε (extendRight0 f₁) (extendLeft0 f₂)
    (extendRight0 ℓ₁) (extendLeft0 ℓ₂) hf₁.extendRight0 hf₂.extendLeft0 true
  let V₂ : ℝ → ℝ → ℝ := fun ε ↦ twoThermostatVal lam ε (extendRight0 f₁) (extendLeft0 f₂)
    (extendRight0 ℓ₁) (extendLeft0 ℓ₂) hf₁.extendRight0 hf₂.extendLeft0 false
  have h31 := theorem_3_1_controllable hlam hf₁ hf₂ hℓ₁ hℓ₂ hctrl₁ hctrl₂
  have hV_cont : Continuous V := h31.1
  have hunif₁ : TendstoUniformlyOn V₁ V (𝓝[>] 0) (Set.Ici 0) := h31.2.2.2.2.2.2.2.1
  have hunif₂ : TendstoUniformlyOn V₂ V (𝓝[>] 0) (Set.Iic 0) := h31.2.2.2.2.2.2.2.2
  rcases hℓ₁.exists_bound with ⟨M₁, hM₁0, hM₁⟩
  rcases hℓ₂.exists_bound with ⟨M₂, hM₂0, hM₂⟩
  rcases abs_exitValIci_ext_sub_zero_le hlam hf₁ hℓ₁ hM₁0 hM₁ hctrl₁ with ⟨C₁, hC₁0, hC₁⟩
  rcases abs_exitValIci_ext_sub_zero_le hlam hf₂.reflect hℓ₂.reflect hM₂0
    (fun x a ↦ hM₂ (-x) a) hctrl₂.reflect with ⟨C₂, hC₂0, hC₂⟩
  have hV₂_close : ∀ ε > 0, ∀ x ∈ Icc 0 ε, |V₂ ε x - V₂ ε 0| ≤ C₂ * ε := by
    intro ε hε x hx
    have hc₁ := IsControllableAt.extendRight0 hctrl₁ (neg_nonpos.mpr hε.le)
    have hc₂ := IsControllableAt.extendLeft0 hctrl₂ hε.le
    have hV₂_ex := twoThermostatVal_eq_exitValIic hlam hε hf₁.extendRight0 hf₂.extendLeft0
      hℓ₁.extendRight0 hℓ₂.extendLeft0 hc₁ hc₂
    have heq_f : (fun z a ↦ -extendLeft0 f₂ (-z) a) = extendRight0 (fun z a ↦ -f₂ (-z) a) := by
      ext z a; simp only [extendLeft0_apply, extendRight0_apply]
      rcases le_total z 0 with h | h <;> simp [h]
    have heq_ℓ : (fun z a ↦ extendLeft0 ℓ₂ (-z) a) = extendRight0 (fun z a ↦ ℓ₂ (-z) a) := by
      ext z a; simp only [extendLeft0_apply, extendRight0_apply]
      rcases le_total z 0 with h | h <;> simp [h]
    have hcongr : ∀ z : ℝ, exitValIic lam (extendLeft0 f₂) (extendLeft0 ℓ₂) hf₂.extendLeft0
        ε (V₁ ε ε) z =
        exitValIci lam (extendRight0 (fun w a ↦ -f₂ (-w) a)) (extendRight0 (fun w a ↦ ℓ₂ (-w) a))
          hf₂.reflect.extendRight0 (-ε) (V₁ ε ε) (-z) := fun z ↦ by
      rw [exitValIic_eq_reflect]
      have h1 : ∀ (f₁' f₂' ℓ₁' ℓ₂' : ℝ → A → ℝ) (hf₁' : IsBranchDynamics f₁')
          (hf₂' : IsBranchDynamics f₂'), f₁' = f₂' → ℓ₁' = ℓ₂' →
          exitValIci lam f₁' ℓ₁' hf₁' (-ε) (V₁ ε ε) (-z) =
            exitValIci lam f₂' ℓ₂' hf₂' (-ε) (V₁ ε ε) (-z) := by
        rintro _ _ _ _ _ _ rfl rfl; rfl
      exact h1 _ _ _ _ hf₂.extendLeft0.reflect hf₂.reflect.extendRight0 heq_f heq_ℓ
    dsimp only [V₂]
    rw [hV₂_ex x hx.2, hV₂_ex 0 hε.le, hcongr x, hcongr 0, neg_zero]
    exact hC₂ ε hε (V₁ ε ε)
      (twoThermostatVal_nonneg _ _ hℓ₁.extendRight0 hℓ₂.extendLeft0 true ε) (-x)
      ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hsol_ext : IsTwofoldJunctionSol lam (branchHamiltonian (extendRight0 f₁) (extendRight0 ℓ₁))
      (branchHamiltonian (extendLeft0 f₂) (extendLeft0 ℓ₂)) V := by
    refine isTwofoldJunctionSol_of_coupled_limit hlam
      (isRegularHamiltonian1D_branchHamiltonian hf₁.extendRight0 hℓ₁.extendRight0)
      (isRegularHamiltonian1D_branchHamiltonian hf₂.extendLeft0 hℓ₂.extendLeft0)
      hV_cont
      (eventually_of_mem self_mem_nhdsWithin fun ε hε ↦
        (twoThermostatVal_ext_isExitSol hlam hε hf₁ hf₂ hℓ₁ hℓ₂ hctrl₁ hctrl₂).2.2.2.2.1)
      (eventually_of_mem self_mem_nhdsWithin fun ε hε ↦
        (twoThermostatVal_ext_isExitSol hlam hε hf₁ hf₂ hℓ₁ hℓ₂ hctrl₁ hctrl₂).2.2.2.2.2)
      (hunif₁.mono Ioi_subset_Ici_self).tendstoLocallyUniformlyOn
      (hunif₂.mono Iio_subset_Iic_self).tendstoLocallyUniformlyOn ?_
    intro η hη
    rcases Metric.continuousAt_iff.mp hV_cont.continuousAt (η / 3) (by positivity) with
      ⟨r_v, hr_v, hball_v⟩
    set r₀ := min r_v (min (η / (3 * (C₁ + 1))) (η / (3 * (C₂ + 1))))
    have hr₀ : 0 < r₀ := lt_min hr_v (lt_min (by positivity) (by positivity))
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif₁ (η / 3) (by positivity),
      Metric.tendstoUniformlyOn_iff.mp hunif₂ (η / 3) (by positivity),
      Ioo_mem_nhdsGT hr₀] with ε h1 h2 hε
    have hC₁ε : C₁ * ε < η / 3 := by
      have hlt := (lt_div_iff₀ (by positivity : 0 < 3 * (C₁ + 1))).mp
        (hε.2.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
      nlinarith [hε.1]
    have hC₂ε : C₂ * ε < η / 3 := by
      have hlt := (lt_div_iff₀ (by positivity : 0 < 3 * (C₂ + 1))).mp
        (hε.2.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
      nlinarith [hε.1]
    have hε_rv : ε < r_v := hε.2.trans_le (min_le_left _ _)
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · rcases le_total 0 x with h0x | hx0
      · have hd := h1 x h0x; rw [Real.dist_eq, abs_sub_comm] at hd; linarith
      · have hV₁_eq := twoThermostatVal_eq_exitValIci hlam hε.1 hf₁.extendRight0 hf₂.extendLeft0
          hℓ₁.extendRight0 hℓ₂.extendLeft0
          (IsControllableAt.extendRight0 hctrl₁ (neg_nonpos.mpr hε.1.le))
          (IsControllableAt.extendLeft0 hctrl₂ hε.1.le)
        have hstep1 : |V₁ ε x - V₁ ε 0| ≤ C₁ * ε := by
          dsimp only [V₁]
          rw [hV₁_eq x hx.1, hV₁_eq 0 (by linarith [hε.1])]
          exact hC₁ ε hε.1 (V₂ ε (-ε))
            (twoThermostatVal_nonneg _ _ hℓ₁.extendRight0 hℓ₂.extendLeft0 false (-ε)) x ⟨hx.1, hx0⟩
        have hstep2 := h1 0 le_rfl; rw [Real.dist_eq, abs_sub_comm] at hstep2
        have hstep3 := hball_v (show dist x 0 < r_v by
          rw [Real.dist_eq, sub_zero, abs_of_nonpos hx0]; linarith [hx.1])
        rw [Real.dist_eq, abs_sub_comm] at hstep3
        exact ((abs_sub_le _ (V₁ ε 0) _).trans
          (add_le_add le_rfl (abs_sub_le _ (V 0) _))).trans_lt (by linarith)
    · rcases le_total x 0 with hx0 | h0x
      · have hd := h2 x hx0; rw [Real.dist_eq, abs_sub_comm] at hd; linarith
      · have hstep1 := hV₂_close ε hε.1 x ⟨h0x, hx.2⟩
        have hstep2 := h2 0 le_rfl; rw [Real.dist_eq, abs_sub_comm] at hstep2
        have hstep3 := hball_v (show dist x 0 < r_v by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg h0x]; linarith [hx.2])
        rw [Real.dist_eq, abs_sub_comm] at hstep3
        exact ((abs_sub_le _ (V₂ ε 0) _).trans
          (add_le_add le_rfl (abs_sub_le _ (V 0) _))).trans_lt (by linarith)
  rw [isTwofoldJunctionSol_iff, isTwofoldJunctionSubsol_iff, isTwofoldJunctionSupersol_iff]
    at hsol_ext ⊢
  rcases hsol_ext with ⟨⟨hc, hsub₁, hsub₂, hsub0⟩, ⟨_, hsup₁, hsup₂, hsup0⟩⟩
  refine ⟨⟨hc, ?_, ?_, fun φ hφ hm ↦ ?_⟩, ⟨hc, ?_, ?_, fun φ hφ hm ↦ ?_⟩⟩
  · refine isViscositySubsolOn_iff.mpr ⟨hsub₁.continuousOn, fun x₀ hx₀ φ hφ hm ↦ ?_⟩
    have h := hsub₁.subsol_ineq hx₀ hφ hm
    rwa [branchHamiltonian_extendRight0_of_nonneg f₁ ℓ₁ (le_of_lt hx₀)] at h
  · refine isViscositySubsolOn_iff.mpr ⟨hsub₂.continuousOn, fun x₀ hx₀ φ hφ hm ↦ ?_⟩
    have h := hsub₂.subsol_ineq hx₀ hφ hm
    rwa [branchHamiltonian_extendLeft0_of_nonpos f₂ ℓ₂ (le_of_lt hx₀)] at h
  · have h := hsub0 φ hφ hm
    rwa [branchHamiltonian_extendRight0_of_nonneg f₁ ℓ₁ le_rfl,
      branchHamiltonian_extendLeft0_of_nonpos f₂ ℓ₂ le_rfl] at h
  · refine isViscositySupersolOn_iff.mpr ⟨hsup₁.continuousOn, fun x₀ hx₀ φ hφ hm ↦ ?_⟩
    have h := hsup₁.supersol_ineq hx₀ hφ hm
    rwa [branchHamiltonian_extendRight0_of_nonneg f₁ ℓ₁ (le_of_lt hx₀)] at h
  · refine isViscositySupersolOn_iff.mpr ⟨hsup₂.continuousOn, fun x₀ hx₀ φ hφ hm ↦ ?_⟩
    have h := hsup₂.supersol_ineq hx₀ hφ hm
    rwa [branchHamiltonian_extendLeft0_of_nonpos f₂ ℓ₂ (le_of_lt hx₀)] at h
  · have h := hsup0 φ hφ hm
    rwa [branchHamiltonian_extendRight0_of_nonneg f₁ ℓ₁ le_rfl,
      branchHamiltonian_extendLeft0_of_nonpos f₂ ℓ₂ le_rfl] at h

end Theorem33

/-! ### Section 4: Theorem 3.5 (Maximal Subsolution Comparison) -/

section Theorem35

variable {A : Type*} [TopologicalSpace A] [MeasurableSpace A] [OpensMeasurableSpace A]

/-- **Theorem 3.5 (`\label{Confronto}`)**: under compact `A`, `0 < lam`, standing branch dynamics
and running costs, and controllability on both branches at `0`, `twofoldLimitVal` is the maximal
bounded continuous viscosity subsolution of the twofold junction HJB problem: every bounded
`IsTwofoldJunctionSubsol` satisfies `u x ≤ twofoldLimitVal ... x` for all `x : ℝ`. -/
theorem theorem_3_5_maximal_subsol [CompactSpace A] {lam : ℝ} (hlam : 0 < lam)
    {f₁ f₂ ℓ₁ ℓ₂ : ℝ → A → ℝ} (hf₁ : IsBranchDynamics f₁) (hf₂ : IsBranchDynamics f₂)
    (hℓ₁ : IsBranchCost ℓ₁) (hℓ₂ : IsBranchCost ℓ₂)
    (hctrl₁ : IsBranchControllable f₁) (hctrl₂ : IsBranchControllable f₂)
    {u : ℝ → ℝ} (hu_bdd : IsBoundedOn Set.univ u)
    (hu : IsTwofoldJunctionSubsol lam (branchHamiltonian f₁ ℓ₁) (branchHamiltonian f₂ ℓ₂) u) :
    ∀ x : ℝ, u x ≤ twofoldLimitVal lam f₁ f₂ ℓ₁ ℓ₂ hf₁ hf₂ x := by
  let V := twofoldLimitVal lam f₁ f₂ ℓ₁ ℓ₂ hf₁ hf₂
  set g₀ := min (twofoldConvexVal lam f₁ f₂ ℓ₁ ℓ₂)
    (min (stateConstraintValIic lam f₂ ℓ₂ hf₂ 0 0) (stateConstraintValIci lam f₁ ℓ₁ hf₁ 0 0))
  have h31 := theorem_3_1_controllable hlam hf₁ hf₂ hℓ₁ hℓ₂ hctrl₁ hctrl₂
  have hV_cont : Continuous V := h31.1
  have hV_bdd : IsBoundedOn Set.univ V := h31.2.1
  have hV0 : V 0 = g₀ := h31.2.2.1
  have hV_sol₁ : IsViscositySolOn lam (branchHamiltonian f₁ ℓ₁) (Set.Ioi 0) V := h31.2.2.2.1
  have hV_sol₂ : IsViscositySolOn lam (branchHamiltonian f₂ ℓ₂) (Set.Iio 0) V := h31.2.2.2.2.1
  rcases isTwofoldJunctionSubsol_iff.mp hu with ⟨hu_cont, hu₁, hu₂, hu0⟩
  have hH₁ := isRegularHamiltonian1D_branchHamiltonian hf₁ hℓ₁
  have hH₂ := isRegularHamiltonian1D_branchHamiltonian hf₂ hℓ₂
  rcases isBranchControllable_iff.mp hctrl₁ with ⟨a₁_neg, a₁_pos, h₁_neg, h₁_pos⟩
  rcases isBranchControllable_iff.mp hctrl₂ with ⟨a₂_neg, a₂_pos, h₂_neg, h₂_pos⟩
  have hle_of_zero : u 0 ≤ V 0 → ∀ x : ℝ, u x ≤ V x := fun h0 x ↦ by
    rcases le_total 0 x with hx | hx
    · exact comparison_Ici_of_le hlam hH₁ hu_cont.continuousOn hV_cont.continuousOn
        (isBoundedOn_mono hu_bdd (subset_univ _)) (isBoundedOn_mono hV_bdd (subset_univ _)) hu₁
        (isViscositySolOn_iff.mp hV_sol₁).2 h0 x hx
    · exact comparison_Iic_of_le hlam hH₂ hu_cont.continuousOn hV_cont.continuousOn
        (isBoundedOn_mono hu_bdd (subset_univ _)) (isBoundedOn_mono hV_bdd (subset_univ _)) hu₂
        (isViscositySolOn_iff.mp hV_sol₂).2 h0 x hx
  -- Case 1: `g₀ = V_{sc(1)}(0)`
  by_cases hsc1 : stateConstraintValIci lam f₁ ℓ₁ hf₁ 0 0 ≤ g₀
  · have hsc1_eq : V 0 = stateConstraintValIci lam f₁ ℓ₁ hf₁ 0 0 :=
      le_antisymm (hV0 ▸ (min_le_right _ _).trans (min_le_right _ _)) (hV0 ▸ hsc1)
    have hcomp := stateConstraint_comparison_Ici hlam hH₁ hu_cont.continuousOn
      (isBoundedOn_mono hu_bdd (subset_univ _))
      (isBoundedOn_stateConstraintValIci hlam hf₁ hℓ₁ ⟨a₁_pos, h₁_pos.le⟩)
      hu₁ (isViscositySupersolOn_stateConstraintValIci hlam hf₁ hℓ₁ ⟨a₁_pos, h₁_pos⟩)
    exact hle_of_zero (hsc1_eq ▸ hcomp 0 le_rfl)
  -- Case 2: `g₀ = V_{sc(-1)}(0)`
  by_cases hsc2 : stateConstraintValIic lam f₂ ℓ₂ hf₂ 0 0 ≤ g₀
  · have hsc2_eq : V 0 = stateConstraintValIic lam f₂ ℓ₂ hf₂ 0 0 :=
      le_antisymm (hV0 ▸ (min_le_right _ _).trans (min_le_left _ _)) (hV0 ▸ hsc2)
    have hcomp := stateConstraint_comparison_Iic hlam hH₂ hu_cont.continuousOn
      (isBoundedOn_mono hu_bdd (subset_univ _))
      (isBoundedOn_stateConstraintValIic hlam hf₂ hℓ₂ ⟨a₂_neg, h₂_neg.le⟩)
      hu₂ (isViscositySupersolOn_stateConstraintValIic hlam hf₂ hℓ₂ ⟨a₂_neg, h₂_neg⟩)
    exact hle_of_zero (hsc2_eq ▸ hcomp 0 le_rfl)
  -- Case 3: `g₀ = u_0(0) < min V_{sc(-1)}(0) V_{sc(1)}(0)`
  push Not at hsc1 hsc2
  have hg₀_conv : g₀ = twofoldConvexVal lam f₁ f₂ ℓ₁ ℓ₂ := by
    rcases le_total (twofoldConvexVal lam f₁ f₂ ℓ₁ ℓ₂)
        (min (stateConstraintValIic lam f₂ ℓ₂ hf₂ 0 0)
          (stateConstraintValIci lam f₁ ℓ₁ hf₁ 0 0)) with h | h
    · exact min_eq_left h
    · exfalso
      have : g₀ = min (stateConstraintValIic lam f₂ ℓ₂ hf₂ 0 0)
          (stateConstraintValIci lam f₁ ℓ₁ hf₁ 0 0) := min_eq_right h
      linarith [lt_min hsc2 hsc1]
  refine hle_of_zero ?_
  by_contra! hgt
  rw [hV0] at hgt
  set δ := u 0 - g₀
  have hδ : 0 < δ := sub_pos.mpr hgt
  have hne : (twofoldA0 f₁ f₂).Nonempty :=
    nonempty_twofoldA0 ⟨a₁_neg, a₂_pos, h₁_neg.le, h₂_pos.le⟩
  rcases exists_mem_twofoldA0_eq lam hf₁ hf₂ hℓ₁ hℓ₂ hne with ⟨⟨μ, a₂, a₁⟩, hz, hconv_eq⟩
  rcases mem_twofoldA0_iff.mp hz with ⟨hμ, hbal, hf1_le, hf2_ge⟩
  have hf1_neg : f₁ 0 a₁ < 0 := lt_of_le_of_ne hf1_le fun hf1_eq ↦ by
    have hsc1_le := stateConstraintValIci_le_of_zero_vel hlam hf₁ hℓ₁ hf1_eq
    by_cases h2gt : 0 < f₂ 0 a₂
    · have hμ0 : μ = 0 := by
        dsimp only at hbal; rw [hf1_eq, mul_zero, add_zero] at hbal
        exact (mul_eq_zero.mp hbal).resolve_right h2gt.ne'
      rw [hg₀_conv, hconv_eq, hμ0] at hsc1
      have : (1 / lam) * (0 * ℓ₂ 0 a₂ + (1 - 0) * ℓ₁ 0 a₁) = ℓ₁ 0 a₁ / lam := by ring
      linarith
    · have hf2_eq : f₂ 0 a₂ = 0 := le_antisymm (not_lt.mp h2gt) hf2_ge
      have hsc2_le := stateConstraintValIic_le_of_zero_vel hlam hf₂ hℓ₂ hf2_eq
      have h1 := mul_le_mul_of_nonneg_left (hsc2.le.trans hsc2_le) hμ.1
      have h2 := mul_le_mul_of_nonneg_left (hsc1.le.trans hsc1_le) (sub_nonneg.mpr hμ.2)
      have hsum : μ * (ℓ₂ 0 a₂ / lam) + (1 - μ) * (ℓ₁ 0 a₁ / lam) = g₀ := by
        rw [hg₀_conv, hconv_eq]; ring
      have hstrict : g₀ < μ * (ℓ₂ 0 a₂ / lam) + (1 - μ) * (ℓ₁ 0 a₁ / lam) := by
        rcases eq_or_lt_of_le hμ.1 with hμ0 | hμpos
        · dsimp only at hμ0 h1 h2; rw [← hμ0]; linarith
        · have h1s := mul_lt_mul_of_pos_left (hsc2.trans_le hsc2_le) hμpos
          linarith
      linarith
  have hf2_pos : 0 < f₂ 0 a₂ := lt_of_le_of_ne hf2_ge fun hf2_eq ↦ by
    have hf2_eq' : f₂ 0 a₂ = 0 := hf2_eq.symm
    have hsc2_le := stateConstraintValIic_le_of_zero_vel hlam hf₂ hℓ₂ hf2_eq'
    have hμ1 : μ = 1 := by
      dsimp only at hbal; rw [hf2_eq', mul_zero, zero_add] at hbal
      rcases mul_eq_zero.mp hbal with h | h
      · linarith
      · exact absurd h hf1_neg.ne
    rw [hg₀_conv, hconv_eq, hμ1] at hsc2
    have : (1 / lam) * (1 * ℓ₂ 0 a₂ + (1 - 1) * ℓ₁ 0 a₁) = ℓ₂ 0 a₂ / lam := by ring
    linarith
  -- Exact limit slope `p_star` balancing both Hamiltonians at `(0, g₀)`
  set p_star := (ℓ₁ 0 a₁ - ℓ₂ 0 a₂) / (f₂ 0 a₂ - f₁ 0 a₁)
  have hden : 0 < f₂ 0 a₂ - f₁ 0 a₁ := by linarith
  have hμ_eq : μ = (-f₁ 0 a₁) / (f₂ 0 a₂ - f₁ 0 a₁) := by
    dsimp only at hbal; exact (eq_div_iff hden.ne').mpr (by linarith)
  have hlam_g₀ : lam * g₀ = μ * ℓ₂ 0 a₂ + (1 - μ) * ℓ₁ 0 a₁ := by
    rw [hg₀_conv, hconv_eq]; field_simp [hlam.ne']
  have hid₁ : lam * g₀ - f₁ 0 a₁ * p_star - ℓ₁ 0 a₁ = 0 := by
    rw [hlam_g₀, hμ_eq]; dsimp only [p_star]; field_simp [hden.ne']; ring
  have hid₂ : lam * g₀ - f₂ 0 a₂ * p_star - ℓ₂ 0 a₂ = 0 := by
    rw [hlam_g₀, hμ_eq]; dsimp only [p_star]; field_simp [hden.ne']; ring
  let φ : ℝ → ℝ := fun x ↦ g₀ + p_star * x
  have hφ_cd : ContDiff ℝ 1 φ := contDiff_const.add (contDiff_const.mul contDiff_id)
  have hdφ : ∀ x, HasDerivAt φ p_star x := fun x ↦ by
    simpa only [mul_one] using ((hasDerivAt_id' x).const_mul p_star).const_add g₀
  have hf1_c : Continuous (fun x ↦ f₁ x a₁) :=
    hf₁.continuous_uncurry.comp (continuous_id.prodMk continuous_const)
  have hf2_c : Continuous (fun x ↦ f₂ x a₂) :=
    hf₂.continuous_uncurry.comp (continuous_id.prodMk continuous_const)
  have hF1_c : Continuous (fun x ↦ lam * u x - f₁ x a₁ * p_star - ℓ₁ x a₁) :=
    ((continuous_const.mul hu_cont).sub (hf1_c.mul continuous_const)).sub
      (hℓ₁.continuous_uncurry.comp (continuous_id.prodMk continuous_const))
  have hF2_c : Continuous (fun x ↦ lam * u x - f₂ x a₂ * p_star - ℓ₂ x a₂) :=
    ((continuous_const.mul hu_cont).sub (hf2_c.mul continuous_const)).sub
      (hℓ₂.continuous_uncurry.comp (continuous_id.prodMk continuous_const))
  have hF1_0 : 0 < lam * u 0 - f₁ 0 a₁ * p_star - ℓ₁ 0 a₁ := by
    have : lam * u 0 - f₁ 0 a₁ * p_star - ℓ₁ 0 a₁ = lam * δ := by dsimp only [δ]; linarith
    rw [this]; positivity
  have hF2_0 : 0 < lam * u 0 - f₂ 0 a₂ * p_star - ℓ₂ 0 a₂ := by
    have : lam * u 0 - f₂ 0 a₂ * p_star - ℓ₂ 0 a₂ = lam * δ := by dsimp only [δ]; linarith
    rw [this]; positivity
  have hev := ((hf1_c.continuousAt.eventually (Iio_mem_nhds hf1_neg)).and
    (hf2_c.continuousAt.eventually (Ioi_mem_nhds hf2_pos))).and
    ((hF1_c.continuousAt.eventually (Ioi_mem_nhds hF1_0)).and
      (hF2_c.continuousAt.eventually (Ioi_mem_nhds hF2_0)))
  rcases Metric.eventually_nhds_iff.mp hev with ⟨r', hr', hball⟩
  set r := r' / 2
  have hr : 0 < r := by positivity
  have hprops : ∀ x ∈ Icc (-r) r, f₁ x a₁ < 0 ∧ 0 < f₂ x a₂ ∧
      0 < lam * u x - f₁ x a₁ * p_star - ℓ₁ x a₁ ∧
      0 < lam * u x - f₂ x a₂ * p_star - ℓ₂ x a₂ := fun x hx ↦ by
    have h := hball (show dist x 0 < r' by
      rw [Real.dist_eq, sub_zero]; exact (abs_le.mpr hx).trans_lt (by dsimp only [r]; linarith))
    exact ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩
  let w : ℝ → ℝ := fun x ↦ u x - φ x
  have hw_cont : Continuous w := hu_cont.sub hφ_cd.continuous
  have hw_anti : AntitoneOn w (Set.Icc 0 r) := by
    refine antitoneOn_Icc_of_visc_deriv_nonpos hr.le hw_cont.continuousOn fun z hz ψ hψ hmax ↦ ?_
    have hloc : IsLocalMaxOn (fun x ↦ u x - (φ x + ψ x)) (Set.Ioi 0) z := by
      have hmem : Set.Ioo 0 r ∈ 𝓝 z := Ioo_mem_nhds hz.1 hz.2
      filter_upwards [nhdsWithin_le_nhds (eventually_nhdsWithin_iff.mp hmax),
        nhdsWithin_le_nhds hmem] with x hx hxIoo
      have h1 := hx hxIoo; dsimp only [w] at h1; linarith
    have hineq := hu₁.subsol_ineq hz.1 (hφ_cd.add hψ) hloc
    have hderiv : deriv (fun x ↦ φ x + ψ x) z = p_star + deriv ψ z :=
      ((hdφ z).add (hψ.differentiable one_ne_zero).differentiableAt.hasDerivAt).deriv
    rw [hderiv] at hineq
    have hH_ge := le_branchHamiltonian hf₁ hℓ₁ z (p_star + deriv ψ z) a₁
    have hp := hprops z ⟨by linarith [hz.1], hz.2.le⟩
    by_contra h; have hpos : 0 < deriv ψ z := lt_of_not_ge h; nlinarith [hp.1, hp.2.2.1]
  have hw_mono : MonotoneOn w (Set.Icc (-r) 0) := by
    refine monotoneOn_Icc_of_visc_deriv_nonneg (by linarith) hw_cont.continuousOn
      fun z hz ψ hψ hmax ↦ ?_
    have hloc : IsLocalMaxOn (fun x ↦ u x - (φ x + ψ x)) (Set.Iio 0) z := by
      have hmem : Set.Ioo (-r) 0 ∈ 𝓝 z := Ioo_mem_nhds hz.1 hz.2
      filter_upwards [nhdsWithin_le_nhds (eventually_nhdsWithin_iff.mp hmax),
        nhdsWithin_le_nhds hmem] with x hx hxIoo
      have h1 := hx hxIoo; dsimp only [w] at h1; linarith
    have hineq := hu₂.subsol_ineq hz.2 (hφ_cd.add hψ) hloc
    have hderiv : deriv (fun x ↦ φ x + ψ x) z = p_star + deriv ψ z :=
      ((hdφ z).add (hψ.differentiable one_ne_zero).differentiableAt.hasDerivAt).deriv
    rw [hderiv] at hineq
    have hH_ge := le_branchHamiltonian hf₂ hℓ₂ z (p_star + deriv ψ z) a₂
    have hp := hprops z ⟨hz.1.le, by linarith [hz.2]⟩
    have hmul : 0 < f₂ z a₂ * deriv ψ z := by nlinarith
    exact (pos_of_mul_pos_right hmul hp.2.1.le).le
  have hmax0 : IsLocalMax (fun x ↦ u x - φ x) 0 := by
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hr) hr] with x hx
    rcases le_total 0 x with h0x | hx0
    · exact hw_anti ⟨le_rfl, hr.le⟩ ⟨h0x, hx.2.le⟩ h0x
    · exact hw_mono ⟨hx.1.le, hx0⟩ ⟨by linarith, le_rfl⟩ hx0
  have hbd0 := hu0 φ hφ_cd hmax0
  rw [(hdφ 0).deriv] at hbd0
  rcases min_le_iff.mp hbd0 with h1 | h2
  · linarith [le_branchHamiltonian hf₁ hℓ₁ 0 p_star a₁]
  · linarith [le_branchHamiltonian hf₂ hℓ₂ 0 p_star a₂]

end Theorem35

/-! ### Section 5: Intended-Domain Non-Vacuity Witness -/

section IntendedDomainWitness

/-- Genuine nontrivial Section 3 witness on `A = Set.Icc (-1 : ℝ) 1` with `lam = 1`,
`f₁ x a = a`, `f₂ x a = a`, `ℓ₁ x a = 1 + (a + 1)^2`, and `ℓ₂ x a = 1 + (a - 1)^2`: all standing
hypotheses hold simultaneously, Theorems 3.1, 3.3, and 3.5 apply, and `twofoldConvexVal ≤ 1`. -/
theorem twofold_intended_domain_witness :
    let A := Set.Icc (-1 : ℝ) 1
    let f₁ : ℝ → A → ℝ := fun _ a ↦ a.1
    let f₂ : ℝ → A → ℝ := fun _ a ↦ a.1
    let ℓ₁ : ℝ → A → ℝ := fun _ a ↦ 1 + (a.1 + 1) ^ 2
    let ℓ₂ : ℝ → A → ℝ := fun _ a ↦ 1 + (a.1 - 1) ^ 2
    CompactSpace A ∧
      ∃ (hf₁ : IsBranchDynamics f₁) (hf₂ : IsBranchDynamics f₂),
        IsBranchCost ℓ₁ ∧ IsBranchCost ℓ₂ ∧
        IsBranchControllable f₁ ∧ IsBranchControllable f₂ ∧
        IsTwofoldJunctionSol 1 (branchHamiltonian f₁ ℓ₁) (branchHamiltonian f₂ ℓ₂)
          (twofoldLimitVal 1 f₁ f₂ ℓ₁ ℓ₂ hf₁ hf₂) ∧
        (∀ u : ℝ → ℝ, IsBoundedOn Set.univ u →
          IsTwofoldJunctionSubsol 1 (branchHamiltonian f₁ ℓ₁) (branchHamiltonian f₂ ℓ₂) u →
          ∀ x : ℝ, u x ≤ twofoldLimitVal 1 f₁ f₂ ℓ₁ ℓ₂ hf₁ hf₂ x) ∧
        TendstoUniformlyOn (fun ε x ↦ tildeThermostatVal 1 ε f₁ f₂ ℓ₁ ℓ₂ hf₁ hf₂ x)
          (twofoldLimitVal 1 f₁ f₂ ℓ₁ ℓ₂ hf₁ hf₂) (𝓝[>] 0) ({0}ᶜ) ∧
        twofoldConvexVal 1 f₁ f₂ ℓ₁ ℓ₂ ≤ 1 := by
  intro A f₁ f₂ ℓ₁ ℓ₂
  have hcomp : CompactSpace A := isCompact_iff_compactSpace.mp isCompact_Icc
  let : CompactSpace A := hcomp
  have hf₁ : IsBranchDynamics f₁ := isBranchDynamics_iff.mpr
    ⟨continuous_subtype_val.comp continuous_snd,
      ⟨1, one_pos, fun _ a ↦ abs_le.mpr a.2⟩,
      ⟨1, one_pos, fun _ _ _ ↦ by simp [f₁]⟩⟩
  have hℓ₁ : IsBranchCost ℓ₁ := isBranchCost_iff.mpr
    ⟨continuous_const.add
        (((continuous_subtype_val.comp continuous_snd).add continuous_const).pow 2),
      fun _ a ↦ by dsimp only [ℓ₁]; positivity,
      ⟨5, by norm_num, fun _ a ↦ by
        dsimp only [ℓ₁]; nlinarith [a.2.1, a.2.2]⟩,
      ⟨fun _ ↦ 0, continuousOn_const, monotoneOn_const, rfl, fun _ _ _ ↦ by simp [ℓ₁]⟩⟩
  have hℓ₂ : IsBranchCost ℓ₂ := isBranchCost_iff.mpr
    ⟨continuous_const.add
        (((continuous_subtype_val.comp continuous_snd).sub continuous_const).pow 2),
      fun _ a ↦ by dsimp only [ℓ₂]; positivity,
      ⟨5, by norm_num, fun _ a ↦ by
        dsimp only [ℓ₂]; nlinarith [a.2.1, a.2.2]⟩,
      ⟨fun _ ↦ 0, continuousOn_const, monotoneOn_const, rfl, fun _ _ _ ↦ by simp [ℓ₂]⟩⟩
  have hctrl : IsBranchControllable f₁ := isBranchControllable_iff.mpr
    ⟨⟨-1, by norm_num, by norm_num⟩, ⟨1, by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
  have hconv_le : twofoldConvexVal 1 f₁ f₂ ℓ₁ ℓ₂ ≤ 1 := by
    let a_neg : A := ⟨-1, by norm_num, by norm_num⟩
    let a_pos : A := ⟨1, by norm_num, by norm_num⟩
    have hmem : ((1 / 2 : ℝ), a_pos, a_neg) ∈ twofoldA0 f₁ f₂ :=
      mem_twofoldA0_iff.mpr ⟨⟨by norm_num, by norm_num⟩, by norm_num [f₁, f₂, a_pos, a_neg],
        by norm_num [f₁, a_neg], by norm_num [f₂, a_pos]⟩
    exact (twofoldConvexVal_le one_pos hℓ₁ hℓ₂ hmem).trans_eq (by
      norm_num [ℓ₁, ℓ₂, a_pos, a_neg])
  exact ⟨hcomp, hf₁, hf₁, hℓ₁, hℓ₂, hctrl, hctrl,
    theorem_3_3_twofold_ishii_sol one_pos hf₁ hf₁ hℓ₁ hℓ₂ hctrl hctrl,
    fun _ hu_bdd hu ↦ theorem_3_5_maximal_subsol one_pos hf₁ hf₁ hℓ₁ hℓ₂ hctrl hctrl hu_bdd hu,
    (theorem_3_1_controllable one_pos hf₁ hf₁ hℓ₁ hℓ₂ hctrl hctrl).2.2.2.2.2.2.1,
    hconv_le⟩

end IntendedDomainWitness

end Papers.arxiv_1710_07160
