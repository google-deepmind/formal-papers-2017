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
public import Papers.arxiv_1710_07160.ViscosityComparison

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Two-Branch Thermostatic HJB Characterization (Theorem 1.1) and Barrier Estimates

This module establishes the coupled exit-time viscosity Hamilton–Jacobi–Bellman (HJB)
characterization and uniqueness (Theorem 1.1) of the two-branch delayed thermostatic value
function `twoThermostatVal`, the non-switching Case (i) reduction, and the constancy-extended
junction estimates feeding Section 3 of Bagagiolo and Maggistro (`arXiv:1710.07160v3`), proved
under standard Lean axioms.

## Main declarations

* `twoThermRunningCost_discountedCost_split_of_le_firstExit_true`,
  `twoThermRunningCost_discountedCost_split_of_le_firstExit_false`,
  `twoThermRunningCost_discountedCost_split_of_le_firstExit`
* `twoThermostatVal_nonneg`, `twoThermostatVal_le_of_control`, `twoThermostatVal_le_div`,
  `isBoundedOn_twoThermostatVal_true`, `isBoundedOn_twoThermostatVal_false`
* `twoThermostatVal_eq_exitValIci`, `twoThermostatVal_eq_exitValIic`,
  `theorem_1_1_twoThermostat_hjb`, `twoThermostatVal_ext_isExitSol`,
  `twoThermostatVal_eq_stateConstraintIic_of_forall_nonpos`,
  `twoThermostatVal_eq_exitValIci_of_forall_nonpos`
* `twoThermostatVal_ext_le_stateConstraintIci`, `twoThermostatVal_ext_le_stateConstraintIic`,
  `twoThermostatVal_ext_boundary_closeness`, `twoThermostatVal_ext_le_switching_asymp`,
  `twoThermostatVal_ext_ge_of_sum_slopes_pos`

## Source correspondence

* `\label{th:sistemapprox}`, `\label{s1}`, `\label{eq:omega}`:
  `twoThermostatVal_eq_exitValIci`, `twoThermostatVal_eq_exitValIic`,
  `theorem_1_1_twoThermostat_hjb`.
* `\label{th:2junction}`, `\label{s2}`:
  `twoThermostatVal_eq_stateConstraintIic_of_forall_nonpos`,
  `twoThermostatVal_eq_exitValIci_of_forall_nonpos`,
  `twoThermostatVal_ext_le_stateConstraintIci`, `twoThermostatVal_ext_le_stateConstraintIic`,
  `twoThermostatVal_ext_boundary_closeness`, `twoThermostatVal_ext_le_switching_asymp`,
  `twoThermostatVal_ext_ge_of_sum_slopes_pos`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_1710_07160

/-! ### Section 1: Pre-Switch Split, Coupling Equalities, and Theorem 1.1 -/

section CouplingAndTheorem11

variable {A : Type*} [TopologicalSpace A] [MeasurableSpace A] [OpensMeasurableSpace A]

private lemma integrableOn_exp_branchCost_two {lam : ℝ} {f ℓ : ℝ → A → ℝ}
    (hlam : 0 < lam) (hf : IsBranchDynamics f) (hℓ : IsBranchCost ℓ)
    {α : ℝ → A} (hα : Measurable α) (x₀ : ℝ) :
    IntegrableOn (fun t ↦ Real.exp (-lam * t) * ℓ (branchTraj f hf α hα x₀ t) (α t)) (Ioi 0) := by
  rcases hℓ.exists_bound with ⟨M, _, hM⟩
  exact integrableOn_exp_neg_mul_of_bdd (M := M) hlam
    (hℓ.continuous_uncurry.measurable.comp
      ((continuous_branchTraj hf hα x₀).measurable.prodMk hα)).aestronglyMeasurable
    fun t _ ↦ by rw [abs_of_nonneg (hℓ.nonneg _ _)]; exact hM _ _

private lemma twoThermRunningCost_congr_eq {ε : ℝ} {f₁ f₂ ℓ₁ ℓ₂ : ℝ → A → ℝ}
    {hf₁ : IsBranchDynamics f₁} {hf₂ : IsBranchDynamics f₂} {α₁ α₂ : ℝ → A} (hα₁ : Measurable α₁)
    (hα₂ : Measurable α₂) (h : α₁ = α₂) (b₀ : Bool) (x₀ : ℝ) :
    twoThermRunningCost ε f₁ f₂ ℓ₁ ℓ₂ hf₁ hf₂ α₁ hα₁ b₀ x₀ =
      twoThermRunningCost ε f₁ f₂ ℓ₁ ℓ₂ hf₁ hf₂ α₂ hα₂ b₀ x₀ := by subst h; rfl

private lemma twoThermRunningCost_congr_params {ε : ℝ} {f₁ f₂ f₁' f₂' ℓ₁ ℓ₂ ℓ₁' ℓ₂' : ℝ → A → ℝ}
    (hf₁ : IsBranchDynamics f₁) (hf₂ : IsBranchDynamics f₂) (hf₁' : IsBranchDynamics f₁')
    (hf₂' : IsBranchDynamics f₂') (h1 : f₁ = f₁') (h2 : f₂ = f₂') (h3 : ℓ₁ = ℓ₁') (h4 : ℓ₂ = ℓ₂')
    (α : ℝ → A) (hα : Measurable α) (b₀ : Bool) (x₀ : ℝ) :
    twoThermRunningCost ε f₁ f₂ ℓ₁ ℓ₂ hf₁ hf₂ α hα b₀ x₀ =
      twoThermRunningCost ε f₁' f₂' ℓ₁' ℓ₂' hf₁' hf₂' α hα b₀ x₀ := by
  subst h1 h2 h3 h4; rfl

private lemma twoThermostatVal_congr {lam ε : ℝ} {f₁ f₂ f₁' f₂' ℓ₁ ℓ₂ ℓ₁' ℓ₂' : ℝ → A → ℝ}
    (hf₁ : IsBranchDynamics f₁) (hf₂ : IsBranchDynamics f₂) (hf₁' : IsBranchDynamics f₁')
    (hf₂' : IsBranchDynamics f₂') (h1 : f₁ = f₁') (h2 : f₂ = f₂') (h3 : ℓ₁ = ℓ₁') (h4 : ℓ₂ = ℓ₂')
    (b₀ : Bool) (x₀ : ℝ) :
    twoThermostatVal lam ε f₁ f₂ ℓ₁ ℓ₂ hf₁ hf₂ b₀ x₀ =
      twoThermostatVal lam ε f₁' f₂' ℓ₁' ℓ₂' hf₁' hf₂' b₀ x₀ := by subst h1 h2 h3 h4; rfl

private lemma twoThermRunningCost_discountedCost_le_div {lam ε M : ℝ} (hlam : 0 < lam) (hε : 0 < ε)
    {f₁ f₂ ℓ₁ ℓ₂ : ℝ → A → ℝ} (hf₁ : IsBranchDynamics f₁) (hf₂ : IsBranchDynamics f₂)
    (hℓ₁ : IsBranchCost ℓ₁) (hℓ₂ : IsBranchCost ℓ₂) (hM₁ : ∀ x a, ℓ₁ x a ≤ M)
    (hM₂ : ∀ x a, ℓ₂ x a ≤ M) (α : ℝ → A) (hα : Measurable α) (b₀ : Bool) (x₀ : ℝ) :
    discountedCost lam (twoThermRunningCost ε f₁ f₂ ℓ₁ ℓ₂ hf₁ hf₂ α hα b₀ x₀) ≤ M / lam :=
  (le_abs_self _).trans (abs_discountedCost_le_div hlam
    (measurable_twoThermRunningCost hε f₁ f₂ ℓ₁ ℓ₂ hf₁ hf₂ hℓ₁ hℓ₂ α hα b₀ x₀).aestronglyMeasurable
    fun t _ ↦ by
      rw [twoThermRunningCost_def]; split_ifs
      · rw [abs_of_nonneg (hℓ₁.nonneg _ _)]; exact hM₁ _ _
      · rw [abs_of_nonneg (hℓ₂.nonneg _ _)]; exact hM₂ _ _)

private lemma twoThermRunningCost_discountedCost_nonneg {lam ε : ℝ} {f₁ f₂ ℓ₁ ℓ₂ : ℝ → A → ℝ}
    (hf₁ : IsBranchDynamics f₁) (hf₂ : IsBranchDynamics f₂) (hℓ₁ : IsBranchCost ℓ₁)
    (hℓ₂ : IsBranchCost ℓ₂) (α : ℝ → A) (hα : Measurable α) (b₀ : Bool) (x₀ : ℝ) :
    0 ≤ discountedCost lam (twoThermRunningCost ε f₁ f₂ ℓ₁ ℓ₂ hf₁ hf₂ α hα b₀ x₀) :=
  discountedCost_nonneg fun t _ ↦ by
    rw [twoThermRunningCost_def]; split_ifs <;> [exact hℓ₁.nonneg _ _; exact hℓ₂.nonneg _ _]

private lemma split_true_top {lam ε : ℝ} (hlam : 0 < lam) (hε : 0 < ε) {f₁ f₂ ℓ₁ ℓ₂ : ℝ → A → ℝ}
    (hf₁ : IsBranchDynamics f₁) (hf₂ : IsBranchDynamics f₂) (hℓ₁ : IsBranchCost ℓ₁)
    (hℓ₂ : IsBranchCost ℓ₂) (α : ℝ → A) (hα : Measurable α) (x₀ : ℝ)
    (hτ : firstExitIci (-ε) (branchTraj f₁ hf₁ α hα x₀) = ⊤) :
    discountedCost lam (twoThermRunningCost ε f₁ f₂ ℓ₁ ℓ₂ hf₁ hf₂ α hα true x₀) =
      discountedCost lam (fun t ↦ ℓ₁ (branchTraj f₁ hf₁ α hα x₀ t) (α t)) := by
  have h := twoThermRunningCost_discountedCost_split hlam hε f₁ f₂ ℓ₁ ℓ₂ hf₁ hf₂ hℓ₁ hℓ₂
    α hα true x₀
  rw [twoThermEpoch_one] at h; simp only [↓reduceIte] at h; rwa [hτ] at h

private lemma split_true_coe {lam ε T : ℝ} (hlam : 0 < lam) (hε : 0 < ε) {f₁ f₂ ℓ₁ ℓ₂ : ℝ → A → ℝ}
    (hf₁ : IsBranchDynamics f₁) (hf₂ : IsBranchDynamics f₂) (hℓ₁ : IsBranchCost ℓ₁)
    (hℓ₂ : IsBranchCost ℓ₂) (α : ℝ → A) (hα : Measurable α) (x₀ : ℝ)
    (hτ : firstExitIci (-ε) (branchTraj f₁ hf₁ α hα x₀) = (T : WithTop ℝ)) :
    discountedCost lam (twoThermRunningCost ε f₁ f₂ ℓ₁ ℓ₂ hf₁ hf₂ α hα true x₀) =
      (∫ t in (0 : ℝ)..T, Real.exp (-lam * t) * ℓ₁ (branchTraj f₁ hf₁ α hα x₀ t) (α t)) +
      Real.exp (-lam * T) * discountedCost lam (twoThermRunningCost ε f₁ f₂ ℓ₁ ℓ₂ hf₁ hf₂
        (shiftControl T α) (measurable_shiftControl T hα) false (-ε)) := by
  have h := twoThermRunningCost_discountedCost_split hlam hε f₁ f₂ ℓ₁ ℓ₂ hf₁ hf₂ hℓ₁ hℓ₂
    α hα true x₀
  rw [twoThermEpoch_one] at h; simp only [↓reduceIte] at h; rwa [hτ] at h

private lemma split_false_top {lam ε : ℝ} (hlam : 0 < lam) (hε : 0 < ε) {f₁ f₂ ℓ₁ ℓ₂ : ℝ → A → ℝ}
    (hf₁ : IsBranchDynamics f₁) (hf₂ : IsBranchDynamics f₂) (hℓ₁ : IsBranchCost ℓ₁)
    (hℓ₂ : IsBranchCost ℓ₂) (α : ℝ → A) (hα : Measurable α) (x₀ : ℝ)
    (hτ : firstExitIic ε (branchTraj f₂ hf₂ α hα x₀) = ⊤) :
    discountedCost lam (twoThermRunningCost ε f₁ f₂ ℓ₁ ℓ₂ hf₁ hf₂ α hα false x₀) =
      discountedCost lam (fun t ↦ ℓ₂ (branchTraj f₂ hf₂ α hα x₀ t) (α t)) := by
  have h := twoThermRunningCost_discountedCost_split hlam hε f₁ f₂ ℓ₁ ℓ₂ hf₁ hf₂ hℓ₁ hℓ₂
    α hα false x₀
  rw [twoThermEpoch_one] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h; rwa [hτ] at h

private lemma split_false_coe {lam ε T : ℝ} (hlam : 0 < lam) (hε : 0 < ε)
    {f₁ f₂ ℓ₁ ℓ₂ : ℝ → A → ℝ} (hf₁ : IsBranchDynamics f₁) (hf₂ : IsBranchDynamics f₂)
    (hℓ₁ : IsBranchCost ℓ₁) (hℓ₂ : IsBranchCost ℓ₂) (α : ℝ → A) (hα : Measurable α) (x₀ : ℝ)
    (hτ : firstExitIic ε (branchTraj f₂ hf₂ α hα x₀) = (T : WithTop ℝ)) :
    discountedCost lam (twoThermRunningCost ε f₁ f₂ ℓ₁ ℓ₂ hf₁ hf₂ α hα false x₀) =
      (∫ t in (0 : ℝ)..T, Real.exp (-lam * t) * ℓ₂ (branchTraj f₂ hf₂ α hα x₀ t) (α t)) +
      Real.exp (-lam * T) * discountedCost lam (twoThermRunningCost ε f₁ f₂ ℓ₁ ℓ₂ hf₁ hf₂
        (shiftControl T α) (measurable_shiftControl T hα) true ε) := by
  have h := twoThermRunningCost_discountedCost_split hlam hε f₁ f₂ ℓ₁ ℓ₂ hf₁ hf₂ hℓ₁ hℓ₂
    α hα false x₀
  rw [twoThermEpoch_one] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h; rwa [hτ] at h

private lemma div_le_firstExitIci_branchTraj_of_bdd {a x₀ B : ℝ} {f : ℝ → A → ℝ}
    (hf : IsBranchDynamics f) {α : ℝ → A} (hα : Measurable α) (hB0 : 0 < B)
    (hB : ∀ x u, |f x u| ≤ B) :
    (((x₀ - a) / B : ℝ) : WithTop ℝ) ≤ firstExitIci a (branchTraj f hf α hα x₀) := by
  have hd := div_le_firstExitIci_of_lipschitz (a := a) (M := B) (y := branchTraj f hf α hα x₀) hB0
    fun t ht ↦ by
      have h := abs_branchTraj_sub_le hf hα x₀ hB ht le_rfl
      rw [branchTraj_zero] at h ⊢; simpa only [sub_zero, abs_of_nonneg ht] using h
  rwa [branchTraj_zero] at hd

private lemma div_le_firstExitIic_branchTraj {b x₀ : ℝ} {f : ℝ → A → ℝ} (hf : IsBranchDynamics f)
    {α : ℝ → A} (hα : Measurable α) :
    (((b - x₀) / hf.bound : ℝ) : WithTop ℝ) ≤ firstExitIic b (branchTraj f hf α hα x₀) := by
  have hd := div_le_firstExitIic_of_lipschitz (b := b) (M := hf.bound)
    (y := branchTraj f hf α hα x₀) hf.bound_pos fun t ht ↦ by
      have h := abs_branchTraj_sub_le hf hα x₀ hf.abs_le_bound ht le_rfl
      rw [branchTraj_zero] at h ⊢; simpa only [sub_zero, abs_of_nonneg ht] using h
  rwa [branchTraj_zero] at hd

private lemma exitValIic_le_of_control {lam b g x₀ : ℝ} {f ℓ : ℝ → A → ℝ}
    (hlam : 0 < lam) (hf : IsBranchDynamics f) (hℓ : IsBranchCost ℓ)
    (α : ℝ → A) (hα : Measurable α) :
    exitValIic lam f ℓ hf b g x₀ ≤
      exitCostFunctional lam (fun t ↦ ℓ (branchTraj f hf α hα x₀ t) (α t)) g
        (firstExitIic b (branchTraj f hf α hα x₀)) := by
  rw [exitValIic_eq_reflect]
  have h := exitValIci_le_of_control (a := -b) (g := g) (x₀ := -x₀) hlam hf.reflect hℓ.reflect α hα
  have hτ : firstExitIci (-b) (branchTraj (fun x a ↦ -f (-x) a) hf.reflect α hα (-x₀)) =
      firstExitIic b (branchTraj f hf α hα x₀) := by
    rw [firstExitIic_eq_reflect]; congr 1; ext t; exact branchTraj_reflect hf hα x₀ t
  refine h.trans_eq ?_; rw [hτ]
  cases firstExitIic b (branchTraj f hf α hα x₀) with
  | top =>
    rw [exitCostFunctional_top, exitCostFunctional_top, discountedCost_def, discountedCost_def]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
      rw [branchTraj_reflect hf hα x₀ t, neg_neg]
  | coe T =>
    rw [exitCostFunctional_coe, exitCostFunctional_coe]; congr 1
    exact intervalIntegral.integral_congr fun t _ ↦ by rw [branchTraj_reflect hf hα x₀ t, neg_neg]

private lemma branchTraj_reflect_congr {f : ℝ → A → ℝ} (hf : IsBranchDynamics f)
    {α₁ α₂ : ℝ → A} (hα₁ : Measurable α₁) (hα₂ : Measurable α₂)
    (hc : ∀ t ≥ 0, α₁ t = α₂ t) (x₀ : ℝ) :
    (∀ t ≥ 0, branchTraj f hf α₁ hα₁ x₀ t =
      -(branchTraj (fun x a ↦ -f (-x) a) hf.reflect α₂ hα₂ (-x₀) t)) ∧
    ∀ ε : ℝ, firstExitIci (-ε) (branchTraj f hf α₁ hα₁ x₀) =
      firstExitIic ε (branchTraj (fun x a ↦ -f (-x) a) hf.reflect α₂ hα₂ (-x₀)) := by
  have htr : ∀ t ≥ 0, branchTraj f hf α₁ hα₁ x₀ t =
      -(branchTraj (fun x a ↦ -f (-x) a) hf.reflect α₂ hα₂ (-x₀) t) := fun t ht ↦ by
    rw [branchTraj_congr hf hα₁ hα₂ x₀ ht (fun s hs ↦ hc s hs.1) t ⟨ht, le_rfl⟩,
      branchTraj_reflect hf hα₂ x₀ t, neg_neg]
  refine ⟨htr, fun ε ↦ ?_⟩
  rw [firstExitIci_def, firstExitIic_def]; congr 2; ext t
  exact and_congr_right fun ht ↦ by rw [htr t ht]; constructor <;> intro h <;> linarith

private lemma twoThermRunningCost_discountedCost_reflect_congr_bd {lam ε B M : ℝ}
    (hlam : 0 < lam) (hε : 0 < ε) (hB0 : 0 < B) (hM0 : 0 ≤ M) :
    ∀ n : ℕ, ∀ (g₁ g₂ c₁ c₂ : ℝ → A → ℝ) (hg₁ : IsBranchDynamics g₁) (hg₂ : IsBranchDynamics g₂),
      IsBranchCost c₁ → IsBranchCost c₂ → (∀ x a, |g₁ x a| ≤ B) → (∀ x a, |g₂ x a| ≤ B) →
      (∀ x a, c₁ x a ≤ M) → (∀ x a, c₂ x a ≤ M) →
      ∀ (β₁ β₂ : ℝ → A) (hβ₁ : Measurable β₁) (hβ₂ : Measurable β₂), (∀ t ≥ 0, β₁ t = β₂ t) →
        |discountedCost lam (twoThermRunningCost ε g₁ g₂ c₁ c₂ hg₁ hg₂ β₁ hβ₁ true ε) -
          discountedCost lam (twoThermRunningCost ε (fun x a ↦ -g₂ (-x) a) (fun x a ↦ -g₁ (-x) a)
            (fun x a ↦ c₂ (-x) a) (fun x a ↦ c₁ (-x) a)
            hg₂.reflect hg₁.reflect β₂ hβ₂ false (-ε))| ≤
          Real.exp (-lam * (2 * ε / B)) ^ n * (M / lam) := by
  set q := Real.exp (-lam * (2 * ε / B)); intro n; induction n with
  | zero =>
    intro g₁ g₂ c₁ c₂ hg₁ hg₂ hc₁ hc₂ _ _ hM₁ hM₂ β₁ β₂ hβ₁ hβ₂ _; simp only [pow_zero, one_mul]
    have h1 := twoThermRunningCost_discountedCost_nonneg (lam := lam) (ε := ε) hg₁ hg₂ hc₁ hc₂
      β₁ hβ₁ true ε
    have h2 := twoThermRunningCost_discountedCost_le_div hlam hε hg₂.reflect hg₁.reflect hc₂.reflect
      hc₁.reflect (fun x a ↦ hM₂ (-x) a) (fun x a ↦ hM₁ (-x) a) β₂ hβ₂ false (-ε)
    have h3 := twoThermRunningCost_discountedCost_nonneg (lam := lam) (ε := ε) hg₂.reflect
      hg₁.reflect hc₂.reflect hc₁.reflect β₂ hβ₂ false (-ε)
    have h4 := twoThermRunningCost_discountedCost_le_div hlam hε hg₁ hg₂ hc₁ hc₂ hM₁ hM₂
      β₁ hβ₁ true ε
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  | succ k ih =>
    intro g₁ g₂ c₁ c₂ hg₁ hg₂ hc₁ hc₂ hB₁ hB₂ hM₁ hM₂ β₁ β₂ hβ₁ hβ₂ hc
    rcases branchTraj_reflect_congr hg₁ hβ₁ hβ₂ hc ε with ⟨htr, hτ⟩
    cases hT : firstExitIci (-ε) (branchTraj g₁ hg₁ β₁ hβ₁ ε) with
    | top =>
      rw [split_true_top hlam hε hg₁ hg₂ hc₁ hc₂ β₁ hβ₁ ε hT,
        split_false_top hlam hε hg₂.reflect hg₁.reflect hc₂.reflect hc₁.reflect β₂ hβ₂ (-ε)
          ((hτ ε).symm.trans hT),
        show discountedCost lam (fun t ↦ c₁ (branchTraj g₁ hg₁ β₁ hβ₁ ε t) (β₁ t)) =
          discountedCost lam (fun t ↦
            c₁ (-(branchTraj (fun x a ↦ -g₁ (-x) a) hg₁.reflect β₂ hβ₂ (-ε) t)) (β₂ t)) from by
          rw [discountedCost_def, discountedCost_def]
          exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by rw [htr t ht.le, hc t ht.le],
        sub_self, abs_zero]
      exact mul_nonneg (pow_nonneg (Real.exp_nonneg _) _) (div_nonneg hM0 hlam.le)
    | coe T =>
      rw [split_true_coe hlam hε hg₁ hg₂ hc₁ hc₂ β₁ hβ₁ ε hT,
        split_false_coe hlam hε hg₂.reflect hg₁.reflect hc₂.reflect hc₁.reflect β₂ hβ₂ (-ε)
          ((hτ ε).symm.trans hT)]
      have hT_ge : 2 * ε / B ≤ T := by
        have hd := div_le_firstExitIci_branchTraj_of_bdd (a := -ε) (x₀ := ε) hg₁ hβ₁ hB0 hB₁
        rwa [hT, WithTop.coe_le_coe, show ε - -ε = 2 * ε by ring] at hd
      have hT0 : 0 ≤ T := le_trans (by positivity) hT_ge
      rw [show (∫ t in (0 : ℝ)..T, Real.exp (-lam * t) * c₁ (branchTraj g₁ hg₁ β₁ hβ₁ ε t) (β₁ t)) =
          ∫ t in (0 : ℝ)..T, Real.exp (-lam * t) *
            c₁ (-(branchTraj (fun x a ↦ -g₁ (-x) a) hg₁.reflect β₂ hβ₂ (-ε) t)) (β₂ t) from
        intervalIntegral.integral_congr fun t ht ↦ by
          rw [uIcc_of_le hT0] at ht; rw [htr t ht.1, hc t ht.1],
        add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _), abs_sub_comm]
      have hih := ih (fun x a ↦ -g₂ (-x) a) (fun x a ↦ -g₁ (-x) a) (fun x a ↦ c₂ (-x) a)
        (fun x a ↦ c₁ (-x) a) hg₂.reflect hg₁.reflect hc₂.reflect hc₁.reflect
        (fun x a ↦ by rw [abs_neg]; exact hB₂ (-x) a) (fun x a ↦ by rw [abs_neg]; exact hB₁ (-x) a)
        (fun x a ↦ hM₂ (-x) a) (fun x a ↦ hM₁ (-x) a) (shiftControl T β₂) (shiftControl T β₁)
        (measurable_shiftControl T hβ₂) (measurable_shiftControl T hβ₁) fun s hs ↦ by
          simp only [shiftControl_apply]; exact (hc (T + s) (add_nonneg hT0 hs)).symm
      rw [twoThermRunningCost_congr_params (ℓ₁' := c₁) (ℓ₂' := c₂) _ _ hg₁ hg₂ (by ext x a; simp)
        (by ext x a; simp) (by ext x a; simp) (by ext x a; simp) _ _ false (-ε)] at hih
      exact (mul_le_mul (Real.exp_le_exp.mpr (show -lam * T ≤ -lam * (2 * ε / B) by nlinarith))
        hih (abs_nonneg _) (Real.exp_nonneg _)).trans_eq (by rw [pow_succ']; ring)

private lemma twoThermRunningCost_discountedCost_reflect_congr_true {lam ε : ℝ} (hlam : 0 < lam)
    (hε : 0 < ε) {f₁ f₂ ℓ₁ ℓ₂ : ℝ → A → ℝ} (hf₁ : IsBranchDynamics f₁) (hf₂ : IsBranchDynamics f₂)
    (hℓ₁ : IsBranchCost ℓ₁) (hℓ₂ : IsBranchCost ℓ₂)
    {α₁ α₂ : ℝ → A} (hα₁ : Measurable α₁) (hα₂ : Measurable α₂)
    (hc : ∀ t ≥ 0, α₁ t = α₂ t) (x₀ : ℝ) :
    discountedCost lam (twoThermRunningCost ε f₁ f₂ ℓ₁ ℓ₂ hf₁ hf₂ α₁ hα₁ true x₀) =
      discountedCost lam (twoThermRunningCost ε (fun x a ↦ -f₂ (-x) a) (fun x a ↦ -f₁ (-x) a)
        (fun x a ↦ ℓ₂ (-x) a) (fun x a ↦ ℓ₁ (-x) a)
        hf₂.reflect hf₁.reflect α₂ hα₂ false (-x₀)) := by
  rcases hℓ₁.exists_bound with ⟨M₁, hM₁0, hM₁⟩; rcases hℓ₂.exists_bound with ⟨M₂, _, hM₂⟩
  set B := max hf₁.bound hf₂.bound; set M := max M₁ M₂
  have hB0 : 0 < B := lt_of_lt_of_le hf₁.bound_pos (le_max_left _ _)
  have hM0 : 0 ≤ M := hM₁0.trans (le_max_left _ _)
  have hlim : Tendsto (fun n : ℕ ↦ Real.exp (-lam * (2 * ε / B)) ^ n * (M / lam)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_nonneg _) (Real.exp_lt_one_iff.mpr
      (by have := div_pos (by linarith : 0 < 2 * ε) hB0; nlinarith))).mul_const (M / lam)
  rcases branchTraj_reflect_congr hf₁ hα₁ hα₂ hc x₀ with ⟨htr, hτ⟩
  cases hT : firstExitIci (-ε) (branchTraj f₁ hf₁ α₁ hα₁ x₀) with
  | top =>
    rw [split_true_top hlam hε hf₁ hf₂ hℓ₁ hℓ₂ α₁ hα₁ x₀ hT,
      split_false_top hlam hε hf₂.reflect hf₁.reflect hℓ₂.reflect hℓ₁.reflect α₂ hα₂ (-x₀)
        ((hτ ε).symm.trans hT), discountedCost_def, discountedCost_def]
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by rw [htr t ht.le, hc t ht.le]
  | coe T =>
    have hT0 : 0 ≤ T := WithTop.coe_le_coe.mp (hT ▸ zero_le_firstExitIci _ _)
    rw [split_true_coe hlam hε hf₁ hf₂ hℓ₁ hℓ₂ α₁ hα₁ x₀ hT,
      split_false_coe hlam hε hf₂.reflect hf₁.reflect hℓ₂.reflect hℓ₁.reflect α₂ hα₂ (-x₀)
        ((hτ ε).symm.trans hT)]
    congr 1
    · exact intervalIntegral.integral_congr fun t ht ↦ by
        rw [uIcc_of_le hT0] at ht; rw [htr t ht.1, hc t ht.1]
    · congr 1
      have heq := sub_eq_zero.mp (abs_nonpos_iff.mp (ge_of_tendsto' hlim fun n ↦
        twoThermRunningCost_discountedCost_reflect_congr_bd hlam hε hB0 hM0 n
          (fun x a ↦ -f₂ (-x) a) (fun x a ↦ -f₁ (-x) a) (fun x a ↦ ℓ₂ (-x) a) (fun x a ↦ ℓ₁ (-x) a)
          hf₂.reflect hf₁.reflect hℓ₂.reflect hℓ₁.reflect
          (fun x a ↦ by rw [abs_neg]; exact (hf₂.abs_le_bound (-x) a).trans (le_max_right _ _))
          (fun x a ↦ by rw [abs_neg]; exact (hf₁.abs_le_bound (-x) a).trans (le_max_left _ _))
          (fun x a ↦ (hM₂ (-x) a).trans (le_max_right _ _))
          (fun x a ↦ (hM₁ (-x) a).trans (le_max_left _ _)) (shiftControl T α₂) (shiftControl T α₁)
          (measurable_shiftControl T hα₂) (measurable_shiftControl T hα₁) fun s hs ↦ by
            simp only [shiftControl_apply]; exact (hc (T + s) (add_nonneg hT0 hs)).symm))
      rw [twoThermRunningCost_congr_params (ℓ₁' := ℓ₁) (ℓ₂' := ℓ₂) _ _ hf₁ hf₂ (by ext x a; simp)
        (by ext x a; simp) (by ext x a; simp) (by ext x a; simp) _ _ false (-ε)] at heq
      exact heq.symm

private lemma twoThermRunningCost_discountedCost_reflect {lam ε : ℝ} (hlam : 0 < lam) (hε : 0 < ε)
    {f₁ f₂ ℓ₁ ℓ₂ : ℝ → A → ℝ} (hf₁ : IsBranchDynamics f₁) (hf₂ : IsBranchDynamics f₂)
    (hℓ₁ : IsBranchCost ℓ₁) (hℓ₂ : IsBranchCost ℓ₂)
    (α : ℝ → A) (hα : Measurable α) (b₀ : Bool) (x₀ : ℝ) :
    discountedCost lam (twoThermRunningCost ε f₁ f₂ ℓ₁ ℓ₂ hf₁ hf₂ α hα b₀ x₀) =
      discountedCost lam (twoThermRunningCost ε (fun x a ↦ -f₂ (-x) a) (fun x a ↦ -f₁ (-x) a)
        (fun x a ↦ ℓ₂ (-x) a) (fun x a ↦ ℓ₁ (-x) a) hf₂.reflect hf₁.reflect α hα (!b₀) (-x₀)) := by
  cases b₀
  · simp only [Bool.not_false]
    have h := twoThermRunningCost_discountedCost_reflect_congr_true hlam hε hf₂.reflect hf₁.reflect
      hℓ₂.reflect hℓ₁.reflect hα hα (fun _ _ ↦ rfl) (-x₀)
    rw [neg_neg, twoThermRunningCost_congr_params (ℓ₁' := ℓ₁) (ℓ₂' := ℓ₂) _ _ hf₁ hf₂
      (by ext x a; simp) (by ext x a; simp) (by ext x a; simp) (by ext x a; simp)
      α hα false x₀] at h
    exact h.symm
  · exact twoThermRunningCost_discountedCost_reflect_congr_true hlam hε hf₁ hf₂ hℓ₁ hℓ₂
      hα hα (fun _ _ ↦ rfl) x₀

private lemma twoThermRunningCost_discountedCost_congr_false {lam ε : ℝ} (hlam : 0 < lam)
    (hε : 0 < ε) {f₁ f₂ ℓ₁ ℓ₂ : ℝ → A → ℝ} (hf₁ : IsBranchDynamics f₁) (hf₂ : IsBranchDynamics f₂)
    (hℓ₁ : IsBranchCost ℓ₁) (hℓ₂ : IsBranchCost ℓ₂)
    {α₁ α₂ : ℝ → A} (hα₁ : Measurable α₁) (hα₂ : Measurable α₂)
    (hc : ∀ t ≥ 0, α₁ t = α₂ t) (x₀ : ℝ) :
    discountedCost lam (twoThermRunningCost ε f₁ f₂ ℓ₁ ℓ₂ hf₁ hf₂ α₁ hα₁ false x₀) =
      discountedCost lam (twoThermRunningCost ε f₁ f₂ ℓ₁ ℓ₂ hf₁ hf₂ α₂ hα₂ false x₀) := by
  rw [twoThermRunningCost_discountedCost_reflect hlam hε hf₁ hf₂ hℓ₁ hℓ₂ α₁ hα₁ false x₀]
  simp only [Bool.not_false]
  rw [twoThermRunningCost_discountedCost_reflect_congr_true hlam hε hf₂.reflect hf₁.reflect
    hℓ₂.reflect hℓ₁.reflect hα₁ hα₂ hc (-x₀), neg_neg]
  exact congrArg (discountedCost lam) (twoThermRunningCost_congr_params (ℓ₁' := ℓ₁) (ℓ₂' := ℓ₂)
    _ _ hf₁ hf₂ (by ext x a; simp) (by ext x a; simp) (by ext x a; simp) (by ext x a; simp)
    α₂ hα₂ false x₀)

private lemma twoThermostatVal_eq_reflect {lam ε : ℝ} (hlam : 0 < lam) (hε : 0 < ε)
    {f₁ f₂ ℓ₁ ℓ₂ : ℝ → A → ℝ} (hf₁ : IsBranchDynamics f₁) (hf₂ : IsBranchDynamics f₂)
    (hℓ₁ : IsBranchCost ℓ₁) (hℓ₂ : IsBranchCost ℓ₂) (b₀ : Bool) (x₀ : ℝ) :
    twoThermostatVal lam ε f₁ f₂ ℓ₁ ℓ₂ hf₁ hf₂ b₀ x₀ =
      twoThermostatVal lam ε (fun x a ↦ -f₂ (-x) a) (fun x a ↦ -f₁ (-x) a)
        (fun x a ↦ ℓ₂ (-x) a) (fun x a ↦ ℓ₁ (-x) a) hf₂.reflect hf₁.reflect (!b₀) (-x₀) := by
  rw [twoThermostatVal_def, twoThermostatVal_def]; congr 1; ext J
  exact exists_congr fun α ↦ exists_congr fun hα ↦ by
    rw [twoThermRunningCost_discountedCost_reflect hlam hε hf₁ hf₂ hℓ₁ hℓ₂ α hα b₀ x₀]

/-- Pre-switch discounted-cost splitting identity on branch `+1` (`true`) for `0 ≤ δ` with
`(δ : WithTop ℝ) ≤ firstExitIci (-ε) (branchTraj f₁ hf₁ α hα x₀)`. -/
theorem twoThermRunningCost_discountedCost_split_of_le_firstExit_true
    {lam ε δ : ℝ} (hlam : 0 < lam) (hε : 0 < ε) {f₁ f₂ ℓ₁ ℓ₂ : ℝ → A → ℝ}
    (hf₁ : IsBranchDynamics f₁) (hf₂ : IsBranchDynamics f₂)
    (hℓ₁ : IsBranchCost ℓ₁) (hℓ₂ : IsBranchCost ℓ₂)
    (α : ℝ → A) (hα : Measurable α) (x₀ : ℝ) (hδ : 0 ≤ δ)
    (hle : (δ : WithTop ℝ) ≤ firstExitIci (-ε) (branchTraj f₁ hf₁ α hα x₀)) :
    discountedCost lam (twoThermRunningCost ε f₁ f₂ ℓ₁ ℓ₂ hf₁ hf₂ α hα true x₀) =
      (∫ t in (0 : ℝ)..δ, Real.exp (-lam * t) * ℓ₁ (branchTraj f₁ hf₁ α hα x₀ t) (α t)) +
      Real.exp (-lam * δ) * discountedCost lam
        (twoThermRunningCost ε f₁ f₂ ℓ₁ ℓ₂ hf₁ hf₂
          (shiftControl δ α) (measurable_shiftControl δ hα) true
          (branchTraj f₁ hf₁ α hα x₀ δ)) := by
  have hy_add : ∀ s ≥ 0, branchTraj f₁ hf₁ α hα x₀ (δ + s) =
      branchTraj f₁ hf₁ (shiftControl δ α) (measurable_shiftControl δ hα)
        (branchTraj f₁ hf₁ α hα x₀ δ) s := fun s hs ↦ branchTraj_add hf₁ hα x₀ hδ hs
  have hτ_eq : firstExitIci (-ε) (branchTraj f₁ hf₁ α hα x₀) = (δ : WithTop ℝ) +
      firstExitIci (-ε) (branchTraj f₁ hf₁ (shiftControl δ α) (measurable_shiftControl δ hα)
        (branchTraj f₁ hf₁ α hα x₀ δ)) := by
    rw [firstExitIci_eq_add_of_le hδ hle]; congr 1
    rw [firstExitIci_def, firstExitIci_def]; congr 2; ext s
    exact and_congr_right fun hs ↦ by rw [hy_add s hs]
  have hint := integrableOn_exp_branchCost_two hlam hf₁ hℓ₁ hα x₀
  cases hτ' : firstExitIci (-ε) (branchTraj f₁ hf₁ (shiftControl δ α)
      (measurable_shiftControl δ hα) (branchTraj f₁ hf₁ α hα x₀ δ)) with
  | top =>
    rw [split_true_top hlam hε hf₁ hf₂ hℓ₁ hℓ₂ α hα x₀ (by rw [hτ_eq, hτ', WithTop.add_top]),
      split_true_top hlam hε hf₁ hf₂ hℓ₁ hℓ₂ _ _ _ hτ', discountedCost_split hδ hint]
    congr 2; rw [discountedCost_def, discountedCost_def]
    exact setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ by
      rw [hy_add s hs.le, shiftControl_apply]
  | coe S =>
    have hS0 : 0 ≤ S := WithTop.coe_le_coe.mp (hτ' ▸ zero_le_firstExitIci _ _)
    rw [split_true_coe hlam hε hf₁ hf₂ hℓ₁ hℓ₂ α hα x₀ (by rw [hτ_eq, hτ', ← WithTop.coe_add]),
      split_true_coe hlam hε hf₁ hf₂ hℓ₁ hℓ₂ _ _ _ hτ']
    let g := discountedCost lam (twoThermRunningCost ε f₁ f₂ ℓ₁ ℓ₂ hf₁ hf₂
      (shiftControl (δ + S) α) (measurable_shiftControl (δ + S) hα) false (-ε))
    have hadd := exitCostFunctional_add (g := g) (τ' := (S : WithTop ℝ)) hδ
      (WithTop.coe_le_coe.mpr hS0) hint
    rw [← WithTop.coe_add, exitCostFunctional_coe, exitCostFunctional_coe] at hadd
    rw [congrArg (discountedCost lam)
        (twoThermRunningCost_congr_eq _ _ (shiftControl_shiftControl δ S α) false (-ε)),
      show (∫ t in (0 : ℝ)..S, Real.exp (-lam * t) * ℓ₁ (branchTraj f₁ hf₁ (shiftControl δ α)
          (measurable_shiftControl δ hα) (branchTraj f₁ hf₁ α hα x₀ δ) t) (shiftControl δ α t)) =
        ∫ t in (0 : ℝ)..S, Real.exp (-lam * t) *
          ℓ₁ (branchTraj f₁ hf₁ α hα x₀ (δ + t)) (α (δ + t)) from
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [uIcc_of_le hS0] at ht; rw [hy_add t ht.1, shiftControl_apply]]
    exact hadd

/-- Pre-switch discounted-cost splitting identity on branch `-1` (`false`) for `0 ≤ δ` with
`(δ : WithTop ℝ) ≤ firstExitIic ε (branchTraj f₂ hf₂ α hα x₀)`. -/
theorem twoThermRunningCost_discountedCost_split_of_le_firstExit_false
    {lam ε δ : ℝ} (hlam : 0 < lam) (hε : 0 < ε) {f₁ f₂ ℓ₁ ℓ₂ : ℝ → A → ℝ}
    (hf₁ : IsBranchDynamics f₁) (hf₂ : IsBranchDynamics f₂)
    (hℓ₁ : IsBranchCost ℓ₁) (hℓ₂ : IsBranchCost ℓ₂)
    (α : ℝ → A) (hα : Measurable α) (x₀ : ℝ) (hδ : 0 ≤ δ)
    (hle : (δ : WithTop ℝ) ≤ firstExitIic ε (branchTraj f₂ hf₂ α hα x₀)) :
    discountedCost lam (twoThermRunningCost ε f₁ f₂ ℓ₁ ℓ₂ hf₁ hf₂ α hα false x₀) =
      (∫ t in (0 : ℝ)..δ, Real.exp (-lam * t) * ℓ₂ (branchTraj f₂ hf₂ α hα x₀ t) (α t)) +
      Real.exp (-lam * δ) * discountedCost lam
        (twoThermRunningCost ε f₁ f₂ ℓ₁ ℓ₂ hf₁ hf₂
          (shiftControl δ α) (measurable_shiftControl δ hα) false
          (branchTraj f₂ hf₂ α hα x₀ δ)) := by
  have h := twoThermRunningCost_discountedCost_split_of_le_firstExit_true hlam hε
    hf₂.reflect hf₁.reflect hℓ₂.reflect hℓ₁.reflect α hα (-x₀) hδ (hle.trans_eq (by
      rw [firstExitIic_eq_reflect]; congr 1; ext t; exact (branchTraj_reflect hf₂ hα x₀ t).symm))
  rw [twoThermRunningCost_discountedCost_reflect hlam hε hf₁ hf₂ hℓ₁ hℓ₂ α hα false x₀,
    twoThermRunningCost_discountedCost_reflect hlam hε hf₁ hf₂ hℓ₁ hℓ₂
      (shiftControl δ α) (measurable_shiftControl δ hα) false (branchTraj f₂ hf₂ α hα x₀ δ)]
  simp only [Bool.not_false]; rw [← branchTraj_reflect hf₂ hα x₀ δ, h]; congr 1
  exact intervalIntegral.integral_congr fun t _ ↦ by rw [branchTraj_reflect hf₂ hα x₀ t, neg_neg]

/-- Combined pre-switch discounted-cost splitting identity for `twoThermRunningCost` up to any
`δ ≥ 0` preceding the first exit from the active branch domain. -/
theorem twoThermRunningCost_discountedCost_split_of_le_firstExit
    {lam ε δ : ℝ} (hlam : 0 < lam) (hε : 0 < ε) {f₁ f₂ ℓ₁ ℓ₂ : ℝ → A → ℝ}
    (hf₁ : IsBranchDynamics f₁) (hf₂ : IsBranchDynamics f₂)
    (hℓ₁ : IsBranchCost ℓ₁) (hℓ₂ : IsBranchCost ℓ₂)
    (α : ℝ → A) (hα : Measurable α) (b₀ : Bool) (x₀ : ℝ) (hδ : 0 ≤ δ)
    (hle : if b₀ then (δ : WithTop ℝ) ≤ firstExitIci (-ε) (branchTraj f₁ hf₁ α hα x₀)
           else (δ : WithTop ℝ) ≤ firstExitIic ε (branchTraj f₂ hf₂ α hα x₀)) :
    discountedCost lam (twoThermRunningCost ε f₁ f₂ ℓ₁ ℓ₂ hf₁ hf₂ α hα b₀ x₀) =
      (∫ t in (0 : ℝ)..δ, Real.exp (-lam * t) *
        (if b₀ then ℓ₁ (branchTraj f₁ hf₁ α hα x₀ t) (α t)
         else ℓ₂ (branchTraj f₂ hf₂ α hα x₀ t) (α t))) +
      Real.exp (-lam * δ) * discountedCost lam
        (twoThermRunningCost ε f₁ f₂ ℓ₁ ℓ₂ hf₁ hf₂
          (shiftControl δ α) (measurable_shiftControl δ hα) b₀
          (if b₀ then branchTraj f₁ hf₁ α hα x₀ δ else branchTraj f₂ hf₂ α hα x₀ δ)) := by
  cases b₀
  · simpa only [Bool.false_eq_true, ↓reduceIte] using
      twoThermRunningCost_discountedCost_split_of_le_firstExit_false hlam hε hf₁ hf₂ hℓ₁ hℓ₂
        α hα x₀ hδ (by simpa only [Bool.false_eq_true, ↓reduceIte] using hle)
  · simpa only [↓reduceIte] using
      twoThermRunningCost_discountedCost_split_of_le_firstExit_true hlam hε hf₁ hf₂ hℓ₁ hℓ₂
        α hα x₀ hδ (by simpa only [↓reduceIte] using hle)

theorem twoThermostatVal_nonneg {lam ε : ℝ} {f₁ f₂ ℓ₁ ℓ₂ : ℝ → A → ℝ}
    (hf₁ : IsBranchDynamics f₁) (hf₂ : IsBranchDynamics f₂)
    (hℓ₁ : IsBranchCost ℓ₁) (hℓ₂ : IsBranchCost ℓ₂) (b₀ : Bool) (x₀ : ℝ) :
    0 ≤ twoThermostatVal lam ε f₁ f₂ ℓ₁ ℓ₂ hf₁ hf₂ b₀ x₀ := by
  rw [twoThermostatVal_def]
  exact Real.sInf_nonneg fun _ ⟨α, hα, h⟩ ↦
    h ▸ twoThermRunningCost_discountedCost_nonneg hf₁ hf₂ hℓ₁ hℓ₂ α hα b₀ x₀

theorem twoThermostatVal_le_of_control {lam ε : ℝ} {f₁ f₂ ℓ₁ ℓ₂ : ℝ → A → ℝ}
    (hf₁ : IsBranchDynamics f₁) (hf₂ : IsBranchDynamics f₂)
    (hℓ₁ : IsBranchCost ℓ₁) (hℓ₂ : IsBranchCost ℓ₂)
    (α : ℝ → A) (hα : Measurable α) (b₀ : Bool) (x₀ : ℝ) :
    twoThermostatVal lam ε f₁ f₂ ℓ₁ ℓ₂ hf₁ hf₂ b₀ x₀ ≤
      discountedCost lam (twoThermRunningCost ε f₁ f₂ ℓ₁ ℓ₂ hf₁ hf₂ α hα b₀ x₀) := by
  rw [twoThermostatVal_def]
  exact csInf_le ⟨0, fun _ ⟨β, hβ, h⟩ ↦
    h ▸ twoThermRunningCost_discountedCost_nonneg hf₁ hf₂ hℓ₁ hℓ₂ β hβ b₀ x₀⟩ ⟨α, hα, rfl⟩

theorem twoThermostatVal_le_div [Nonempty A] {lam ε M : ℝ} (hlam : 0 < lam) (hε : 0 < ε)
    {f₁ f₂ ℓ₁ ℓ₂ : ℝ → A → ℝ} (hf₁ : IsBranchDynamics f₁) (hf₂ : IsBranchDynamics f₂)
    (hℓ₁ : IsBranchCost ℓ₁) (hℓ₂ : IsBranchCost ℓ₂)
    (hM₁ : ∀ x a, ℓ₁ x a ≤ M) (hM₂ : ∀ x a, ℓ₂ x a ≤ M) (b₀ : Bool) (x₀ : ℝ) :
    twoThermostatVal lam ε f₁ f₂ ℓ₁ ℓ₂ hf₁ hf₂ b₀ x₀ ≤ M / lam :=
  (twoThermostatVal_le_of_control hf₁ hf₂ hℓ₁ hℓ₂ (fun _ ↦ Classical.arbitrary A) measurable_const
    b₀ x₀).trans (twoThermRunningCost_discountedCost_le_div hlam hε hf₁ hf₂ hℓ₁ hℓ₂ hM₁ hM₂
    (fun _ ↦ Classical.arbitrary A) measurable_const b₀ x₀)

private lemma isBoundedOn_twoThermostatVal {lam ε : ℝ} (hlam : 0 < lam) (hε : 0 < ε)
    {f₁ f₂ ℓ₁ ℓ₂ : ℝ → A → ℝ} (hf₁ : IsBranchDynamics f₁) (hf₂ : IsBranchDynamics f₂)
    (hℓ₁ : IsBranchCost ℓ₁) (hℓ₂ : IsBranchCost ℓ₂) (b₀ : Bool) (Ω : Set ℝ) :
    IsBoundedOn Ω (twoThermostatVal lam ε f₁ f₂ ℓ₁ ℓ₂ hf₁ hf₂ b₀) := by
  rcases hℓ₁.exists_bound with ⟨M₁, hM₁0, hM₁⟩; rcases hℓ₂.exists_bound with ⟨M₂, _, hM₂⟩
  rcases isEmpty_or_nonempty A with hE | _
  · refine isBoundedOn_iff.mpr ⟨0, le_rfl, fun x _ ↦ ?_⟩
    rw [twoThermostatVal_def, show {J : ℝ | ∃ (α : ℝ → A) (hα : Measurable α),
      J = discountedCost lam (twoThermRunningCost ε f₁ f₂ ℓ₁ ℓ₂ hf₁ hf₂ α hα b₀ x)} = ∅ from
      Set.eq_empty_of_forall_notMem fun _ ⟨α, _, _⟩ ↦ hE.false (α 0), Real.sInf_empty, abs_zero]
  · refine isBoundedOn_iff.mpr ⟨max M₁ M₂ / lam,
      div_nonneg (hM₁0.trans (le_max_left _ _)) hlam.le, fun x _ ↦ ?_⟩
    rw [abs_of_nonneg (twoThermostatVal_nonneg hf₁ hf₂ hℓ₁ hℓ₂ b₀ x)]
    exact twoThermostatVal_le_div hlam hε hf₁ hf₂ hℓ₁ hℓ₂
      (fun y a ↦ (hM₁ y a).trans (le_max_left _ _))
      (fun y a ↦ (hM₂ y a).trans (le_max_right _ _)) b₀ x

theorem isBoundedOn_twoThermostatVal_true {lam ε : ℝ} (hlam : 0 < lam) (hε : 0 < ε)
    {f₁ f₂ ℓ₁ ℓ₂ : ℝ → A → ℝ} (hf₁ : IsBranchDynamics f₁) (hf₂ : IsBranchDynamics f₂)
    (hℓ₁ : IsBranchCost ℓ₁) (hℓ₂ : IsBranchCost ℓ₂) :
    IsBoundedOn (Set.Ici (-ε)) (twoThermostatVal lam ε f₁ f₂ ℓ₁ ℓ₂ hf₁ hf₂ true) :=
  isBoundedOn_twoThermostatVal hlam hε hf₁ hf₂ hℓ₁ hℓ₂ true (Set.Ici (-ε))

theorem isBoundedOn_twoThermostatVal_false {lam ε : ℝ} (hlam : 0 < lam) (hε : 0 < ε)
    {f₁ f₂ ℓ₁ ℓ₂ : ℝ → A → ℝ} (hf₁ : IsBranchDynamics f₁) (hf₂ : IsBranchDynamics f₂)
    (hℓ₁ : IsBranchCost ℓ₁) (hℓ₂ : IsBranchCost ℓ₂) :
    IsBoundedOn (Set.Iic ε) (twoThermostatVal lam ε f₁ f₂ ℓ₁ ℓ₂ hf₁ hf₂ false) :=
  isBoundedOn_twoThermostatVal hlam hε hf₁ hf₂ hℓ₁ hℓ₂ false (Set.Iic ε)

private lemma abs_exitValIci_sub_le_exp [Nonempty A] {lam ε g₁ g₂ : ℝ} (hlam : 0 < lam)
    {f ℓ : ℝ → A → ℝ} (hf : IsBranchDynamics f) (hℓ : IsBranchCost ℓ) :
    |exitValIci lam f ℓ hf (-ε) g₁ ε - exitValIci lam f ℓ hf (-ε) g₂ ε| ≤
      Real.exp (-lam * (2 * ε / hf.bound)) * |g₁ - g₂| := by
  set q := Real.exp (-lam * (2 * ε / hf.bound))
  have h1 : ∀ h₁ h₂ : ℝ,
      exitValIci lam f ℓ hf (-ε) h₁ ε - exitValIci lam f ℓ hf (-ε) h₂ ε ≤ q * |h₁ - h₂| := by
    intro h₁ h₂
    suffices exitValIci lam f ℓ hf (-ε) h₁ ε - q * |h₁ - h₂| ≤
        exitValIci lam f ℓ hf (-ε) h₂ ε by linarith
    rw [exitValIci_def (g := h₂)]
    refine le_csInf ⟨_, fun _ ↦ Classical.arbitrary A, measurable_const, rfl⟩ fun _ ⟨α, hα, h⟩ ↦ ?_
    rw [h]; have hle := exitValIci_le_of_control (a := -ε) (g := h₁) (x₀ := ε) hlam hf hℓ α hα
    cases hτ : firstExitIci (-ε) (branchTraj f hf α hα ε) with
    | top =>
      rw [hτ, exitCostFunctional_top] at hle; rw [exitCostFunctional_top]
      linarith [mul_nonneg (Real.exp_nonneg (-lam * (2 * ε / hf.bound))) (abs_nonneg (h₁ - h₂))]
    | coe T =>
      rw [hτ, exitCostFunctional_coe] at hle; rw [exitCostFunctional_coe]
      have hd := div_le_firstExitIci_branchTraj_of_bdd (a := -ε) (x₀ := ε) hf hα
        hf.bound_pos hf.abs_le_bound
      rw [hτ, WithTop.coe_le_coe, show ε - -ε = 2 * ε by ring] at hd
      have hdiff : Real.exp (-lam * T) * (h₁ - h₂) ≤ q * |h₁ - h₂| :=
        (mul_le_mul_of_nonneg_left (le_abs_self _) (Real.exp_nonneg _)).trans
          (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) (abs_nonneg _))
      linarith
  exact abs_le.mpr ⟨by have := h1 g₂ g₁; rw [abs_sub_comm] at this; linarith, h1 g₁ g₂⟩

private lemma abs_exitValIic_sub_le_exp [Nonempty A] {lam ε g₁ g₂ : ℝ} (hlam : 0 < lam)
    {f ℓ : ℝ → A → ℝ} (hf : IsBranchDynamics f) (hℓ : IsBranchCost ℓ) :
    |exitValIic lam f ℓ hf ε g₁ (-ε) - exitValIic lam f ℓ hf ε g₂ (-ε)| ≤
      Real.exp (-lam * (2 * ε / hf.reflect.bound)) * |g₁ - g₂| := by
  rw [exitValIic_eq_reflect, exitValIic_eq_reflect, neg_neg]
  exact abs_exitValIci_sub_le_exp hlam hf.reflect hℓ.reflect

private lemma exitValIci_le_twoThermostatVal_true [Nonempty A] {lam ε g x : ℝ} (hlam : 0 < lam)
    (hε : 0 < ε) {f₁ f₂ ℓ₁ ℓ₂ : ℝ → A → ℝ} (hf₁ : IsBranchDynamics f₁) (hf₂ : IsBranchDynamics f₂)
    (hℓ₁ : IsBranchCost ℓ₁) (hℓ₂ : IsBranchCost ℓ₂)
    (hg : g ≤ twoThermostatVal lam ε f₁ f₂ ℓ₁ ℓ₂ hf₁ hf₂ false (-ε)) :
    exitValIci lam f₁ ℓ₁ hf₁ (-ε) g x ≤ twoThermostatVal lam ε f₁ f₂ ℓ₁ ℓ₂ hf₁ hf₂ true x := by
  rw [twoThermostatVal_def]
  refine le_csInf ⟨_, fun _ ↦ Classical.arbitrary A, measurable_const, rfl⟩ fun _ ⟨α, hα, h⟩ ↦ ?_
  rw [h]; have hle := exitValIci_le_of_control (a := -ε) (g := g) (x₀ := x) hlam hf₁ hℓ₁ α hα
  cases hT : firstExitIci (-ε) (branchTraj f₁ hf₁ α hα x) with
  | top =>
    rw [hT, exitCostFunctional_top] at hle
    rw [split_true_top hlam hε hf₁ hf₂ hℓ₁ hℓ₂ α hα x hT]; exact hle
  | coe T =>
    rw [hT, exitCostFunctional_coe] at hle
    rw [split_true_coe hlam hε hf₁ hf₂ hℓ₁ hℓ₂ α hα x hT]
    linarith [mul_le_mul_of_nonneg_left (hg.trans (twoThermostatVal_le_of_control hf₁ hf₂ hℓ₁ hℓ₂
      (shiftControl T α) (measurable_shiftControl T hα) false (-ε))) (Real.exp_nonneg (-lam * T))]

private lemma twoThermostatVal_true_le_exitValIci_step [Nonempty A]
    {lam ε B_tail q_x x : ℝ} (hlam : 0 < lam) (hε : 0 < ε)
    {f₁ f₂ ℓ₁ ℓ₂ : ℝ → A → ℝ} (hf₁ : IsBranchDynamics f₁) (hf₂ : IsBranchDynamics f₂)
    (hℓ₁ : IsBranchCost ℓ₁) (hℓ₂ : IsBranchCost ℓ₂)
    {U₂ : ℝ → ℝ} (hU₂_cont : ContinuousOn U₂ (Set.Iic ε))
    (hB : 0 ≤ B_tail) (hq_nn : 0 ≤ q_x)
    (hV₂_le : ∀ y ≤ 0, twoThermostatVal lam ε f₁ f₂ ℓ₁ ℓ₂ hf₁ hf₂ false y ≤ U₂ y + B_tail)
    (hx : -ε ≤ x)
    (hq_exp : ∀ T : ℝ, 0 ≤ T → (x - (-ε)) / hf₁.bound ≤ T → Real.exp (-lam * T) ≤ q_x) :
    twoThermostatVal lam ε f₁ f₂ ℓ₁ ℓ₂ hf₁ hf₂ true x ≤
      exitValIci lam f₁ ℓ₁ hf₁ (-ε) (U₂ (-ε)) x + q_x * B_tail := by
  rcases hℓ₂.exists_bound with ⟨M₂, hM₂0, hM₂⟩
  refine le_of_forall_pos_le_add fun η_tot hη_tot ↦ ?_
  set η := η_tot / 4; have hη : 0 < η := by positivity
  have h4η : 4 * η = η_tot := by dsimp only [η]; ring
  have hlt₁ : exitValIci lam f₁ ℓ₁ hf₁ (-ε) (U₂ (-ε)) x <
      exitValIci lam f₁ ℓ₁ hf₁ (-ε) (U₂ (-ε)) x + η := lt_add_of_pos_right _ hη
  rw [exitValIci_def] at hlt₁
  rcases exists_lt_of_csInf_lt (by exact ⟨_, fun _ ↦ Classical.arbitrary A, measurable_const, rfl⟩)
      hlt₁ with ⟨_, ⟨α, hα, rfl⟩, hJα⟩
  rw [← exitValIci_def] at hJα
  let y := branchTraj f₁ hf₁ α hα x
  cases hτ : firstExitIci (-ε) y with
  | top =>
    rw [hτ, exitCostFunctional_top] at hJα
    have hle := twoThermostatVal_le_of_control (lam := lam) (ε := ε) hf₁ hf₂ hℓ₁ hℓ₂ α hα true x
    rw [split_true_top hlam hε hf₁ hf₂ hℓ₁ hℓ₂ α hα x hτ] at hle
    linarith [mul_nonneg hq_nn hB]
  | coe T =>
    rw [hτ, exitCostFunctional_coe] at hJα
    rcases firstExitIci_eq_coe_props (continuousOn_branchTraj hf₁ hα x) (by simpa [y] using hx) hτ
      with ⟨hT0, _, hstayT⟩
    have hexp_q : Real.exp (-lam * T) ≤ q_x := hq_exp T hT0 (by
      have hd := div_le_firstExitIci_branchTraj_of_bdd (a := -ε) (x₀ := x) hf₁ hα
        hf₁.bound_pos hf₁.abs_le_bound
      rwa [hτ, WithTop.coe_le_coe] at hd)
    have hexp_1 : Real.exp (-lam * T) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    rcases Metric.continuousOn_iff.mp hU₂_cont (-ε) (show -ε ≤ ε by linarith) η hη with
      ⟨r_c, hr_c, hr_ball⟩
    set δ₁ := min (ε / hf₂.bound) (min (r_c / (2 * hf₂.bound)) (η / (M₂ + 1)))
    have hδ₁ : 0 < δ₁ := lt_min (div_pos hε hf₂.bound_pos)
      (lt_min (div_pos hr_c (by linarith [hf₂.bound_pos])) (by positivity))
    have hex_te : ∃ t_e ∈ Ico 0 (T + δ₁), y t_e < -ε := by
      by_contra hno; push Not at hno
      have hle' := coe_le_firstExitIci_iff_Ico.mpr hno
      rw [hτ, WithTop.coe_le_coe] at hle'; linarith
    rcases hex_te with ⟨t_e, ht_e, hyt_e⟩
    have hT_lt_te : T < t_e := by by_contra! hle'; linarith [hstayT t_e ⟨ht_e.1, hle'⟩]
    set δ := t_e - T; have hδ_pos : 0 < δ := sub_pos.mpr hT_lt_te
    have hδ_lt : δ < δ₁ := by linarith [ht_e.2]
    let z := branchTraj f₂ hf₂ (shiftControl T α) (measurable_shiftControl T hα) (-ε)
    have hz_dist : ∀ s ∈ Icc 0 δ, |z s - (-ε)| ≤ hf₂.bound * δ := fun s hs ↦ by
      have h1 := abs_branchTraj_sub_le hf₂ (measurable_shiftControl T hα) (-ε) hf₂.abs_le_bound
        hs.1 le_rfl
      rw [branchTraj_zero, sub_zero, abs_of_nonneg hs.1] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hs.2 hf₂.bound_pos.le)
    have hBδ_le_ε : hf₂.bound * δ ≤ ε := by
      have := (le_div_iff₀ hf₂.bound_pos).mp (hδ_lt.le.trans (min_le_left _ _)); linarith
    have hz_nonpos : ∀ s ∈ Icc 0 δ, z s ≤ 0 := fun s hs ↦ by linarith [(abs_le.mp (hz_dist s hs)).2]
    have hzδ_close : U₂ (z δ) ≤ U₂ (-ε) + η := by
      have h1 := (lt_div_iff₀ (by linarith [hf₂.bound_pos] : 0 < 2 * hf₂.bound)).mp
        (hδ_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
      have hb := hr_ball (z δ) (show z δ ≤ ε by linarith [hz_nonpos δ ⟨hδ_pos.le, le_rfl⟩])
        (by rw [Real.dist_eq]; exact (hz_dist δ ⟨hδ_pos.le, le_rfl⟩).trans_lt (by linarith))
      rw [Real.dist_eq] at hb; linarith [(abs_lt.mp hb).2]
    have hlt₂ : twoThermostatVal lam ε f₁ f₂ ℓ₁ ℓ₂ hf₁ hf₂ false (z δ) <
        twoThermostatVal lam ε f₁ f₂ ℓ₁ ℓ₂ hf₁ hf₂ false (z δ) + η := lt_add_of_pos_right _ hη
    rw [twoThermostatVal_def] at hlt₂
    rcases exists_lt_of_csInf_lt
      (by exact ⟨_, fun _ ↦ Classical.arbitrary A, measurable_const, rfl⟩) hlt₂ with
      ⟨_, ⟨β, hβ, rfl⟩, hJβ⟩
    rw [← twoThermostatVal_def] at hJβ
    let γ := glueControl (T + δ) α β; have hγ : Measurable γ := measurable_glueControl (T + δ) hα hβ
    let w := branchTraj f₁ hf₁ γ hγ x
    have hw_eq : ∀ t ∈ Icc 0 (T + δ), w t = y t := fun t ht ↦
      branchTraj_glueControl_of_le hf₁ hα hβ x ht.1 ht.2
    have hτw : firstExitIci (-ε) w = (T : WithTop ℝ) := by
      have hge : (T : WithTop ℝ) ≤ firstExitIci (-ε) w := coe_le_firstExitIci_iff_Ico.mpr fun r hr ↦
        by rw [hw_eq r ⟨hr.1, hr.2.le.trans (by linarith)⟩]; exact hstayT r ⟨hr.1, hr.2.le⟩
      cases hTw : firstExitIci (-ε) w with
      | top =>
        have h1 := firstExitIci_eq_top_iff.mp hTw (T + δ) (by linarith)
        rw [hw_eq (T + δ) ⟨by linarith, le_rfl⟩, show T + δ = t_e by ring] at h1; linarith
      | coe T' =>
        rw [hTw] at hge; refine congrArg WithTop.some (le_antisymm ?_ (WithTop.coe_le_coe.mp hge))
        by_contra! hlt; set s := min T' (T + δ)
        have hs_le : (s : WithTop ℝ) ≤ firstExitIci (-ε) y :=
          coe_le_firstExitIci_iff_Ico.mpr fun r hr ↦ by
            rw [← hw_eq r ⟨hr.1, hr.2.le.trans (min_le_right _ _)⟩]
            exact coe_le_firstExitIci_iff_Ico.mp
              (hTw ▸ WithTop.coe_le_coe.mpr (min_le_left _ _)) r hr
        rw [hτ, WithTop.coe_le_coe] at hs_le; linarith [lt_min hlt (by linarith : T < T + δ)]
    have hw₂_eq : ∀ s ∈ Icc 0 δ,
        branchTraj f₂ hf₂ (shiftControl T γ) (measurable_shiftControl T hγ) (-ε) s = z s :=
      fun s hs ↦ branchTraj_congr_Ico hf₂ (measurable_shiftControl T hγ)
        (measurable_shiftControl T hα) (-ε) hδ_pos.le (fun r hr ↦ by
          rw [shiftControl_apply, shiftControl_apply]
          exact glueControl_of_lt (T + δ) α β (by linarith [hr.2])) s hs
    have hsp_δ := twoThermRunningCost_discountedCost_split_of_le_firstExit_false hlam hε hf₁ hf₂
      hℓ₁ hℓ₂ (shiftControl T γ) (measurable_shiftControl T hγ) (-ε) hδ_pos.le
      (coe_le_firstExitIic_iff_Ico.mpr fun s hs ↦ by
        rw [hw₂_eq s ⟨hs.1, hs.2.le⟩]; linarith [hz_nonpos s ⟨hs.1, hs.2.le⟩])
    rw [hw₂_eq δ ⟨hδ_pos.le, le_rfl⟩, twoThermRunningCost_discountedCost_congr_false hlam hε
      hf₁ hf₂ hℓ₁ hℓ₂ _ hβ (fun s hs ↦ by
        rw [shiftControl_apply, shiftControl_apply]; dsimp only [γ]
        rw [glueControl_of_ge (T + δ) α β (by linarith)]; ring_nf) (z δ)] at hsp_δ
    have hI₁_eq : (∫ t in (0 : ℝ)..T, Real.exp (-lam * t) * ℓ₁ (w t) (γ t)) =
        ∫ t in (0 : ℝ)..T, Real.exp (-lam * t) * ℓ₁ (y t) (α t) :=
      intervalIntegral.integral_congr_ae <| (show ∀ᵐ t : ℝ ∂volume, t ≠ T by simp [ae_iff]).mono
        fun t _ ht ↦ by
          rw [uIoc_of_le hT0] at ht; rw [hw_eq t ⟨ht.1.le, ht.2.trans (by linarith)⟩]
          exact congrArg (fun u ↦ Real.exp (-lam * t) * ℓ₁ (y t) u)
            (glueControl_of_lt (T + δ) α β (by linarith [ht.2]))
    have hI₂_le : (∫ s in (0 : ℝ)..δ, Real.exp (-lam * s) *
          ℓ₂ (branchTraj f₂ hf₂ (shiftControl T γ) (measurable_shiftControl T hγ) (-ε) s)
            (shiftControl T γ s)) ≤ η := by
      have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hδ_pos.le).mpr
        ((integrableOn_exp_branchCost_two hlam hf₂ hℓ₂ (measurable_shiftControl T hγ)
          (-ε)).mono_set Ioc_subset_Ioi_self)
      have hle_c := intervalIntegral.integral_mono_on hδ_pos.le hi
        (intervalIntegrable_const (μ := volume) (c := M₂)) fun s hs ↦
        (mul_le_of_le_one_left (hℓ₂.nonneg _ _)
          (Real.exp_le_one_iff.mpr (by nlinarith [hs.1]))).trans (hM₂ _ _)
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle_c
      have h2 := (le_div_iff₀ (by linarith : 0 < M₂ + 1)).mp
        (hδ_lt.le.trans ((min_le_right _ _).trans (min_le_right _ _)))
      nlinarith [hδ_pos]
    have htail_bd : discountedCost lam (twoThermRunningCost ε f₁ f₂ ℓ₁ ℓ₂ hf₁ hf₂
        (shiftControl T γ) (measurable_shiftControl T hγ) false (-ε)) ≤
        U₂ (-ε) + B_tail + 3 * η := by
      linarith [hV₂_le (z δ) (hz_nonpos δ ⟨hδ_pos.le, le_rfl⟩), mul_le_of_le_one_left
        (twoThermRunningCost_discountedCost_nonneg (lam := lam) (ε := ε) hf₁ hf₂ hℓ₁ hℓ₂
          β hβ false (z δ)) (Real.exp_le_one_iff.mpr (by nlinarith : -lam * δ ≤ 0))]
    have hV_le := twoThermostatVal_le_of_control (lam := lam) (ε := ε) hf₁ hf₂ hℓ₁ hℓ₂ γ hγ true x
    rw [split_true_coe hlam hε hf₁ hf₂ hℓ₁ hℓ₂ γ hγ x hτw] at hV_le
    change twoThermostatVal lam ε f₁ f₂ ℓ₁ ℓ₂ hf₁ hf₂ true x ≤
      (∫ t in (0 : ℝ)..T, Real.exp (-lam * t) * ℓ₁ (w t) (γ t)) + _ at hV_le
    rw [hI₁_eq] at hV_le
    linarith [mul_le_mul_of_nonneg_left htail_bd (Real.exp_nonneg (-lam * T)),
      mul_le_mul_of_nonneg_right hexp_q hB,
      mul_le_of_le_one_left (by positivity : (0 : ℝ) ≤ 3 * η) hexp_1]

/-- **Two-branch coupling equality on `[-ε, ∞)`**: under local controllability at `-ε` and `ε`,
`twoThermostatVal ... true` equals the single-branch exit-time value function on `[-ε, ∞)` with
exit datum `twoThermostatVal ... false (-ε)`. -/
theorem twoThermostatVal_eq_exitValIci {lam ε : ℝ} (hlam : 0 < lam) (hε : 0 < ε)
    {f₁ f₂ ℓ₁ ℓ₂ : ℝ → A → ℝ} (hf₁ : IsBranchDynamics f₁) (hf₂ : IsBranchDynamics f₂)
    (hℓ₁ : IsBranchCost ℓ₁) (hℓ₂ : IsBranchCost ℓ₂)
    (hctrl₁ : IsControllableAt f₁ (-ε)) (hctrl₂ : IsControllableAt f₂ ε) :
    ∀ x ≥ -ε, twoThermostatVal lam ε f₁ f₂ ℓ₁ ℓ₂ hf₁ hf₂ true x =
      exitValIci lam f₁ ℓ₁ hf₁ (-ε)
        (twoThermostatVal lam ε f₁ f₂ ℓ₁ ℓ₂ hf₁ hf₂ false (-ε)) x := by
  have : Nonempty A := hctrl₁.nonempty
  rcases hℓ₁.exists_bound with ⟨M₁, hM₁0, hM₁⟩; rcases hℓ₂.exists_bound with ⟨M₂, _, hM₂⟩
  set M := max M₁ M₂; have hM0 : 0 ≤ M := hM₁0.trans (le_max_left _ _)
  let Φ₁ : ℝ → ℝ := fun g₂ ↦ exitValIci lam f₁ ℓ₁ hf₁ (-ε) g₂ ε
  let Φ₂ : ℝ → ℝ := fun g₁ ↦ exitValIic lam f₂ ℓ₂ hf₂ ε g₁ (-ε)
  set q₁ := Real.exp (-lam * (2 * ε / hf₁.bound))
  set q₂ := Real.exp (-lam * (2 * ε / hf₂.reflect.bound))
  have hq₁_pos : 0 < q₁ := Real.exp_pos _; have hq₂_pos : 0 < q₂ := Real.exp_pos _
  have hq₁_lt : q₁ < 1 := Real.exp_lt_one_iff.mpr (by
    have := div_pos (by linarith : 0 < 2 * ε) hf₁.bound_pos; nlinarith)
  have hq₂_lt : q₂ < 1 := Real.exp_lt_one_iff.mpr (by
    have := div_pos (by linarith : 0 < 2 * ε) hf₂.reflect.bound_pos; nlinarith)
  have hcontr : ContractingWith ⟨q₁ * q₂, mul_nonneg hq₁_pos.le hq₂_pos.le⟩ (Φ₁ ∘ Φ₂) := by
    refine ⟨by exact_mod_cast (by nlinarith : q₁ * q₂ < 1),
      lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ ?_⟩
    simp only [Function.comp_apply, Real.dist_eq]
    calc |Φ₁ (Φ₂ x) - Φ₁ (Φ₂ y)| ≤ q₁ * |Φ₂ x - Φ₂ y| := abs_exitValIci_sub_le_exp hlam hf₁ hℓ₁
      _ ≤ q₁ * (q₂ * |x - y|) :=
          mul_le_mul_of_nonneg_left (abs_exitValIic_sub_le_exp hlam hf₂ hℓ₂) hq₁_pos.le
      _ = q₁ * q₂ * |x - y| := by ring
  let g₁ := hcontr.fixedPoint (Φ₁ ∘ Φ₂); let g₂ := Φ₂ g₁
  have hg₁_eq : Φ₁ g₂ = g₁ := hcontr.fixedPoint_isFixedPt
  have hg₁_nn : 0 ≤ g₁ := isClosed_Ici.mem_of_tendsto (hcontr.tendsto_iterate_fixedPoint 0)
    (Eventually.of_forall fun n ↦ by
      induction n with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact exitValIci_nonneg hf₁ hℓ₁ (exitValIic_nonneg hf₂ hℓ₂ ih))
  have hg₂_nn : 0 ≤ g₂ := exitValIic_nonneg hf₂ hℓ₂ hg₁_nn
  let U₁ : ℝ → ℝ := exitValIci lam f₁ ℓ₁ hf₁ (-ε) g₂
  let U₂ : ℝ → ℝ := exitValIic lam f₂ ℓ₂ hf₂ ε g₁
  let V₁ : ℝ → ℝ := twoThermostatVal lam ε f₁ f₂ ℓ₁ ℓ₂ hf₁ hf₂ true
  let V₂ : ℝ → ℝ := twoThermostatVal lam ε f₁ f₂ ℓ₁ ℓ₂ hf₁ hf₂ false
  set Δ_min := min (2 * ε / hf₁.bound) (2 * ε / hf₂.bound)
  have hΔ_min : 0 < Δ_min := lt_min (div_pos (by linarith) hf₁.bound_pos)
    (div_pos (by linarith) hf₂.bound_pos)
  set q_max := Real.exp (-lam * Δ_min); have hqm0 : 0 ≤ q_max := Real.exp_nonneg _
  have hqm1 : q_max < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  set C₀ := max g₁ g₂; have hC₀_nn : 0 ≤ C₀ := hg₁_nn.trans (le_max_left _ _)
  have hqpow : ∀ (T : ℝ) (k : ℕ), Δ_min ≤ T →
      Real.exp (-lam * T) * (q_max ^ k * C₀) ≤ q_max ^ (k + 1) * C₀ := fun T k hT ↦
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (show -lam * T ≤ -lam * Δ_min by nlinarith))
      (mul_nonneg (pow_nonneg hqm0 k) hC₀_nn)).trans_eq (by rw [pow_succ']; ring)
  have hlo_step : ∀ n : ℕ,
      (∀ (α : ℝ → A) (hα : Measurable α),
        g₁ ≤ discountedCost lam (twoThermRunningCost ε f₁ f₂ ℓ₁ ℓ₂ hf₁ hf₂ α hα true ε) +
          q_max ^ n * C₀) ∧
      (∀ (α : ℝ → A) (hα : Measurable α),
        g₂ ≤ discountedCost lam (twoThermRunningCost ε f₁ f₂ ℓ₁ ℓ₂ hf₁ hf₂ α hα false (-ε)) +
          q_max ^ n * C₀) := by
    intro n; induction n with
    | zero =>
      simp only [pow_zero, one_mul]; exact ⟨fun α hα ↦ by
        linarith [twoThermRunningCost_discountedCost_nonneg (lam := lam) (ε := ε) hf₁ hf₂ hℓ₁ hℓ₂
          α hα true ε, le_max_left g₁ g₂], fun α hα ↦ by
        linarith [twoThermRunningCost_discountedCost_nonneg (lam := lam) (ε := ε) hf₁ hf₂ hℓ₁ hℓ₂
          α hα false (-ε), le_max_right g₁ g₂]⟩
    | succ k ih =>
      refine ⟨fun α hα ↦ ?_, fun α hα ↦ ?_⟩
      · have hle := exitValIci_le_of_control (a := -ε) (g := g₂) (x₀ := ε) hlam hf₁ hℓ₁ α hα
        rw [show exitValIci lam f₁ ℓ₁ hf₁ (-ε) g₂ ε = g₁ from hg₁_eq] at hle
        cases hT : firstExitIci (-ε) (branchTraj f₁ hf₁ α hα ε) with
        | top =>
          rw [hT, exitCostFunctional_top] at hle
          rw [split_true_top hlam hε hf₁ hf₂ hℓ₁ hℓ₂ α hα ε hT]
          linarith [mul_nonneg (pow_nonneg hqm0 (k + 1)) hC₀_nn]
        | coe T =>
          rw [hT, exitCostFunctional_coe] at hle
          rw [split_true_coe hlam hε hf₁ hf₂ hℓ₁ hℓ₂ α hα ε hT]
          have hd := div_le_firstExitIci_branchTraj_of_bdd (a := -ε) (x₀ := ε) hf₁ hα
            hf₁.bound_pos hf₁.abs_le_bound
          rw [hT, WithTop.coe_le_coe, show ε - -ε = 2 * ε by ring] at hd
          linarith [mul_le_mul_of_nonneg_left
            (ih.2 (shiftControl T α) (measurable_shiftControl T hα)) (Real.exp_nonneg (-lam * T)),
            hqpow T k ((min_le_left _ _).trans hd)]
      · have hle := exitValIic_le_of_control (b := ε) (g := g₁) (x₀ := -ε) hlam hf₂ hℓ₂ α hα
        cases hT : firstExitIic ε (branchTraj f₂ hf₂ α hα (-ε)) with
        | top =>
          rw [hT, exitCostFunctional_top] at hle
          rw [split_false_top hlam hε hf₁ hf₂ hℓ₁ hℓ₂ α hα (-ε) hT]
          linarith [mul_nonneg (pow_nonneg hqm0 (k + 1)) hC₀_nn]
        | coe T =>
          rw [hT, exitCostFunctional_coe] at hle
          rw [split_false_coe hlam hε hf₁ hf₂ hℓ₁ hℓ₂ α hα (-ε) hT]
          have hd := div_le_firstExitIic_branchTraj (b := ε) (x₀ := -ε) hf₂ hα
          rw [hT, WithTop.coe_le_coe, show ε - -ε = 2 * ε by ring] at hd
          linarith [mul_le_mul_of_nonneg_left
            (ih.1 (shiftControl T α) (measurable_shiftControl T hα)) (Real.exp_nonneg (-lam * T)),
            hqpow T k ((min_le_right _ _).trans hd)]
  have hg₂_le_V₂ : g₂ ≤ V₂ (-ε) := le_of_tendsto' (by
      simpa using tendsto_const_nhds.sub
        ((tendsto_pow_atTop_nhds_zero_of_lt_one hqm0 hqm1).mul_const C₀)) fun n ↦ by
    dsimp only [V₂]; rw [twoThermostatVal_def]
    exact le_csInf ⟨_, fun _ ↦ Classical.arbitrary A, measurable_const, rfl⟩ fun _ ⟨α, hα, h⟩ ↦ by
      rw [h]; linarith [(hlo_step n).2 α hα]
  set Δ_half := min (ε / hf₁.bound) (ε / hf₂.reflect.bound)
  have hΔ_half : 0 < Δ_half := lt_min (div_pos hε hf₁.bound_pos) (div_pos hε hf₂.reflect.bound_pos)
  set q := Real.exp (-lam * Δ_half); have hq0 : 0 ≤ q := Real.exp_nonneg _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  set C := M / lam; have hC0 : 0 ≤ C := div_nonneg hM0 hlam.le
  have hU₁_cont : ContinuousOn U₁ (Set.Ici (-ε)) := continuousOn_exitValIci hlam hf₁ hℓ₁ hctrl₁
  have hU₂_cont : ContinuousOn U₂ (Set.Iic ε) := continuousOn_exitValIic hlam hf₂ hℓ₂ hctrl₂
  have hup_half : ∀ N : ℕ, (∀ x ≥ 0, V₁ x ≤ U₁ x + q ^ N * C) ∧
      (∀ y ≤ 0, V₂ y ≤ U₂ y + q ^ N * C) := by
    intro N; induction N with
    | zero =>
      simp only [pow_zero, one_mul]; exact ⟨fun x _ ↦ by
        linarith [exitValIci_nonneg (lam := lam) (a := -ε) (x₀ := x) hf₁ hℓ₁ hg₂_nn,
          twoThermostatVal_le_div hlam hε hf₁ hf₂ hℓ₁ hℓ₂
            (fun y a ↦ (hM₁ y a).trans (le_max_left _ _))
            (fun y a ↦ (hM₂ y a).trans (le_max_right _ _)) true x], fun y _ ↦ by
        linarith [exitValIic_nonneg (lam := lam) (b := ε) (x₀ := y) hf₂ hℓ₂ hg₁_nn,
          twoThermostatVal_le_div hlam hε hf₁ hf₂ hℓ₁ hℓ₂
            (fun z a ↦ (hM₁ z a).trans (le_max_left _ _))
            (fun z a ↦ (hM₂ z a).trans (le_max_right _ _)) false y]⟩
    | succ k ih =>
      have hqp : q * (q ^ k * C) = q ^ (k + 1) * C := by rw [pow_succ']; ring
      refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
      · have h1 := twoThermostatVal_true_le_exitValIci_step (U₂ := U₂) (B_tail := q ^ k * C)
          (q_x := q) (x := x) hlam hε hf₁ hf₂ hℓ₁ hℓ₂ hU₂_cont
          (mul_nonneg (pow_nonneg hq0 k) hC0) hq0 ih.2 (by linarith) fun T _ hT_ge ↦
            Real.exp_le_exp.mpr (by
              have hle : Δ_half ≤ T := (min_le_left _ _).trans
                ((div_le_div_of_nonneg_right (by linarith : ε ≤ x - -ε)
                  hf₁.bound_pos.le).trans hT_ge)
              nlinarith)
        rwa [hqp] at h1
      · let U₁_ref : ℝ → ℝ := fun z ↦ U₁ (-z)
        have h1 := twoThermostatVal_true_le_exitValIci_step (U₂ := U₁_ref) (B_tail := q ^ k * C)
          (q_x := q) (x := -y) hlam hε hf₂.reflect hf₁.reflect hℓ₂.reflect hℓ₁.reflect
          (hU₁_cont.comp continuous_neg.continuousOn fun z (hz : z ≤ ε) ↦ (by linarith : -ε ≤ -z))
          (mul_nonneg (pow_nonneg hq0 k) hC0) hq0 (fun z hz ↦ by
            have hr := twoThermostatVal_eq_reflect hlam hε hf₁ hf₂ hℓ₁ hℓ₂ true (-z)
            simp only [Bool.not_true, neg_neg] at hr; rw [← hr]
            exact ih.1 (-z) (neg_nonneg.mpr hz))
          (by linarith) fun T _ hT_ge ↦ Real.exp_le_exp.mpr (by
            have hle : Δ_half ≤ T := (min_le_right _ _).trans
              ((div_le_div_of_nonneg_right (by linarith : ε ≤ -y - -ε)
                hf₂.reflect.bound_pos.le).trans hT_ge)
            nlinarith)
        have hr_y := twoThermostatVal_eq_reflect hlam hε hf₁ hf₂ hℓ₁ hℓ₂ false y
        simp only [Bool.not_false] at hr_y
        rw [show U₁_ref (-ε) = g₁ from by dsimp only [U₁_ref, U₁]; rw [neg_neg]; exact hg₁_eq,
          ← hr_y, ← exitValIic_eq_reflect, hqp] at h1; exact h1
  have hV₂_le_U₂_nonpos : ∀ y ≤ 0, V₂ y ≤ U₂ y := fun y hy ↦ ge_of_tendsto' (by
      simpa using tendsto_const_nhds.add
        ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const C)) fun N ↦ (hup_half N).2 y hy
  have hV₂_negε : V₂ (-ε) = g₂ := le_antisymm (hV₂_le_U₂_nonpos (-ε) (by linarith)) hg₂_le_V₂
  intro x hx
  rw [show twoThermostatVal lam ε f₁ f₂ ℓ₁ ℓ₂ hf₁ hf₂ false (-ε) = g₂ from hV₂_negε]
  refine le_antisymm ?_ (exitValIci_le_twoThermostatVal_true hlam hε hf₁ hf₂ hℓ₁ hℓ₂ hg₂_le_V₂)
  simpa using twoThermostatVal_true_le_exitValIci_step (U₂ := U₂) (B_tail := 0) (q_x := 1) (x := x)
    hlam hε hf₁ hf₂ hℓ₁ hℓ₂ hU₂_cont le_rfl zero_le_one
    (fun y hy ↦ by simpa using hV₂_le_U₂_nonpos y hy) hx
    (fun T hT0 _ ↦ Real.exp_le_one_iff.mpr (by nlinarith))

/-- **Two-branch coupling equality on `(-∞, ε]`**: under local controllability at `-ε` and `ε`,
`twoThermostatVal ... false` equals the single-branch exit-time value function on `(-∞, ε]` with
exit datum `twoThermostatVal ... true ε`. -/
theorem twoThermostatVal_eq_exitValIic {lam ε : ℝ} (hlam : 0 < lam) (hε : 0 < ε)
    {f₁ f₂ ℓ₁ ℓ₂ : ℝ → A → ℝ} (hf₁ : IsBranchDynamics f₁) (hf₂ : IsBranchDynamics f₂)
    (hℓ₁ : IsBranchCost ℓ₁) (hℓ₂ : IsBranchCost ℓ₂)
    (hctrl₁ : IsControllableAt f₁ (-ε)) (hctrl₂ : IsControllableAt f₂ ε) :
    ∀ x ≤ ε, twoThermostatVal lam ε f₁ f₂ ℓ₁ ℓ₂ hf₁ hf₂ false x =
      exitValIic lam f₂ ℓ₂ hf₂ ε
        (twoThermostatVal lam ε f₁ f₂ ℓ₁ ℓ₂ hf₁ hf₂ true ε) x := by
  intro x hx
  have hctrl₁' : IsControllableAt (fun z a ↦ -f₁ (-z) a) ε := by
    have h := hctrl₁.reflect; rwa [neg_neg] at h
  have h := twoThermostatVal_eq_exitValIci hlam hε hf₂.reflect hf₁.reflect hℓ₂.reflect hℓ₁.reflect
    hctrl₂.reflect hctrl₁' (-x) (by linarith)
  have hr1 := twoThermostatVal_eq_reflect hlam hε hf₁ hf₂ hℓ₁ hℓ₂ false x
  have hr2 := twoThermostatVal_eq_reflect hlam hε hf₁ hf₂ hℓ₁ hℓ₂ true ε
  simp only [Bool.not_false, Bool.not_true] at hr1 hr2
  rw [← hr1, ← hr2, ← exitValIic_eq_reflect] at h; exact h

/-- **Theorem 1.1 (`\label{th:sistemapprox}`, `\label{s1}`)**: Under local controllability at `-ε`
and `ε`, `(V_ε(·, 1), V_ε(·, -1))` is the unique bounded continuous coupled exit-time viscosity
solution of the two-branch thermostatic HJB boundary value problem on `[-ε, ∞)` and `(-∞, ε]`. -/
theorem theorem_1_1_twoThermostat_hjb {lam ε : ℝ} (hlam : 0 < lam) (hε : 0 < ε)
    {f₁ f₂ ℓ₁ ℓ₂ : ℝ → A → ℝ} (hf₁ : IsBranchDynamics f₁) (hf₂ : IsBranchDynamics f₂)
    (hℓ₁ : IsBranchCost ℓ₁) (hℓ₂ : IsBranchCost ℓ₂)
    (hctrl₁ : IsControllableAt f₁ (-ε)) (hctrl₂ : IsControllableAt f₂ ε) :
    let V₁ : ℝ → ℝ := twoThermostatVal lam ε f₁ f₂ ℓ₁ ℓ₂ hf₁ hf₂ true
    let V₂ : ℝ → ℝ := twoThermostatVal lam ε f₁ f₂ ℓ₁ ℓ₂ hf₁ hf₂ false
    IsBoundedOn (Set.Ici (-ε)) V₁ ∧ IsBoundedOn (Set.Iic ε) V₂ ∧
      ContinuousOn V₁ (Set.Ici (-ε)) ∧ ContinuousOn V₂ (Set.Iic ε) ∧
      IsExitViscositySolIci lam (branchHamiltonian f₁ ℓ₁) (-ε) (V₂ (-ε)) V₁ ∧
      IsExitViscositySolIic lam (branchHamiltonian f₂ ℓ₂) ε (V₁ ε) V₂ ∧
      ∀ U₁ U₂ : ℝ → ℝ, IsBoundedOn (Set.Ici (-ε)) U₁ → IsBoundedOn (Set.Iic ε) U₂ →
        IsExitViscositySolIci lam (branchHamiltonian f₁ ℓ₁) (-ε) (U₂ (-ε)) U₁ →
        IsExitViscositySolIic lam (branchHamiltonian f₂ ℓ₂) ε (U₁ ε) U₂ →
        Set.EqOn U₁ V₁ (Set.Ici (-ε)) ∧ Set.EqOn U₂ V₂ (Set.Iic ε) := by
  intro V₁ V₂
  have heq₁ : Set.EqOn (exitValIci lam f₁ ℓ₁ hf₁ (-ε) (V₂ (-ε))) V₁ (Set.Ici (-ε)) :=
    fun x hx ↦ (twoThermostatVal_eq_exitValIci hlam hε hf₁ hf₂ hℓ₁ hℓ₂ hctrl₁ hctrl₂ x hx).symm
  have heq₂ : Set.EqOn (exitValIic lam f₂ ℓ₂ hf₂ ε (V₁ ε)) V₂ (Set.Iic ε) :=
    fun x hx ↦ (twoThermostatVal_eq_exitValIic hlam hε hf₁ hf₂ hℓ₁ hℓ₂ hctrl₁ hctrl₂ x hx).symm
  have h1 := isExitViscositySolIci_exitValIci (g := V₂ (-ε)) hlam hf₁ hℓ₁ hctrl₁
  have h2 := isExitViscositySolIic_exitValIic (g := V₁ ε) hlam hf₂ hℓ₂ hctrl₂
  rw [isExitViscositySolIci_iff, isExitViscositySubsolIci_iff, isExitViscositySupersolIci_iff] at h1
  rw [isExitViscositySolIic_iff, isExitViscositySubsolIic_iff, isExitViscositySupersolIic_iff] at h2
  rcases h1 with ⟨⟨hc₁, hsub₁, hsub₁_bd⟩, ⟨_, hsup₁, hsup₁_bd⟩⟩
  rcases h2 with ⟨⟨hc₂, hsub₂, hsub₂_bd⟩, ⟨_, hsup₂, hsup₂_bd⟩⟩
  have hV₁_cont : ContinuousOn V₁ (Set.Ici (-ε)) := hc₁.congr heq₁.symm
  have hV₂_cont : ContinuousOn V₂ (Set.Iic ε) := hc₂.congr heq₂.symm
  have hsol₁ : IsExitViscositySolIci lam (branchHamiltonian f₁ ℓ₁) (-ε) (V₂ (-ε)) V₁ := by
    rw [isExitViscositySolIci_iff, isExitViscositySubsolIci_iff, isExitViscositySupersolIci_iff]
    refine ⟨⟨hV₁_cont, hsub₁.congr (heq₁.mono Ioi_subset_Ici_self), fun φ hφ h ↦ ?_⟩,
      ⟨hV₁_cont, hsup₁.congr (heq₁.mono Ioi_subset_Ici_self), fun φ hφ h ↦ ?_⟩⟩ <;>
    · rw [← heq₁ le_rfl]; first | apply hsub₁_bd φ hφ | apply hsup₁_bd φ hφ
      exact (h.and self_mem_nhdsWithin).mono fun x ⟨hx, hxI⟩ ↦ by
        dsimp only at hx ⊢; rwa [heq₁ hxI, heq₁ le_rfl]
  have hsol₂ : IsExitViscositySolIic lam (branchHamiltonian f₂ ℓ₂) ε (V₁ ε) V₂ := by
    rw [isExitViscositySolIic_iff, isExitViscositySubsolIic_iff, isExitViscositySupersolIic_iff]
    refine ⟨⟨hV₂_cont, hsub₂.congr (heq₂.mono Iio_subset_Iic_self), fun φ hφ h ↦ ?_⟩,
      ⟨hV₂_cont, hsup₂.congr (heq₂.mono Iio_subset_Iic_self), fun φ hφ h ↦ ?_⟩⟩ <;>
    · rw [← heq₂ le_rfl]; first | apply hsub₂_bd φ hφ | apply hsup₂_bd φ hφ
      exact (h.and self_mem_nhdsWithin).mono fun x ⟨hx, hxI⟩ ↦ by
        dsimp only at hx ⊢; rwa [heq₂ hxI, heq₂ le_rfl]
  have hbdd₁ := isBoundedOn_twoThermostatVal_true hlam hε hf₁ hf₂ hℓ₁ hℓ₂
  have hbdd₂ := isBoundedOn_twoThermostatVal_false hlam hε hf₁ hf₂ hℓ₁ hℓ₂
  exact ⟨hbdd₁, hbdd₂, hV₁_cont, hV₂_cont, hsol₁, hsol₂,
    fun U₁ U₂ hU₁b hU₂b hU₁s hU₂s ↦ coupled_twoBranch_unique hlam hε
      (isRegularHamiltonian1D_branchHamiltonian hf₁ hℓ₁)
      (isRegularHamiltonian1D_branchHamiltonian hf₂ hℓ₂)
      hU₁b hU₂b hbdd₁ hbdd₂ hU₁s hU₂s hsol₁ hsol₂⟩

/-- Constancy-extended specialization of Theorem 1.1 under `IsBranchControllable f₁` and
`IsBranchControllable f₂`. -/
theorem twoThermostatVal_ext_isExitSol {lam ε : ℝ} (hlam : 0 < lam) (hε : 0 < ε)
    {f₁ f₂ ℓ₁ ℓ₂ : ℝ → A → ℝ} (hf₁ : IsBranchDynamics f₁) (hf₂ : IsBranchDynamics f₂)
    (hℓ₁ : IsBranchCost ℓ₁) (hℓ₂ : IsBranchCost ℓ₂)
    (hctrl₁ : IsBranchControllable f₁) (hctrl₂ : IsBranchControllable f₂) :
    let V₁ : ℝ → ℝ := twoThermostatVal lam ε (extendRight0 f₁) (extendLeft0 f₂)
      (extendRight0 ℓ₁) (extendLeft0 ℓ₂) hf₁.extendRight0 hf₂.extendLeft0 true
    let V₂ : ℝ → ℝ := twoThermostatVal lam ε (extendRight0 f₁) (extendLeft0 f₂)
      (extendRight0 ℓ₁) (extendLeft0 ℓ₂) hf₁.extendRight0 hf₂.extendLeft0 false
    IsBoundedOn (Set.Ici (-ε)) V₁ ∧ IsBoundedOn (Set.Iic ε) V₂ ∧
      ContinuousOn V₁ (Set.Ici (-ε)) ∧ ContinuousOn V₂ (Set.Iic ε) ∧
      IsExitViscositySolIci lam (branchHamiltonian (extendRight0 f₁) (extendRight0 ℓ₁))
        (-ε) (V₂ (-ε)) V₁ ∧
      IsExitViscositySolIic lam (branchHamiltonian (extendLeft0 f₂) (extendLeft0 ℓ₂))
        ε (V₁ ε) V₂ := by
  have h := theorem_1_1_twoThermostat_hjb hlam hε hf₁.extendRight0 hf₂.extendLeft0
    hℓ₁.extendRight0 hℓ₂.extendLeft0 (IsControllableAt.extendRight0 hctrl₁ (neg_nonpos.mpr hε.le))
    (IsControllableAt.extendLeft0 hctrl₂ hε.le)
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩

/-- **Non-switching Case (i) reduction on branch `-1` (`false`)**: if `∀ a, f₂ ε a ≤ 0`, no
trajectory starting in `(-∞, ε]` ever exits `(-∞, ε]`, so `twoThermostatVal ... false` equals
`stateConstraintValIic lam f₂ ℓ₂ hf₂ ε` on `(-∞, ε]`. -/
theorem twoThermostatVal_eq_stateConstraintIic_of_forall_nonpos
    {lam ε : ℝ} (hlam : 0 < lam) (hε : 0 < ε)
    {f₁ f₂ ℓ₁ ℓ₂ : ℝ → A → ℝ} (hf₁ : IsBranchDynamics f₁) (hf₂ : IsBranchDynamics f₂)
    (hℓ₁ : IsBranchCost ℓ₁) (hℓ₂ : IsBranchCost ℓ₂) (hnonpos : ∀ a : A, f₂ ε a ≤ 0) :
    ∀ x ≤ ε, twoThermostatVal lam ε f₁ f₂ ℓ₁ ℓ₂ hf₁ hf₂ false x =
      stateConstraintValIic lam f₂ ℓ₂ hf₂ ε x := by
  intro x hx; rw [twoThermostatVal_def, stateConstraintValIic_def]; congr 1; ext J
  refine exists_congr fun α ↦ exists_congr fun hα ↦ ?_
  have htop := firstExitIic_eq_top_of_forall_nonpos hf₂ hnonpos hx α hα
  rw [split_false_top hlam hε hf₁ hf₂ hℓ₁ hℓ₂ α hα x htop]
  exact ⟨fun h ↦ ⟨firstExitIic_eq_top_iff.mp htop, h⟩, fun h ↦ h.2⟩

/-- **Non-switching Case (i) reduction on branch `+1` (`true`)**: if `∀ a, f₂ ε a ≤ 0`, then
`twoThermostatVal ... true` equals
`exitValIci lam f₁ ℓ₁ hf₁ (-ε) (stateConstraintValIic lam f₂ ℓ₂ hf₂ ε (-ε))` on `[-ε, ∞)`, with no
controllability assumption on `f₁` or `f₂`. -/
theorem twoThermostatVal_eq_exitValIci_of_forall_nonpos [Nonempty A]
    {lam ε : ℝ} (hlam : 0 < lam) (hε : 0 < ε)
    {f₁ f₂ ℓ₁ ℓ₂ : ℝ → A → ℝ} (hf₁ : IsBranchDynamics f₁) (hf₂ : IsBranchDynamics f₂)
    (hℓ₁ : IsBranchCost ℓ₁) (hℓ₂ : IsBranchCost ℓ₂) (hnonpos : ∀ a : A, f₂ ε a ≤ 0) :
    ∀ x ≥ -ε, twoThermostatVal lam ε f₁ f₂ ℓ₁ ℓ₂ hf₁ hf₂ true x =
      exitValIci lam f₁ ℓ₁ hf₁ (-ε) (stateConstraintValIic lam f₂ ℓ₂ hf₂ ε (-ε)) x := by
  intro x hx
  have hV₂ := twoThermostatVal_eq_stateConstraintIic_of_forall_nonpos hlam hε hf₁ hf₂ hℓ₁ hℓ₂
    hnonpos
  refine le_antisymm ?_ (exitValIci_le_twoThermostatVal_true hlam hε hf₁ hf₂ hℓ₁ hℓ₂
    (hV₂ (-ε) (by linarith)).ge)
  simpa using twoThermostatVal_true_le_exitValIci_step
    (U₂ := stateConstraintValIic lam f₂ ℓ₂ hf₂ ε) (B_tail := 0) (q_x := 1) (x := x)
    hlam hε hf₁ hf₂ hℓ₁ hℓ₂
    (continuousOn_stateConstraintValIic_of_forall_nonpos (lam := lam) hlam hf₂ hℓ₂ hnonpos)
    le_rfl zero_le_one (fun y hy ↦ by rw [hV₂ y (by linarith), add_zero]) hx
    (fun T hT0 _ ↦ Real.exp_le_one_iff.mpr (by nlinarith))

end CouplingAndTheorem11

/-! ### Section 2: Constancy-Extended Two-Branch Bounds for Section 3 -/

section ConstancyExtendedBounds

variable {A : Type*} [TopologicalSpace A] [MeasurableSpace A] [OpensMeasurableSpace A]

private lemma twoThermostatVal_ext_eq_reflect {lam ε : ℝ} (hlam : 0 < lam) (hε : 0 < ε)
    {f₁ f₂ ℓ₁ ℓ₂ : ℝ → A → ℝ} (hf₁ : IsBranchDynamics f₁) (hf₂ : IsBranchDynamics f₂)
    (hℓ₁ : IsBranchCost ℓ₁) (hℓ₂ : IsBranchCost ℓ₂) (b₀ : Bool) (x : ℝ) :
    twoThermostatVal lam ε (extendRight0 f₁) (extendLeft0 f₂) (extendRight0 ℓ₁) (extendLeft0 ℓ₂)
        hf₁.extendRight0 hf₂.extendLeft0 b₀ x =
      twoThermostatVal lam ε (extendRight0 (fun z a ↦ -f₂ (-z) a))
        (extendLeft0 (fun z a ↦ -f₁ (-z) a)) (extendRight0 (fun z a ↦ ℓ₂ (-z) a))
        (extendLeft0 (fun z a ↦ ℓ₁ (-z) a))
        hf₂.reflect.extendRight0 hf₁.reflect.extendLeft0 (!b₀) (-x) := by
  refine (twoThermostatVal_eq_reflect hlam hε hf₁.extendRight0 hf₂.extendLeft0 hℓ₁.extendRight0
    hℓ₂.extendLeft0 b₀ x).trans (twoThermostatVal_congr _ _ _ _ ?_ ?_ ?_ ?_ _ _) <;>
  · ext z a; simp only [extendLeft0_apply, extendRight0_apply]
    rcases le_total z 0 with h | h <;> simp [h]

private lemma twoThermostatVal_ext_false_eq_exitValIci_reflect {lam ε z : ℝ} (hlam : 0 < lam)
    (hε : 0 < ε) {f₁ f₂ ℓ₁ ℓ₂ : ℝ → A → ℝ} (hf₁ : IsBranchDynamics f₁) (hf₂ : IsBranchDynamics f₂)
    (hℓ₁ : IsBranchCost ℓ₁) (hℓ₂ : IsBranchCost ℓ₂)
    (hctrl₁ : IsBranchControllable f₁) (hctrl₂ : IsBranchControllable f₂) (hz : z ≤ ε) :
    twoThermostatVal lam ε (extendRight0 f₁) (extendLeft0 f₂) (extendRight0 ℓ₁) (extendLeft0 ℓ₂)
        hf₁.extendRight0 hf₂.extendLeft0 false z =
      exitValIci lam (extendRight0 (fun w a ↦ -f₂ (-w) a)) (extendRight0 (fun w a ↦ ℓ₂ (-w) a))
        hf₂.reflect.extendRight0 (-ε) (twoThermostatVal lam ε (extendRight0 f₁) (extendLeft0 f₂)
          (extendRight0 ℓ₁) (extendLeft0 ℓ₂) hf₁.extendRight0 hf₂.extendLeft0 true ε) (-z) := by
  have hr1 := twoThermostatVal_ext_eq_reflect hlam hε hf₁ hf₂ hℓ₁ hℓ₂ false z
  have hr2 := twoThermostatVal_ext_eq_reflect hlam hε hf₁ hf₂ hℓ₁ hℓ₂ true ε
  simp only [Bool.not_false, Bool.not_true] at hr1 hr2
  rw [hr1, twoThermostatVal_eq_exitValIci hlam hε hf₂.reflect.extendRight0 hf₁.reflect.extendLeft0
    hℓ₂.reflect.extendRight0 hℓ₁.reflect.extendLeft0
    (IsControllableAt.extendRight0 hctrl₂.reflect (neg_nonpos.mpr hε.le))
    (IsControllableAt.extendLeft0 hctrl₁.reflect hε.le) (-z) (by linarith), ← hr2]

/-- State-constraint upper bound on `[0, ∞)` for the constancy-extended two-branch thermostatic
value function on branch `+1` (`true`). -/
theorem twoThermostatVal_ext_le_stateConstraintIci {lam ε x : ℝ} (hlam : 0 < lam) (hε : 0 < ε)
    {f₁ f₂ ℓ₁ ℓ₂ : ℝ → A → ℝ} (hf₁ : IsBranchDynamics f₁) (hf₂ : IsBranchDynamics f₂)
    (hℓ₁ : IsBranchCost ℓ₁) (hℓ₂ : IsBranchCost ℓ₂)
    (ha₁ : ∃ u : A, 0 ≤ f₁ 0 u) (hx : 0 ≤ x) :
    twoThermostatVal lam ε (extendRight0 f₁) (extendLeft0 f₂) (extendRight0 ℓ₁) (extendLeft0 ℓ₂)
        hf₁.extendRight0 hf₂.extendLeft0 true x ≤
      stateConstraintValIci lam f₁ ℓ₁ hf₁ 0 x := by
  rcases ha₁ with ⟨u₀, hu₀⟩; rw [stateConstraintValIci_def]
  refine le_csInf ⟨_, fun _ ↦ u₀, measurable_const, firstExitIci_eq_top_iff.mp
    (firstExitIci_eq_top_of_nonneg_control hf₁ measurable_const (fun _ _ ↦ hu₀) hx), rfl⟩ ?_
  rintro _ ⟨α, hα, hadm, rfl⟩
  have htr : ∀ t ≥ 0, branchTraj (extendRight0 f₁) hf₁.extendRight0 α hα x t =
      branchTraj f₁ hf₁ α hα x t := fun t ht ↦ (eq_branchTraj_of_eq_add_intervalIntegral
    hf₁.extendRight0 hα (continuousOn_branchTraj hf₁ hα x) (fun r hr ↦ by
      rw [branchTraj_eq_add_intervalIntegral hf₁ hα x hr]; congr 1
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hr] at hs; rw [extendRight0_of_nonneg f₁ (hadm s hs.1)]) t ht).symm
  have htop : firstExitIci (-ε) (branchTraj (extendRight0 f₁) hf₁.extendRight0 α hα x) = ⊤ :=
    firstExitIci_eq_top_iff.mpr fun t ht ↦ by rw [htr t ht]; linarith [hadm t ht]
  have hle := twoThermostatVal_le_of_control (lam := lam) (ε := ε)
    hf₁.extendRight0 hf₂.extendLeft0 hℓ₁.extendRight0 hℓ₂.extendLeft0 α hα true x
  rw [split_true_top hlam hε hf₁.extendRight0 hf₂.extendLeft0 hℓ₁.extendRight0 hℓ₂.extendLeft0
    α hα x htop] at hle
  refine hle.trans_eq ?_; rw [discountedCost_def, discountedCost_def]
  exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
    rw [htr t ht.le, extendRight0_of_nonneg ℓ₁ (hadm t ht.le)]

/-- Reflected state-constraint upper bound on `(-∞, 0]` for the constancy-extended two-branch
thermostatic value function on branch `-1` (`false`). -/
theorem twoThermostatVal_ext_le_stateConstraintIic {lam ε x : ℝ} (hlam : 0 < lam) (hε : 0 < ε)
    {f₁ f₂ ℓ₁ ℓ₂ : ℝ → A → ℝ} (hf₁ : IsBranchDynamics f₁) (hf₂ : IsBranchDynamics f₂)
    (hℓ₁ : IsBranchCost ℓ₁) (hℓ₂ : IsBranchCost ℓ₂)
    (ha₂ : ∃ u : A, f₂ 0 u ≤ 0) (hx : x ≤ 0) :
    twoThermostatVal lam ε (extendRight0 f₁) (extendLeft0 f₂) (extendRight0 ℓ₁) (extendLeft0 ℓ₂)
        hf₁.extendRight0 hf₂.extendLeft0 false x ≤
      stateConstraintValIic lam f₂ ℓ₂ hf₂ 0 x := by
  rcases ha₂ with ⟨u₀, hu₀⟩
  have hr := twoThermostatVal_ext_eq_reflect hlam hε hf₁ hf₂ hℓ₁ hℓ₂ false x
  simp only [Bool.not_false] at hr; rw [hr, stateConstraintValIic_eq_reflect, neg_zero]
  exact twoThermostatVal_ext_le_stateConstraintIci hlam hε hf₂.reflect hf₁.reflect
    hℓ₂.reflect hℓ₁.reflect ⟨u₀, by simpa using hu₀⟩ (neg_nonneg.mpr hx)

private lemma exitValIci_ext_boundary_closeness_one {lam M : ℝ} (hlam : 0 < lam)
    {f ℓ : ℝ → A → ℝ} (hf : IsBranchDynamics f) (hℓ : IsBranchCost ℓ)
    (hM0 : 0 ≤ M) (hM : ∀ x a, ℓ x a ≤ M) (hctrl : IsBranchControllable f) :
    ∃ C ≥ 0, ∃ r > 0, ∀ ε ∈ Set.Ioo 0 r, ∀ g ≥ 0,
      let U := exitValIci lam (extendRight0 f) (extendRight0 ℓ) hf.extendRight0 (-ε) g
      U ε - g ≤ C * ε ∧ |U 0 - U ε| ≤ C * ε := by
  rcases isBranchControllable_iff.mp hctrl with ⟨a_neg, a_pos, hneg, hpos⟩
  rcases exists_const_control_reach_neg hf.extendRight0 (x₀ := 0)
    (by rwa [extendRight0_of_nonpos f le_rfl]) with ⟨r_n, hr_n, hst_n⟩
  rcases exists_const_control_reach hf.extendRight0 (x₀ := 0)
    (by rwa [extendRight0_of_nonpos f le_rfl]) with ⟨r_p, hr_p, hst_p⟩
  set C := max (6 * M / |extendRight0 f 0 a_neg|) (2 * M / |extendRight0 f 0 a_pos|)
  refine ⟨C, le_trans (by positivity) (le_max_left _ _), min (r_n / 2) r_p,
    lt_min (by positivity) hr_p, fun ε hε g hg ↦ ?_⟩
  intro U
  have hε_rn : 2 * ε ≤ r_n := by linarith [hε.2.trans_le (min_le_left _ _)]
  have hε_rp : ε ≤ r_p := hε.2.le.trans (min_le_right _ _)
  have hI_bd : ∀ (a : A) (x₀ T : ℝ), 0 ≤ T → (∫ t in (0 : ℝ)..T, Real.exp (-lam * t) *
      extendRight0 ℓ (branchTraj (extendRight0 f) hf.extendRight0 (fun _ ↦ a)
        measurable_const x₀ t) a) ≤ T * M := fun a x₀ T hT0 ↦ by
    have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hT0).mpr
      ((integrableOn_exp_branchCost_two (α := fun _ ↦ a) hlam hf.extendRight0 hℓ.extendRight0
        measurable_const x₀).mono_set Ioc_subset_Ioi_self)
    have hle := intervalIntegral.integral_mono_on hT0 hi
      (intervalIntegrable_const (μ := volume) (c := M)) fun t ht ↦
      (mul_le_of_le_one_left (hℓ.extendRight0.nonneg _ _)
        (Real.exp_le_one_iff.mpr (by nlinarith [ht.1]))).trans (by
          rw [extendRight0_apply]; exact hM _ _)
    rwa [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle
  have hstep_dpp : ∀ (a : A) (x₁ x₂ T : ℝ), 0 ≤ T →
      branchTraj (extendRight0 f) hf.extendRight0 (fun _ ↦ a) measurable_const x₁ T = x₂ →
      (∀ t ∈ Icc 0 T, -ε ≤ branchTraj (extendRight0 f) hf.extendRight0 (fun _ ↦ a)
        measurable_const x₁ t) → U x₁ - U x₂ ≤ T * M := fun a x₁ x₂ T hT0 hreach hstay ↦ by
    have hT_ex : (T : WithTop ℝ) ≤ firstExitIci (-ε) (branchTraj (extendRight0 f) hf.extendRight0
        (fun _ ↦ a) measurable_const x₁) :=
      coe_le_firstExitIci_iff_Ico.mpr fun t ht ↦ hstay t ⟨ht.1, ht.2.le⟩
    have hdpp := exitValIci_le_dpp (a := -ε) (g := g) (x₀ := x₁) hlam hf.extendRight0
      hℓ.extendRight0 hT0 (fun _ ↦ a) measurable_const
    dsimp only at hdpp; simp only [hT_ex, ↓reduceIte, hreach] at hdpp
    linarith [hI_bd a x₁ T hT0, mul_le_of_le_one_left (exitValIci_nonneg (lam := lam) (a := -ε)
      (x₀ := x₂) hf.extendRight0 hℓ.extendRight0 hg)
      (Real.exp_le_one_iff.mpr (by nlinarith : -lam * T ≤ 0))]
  have h1 : U ε - g ≤ C * ε := by
    rcases hst_n ε (-2 * ε) (by rw [sub_zero, abs_of_pos hε.1]; linarith)
        (by rw [sub_zero, show |-2 * ε| = 2 * ε by rw [abs_mul, abs_neg, abs_two, abs_of_pos hε.1]]
            exact hε_rn) (by linarith [hε.1]) with ⟨T, hT0, hTle, hreach, _⟩
    have hex_le : firstExitIci (-ε) (branchTraj (extendRight0 f) hf.extendRight0
        (fun _ ↦ a_neg) measurable_const ε) ≤ (T : WithTop ℝ) := by
      rw [firstExitIci_def]
      exact csInf_le ⟨((0 : ℝ) : WithTop ℝ), fun _ ⟨r, hr, hr'⟩ ↦
        hr' ▸ WithTop.coe_le_coe.mpr hr.1⟩ ⟨T, ⟨hT0, by rw [hreach]; linarith [hε.1]⟩, rfl⟩
    cases hτ : firstExitIci (-ε) (branchTraj (extendRight0 f) hf.extendRight0
        (fun _ ↦ a_neg) measurable_const ε) with
    | top => rw [hτ] at hex_le; exact absurd (WithTop.top_le_iff.mp hex_le) WithTop.coe_ne_top
    | coe S =>
      have hS0 : 0 ≤ S := WithTop.coe_le_coe.mp (hτ ▸ zero_le_firstExitIci _ _)
      have hle := exitValIci_le_of_control (a := -ε) (g := g) (x₀ := ε) hlam
        hf.extendRight0 hℓ.extendRight0 (fun _ ↦ a_neg) measurable_const
      rw [hτ, exitCostFunctional_coe] at hle
      rw [show |-2 * ε - ε| = 3 * ε by
        rw [show -2 * ε - ε = -(3 * ε) by ring, abs_neg, abs_of_pos (by linarith [hε.1])]] at hTle
      have hSM : S * M ≤ C * ε :=
        ((mul_le_mul_of_nonneg_right (WithTop.coe_le_coe.mp (hτ ▸ hex_le)) hM0).trans
          ((mul_le_mul_of_nonneg_right hTle hM0).trans_eq (by ring))).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hε.1.le)
      linarith [hI_bd a_neg ε S hS0, mul_le_of_le_one_left hg
        (Real.exp_le_one_iff.mpr (by nlinarith : -lam * S ≤ 0))]
  have h2 : U 0 - U ε ≤ C * ε := by
    rcases hst_p 0 ε (by simp [hr_p.le]) (by rw [sub_zero, abs_of_pos hε.1]; exact hε_rp) hε.1.le
      with ⟨T, hT0, hTle, hreach, hstay⟩
    rw [sub_zero, abs_of_pos hε.1] at hTle
    exact (hstep_dpp a_pos 0 ε T hT0 hreach fun t ht ↦ by linarith [(hstay t ht).1, hε.1]).trans
      (((mul_le_mul_of_nonneg_right hTle hM0).trans_eq (by ring)).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hε.1.le))
  have h3 : U ε - U 0 ≤ C * ε := by
    rcases hst_n ε 0 (by rw [sub_zero, abs_of_pos hε.1]; linarith) (by simp [hr_n.le]) hε.1.le
      with ⟨T, hT0, hTle, hreach, hstay⟩
    rw [zero_sub, abs_neg, abs_of_pos hε.1] at hTle
    exact (hstep_dpp a_neg ε 0 T hT0 hreach fun t ht ↦ by linarith [(hstay t ht).1, hε.1]).trans
      ((((mul_le_mul_of_nonneg_right hTle hM0).trans_eq (by ring)).trans
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (show 2 * M ≤ 6 * M by linarith)
          (abs_nonneg _)) hε.1.le)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hε.1.le))
  exact ⟨h1, abs_le.mpr ⟨by linarith, h2⟩⟩

/-- **Junction boundary closeness**: under `IsBranchControllable f₁` and `IsBranchControllable f₂`,
the constancy-extended two-branch thermostatic value functions satisfy `O(ε)` closeness across
`0`, `ε`, and `-ε`. -/
theorem twoThermostatVal_ext_boundary_closeness {lam : ℝ} (hlam : 0 < lam)
    {f₁ f₂ ℓ₁ ℓ₂ : ℝ → A → ℝ} (hf₁ : IsBranchDynamics f₁) (hf₂ : IsBranchDynamics f₂)
    (hℓ₁ : IsBranchCost ℓ₁) (hℓ₂ : IsBranchCost ℓ₂)
    (hctrl₁ : IsBranchControllable f₁) (hctrl₂ : IsBranchControllable f₂) :
    ∃ C ≥ 0, ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo 0 ε₀,
      let V₁ := twoThermostatVal lam ε (extendRight0 f₁) (extendLeft0 f₂)
        (extendRight0 ℓ₁) (extendLeft0 ℓ₂) hf₁.extendRight0 hf₂.extendLeft0 true
      let V₂ := twoThermostatVal lam ε (extendRight0 f₁) (extendLeft0 f₂)
        (extendRight0 ℓ₁) (extendLeft0 ℓ₂) hf₁.extendRight0 hf₂.extendLeft0 false
      |V₁ ε - V₂ (-ε)| ≤ C * ε ∧ |V₁ 0 - V₂ 0| ≤ C * ε ∧
        |V₁ 0 - V₁ ε| ≤ C * ε ∧ |V₂ 0 - V₂ (-ε)| ≤ C * ε := by
  rcases hℓ₁.exists_bound with ⟨M₁, hM₁0, hM₁⟩; rcases hℓ₂.exists_bound with ⟨M₂, hM₂0, hM₂⟩
  rcases exitValIci_ext_boundary_closeness_one hlam hf₁ hℓ₁ hM₁0 hM₁ hctrl₁ with
    ⟨C₁, hC₁0, r₁, hr₁, hb₁⟩
  rcases exitValIci_ext_boundary_closeness_one hlam hf₂.reflect hℓ₂.reflect hM₂0
      (fun x a ↦ hM₂ (-x) a) hctrl₂.reflect with ⟨C₂, hC₂0, r₂, hr₂, hb₂⟩
  set C := 3 * max C₁ C₂
  refine ⟨C, by positivity, min r₁ r₂, lt_min hr₁ hr₂, fun ε hε ↦ ?_⟩
  intro V₁ V₂
  have hV₁_eq := twoThermostatVal_eq_exitValIci hlam hε.1 hf₁.extendRight0 hf₂.extendLeft0
    hℓ₁.extendRight0 hℓ₂.extendLeft0 (IsControllableAt.extendRight0 hctrl₁ (neg_nonpos.mpr hε.1.le))
    (IsControllableAt.extendLeft0 hctrl₂ hε.1.le)
  rcases hb₁ ε ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩ (V₂ (-ε))
    (twoThermostatVal_nonneg _ _ hℓ₁.extendRight0 hℓ₂.extendLeft0 false (-ε)) with ⟨h1_diff, h1_0ε⟩
  rw [← hV₁_eq ε (by linarith [hε.1])] at h1_diff h1_0ε
  rw [← hV₁_eq 0 (by linarith [hε.1])] at h1_0ε
  rcases hb₂ ε ⟨hε.1, hε.2.trans_le (min_le_right _ _)⟩ (V₁ ε)
    (twoThermostatVal_nonneg _ _ hℓ₁.extendRight0 hℓ₂.extendLeft0 true ε) with ⟨h2_diff, h2_0ε⟩
  have hV₂_neg := twoThermostatVal_ext_false_eq_exitValIci_reflect hlam hε.1 hf₁ hf₂ hℓ₁ hℓ₂
    hctrl₁ hctrl₂ (by linarith [hε.1] : -ε ≤ ε)
  have hV₂_0 := twoThermostatVal_ext_false_eq_exitValIci_reflect hlam hε.1 hf₁ hf₂ hℓ₁ hℓ₂
    hctrl₁ hctrl₂ hε.1.le
  rw [neg_neg] at hV₂_neg; rw [neg_zero] at hV₂_0
  rw [← hV₂_neg] at h2_diff h2_0ε; rw [← hV₂_0] at h2_0ε
  have hC₁_le : C₁ * ε ≤ max C₁ C₂ * ε := mul_le_mul_of_nonneg_right (le_max_left _ _) hε.1.le
  have hC₂_le : C₂ * ε ≤ max C₁ C₂ * ε := mul_le_mul_of_nonneg_right (le_max_right _ _) hε.1.le
  have hε_bd : |V₁ ε - V₂ (-ε)| ≤ max C₁ C₂ * ε := abs_le.mpr ⟨by linarith, by linarith⟩
  have htri := (abs_sub_le (V₁ 0) (V₁ ε) (V₂ 0)).trans (add_le_add le_rfl
    ((abs_sub_le (V₁ ε) (V₂ (-ε)) (V₂ 0)).trans_eq (by rw [abs_sub_comm (V₂ (-ε))])))
  dsimp only [C]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma exitValIci_ext_const_crossing {lam ε g : ℝ} (hlam : 0 < lam) (hε : 0 < ε)
    {f ℓ : ℝ → A → ℝ} (hf : IsBranchDynamics f) (hℓ : IsBranchCost ℓ)
    {ω : ℝ → ℝ} (hωm : MonotoneOn ω (Ici 0)) (hω : ∀ x y a, |ℓ x a - ℓ y a| ≤ ω |x - y|)
    {a₀ : A} (hneg : f 0 a₀ < 0) (hsmall : hf.lip * ε ≤ (-f 0 a₀) / 2) :
    let v := -f 0 a₀
    ∃ T : ℝ, 2 * ε / (v + hf.lip * ε) ≤ T ∧ T ≤ 2 * ε / (v - hf.lip * ε) ∧
      exitValIci lam (extendRight0 f) (extendRight0 ℓ) hf.extendRight0 (-ε) g ε ≤
        T * (ℓ 0 a₀ + ω ε) + Real.exp (-lam * T) * g := by
  intro v; have hv : 0 < v := neg_pos.mpr hneg
  set v_lo := v - hf.lip * ε; set v_hi := v + hf.lip * ε
  have hv_lo : 0 < v_lo := (by linarith); have hv_hi : 0 < v_hi := by nlinarith [hf.lip_pos]
  let y := branchTraj (extendRight0 f) hf.extendRight0 (fun _ ↦ a₀) measurable_const ε
  have hvel_band : ∀ x ≤ ε, -v_hi ≤ extendRight0 f x a₀ ∧ extendRight0 f x a₀ ≤ -v_lo := by
    intro x hx; rw [extendRight0_apply]
    have hlip := hf.abs_sub_le_lip (max x 0) 0 a₀
    rw [sub_zero, abs_of_nonneg (le_max_right x 0)] at hlip
    have hbd := hlip.trans (mul_le_mul_of_nonneg_left (max_le hx hε.le) hf.lip_pos.le)
    exact ⟨by linarith [(abs_le.mp hbd).1], by linarith [(abs_le.mp hbd).2]⟩
  have hy_le_ε : ∀ t ≥ 0, y t ≤ ε := fun t ht ↦ by
    have h := firstExitIci_eq_top_iff.mp (firstExitIci_eq_top_of_nonneg_control (a := -ε) (x₀ := -ε)
      hf.extendRight0.reflect measurable_const (fun _ _ ↦ by
        simp only [neg_neg, neg_nonneg]; linarith [(hvel_band ε le_rfl).2]) le_rfl) t ht
    rw [branchTraj_reflect hf.extendRight0 measurable_const ε t] at h; linarith
  have hcont_f : Continuous (fun r ↦ extendRight0 f (y r) a₀) :=
    hf.extendRight0.continuous_uncurry.comp
      ((continuous_branchTraj hf.extendRight0 measurable_const ε).prodMk continuous_const)
  have hex_le : firstExitIci (-ε) y ≤ ((2 * ε / v_lo : ℝ) : WithTop ℝ) := by
    by_contra! hgt
    have hex_T' : ∃ T' : ℝ, 2 * ε / v_lo < T' ∧ (T' : WithTop ℝ) ≤ firstExitIci (-ε) y := by
      cases hτ : firstExitIci (-ε) y with
      | top => exact ⟨2 * ε / v_lo + 1, by linarith, le_top⟩
      | coe T => rw [hτ, WithTop.coe_lt_coe] at hgt; exact ⟨T, hgt, le_rfl⟩
    rcases hex_T' with ⟨T', hT'_gt, hT'_le⟩; set s := (2 * ε / v_lo + T') / 2
    have hs_gt : 2 * ε / v_lo < s := by dsimp only [s]; linarith
    have hs0 : 0 ≤ s := le_trans (by positivity) hs_gt.le
    have hint_le := intervalIntegral.integral_mono_on hs0 (hcont_f.intervalIntegrable 0 s)
      (intervalIntegrable_const (μ := volume) (c := -v_lo))
      fun r hr ↦ (hvel_band (y r) (hy_le_ε r hr.1)).2
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint_le
    have hyeq := branchTraj_eq_add_intervalIntegral (α := fun _ ↦ a₀) hf.extendRight0
      measurable_const ε hs0
    change y s = ε + ∫ r in (0 : ℝ)..s, extendRight0 f (y r) a₀ at hyeq
    linarith [(div_lt_iff₀ hv_lo).mp hs_gt,
      coe_le_firstExitIci_iff_Ico.mp hT'_le s ⟨hs0, by dsimp only [s]; linarith⟩]
  cases hτ : firstExitIci (-ε) y with
  | top => rw [hτ] at hex_le; exact absurd (WithTop.top_le_iff.mp hex_le) WithTop.coe_ne_top
  | coe T =>
    rcases firstExitIci_eq_coe_props (continuousOn_branchTraj hf.extendRight0 measurable_const ε)
        (by simpa [y] using (by linarith : -ε ≤ ε)) hτ with ⟨hT0, hyT, _⟩
    have hT_ge : 2 * ε / v_hi ≤ T := by
      rw [div_le_iff₀ hv_hi]
      have hint_ge := intervalIntegral.integral_mono_on hT0
        (intervalIntegrable_const (μ := volume) (c := -v_hi)) (hcont_f.intervalIntegrable 0 T)
        fun s hs ↦ (hvel_band (y s) (hy_le_ε s hs.1)).1
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint_ge
      have hyeq := branchTraj_eq_add_intervalIntegral (α := fun _ ↦ a₀) hf.extendRight0
        measurable_const ε hT0
      change y T = ε + ∫ s in (0 : ℝ)..T, extendRight0 f (y s) a₀ at hyeq
      change y T = -ε at hyT; linarith
    refine ⟨T, hT_ge, WithTop.coe_le_coe.mp (hτ ▸ hex_le), ?_⟩
    have hle := exitValIci_le_of_control (a := -ε) (g := g) (x₀ := ε) hlam
      hf.extendRight0 hℓ.extendRight0 (fun _ ↦ a₀) measurable_const
    change _ ≤ exitCostFunctional lam (fun t ↦ extendRight0 ℓ (y t) a₀) g (firstExitIci (-ε) y)
      at hle
    rw [hτ, exitCostFunctional_coe] at hle
    have hInt : (∫ t in (0 : ℝ)..T, Real.exp (-lam * t) * extendRight0 ℓ (y t) a₀) ≤
        T * (ℓ 0 a₀ + ω ε) := by
      have hi_c := (intervalIntegrable_iff_integrableOn_Ioc_of_le hT0).mpr
        ((integrableOn_exp_branchCost_two (α := fun _ ↦ a₀) hlam hf.extendRight0 hℓ.extendRight0
          measurable_const ε).mono_set Ioc_subset_Ioi_self)
      have h := intervalIntegral.integral_mono_on hT0 hi_c
        (intervalIntegrable_const (μ := volume) (c := ℓ 0 a₀ + ω ε)) fun t ht ↦ by
        have h1 := mul_le_of_le_one_left (hℓ.extendRight0.nonneg (y t) a₀)
          (Real.exp_le_one_iff.mpr (by nlinarith [ht.1] : -lam * t ≤ 0))
        have h2 := (abs_le.mp (hω (max (y t) 0) 0 a₀)).2
        rw [sub_zero, abs_of_nonneg (le_max_right (y t) 0)] at h2
        have h3 := h2.trans (hωm (le_max_right _ _) hε.le (max_le (hy_le_ε t ht.1) hε.le))
        change Real.exp (-lam * t) * extendRight0 ℓ (y t) a₀ ≤ ℓ 0 a₀ + ω ε
        rw [extendRight0_apply] at h1 ⊢; linarith
      rwa [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h
    exact hle.trans (add_le_add hInt le_rfl)

omit [TopologicalSpace A] [MeasurableSpace A] [OpensMeasurableSpace A] in
private lemma switching_asymp_alg {lam ε v₁ v₂ L₁ L₂ c₁ c₂ T₁ T₂ V₁ V₂ : ℝ}
    (hlam : 0 < lam) (hε : 0 < ε) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hV₁ : 0 ≤ V₁) (hsm₁ : L₁ * ε ≤ v₁ / 2) (hsm₂ : L₂ * ε ≤ v₂ / 2)
    (hT₁_ge : 2 * ε / (v₁ + L₁ * ε) ≤ T₁) (hT₁_le : T₁ ≤ 2 * ε / (v₁ - L₁ * ε))
    (hT₂_ge : 2 * ε / (v₂ + L₂ * ε) ≤ T₂) (hT₂_le : T₂ ≤ 2 * ε / (v₂ - L₂ * ε))
    (hV₁_bd : V₁ ≤ T₁ * c₁ + Real.exp (-lam * T₁) * V₂)
    (hV₂_bd : V₂ ≤ T₂ * c₂ + Real.exp (-lam * T₂) * V₁) :
    V₁ ≤ (1 + lam * (2 * ε) * ((v₁ - L₁ * ε)⁻¹ + (v₂ - L₂ * ε)⁻¹)) *
      (((v₁ - L₁ * ε)⁻¹ * c₁ + (v₂ - L₂ * ε)⁻¹ * c₂) /
        (lam * ((v₁ + L₁ * ε)⁻¹ + (v₂ + L₂ * ε)⁻¹))) := by
  have h2ε : 0 < 2 * ε := by linarith
  have hvp₁ : 0 < v₁ + L₁ * ε := (by nlinarith); have hvp₂ : 0 < v₂ + L₂ * ε := by nlinarith
  have hvm₁ : 0 < v₁ - L₁ * ε := (by linarith); have hvm₂ : 0 < v₂ - L₂ * ε := by linarith
  set t₁ := T₁ / (2 * ε); set t₂ := T₂ / (2 * ε)
  have hT₁_eq : T₁ = 2 * ε * t₁ := (mul_div_cancel₀ T₁ h2ε.ne').symm
  have hT₂_eq : T₂ = 2 * ε * t₂ := (mul_div_cancel₀ T₂ h2ε.ne').symm
  have ht₁_ge : (v₁ + L₁ * ε)⁻¹ ≤ t₁ := by rw [le_div_iff₀ h2ε, inv_mul_eq_div]; exact hT₁_ge
  have ht₁_le : t₁ ≤ (v₁ - L₁ * ε)⁻¹ := by rw [div_le_iff₀ h2ε, inv_mul_eq_div]; exact hT₁_le
  have ht₂_ge : (v₂ + L₂ * ε)⁻¹ ≤ t₂ := by rw [le_div_iff₀ h2ε, inv_mul_eq_div]; exact hT₂_ge
  have ht₂_le : t₂ ≤ (v₂ - L₂ * ε)⁻¹ := by rw [div_le_iff₀ h2ε, inv_mul_eq_div]; exact hT₂_le
  have ht₁_pos : 0 < t₁ := lt_of_lt_of_le (inv_pos.mpr hvp₁) ht₁_ge
  have ht₂_pos : 0 < t₂ := lt_of_lt_of_le (inv_pos.mpr hvp₂) ht₂_ge
  have hT₁_pos : 0 < T₁ := by rw [hT₁_eq]; positivity
  have hT₂_pos : 0 < T₂ := by rw [hT₂_eq]; positivity
  have hcombine : (1 - Real.exp (-lam * (T₁ + T₂))) * V₁ ≤ T₁ * c₁ + T₂ * c₂ := by
    have heprod : Real.exp (-lam * T₁) * (Real.exp (-lam * T₂) * V₁) =
        Real.exp (-lam * (T₁ + T₂)) * V₁ := by rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    linarith [mul_le_mul_of_nonneg_left hV₂_bd (Real.exp_nonneg (-lam * T₁)),
      mul_le_of_le_one_left (mul_nonneg hT₂_pos.le hc₂)
        (Real.exp_le_one_iff.mpr (by nlinarith : -lam * T₁ ≤ 0))]
  set x := lam * (T₁ + T₂); have hx_pos : 0 < x := mul_pos hlam (add_pos hT₁_pos hT₂_pos)
  have hexp_inv : x / (1 + x) ≤ 1 - Real.exp (-x) := by
    rw [div_le_iff₀ (by linarith : 0 < 1 + x)]
    have h1 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp x) (Real.exp_nonneg (-x))
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h1; linarith
  have hV₁_le_x : V₁ ≤ (1 + x) * ((t₁ * c₁ + t₂ * c₂) / (lam * (t₁ + t₂))) := by
    have h1 : V₁ * (x / (1 + x)) ≤ T₁ * c₁ + T₂ * c₂ := by
      rw [mul_comm]; exact (mul_le_mul_of_nonneg_right hexp_inv hV₁).trans (by
        simpa only [x, neg_mul] using hcombine)
    refine ((le_div_iff₀ (div_pos hx_pos (by linarith : 0 < 1 + x))).mpr h1).trans_eq ?_
    dsimp only [x]; rw [hT₁_eq, hT₂_eq]
    field_simp [h2ε.ne', hlam.ne', (add_pos ht₁_pos ht₂_pos).ne', (by linarith : 1 + x ≠ 0)]
  refine hV₁_le_x.trans (mul_le_mul ?_ ?_ (by positivity) (by positivity))
  · dsimp only [x]; rw [hT₁_eq, hT₂_eq]
    linarith [mul_le_mul_of_nonneg_left (add_le_add ht₁_le ht₂_le) (mul_nonneg hlam.le h2ε.le)]
  · exact (div_le_div_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_right ht₁_le hc₁)
        (mul_le_mul_of_nonneg_right ht₂_le hc₂)) (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left (add_le_add ht₁_ge ht₂_ge) hlam.le))

/-- **Constant-control switching asymptotic upper bound**: for any outgoing controls
`f₁ 0 a₁ < 0 < f₂ 0 a₂` and any `η > 0`, eventually as `ε → 0⁺`,
`V_ε(ε, true) ≤ (μ ℓ₂(0, a₂) + (1 - μ) ℓ₁(0, a₁)) / λ + η` where
`μ = (-f₁ 0 a₁) / (f₂ 0 a₂ - f₁ 0 a₁)`. -/
theorem twoThermostatVal_ext_le_switching_asymp {lam η : ℝ} (hlam : 0 < lam)
    {f₁ f₂ ℓ₁ ℓ₂ : ℝ → A → ℝ} (hf₁ : IsBranchDynamics f₁) (hf₂ : IsBranchDynamics f₂)
    (hℓ₁ : IsBranchCost ℓ₁) (hℓ₂ : IsBranchCost ℓ₂)
    (hctrl₁ : IsBranchControllable f₁) (hctrl₂ : IsBranchControllable f₂)
    {a₁ a₂ : A} (h1 : f₁ 0 a₁ < 0) (h2 : 0 < f₂ 0 a₂) (hη : 0 < η) :
    let μ := (-f₁ 0 a₁) / (f₂ 0 a₂ - f₁ 0 a₁)
    ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo 0 ε₀,
      twoThermostatVal lam ε (extendRight0 f₁) (extendLeft0 f₂)
        (extendRight0 ℓ₁) (extendLeft0 ℓ₂) hf₁.extendRight0 hf₂.extendLeft0 true ε ≤
        (μ * ℓ₂ 0 a₂ + (1 - μ) * ℓ₁ 0 a₁) / lam + η := by
  intro μ
  rcases hℓ₁.exists_modulus with ⟨ω₁, hω₁c, hω₁m, hω₁0, hω₁⟩
  rcases hℓ₂.exists_modulus with ⟨ω₂, hω₂c, hω₂m, hω₂0, hω₂⟩
  set v₁ := -f₁ 0 a₁; set v₂ := f₂ 0 a₂; set L₁ := hf₁.lip; set L₂ := hf₂.reflect.lip
  have hv₁ : 0 < v₁ := neg_pos.mpr h1; have hv₂ : 0 < v₂ := h2
  set r_lip := min (v₁ / (2 * L₁)) (v₂ / (2 * L₂))
  have hr_lip : 0 < r_lip := lt_min (div_pos hv₁ (by linarith [hf₁.lip_pos]))
    (div_pos hv₂ (by linarith [hf₂.reflect.lip_pos]))
  let U : ℝ → ℝ := fun ε ↦
    (1 + lam * (2 * ε) * ((v₁ - L₁ * ε)⁻¹ + (v₂ - L₂ * ε)⁻¹)) *
      (((v₁ - L₁ * ε)⁻¹ * (ℓ₁ 0 a₁ + ω₁ ε) + (v₂ - L₂ * ε)⁻¹ * (ℓ₂ 0 a₂ + ω₂ ε)) /
      (lam * ((v₁ + L₁ * ε)⁻¹ + (v₂ + L₂ * ε)⁻¹)))
  have hU0 : U 0 = (μ * ℓ₂ 0 a₂ + (1 - μ) * ℓ₁ 0 a₁) / lam := by
    dsimp only [U, μ]; rw [hω₁0, hω₂0]; simp only [mul_zero, sub_zero, add_zero, zero_mul]
    rw [show f₂ 0 a₂ - f₁ 0 a₁ = v₁ + v₂ by dsimp only [v₁, v₂]; ring]
    field_simp [hv₁.ne', hv₂.ne', (add_pos hv₁ hv₂).ne', hlam.ne']; ring
  have hU_tend : Tendsto U (𝓝[>] 0) (𝓝 ((μ * ℓ₂ 0 a₂ + (1 - μ) * ℓ₁ 0 a₁) / lam)) := by
    rw [← hU0]
    have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    have hω₁t := (hω₁c.continuousWithinAt le_rfl).tendsto.mono_left
      (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    have hω₂t := (hω₂c.continuousWithinAt le_rfl).tendsto.mono_left
      (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    have hsub : ∀ v L : ℝ, Tendsto (fun ε ↦ v - L * ε) (𝓝[>] 0) (𝓝 v) := fun v L ↦ by
      simpa using tendsto_const_nhds.sub (hid.const_mul L)
    have hadd : ∀ v L : ℝ, Tendsto (fun ε ↦ v + L * ε) (𝓝[>] 0) (𝓝 v) := fun v L ↦ by
      simpa using tendsto_const_nhds.add (hid.const_mul L)
    simpa [U] using ((tendsto_const_nhds (x := (1 : ℝ))).add
      (((hid.const_mul 2).const_mul lam).mul
        (((hsub v₁ L₁).inv₀ hv₁.ne').add ((hsub v₂ L₂).inv₀ hv₂.ne')))).mul
      (((((hsub v₁ L₁).inv₀ hv₁.ne').mul ((tendsto_const_nhds (x := ℓ₁ 0 a₁)).add hω₁t)).add
        (((hsub v₂ L₂).inv₀ hv₂.ne').mul ((tendsto_const_nhds (x := ℓ₂ 0 a₂)).add hω₂t))).div
      ((((hadd v₁ L₁).inv₀ hv₁.ne').add ((hadd v₂ L₂).inv₀ hv₂.ne')).const_mul lam) (by positivity))
  rcases Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
    (hU_tend.eventually (Iio_mem_nhds (lt_add_of_pos_right _ hη)))) with ⟨r_u, hr_u, hr_prop⟩
  refine ⟨min r_lip r_u, lt_min hr_lip hr_u, fun ε hε ↦ ?_⟩
  let V₁ := twoThermostatVal lam ε (extendRight0 f₁) (extendLeft0 f₂)
    (extendRight0 ℓ₁) (extendLeft0 ℓ₂) hf₁.extendRight0 hf₂.extendLeft0 true
  let V₂ := twoThermostatVal lam ε (extendRight0 f₁) (extendLeft0 f₂)
    (extendRight0 ℓ₁) (extendLeft0 ℓ₂) hf₁.extendRight0 hf₂.extendLeft0 false
  have hsm₁ : L₁ * ε ≤ v₁ / 2 := by
    have := (le_div_iff₀ (by linarith [hf₁.lip_pos] : 0 < 2 * L₁)).mp
      (hε.2.le.trans ((min_le_left _ _).trans (min_le_left _ _))); linarith
  have hsm₂ : L₂ * ε ≤ v₂ / 2 := by
    have := (le_div_iff₀ (by linarith [hf₂.reflect.lip_pos] : 0 < 2 * L₂)).mp
      (hε.2.le.trans ((min_le_left _ _).trans (min_le_right _ _))); linarith
  rcases exitValIci_ext_const_crossing (g := V₂ (-ε)) hlam hε.1 hf₁ hℓ₁ hω₁m hω₁ h1 hsm₁ with
    ⟨T₁, hT₁_ge, hT₁_le, hV₁_bd⟩
  have hω₂_ref : ∀ x y a, |(fun z u ↦ ℓ₂ (-z) u) x a - (fun z u ↦ ℓ₂ (-z) u) y a| ≤ ω₂ |x - y| :=
    fun x y a ↦ by
      simpa [show -x - -y = -(x - y) by ring, abs_neg, abs_sub_comm] using hω₂ (-x) (-y) a
  rcases exitValIci_ext_const_crossing (g := V₁ ε) hlam hε.1 hf₂.reflect hℓ₂.reflect hω₂m
      hω₂_ref (by simpa using h2) (by simpa [L₂, v₂] using hsm₂) with ⟨T₂, hT₂_ge, hT₂_le, hV₂_bd⟩
  simp only [neg_zero, neg_neg] at hT₂_ge hT₂_le hV₂_bd
  rw [← twoThermostatVal_eq_exitValIci hlam hε.1 hf₁.extendRight0 hf₂.extendLeft0
    hℓ₁.extendRight0 hℓ₂.extendLeft0 (IsControllableAt.extendRight0 hctrl₁ (neg_nonpos.mpr hε.1.le))
    (IsControllableAt.extendLeft0 hctrl₂ hε.1.le) ε (by linarith [hε.1])] at hV₁_bd
  have hV₂_eq := twoThermostatVal_ext_false_eq_exitValIci_reflect hlam hε.1 hf₁ hf₂ hℓ₁ hℓ₂
    hctrl₁ hctrl₂ (by linarith [hε.1] : -ε ≤ ε)
  rw [neg_neg] at hV₂_eq; rw [← hV₂_eq] at hV₂_bd
  have hV₁_le_U : V₁ ε ≤ U ε := switching_asymp_alg hlam hε.1 hv₁ hv₂ hf₁.lip_pos
    hf₂.reflect.lip_pos (add_nonneg (hℓ₁.nonneg _ _) (hω₁0 ▸ hω₁m le_rfl hε.1.le hε.1.le))
    (add_nonneg (hℓ₂.nonneg _ _) (hω₂0 ▸ hω₂m le_rfl hε.1.le hε.1.le))
    (twoThermostatVal_nonneg _ _ hℓ₁.extendRight0 hℓ₂.extendLeft0 true ε)
    hsm₁ hsm₂ hT₁_ge hT₁_le hT₂_ge hT₂_le hV₁_bd hV₂_bd
  exact hV₁_le_U.trans (hr_prop (show dist ε 0 < r_u by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε.1]; exact hε.2.trans_le (min_le_right _ _)) hε.1).le

/-- **Linear-barrier lower bound for the coupled two-branch thermostatic value function**: if
`c₀ < c' < min(V₁^sc(0), V₂^sc(0))` and the sum of the two infimum outgoing slopes `p₁ + q₂ > 0`,
then eventually for small `ε > 0`, at least one of `V_ε(ε, true)` or `V_ε(-ε, false)` exceeds
`c₀`. -/
theorem twoThermostatVal_ext_ge_of_sum_slopes_pos {lam c₀ c' : ℝ} (hlam : 0 < lam)
    {f₁ f₂ ℓ₁ ℓ₂ : ℝ → A → ℝ} (hf₁ : IsBranchDynamics f₁) (hf₂ : IsBranchDynamics f₂)
    (hℓ₁ : IsBranchCost ℓ₁) (hℓ₂ : IsBranchCost ℓ₂)
    (hctrl₁ : IsBranchControllable f₁) (hctrl₂ : IsBranchControllable f₂)
    (hc₀ : c₀ < c')
    (hc₁ : c' < stateConstraintValIci lam f₁ ℓ₁ hf₁ 0 0)
    (hc₂ : c' < stateConstraintValIic lam f₂ ℓ₂ hf₂ 0 0) :
    let p₁ := sInf {r : ℝ | ∃ a : A, f₁ 0 a < 0 ∧ r = (ℓ₁ 0 a - lam * c') / (-f₁ 0 a)}
    let q₂ := sInf {r : ℝ | ∃ a : A, 0 < f₂ 0 a ∧ r = (ℓ₂ 0 a - lam * c') / (f₂ 0 a)}
    0 < p₁ + q₂ →
    ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo 0 ε₀,
      c₀ < twoThermostatVal lam ε (extendRight0 f₁) (extendLeft0 f₂)
          (extendRight0 ℓ₁) (extendLeft0 ℓ₂) hf₁.extendRight0 hf₂.extendLeft0 true ε ∨
        c₀ < twoThermostatVal lam ε (extendRight0 f₁) (extendLeft0 f₂)
          (extendRight0 ℓ₁) (extendLeft0 ℓ₂) hf₁.extendRight0 hf₂.extendLeft0 false (-ε) := by
  intro p₁ q₂ hsum
  rcases exitValIci_ext_ge_linear hlam hf₁ hℓ₁ hctrl₁ hc₀ hc₁ with ⟨ε₁, hε₁, hb₁⟩
  rcases exitValIic_ext_ge_linear hlam hf₂ hℓ₂ hctrl₂ hc₀ hc₂ with ⟨ε₂, hε₂, hb₂⟩
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hε ↦ ?_⟩
  by_contra hno; push Not at hno; rcases hno with ⟨hV₁_le, hV₂_le⟩
  have hc₁' := IsControllableAt.extendRight0 hctrl₁ (neg_nonpos.mpr hε.1.le)
  have hc₂' := IsControllableAt.extendLeft0 hctrl₂ hε.1.le
  have h1 := hb₁ ε ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩ _ hV₂_le
  have h2 := hb₂ ε ⟨hε.1, hε.2.trans_le (min_le_right _ _)⟩ _ hV₁_le
  rw [← twoThermostatVal_eq_exitValIci hlam hε.1 hf₁.extendRight0 hf₂.extendLeft0
    hℓ₁.extendRight0 hℓ₂.extendLeft0 hc₁' hc₂' ε (by linarith [hε.1])] at h1
  rw [← twoThermostatVal_eq_exitValIic hlam hε.1 hf₁.extendRight0 hf₂.extendLeft0
    hℓ₁.extendRight0 hℓ₂.extendLeft0 hc₁' hc₂' (-ε) (by linarith [hε.1])] at h2
  dsimp only [p₁, q₂] at hsum; nlinarith [hε.1]

end ConstancyExtendedBounds

end Papers.arxiv_1710_07160
