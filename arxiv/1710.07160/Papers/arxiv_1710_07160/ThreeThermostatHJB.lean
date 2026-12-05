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

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.UniformSpace.Pi

/-!
# Three-Branch Cyclic Thermostatic HJB Characterization and Cyclic Barrier Estimates

This module establishes the coupled exit-time dynamic programming characterization, continuity,
boundedness, and viscosity HJB uniqueness of the three-branch cyclic delayed thermostatic value
function `threeThermostatVal` (Proposition 4.1 of Bagagiolo and Maggistro, `arXiv:1710.07160v3`),
along with constancy-extended junction closeness, cyclic asymptotic upper bounds, and parametric
linear-barrier lower bounds on `threeThermostatExtVal`, proved under standard Lean axioms.

## Main declarations

* `threeThermRunningCost_discountedCost_split_of_le_firstExit`: discounted-cost splitting prior
  to the first branch switch.
* `threeThermostatVal_nonneg`, `threeThermostatVal_le_of_control`, `threeThermostatVal_le_div`,
  `isBoundedOn_threeThermostatVal`: nonnegativity and uniform bounds on `threeThermostatVal`.
* `threeThermostatVal_eq_exitValIci`, `continuousOn_threeThermostatVal`,
  `isExitViscositySolIci_threeThermostatVal`, `proposition_4_1_threeThermostat_hjb`:
  coupled three-branch exit-time coupling identity and viscosity HJB characterization/uniqueness.
* `threeThermostatExtVal_eq_exitValIci`, `threeThermostatExtVal_isExitSol`,
  `isBoundedOn_threeThermostatExtVal`, `continuousOn_threeThermostatExtVal`:
  constancy-extended corollaries for `threeThermostatExtVal`.
* `threeThermostatExtVal_le_stateConstraintIci`, `threeThermostatExtVal_junction_closeness`,
  `threeThermostatExtVal_le_cyclic_asymp`, `threeThermostatExtVal_ge_of_weighted_sum_slopes_pos`:
  state-constraint comparison, junction closeness across all three branches, uniform cyclic
  asymptotic upper bound, and weighted-slope linear barrier lower bound.

## Source correspondence

* `\label{sec:4}`, `\label{s4}`, `\label{s5}`, `\label{Approx3}`, `\label{RO}`:
  Proposition 4.1 (`proposition_4_1_threeThermostat_hjb`), junction closeness, cyclic upper bound,
  and linear barrier lower bound for the three-branch thermostatic problem.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology NNReal

namespace Papers.arxiv_1710_07160

/-! ### Section 1: Pre-Switch Split, Coupling, and Proposition 4.1 -/

section ThreeBranchHJB

variable {A : Type*} [TopologicalSpace A] [MeasurableSpace A] [OpensMeasurableSpace A]

private lemma fin3_eq (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  rcases i with ⟨_ | _ | _ | n, hn⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · omega

private def max3 (u : Fin 3 → ℝ) : ℝ := max (u 0) (max (u 1) (u 2))
private def min3 (u : Fin 3 → ℝ) : ℝ := min (u 0) (min (u 1) (u 2))

private lemma le_max3 (u : Fin 3 → ℝ) (i : Fin 3) : u i ≤ max3 u := by
  rcases fin3_eq i with rfl | rfl | rfl
  · exact le_max_left _ _
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

private lemma min3_le (u : Fin 3 → ℝ) (i : Fin 3) : min3 u ≤ u i := by
  rcases fin3_eq i with rfl | rfl | rfl
  · exact min_le_left _ _
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans (min_le_right _ _)

private lemma lt_min3 {u : Fin 3 → ℝ} {c : ℝ} (h : ∀ i, c < u i) : c < min3 u :=
  lt_min (h 0) (lt_min (h 1) (h 2))

omit [MeasurableSpace A] [OpensMeasurableSpace A] in
private lemma exists_uniform_cost_bound {ℓ : Fin 3 → ℝ → A → ℝ} (hℓ : ∀ i, IsBranchCost (ℓ i)) :
    ∃ M ≥ 0, ∀ i x u, ℓ i x u ≤ M := by
  choose Mℓ hMℓ0 hMℓ using fun j ↦ (hℓ j).exists_bound
  exact ⟨max3 Mℓ, (hMℓ0 0).trans (le_max3 Mℓ 0), fun j x u ↦ (hMℓ j x u).trans (le_max3 Mℓ j)⟩

private lemma measurable_branchCost' {f ℓ : ℝ → A → ℝ} (hf : IsBranchDynamics f)
    (hℓ : IsBranchCost ℓ) {α : ℝ → A} (hα : Measurable α) (x₀ : ℝ) :
    Measurable (fun t ↦ ℓ (branchTraj f hf α hα x₀ t) (α t)) :=
  hℓ.continuous_uncurry.measurable.comp ((continuous_branchTraj hf hα x₀).measurable.prodMk hα)

private lemma integrableOn_exp_branchCost'' {lam : ℝ} {f ℓ : ℝ → A → ℝ}
    (hlam : 0 < lam) (hf : IsBranchDynamics f) (hℓ : IsBranchCost ℓ)
    {α : ℝ → A} (hα : Measurable α) (x₀ : ℝ) :
    IntegrableOn (fun t ↦ Real.exp (-lam * t) * ℓ (branchTraj f hf α hα x₀ t) (α t)) (Ioi 0) := by
  rcases hℓ.exists_bound with ⟨M, _, hM⟩
  refine integrableOn_exp_neg_mul_of_bdd (M := M) hlam
    (measurable_branchCost' hf hℓ hα x₀).aestronglyMeasurable fun t _ ↦ ?_
  rw [abs_of_nonneg (hℓ.nonneg _ _)]; exact hM _ _

private lemma intervalIntegrable_exp_branchCost'' {lam a b : ℝ} {f ℓ : ℝ → A → ℝ}
    (hlam : 0 < lam) (hf : IsBranchDynamics f) (hℓ : IsBranchCost ℓ)
    {α : ℝ → A} (hα : Measurable α) (x₀ : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun t ↦ Real.exp (-lam * t) * ℓ (branchTraj f hf α hα x₀ t) (α t))
      volume a b :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
    ((integrableOn_exp_branchCost'' hlam hf hℓ hα x₀).mono_set fun _ ht ↦ lt_of_le_of_lt ha ht.1)

private lemma threeThermRunningCost_congr_control {ε : Fin 3 → ℝ} {f ℓ : Fin 3 → ℝ → A → ℝ}
    {hf : ∀ i, IsBranchDynamics (f i)} {α₁ α₂ : ℝ → A}
    (hα₁ : Measurable α₁) (hα₂ : Measurable α₂) (hα : α₁ = α₂) (i₀ : Fin 3) (x₀ : ℝ) :
    threeThermRunningCost ε f ℓ hf α₁ hα₁ i₀ x₀ =
      threeThermRunningCost ε f ℓ hf α₂ hα₂ i₀ x₀ := by
  subst hα; rfl

/-- Dynamic-programming splitting of `discountedCost lam (threeThermRunningCost ...)` at any
pre-switch horizon `0 ≤ δ ≤ firstExitIci (-ε i₀) (branchTraj (f i₀) (hf i₀) α hα x₀)`. -/
theorem threeThermRunningCost_discountedCost_split_of_le_firstExit
    {lam δ : ℝ} {ε : Fin 3 → ℝ} {f ℓ : Fin 3 → ℝ → A → ℝ}
    (hlam : 0 < lam) (hε : ∀ i, 0 < ε i)
    (hf : ∀ i, IsBranchDynamics (f i)) (hℓ : ∀ i, IsBranchCost (ℓ i))
    (hδ : 0 ≤ δ) (α : ℝ → A) (hα : Measurable α) (i₀ : Fin 3) (x₀ : ℝ)
    (hle : (δ : WithTop ℝ) ≤ firstExitIci (-ε i₀) (branchTraj (f i₀) (hf i₀) α hα x₀)) :
    discountedCost lam (threeThermRunningCost ε f ℓ hf α hα i₀ x₀) =
      (∫ t in (0 : ℝ)..δ,
        Real.exp (-lam * t) * ℓ i₀ (branchTraj (f i₀) (hf i₀) α hα x₀ t) (α t)) +
      Real.exp (-lam * δ) * discountedCost lam
        (threeThermRunningCost ε f ℓ hf (shiftControl δ α) (measurable_shiftControl δ hα)
          i₀ (branchTraj (f i₀) (hf i₀) α hα x₀ δ)) := by
  set y₀ := branchTraj (f i₀) (hf i₀) α hα x₀
  set α' := shiftControl δ α
  have hα' : Measurable α' := measurable_shiftControl δ hα
  set y' := branchTraj (f i₀) (hf i₀) α' hα' (y₀ δ)
  have hy_add : ∀ s ≥ 0, y₀ (δ + s) = y' s := fun s hs ↦ branchTraj_add (hf i₀) hα x₀ hδ hs
  have hτ_eq : firstExitIci (-ε i₀) y₀ = (δ : WithTop ℝ) + firstExitIci (-ε i₀) y' := by
    rw [firstExitIci_eq_add_of_le hδ hle]
    congr 1; rw [firstExitIci_def, firstExitIci_def]
    congr 2; ext s; exact and_congr_right fun hs ↦ by rw [hy_add s hs]
  have hsp₁ := threeThermRunningCost_discountedCost_split hlam hε f ℓ hf hℓ α hα i₀ x₀
  have hsp₂ := threeThermRunningCost_discountedCost_split hlam hε f ℓ hf hℓ α' hα' i₀ (y₀ δ)
  rw [threeThermEpoch_one] at hsp₁ hsp₂
  dsimp only at hsp₁ hsp₂
  cases hτ : firstExitIci (-ε i₀) y₀ with
  | top =>
    have hτ' : firstExitIci (-ε i₀) y' = ⊤ := by
      rw [hτ] at hτ_eq
      cases hx' : firstExitIci (-ε i₀) y' with
      | top => rfl
      | coe S =>
        rw [hx', ← WithTop.coe_add] at hτ_eq
        exact absurd hτ_eq WithTop.top_ne_coe
    change _ = match firstExitIci (-ε i₀) y₀ with | ⊤ => _ | (T : ℝ) => _ at hsp₁
    change _ = match firstExitIci (-ε i₀) y' with | ⊤ => _ | (T : ℝ) => _ at hsp₂
    simp only [hτ] at hsp₁; simp only [hτ'] at hsp₂
    rw [hsp₁, hsp₂,
      discountedCost_split hδ (integrableOn_exp_branchCost'' hlam (hf i₀) (hℓ i₀) hα x₀)]
    congr 1; congr 1
    rw [discountedCost_def, discountedCost_def]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    simp only [y₀, α', branchTraj_add (hf i₀) hα x₀ hδ hs.le, shiftControl_apply]
  | coe T =>
    have hτ_coe : (T : WithTop ℝ) = (δ : WithTop ℝ) + firstExitIci (-ε i₀) y' := by rwa [← hτ]
    cases hτ' : firstExitIci (-ε i₀) y' with
    | top =>
      rw [hτ', WithTop.add_top] at hτ_coe
      exact absurd hτ_coe WithTop.coe_ne_top
    | coe S =>
      have hS0 : 0 ≤ S := WithTop.coe_le_coe.mp (hτ' ▸ zero_le_firstExitIci _ _)
      rw [hτ', ← WithTop.coe_add, WithTop.coe_eq_coe] at hτ_coe
      change _ = match firstExitIci (-ε i₀) y₀ with | ⊤ => _ | (T : ℝ) => _ at hsp₁
      change _ = match firstExitIci (-ε i₀) y' with | ⊤ => _ | (T : ℝ) => _ at hsp₂
      simp only [hτ] at hsp₁; simp only [hτ'] at hsp₂
      rw [hsp₁, hsp₂]
      have hT_ge : δ ≤ T := by linarith
      have hi₁ := intervalIntegrable_exp_branchCost'' hlam (hf i₀) (hℓ i₀) hα x₀ le_rfl hδ
      have hi₂ := intervalIntegrable_exp_branchCost'' hlam (hf i₀) (hℓ i₀) hα x₀ hδ hT_ge
      have hshift_int :
          (∫ t in δ..T, Real.exp (-lam * t) * ℓ i₀ (y₀ t) (α t)) =
            Real.exp (-lam * δ) *
              ∫ s in (0 : ℝ)..S, Real.exp (-lam * s) * ℓ i₀ (y' s) (α' s) := by
        have hcomp := (intervalIntegral.integral_comp_add_left
          (fun t ↦ Real.exp (-lam * t) * ℓ i₀ (y₀ t) (α t)) δ (a := 0) (b := S)).symm
        rw [add_zero, ← hτ_coe] at hcomp
        rw [hcomp, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le hS0] at hs
        rw [hy_add s hs.1, show α' s = α (δ + s) from shiftControl_apply δ α s,
          show -lam * (δ + s) = -lam * δ + -lam * s by ring, Real.exp_add]
        ring
      have hadj := intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂
      have hexp_eq : Real.exp (-lam * T) = Real.exp (-lam * δ) * Real.exp (-lam * S) := by
        rw [hτ_coe, show -lam * (δ + S) = -lam * δ + -lam * S by ring, Real.exp_add]
      have htail_eq :
          threeThermRunningCost ε f ℓ hf (shiftControl S α') (measurable_shiftControl S hα')
              (i₀ + 1) (ε (i₀ + 1)) =
            threeThermRunningCost ε f ℓ hf (shiftControl T α) (measurable_shiftControl T hα)
              (i₀ + 1) (ε (i₀ + 1)) :=
        threeThermRunningCost_congr_control (measurable_shiftControl S hα')
          (measurable_shiftControl T hα)
          ((shiftControl_shiftControl δ S α).trans (by rw [← hτ_coe])) (i₀ + 1) (ε (i₀ + 1))
      rw [htail_eq, ← hadj, hshift_int, hexp_eq]
      ring

/-- Nonnegativity of `threeThermostatVal` for all initial branches and states. -/
theorem threeThermostatVal_nonneg {lam : ℝ} {ε : Fin 3 → ℝ} {f ℓ : Fin 3 → ℝ → A → ℝ}
    (hf : ∀ i, IsBranchDynamics (f i)) (hℓ : ∀ i, IsBranchCost (ℓ i))
    {i₀ : Fin 3} {x₀ : ℝ} :
    0 ≤ threeThermostatVal lam ε f ℓ hf i₀ x₀ := by
  rw [threeThermostatVal_def]
  refine Real.sInf_nonneg ?_
  rintro _ ⟨α, hα, rfl⟩
  exact discountedCost_nonneg fun _ _ ↦ by rw [threeThermRunningCost_def]; exact (hℓ _).nonneg _ _

/-- Upper bound on `threeThermostatVal` by the discounted cost of any measurable control. -/
theorem threeThermostatVal_le_of_control {lam : ℝ} {ε : Fin 3 → ℝ} {f ℓ : Fin 3 → ℝ → A → ℝ}
    (hf : ∀ i, IsBranchDynamics (f i)) (hℓ : ∀ i, IsBranchCost (ℓ i))
    (α : ℝ → A) (hα : Measurable α) (i₀ : Fin 3) (x₀ : ℝ) :
    threeThermostatVal lam ε f ℓ hf i₀ x₀ ≤
      discountedCost lam (threeThermRunningCost ε f ℓ hf α hα i₀ x₀) := by
  rw [threeThermostatVal_def]
  refine csInf_le ⟨0, ?_⟩ ⟨α, hα, rfl⟩
  rintro _ ⟨β, hβ, rfl⟩
  exact discountedCost_nonneg fun _ _ ↦ by rw [threeThermRunningCost_def]; exact (hℓ _).nonneg _ _

/-- Uniform upper bound `M / lam` on `threeThermostatVal` under `ℓ i x u ≤ M`. -/
theorem threeThermostatVal_le_div [Nonempty A] {lam M : ℝ} {ε : Fin 3 → ℝ}
    {f ℓ : Fin 3 → ℝ → A → ℝ} (hlam : 0 < lam) (hε : ∀ i, 0 < ε i)
    (hf : ∀ i, IsBranchDynamics (f i)) (hℓ : ∀ i, IsBranchCost (ℓ i))
    (hM : ∀ i x u, ℓ i x u ≤ M) {i₀ : Fin 3} {x₀ : ℝ} :
    threeThermostatVal lam ε f ℓ hf i₀ x₀ ≤ M / lam := by
  let u₀ : A := Classical.arbitrary A
  refine (threeThermostatVal_le_of_control hf hℓ (fun _ ↦ u₀) measurable_const i₀ x₀).trans ?_
  refine (le_abs_self _).trans (abs_discountedCost_le_div hlam ?_ fun t _ ↦ ?_)
  · exact (measurable_threeThermRunningCost hε f ℓ hf hℓ (fun _ ↦ u₀) measurable_const
      i₀ x₀).aestronglyMeasurable
  · rw [threeThermRunningCost_def, abs_of_nonneg ((hℓ _).nonneg _ _)]
    exact hM _ _ _

/-- Uniform boundedness of `threeThermostatVal ... i` on `Set.Ici (-ε i)`. -/
theorem isBoundedOn_threeThermostatVal {lam : ℝ} {ε : Fin 3 → ℝ}
    {f ℓ : Fin 3 → ℝ → A → ℝ} (hlam : 0 < lam) (hε : ∀ i, 0 < ε i)
    (hf : ∀ i, IsBranchDynamics (f i)) (hℓ : ∀ i, IsBranchCost (ℓ i)) (i : Fin 3) :
    IsBoundedOn (Set.Ici (-ε i)) (threeThermostatVal lam ε f ℓ hf i) := by
  rcases isEmpty_or_nonempty A with hE | _
  · refine isBoundedOn_iff.mpr ⟨0, le_rfl, fun x _ ↦ ?_⟩
    have hemp : {J : ℝ | ∃ (α : ℝ → A) (hα : Measurable α),
        J = discountedCost lam (threeThermRunningCost ε f ℓ hf α hα i x)} = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ ⟨α, _, _⟩ ↦ hE.false (α 0)
    rw [threeThermostatVal_def, hemp, Real.sInf_empty, abs_zero]
  · rcases exists_uniform_cost_bound hℓ with ⟨M, hM0, hM⟩
    refine isBoundedOn_iff.mpr ⟨M / lam, div_nonneg hM0 hlam.le, fun x _ ↦ ?_⟩
    rw [abs_of_nonneg (threeThermostatVal_nonneg hf hℓ)]
    exact threeThermostatVal_le_div hlam hε hf hℓ hM

private def threeDeltaMin (ε : Fin 3 → ℝ)
    (f : Fin 3 → ℝ → A → ℝ) (hf : ∀ i, IsBranchDynamics (f i)) : ℝ :=
  2 * min3 ε / max3 (fun i ↦ (hf i).bound)

omit [MeasurableSpace A] [OpensMeasurableSpace A] in
private lemma threeDeltaMin_pos {ε : Fin 3 → ℝ}
    (hε : ∀ i, 0 < ε i) {f : Fin 3 → ℝ → A → ℝ} (hf : ∀ i, IsBranchDynamics (f i)) :
    0 < threeDeltaMin ε f hf :=
  div_pos (mul_pos zero_lt_two (lt_min3 hε))
    (lt_of_lt_of_le (hf 0).bound_pos (le_max3 (fun i ↦ (hf i).bound) 0))

omit [MeasurableSpace A] [OpensMeasurableSpace A] in
private lemma threeDeltaMin_le {ε : Fin 3 → ℝ}
    (hε : ∀ i, 0 < ε i) (f : Fin 3 → ℝ → A → ℝ) (hf : ∀ i, IsBranchDynamics (f i)) (i : Fin 3) :
    threeDeltaMin ε f hf ≤ 2 * ε i / (hf i).bound := by
  have hden := le_max3 (fun j ↦ (hf j).bound) i
  have hmax : 0 < max3 (fun j ↦ (hf j).bound) := lt_of_lt_of_le (hf i).bound_pos hden
  exact (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (min3_le ε i) zero_le_two) hmax.le).trans
    (div_le_div_of_nonneg_left (mul_nonneg zero_le_two (hε i).le) (hf i).bound_pos hden)

private lemma threeDeltaMin_le_firstExit {ε : Fin 3 → ℝ} (hε : ∀ i, 0 < ε i)
    {f : Fin 3 → ℝ → A → ℝ} (hf : ∀ i, IsBranchDynamics (f i))
    (α : ℝ → A) (hα : Measurable α) (i : Fin 3) :
    (threeDeltaMin ε f hf : WithTop ℝ) ≤
      firstExitIci (-ε i) (branchTraj (f i) (hf i) α hα (ε i)) := by
  have hd := div_le_firstExitIci_of_lipschitz (a := -ε i) (M := (hf i).bound)
    (y := branchTraj (f i) (hf i) α hα (ε i)) (hf i).bound_pos fun t ht ↦ by
      simpa only [branchTraj_zero, sub_zero, abs_of_nonneg ht] using
        abs_branchTraj_sub_le (hf i) hα (ε i) (hf i).abs_le_bound ht le_rfl
  rw [branchTraj_zero, show ε i - -ε i = 2 * ε i by ring] at hd
  exact (WithTop.coe_le_coe.mpr (threeDeltaMin_le hε f hf i)).trans hd

private lemma abs_exitValIci_sub_le_exp_delta [Nonempty A] {lam : ℝ} {ε : Fin 3 → ℝ}
    {f ℓ : Fin 3 → ℝ → A → ℝ} (hlam : 0 < lam) (hε : ∀ i, 0 < ε i)
    (hf : ∀ i, IsBranchDynamics (f i)) (hℓ : ∀ i, IsBranchCost (ℓ i))
    (i : Fin 3) (d₁ d₂ : ℝ) :
    |exitValIci lam (f i) (ℓ i) (hf i) (-ε i) d₁ (ε i) -
      exitValIci lam (f i) (ℓ i) (hf i) (-ε i) d₂ (ε i)| ≤
        Real.exp (-lam * threeDeltaMin ε f hf) * |d₁ - d₂| := by
  set q := Real.exp (-lam * threeDeltaMin ε f hf)
  have h1 : ∀ h₁ h₂ : ℝ,
      exitValIci lam (f i) (ℓ i) (hf i) (-ε i) h₁ (ε i) -
        exitValIci lam (f i) (ℓ i) (hf i) (-ε i) h₂ (ε i) ≤ q * |h₁ - h₂| := by
    intro h₁ h₂
    suffices exitValIci lam (f i) (ℓ i) (hf i) (-ε i) h₁ (ε i) - q * |h₁ - h₂| ≤
        exitValIci lam (f i) (ℓ i) (hf i) (-ε i) h₂ (ε i) by linarith
    rw [exitValIci_def (g := h₂)]
    refine le_csInf ⟨_, fun _ ↦ Classical.arbitrary A, measurable_const, rfl⟩ ?_
    rintro _ ⟨α, hα, rfl⟩
    have hle := exitValIci_le_of_control (a := -ε i) (g := h₁) (x₀ := ε i)
      hlam (hf i) (hℓ i) α hα
    have hΔ := threeDeltaMin_le_firstExit hε hf α hα i
    cases hτ : firstExitIci (-ε i) (branchTraj (f i) (hf i) α hα (ε i)) with
    | top =>
      rw [hτ, exitCostFunctional_top] at hle; rw [exitCostFunctional_top]
      linarith [mul_nonneg (Real.exp_nonneg (-lam * threeDeltaMin ε f hf)) (abs_nonneg (h₁ - h₂))]
    | coe T =>
      rw [hτ, exitCostFunctional_coe] at hle; rw [exitCostFunctional_coe]
      have hT_ge : threeDeltaMin ε f hf ≤ T := WithTop.coe_le_coe.mp (hτ ▸ hΔ)
      have hexp : Real.exp (-lam * T) ≤ q := Real.exp_le_exp.mpr (by nlinarith)
      have hdiff : Real.exp (-lam * T) * (h₁ - h₂) ≤ q * |h₁ - h₂| :=
        (mul_le_mul_of_nonneg_left (le_abs_self _) (Real.exp_nonneg _)).trans
          (mul_le_mul_of_nonneg_right hexp (abs_nonneg _))
      linarith
  exact abs_le.mpr ⟨by have := h1 d₂ d₁; rw [abs_sub_comm] at this; linarith, h1 d₁ d₂⟩

private lemma branchTraj_congr_nonneg {f : ℝ → A → ℝ} (hf : IsBranchDynamics f)
    {α₁ α₂ : ℝ → A} (hα₁ : Measurable α₁) (hα₂ : Measurable α₂)
    (hα : ∀ t ≥ 0, α₁ t = α₂ t) (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    branchTraj f hf α₁ hα₁ x t = branchTraj f hf α₂ hα₂ x t :=
  branchTraj_congr hf hα₁ hα₂ x ht (fun r hr ↦ hα r hr.1) t ⟨ht, le_rfl⟩

private lemma firstExitIci_branchTraj_congr_nonneg {a : ℝ} {f : ℝ → A → ℝ}
    (hf : IsBranchDynamics f) {α₁ α₂ : ℝ → A} (hα₁ : Measurable α₁) (hα₂ : Measurable α₂)
    (hα : ∀ t ≥ 0, α₁ t = α₂ t) (x : ℝ) :
    firstExitIci a (branchTraj f hf α₁ hα₁ x) = firstExitIci a (branchTraj f hf α₂ hα₂ x) := by
  rw [firstExitIci_def, firstExitIci_def]; congr 2; ext s
  exact and_congr_right fun hs ↦ by rw [branchTraj_congr_nonneg hf hα₁ hα₂ hα x hs]

private lemma discountedCost_threeThermRunningCost_congr_nonneg {lam : ℝ} {ε : Fin 3 → ℝ}
    (hlam : 0 < lam) (hε : ∀ i, 0 < ε i) {f ℓ : Fin 3 → ℝ → A → ℝ}
    (hf : ∀ i, IsBranchDynamics (f i)) (hℓ : ∀ i, IsBranchCost (ℓ i))
    {α₁ α₂ : ℝ → A} (hα₁ : Measurable α₁) (hα₂ : Measurable α₂)
    (hα : ∀ t ≥ 0, α₁ t = α₂ t) (i₀ : Fin 3) (x₀ : ℝ) :
    discountedCost lam (threeThermRunningCost ε f ℓ hf α₁ hα₁ i₀ x₀) =
      discountedCost lam (threeThermRunningCost ε f ℓ hf α₂ hα₂ i₀ x₀) := by
  let J (β : ℝ → A) (hβ : Measurable β) (j : Fin 3) (z : ℝ) : ℝ :=
    discountedCost lam (threeThermRunningCost ε f ℓ hf β hβ j z)
  rcases exists_uniform_cost_bound hℓ with ⟨M, hM0, hM⟩
  set Δmin := threeDeltaMin ε f hf
  have hΔmin : 0 < Δmin := threeDeltaMin_pos hε hf
  set q := Real.exp (-lam * Δmin)
  have hq_lt : q < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hstep : ∀ (C : ℝ), 0 ≤ C →
      (∀ (β₁ β₂ : ℝ → A) (hβ₁ : Measurable β₁) (hβ₂ : Measurable β₂),
        (∀ t ≥ 0, β₁ t = β₂ t) → ∀ j, |J β₁ hβ₁ j (ε j) - J β₂ hβ₂ j (ε j)| ≤ C) →
      ∀ (β₁ β₂ : ℝ → A) (hβ₁ : Measurable β₁) (hβ₂ : Measurable β₂),
        (∀ t ≥ 0, β₁ t = β₂ t) → ∀ i x,
          |J β₁ hβ₁ i x - J β₂ hβ₂ i x| ≤ if x = ε i then q * C else C := by
    intro C hC hIH β₁ β₂ hβ₁ hβ₂ hβ i x
    have hsp₁ := threeThermRunningCost_discountedCost_split hlam hε f ℓ hf hℓ β₁ hβ₁ i x
    have hsp₂ := threeThermRunningCost_discountedCost_split hlam hε f ℓ hf hℓ β₂ hβ₂ i x
    rw [threeThermEpoch_one] at hsp₁ hsp₂
    have hτeq := firstExitIci_branchTraj_congr_nonneg (a := -ε i) (hf i) hβ₁ hβ₂ hβ x
    cases hτ : firstExitIci (-ε i) (branchTraj (f i) (hf i) β₁ hβ₁ x) with
    | top =>
      have hτ₂ : firstExitIci (-ε i) (branchTraj (f i) (hf i) β₂ hβ₂ x) = ⊤ := hτeq.symm.trans hτ
      change J β₁ hβ₁ i x = match firstExitIci (-ε i) (branchTraj (f i) (hf i) β₁ hβ₁ x) with
        | ⊤ => _ | (T : ℝ) => _ at hsp₁
      change J β₂ hβ₂ i x = match firstExitIci (-ε i) (branchTraj (f i) (hf i) β₂ hβ₂ x) with
        | ⊤ => _ | (T : ℝ) => _ at hsp₂
      simp only [hτ] at hsp₁; simp only [hτ₂] at hsp₂
      have heq : discountedCost lam (fun t ↦ ℓ i (branchTraj (f i) (hf i) β₁ hβ₁ x t) (β₁ t)) =
          discountedCost lam (fun t ↦ ℓ i (branchTraj (f i) (hf i) β₂ hβ₂ x t) (β₂ t)) := by
        rw [discountedCost_def, discountedCost_def]
        exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
          rw [branchTraj_congr_nonneg (hf i) hβ₁ hβ₂ hβ x ht.le, hβ t ht.le]
      rw [hsp₁, hsp₂, heq, sub_self, abs_zero]; split_ifs <;> positivity
    | coe T =>
      have hτ₂ : firstExitIci (-ε i) (branchTraj (f i) (hf i) β₂ hβ₂ x) = (T : WithTop ℝ) :=
        hτeq.symm.trans hτ
      have hT0 : 0 ≤ T := WithTop.coe_le_coe.mp (hτ ▸ zero_le_firstExitIci _ _)
      change J β₁ hβ₁ i x = match firstExitIci (-ε i) (branchTraj (f i) (hf i) β₁ hβ₁ x) with
        | ⊤ => _ | (T : ℝ) => _ at hsp₁
      change J β₂ hβ₂ i x = match firstExitIci (-ε i) (branchTraj (f i) (hf i) β₂ hβ₂ x) with
        | ⊤ => _ | (T : ℝ) => _ at hsp₂
      simp only [hτ] at hsp₁; simp only [hτ₂] at hsp₂
      have hint : (∫ t in (0 : ℝ)..T, Real.exp (-lam * t) *
          ℓ i (branchTraj (f i) (hf i) β₁ hβ₁ x t) (β₁ t)) =
          ∫ t in (0 : ℝ)..T, Real.exp (-lam * t) *
            ℓ i (branchTraj (f i) (hf i) β₂ hβ₂ x t) (β₂ t) :=
        intervalIntegral.integral_congr fun t ht ↦ by
          rw [uIcc_of_le hT0] at ht
          rw [branchTraj_congr_nonneg (hf i) hβ₁ hβ₂ hβ x ht.1, hβ t ht.1]
      rw [hsp₁, hsp₂, hint, add_sub_add_left_eq_sub, ← mul_sub, abs_mul,
        abs_of_nonneg (Real.exp_nonneg _)]
      have htail := hIH (shiftControl T β₁) (shiftControl T β₂) (measurable_shiftControl T hβ₁)
        (measurable_shiftControl T hβ₂)
        (fun t ht ↦ by simp only [shiftControl_apply]; exact hβ (T + t) (add_nonneg hT0 ht)) (i + 1)
      refine (mul_le_mul_of_nonneg_left htail (Real.exp_nonneg _)).trans ?_
      split_ifs with hxe
      · subst hxe
        have hT_ge : Δmin ≤ T :=
          WithTop.coe_le_coe.mp (hτ ▸ threeDeltaMin_le_firstExit hε hf β₁ hβ₁ i)
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) hC
      · exact mul_le_of_le_one_left hC (Real.exp_le_one_iff.mpr (by nlinarith : -lam * T ≤ 0))
  have hbd : ∀ (β : ℝ → A) (hβ : Measurable β) j, 0 ≤ J β hβ j (ε j) ∧ J β hβ j (ε j) ≤ M / lam :=
    fun β hβ j ↦ ⟨discountedCost_nonneg fun _ _ ↦ by
        rw [threeThermRunningCost_def]; exact (hℓ _).nonneg _ _,
      (le_abs_self _).trans (abs_discountedCost_le_div hlam
        (measurable_threeThermRunningCost hε f ℓ hf hℓ β hβ j (ε j)).aestronglyMeasurable
        fun t _ ↦ by
          rw [threeThermRunningCost_def, abs_of_nonneg ((hℓ _).nonneg _ _)]; exact hM _ _ _)⟩
  have hind : ∀ (n : ℕ) (β₁ β₂ : ℝ → A) (hβ₁ : Measurable β₁) (hβ₂ : Measurable β₂),
      (∀ t ≥ 0, β₁ t = β₂ t) → ∀ j, |J β₁ hβ₁ j (ε j) - J β₂ hβ₂ j (ε j)| ≤ q ^ n * (M / lam) := by
    intro n; induction n with
    | zero =>
      intro β₁ β₂ hβ₁ hβ₂ _ j; rw [pow_zero, one_mul, abs_le]
      exact ⟨by linarith [hbd β₁ hβ₁ j, hbd β₂ hβ₂ j], by linarith [hbd β₁ hβ₁ j, hbd β₂ hβ₂ j]⟩
    | succ m ih =>
      intro β₁ β₂ hβ₁ hβ₂ hβ j
      simpa only [↓reduceIte, pow_succ', mul_assoc] using
        hstep (q ^ m * (M / lam)) (by positivity) ih β₁ β₂ hβ₁ hβ₂ hβ j (ε j)
  have hzero : ∀ (β₁ β₂ : ℝ → A) (hβ₁ : Measurable β₁) (hβ₂ : Measurable β₂),
      (∀ t ≥ 0, β₁ t = β₂ t) → ∀ j, |J β₁ hβ₁ j (ε j) - J β₂ hβ₂ j (ε j)| ≤ 0 := by
    intro β₁ β₂ hβ₁ hβ₂ hβ j
    have htend : Tendsto (fun n : ℕ ↦ q ^ n * (M / lam)) atTop (𝓝 0) := by
      have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_nonneg _) hq_lt).mul_const
        (M / lam)
      rwa [zero_mul] at h
    exact ge_of_tendsto htend (Eventually.of_forall fun n ↦ hind n β₁ β₂ hβ₁ hβ₂ hβ j)
  have hfin := hstep 0 le_rfl hzero α₁ α₂ hα₁ hα₂ hα i₀ x₀
  simp only [mul_zero, ite_self] at hfin
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hfin)

private lemma firstExitIci_glueControl_eq_of_eq_coe {a T δ x : ℝ} {f : ℝ → A → ℝ}
    (hf : IsBranchDynamics f) {α β : ℝ → A} (hα : Measurable α) (hβ : Measurable β)
    (hT : firstExitIci a (branchTraj f hf α hα x) = (T : WithTop ℝ)) (hδ : 0 < δ) :
    firstExitIci a (branchTraj f hf (glueControl (T + δ) α β)
      (measurable_glueControl (T + δ) hα hβ) x) = (T : WithTop ℝ) := by
  let y := branchTraj f hf α hα x
  let w := branchTraj f hf (glueControl (T + δ) α β) (measurable_glueControl (T + δ) hα hβ) x
  have hge : (T : WithTop ℝ) ≤ firstExitIci a w := by
    rw [coe_le_firstExitIci_iff_Ico]; intro r hr
    rw [show w r = y r from branchTraj_glueControl_of_le hf hα hβ x hr.1 (by linarith [hr.2])]
    exact coe_le_firstExitIci_iff_Ico.mp hT.symm.le r hr
  refine le_antisymm ?_ hge
  by_contra! hlt
  have hstep : ∀ s : ℝ, T < s → s ≤ T + δ → ¬ (s : WithTop ℝ) ≤ firstExitIci a w := by
    intro s hsT hsδ hle_w
    have hle_y : (s : WithTop ℝ) ≤ firstExitIci a y := by
      rw [coe_le_firstExitIci_iff_Ico]; intro r hr
      change a ≤ branchTraj f hf α hα x r
      rw [← branchTraj_glueControl_of_le hf hα hβ x hr.1 (hr.2.le.trans hsδ)]
      exact coe_le_firstExitIci_iff_Ico.mp hle_w r hr
    rw [hT, WithTop.coe_le_coe] at hle_y
    linarith
  cases hw : firstExitIci a w with
  | top => exact hstep (T + δ) (by linarith) le_rfl (by rw [hw]; exact le_top)
  | coe S =>
    rw [hw, WithTop.coe_lt_coe] at hlt
    exact hstep (min S (T + δ)) (lt_min hlt (by linarith)) (min_le_right _ _)
      (by rw [hw, WithTop.coe_le_coe]; exact min_le_left _ _)

private lemma threeThermostatVal_le_exit_step {lam R k : ℝ} {ε : Fin 3 → ℝ}
    {f ℓ : Fin 3 → ℝ → A → ℝ} {gstar : Fin 3 → ℝ}
    (hlam : 0 < lam) (hε : ∀ i, 0 < ε i)
    (hf : ∀ i, IsBranchDynamics (f i)) (hℓ : ∀ i, IsBranchCost (ℓ i))
    (hctrl : ∀ i, IsControllableAt (f i) (-ε i))
    (hg_fix : ∀ i, exitValIci lam (f i) (ℓ i) (hf i) (-ε i) (gstar (i + 1)) (ε i) = gstar i)
    (hR : 0 ≤ R) (hk0 : 0 ≤ k)
    (hrem : ∀ j : Fin 3, ∀ z ≥ 0,
      threeThermostatVal lam ε f ℓ hf j z ≤
        exitValIci lam (f j) (ℓ j) (hf j) (-ε j) (gstar (j + 1)) z + R)
    {i : Fin 3} {x : ℝ}
    (hexp : ∀ (α : ℝ → A) (hα : Measurable α) (T : ℝ),
      firstExitIci (-ε i) (branchTraj (f i) (hf i) α hα x) = (T : WithTop ℝ) →
        Real.exp (-lam * T) ≤ k) :
    threeThermostatVal lam ε f ℓ hf i x ≤
      exitValIci lam (f i) (ℓ i) (hf i) (-ε i) (gstar (i + 1)) x + k * R := by
  have _ : Nonempty A := (hctrl 0).nonempty
  set V := threeThermostatVal lam ε f ℓ hf
  let U : Fin 3 → ℝ → ℝ := fun j z ↦
    exitValIci lam (f j) (ℓ j) (hf j) (-ε j) (gstar (j + 1)) z
  rcases exists_uniform_cost_bound hℓ with ⟨M, hM0, hM⟩
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  set η' := η / 4
  have hη' : 0 < η' := by positivity
  have hneU : {J : ℝ | ∃ (α : ℝ → A) (hα : Measurable α),
      J = exitCostFunctional lam (fun t ↦ ℓ i (branchTraj (f i) (hf i) α hα x t) (α t))
        (gstar (i + 1)) (firstExitIci (-ε i) (branchTraj (f i) (hf i) α hα x))}.Nonempty :=
    ⟨_, fun _ ↦ Classical.arbitrary A, measurable_const, rfl⟩
  have hltU : exitValIci lam (f i) (ℓ i) (hf i) (-ε i) (gstar (i + 1)) x < U i x + η' :=
    lt_add_of_pos_right _ hη'
  rw [exitValIci_def] at hltU
  rcases exists_lt_of_csInf_lt hneU hltU with ⟨_, ⟨α, hα, rfl⟩, hJα⟩
  set y := branchTraj (f i) (hf i) α hα x
  cases hτ : firstExitIci (-ε i) y with
  | top =>
    have hsp := threeThermRunningCost_discountedCost_split hlam hε f ℓ hf hℓ α hα i x
    rw [threeThermEpoch_one] at hsp
    change _ = match firstExitIci (-ε i) y with | ⊤ => _ | (T : ℝ) => _ at hsp
    simp only [hτ] at hsp hJα
    rw [exitCostFunctional_top] at hJα
    have hVle := threeThermostatVal_le_of_control (lam := lam) (ε := ε) hf hℓ α hα i x
    rw [hsp] at hVle
    have hmul_nn : 0 ≤ k * R := mul_nonneg hk0 hR
    dsimp only [V, U, y, η'] at hJα ⊢
    linarith
  | coe T =>
    have hT0 : 0 ≤ T := WithTop.coe_le_coe.mp (hτ ▸ zero_le_firstExitIci (-ε i) y)
    have hTk : Real.exp (-lam * T) ≤ k := hexp α hα T hτ
    have hT1 : Real.exp (-lam * T) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hUcont := continuousOn_exitValIci (lam := lam) (a := -ε (i + 1)) (g := gstar (i + 1 + 1))
      hlam (hf (i + 1)) (hℓ (i + 1)) (hctrl (i + 1))
    rcases Metric.continuousOn_iff.mp hUcont (ε (i + 1))
        (show -ε (i + 1) ≤ ε (i + 1) by linarith [hε (i + 1)]) η' hη' with ⟨δc, hδc, hball⟩
    set δ := min (ε (i + 1) / (hf (i + 1)).bound)
      (min (η' / (M + 1)) (δc / ((hf (i + 1)).bound + 1)))
    have hδ : 0 < δ := lt_min (div_pos (hε (i + 1)) (hf (i + 1)).bound_pos)
      (lt_min (div_pos hη' (by linarith)) (div_pos hδc (by linarith [(hf (i + 1)).bound_pos])))
    have hBδ_le : (hf (i + 1)).bound * δ ≤ ε (i + 1) := by
      have h1 : δ * (hf (i + 1)).bound ≤ ε (i + 1) :=
        (le_div_iff₀ (hf (i + 1)).bound_pos).mp (min_le_left _ _)
      linarith
    have hδM : δ * M ≤ η' := by
      have h1 : δ * (M + 1) ≤ η' :=
        (le_div_iff₀ (by linarith : 0 < M + 1)).mp ((min_le_right _ _).trans (min_le_left _ _))
      nlinarith
    have hBδ_lt : (hf (i + 1)).bound * δ < δc := by
      have h1 : δ * ((hf (i + 1)).bound + 1) ≤ δc :=
        (le_div_iff₀ (by linarith [(hf (i + 1)).bound_pos])).mp
          ((min_le_right _ _).trans (min_le_right _ _))
      nlinarith
    set z₀ := branchTraj (f (i + 1)) (hf (i + 1)) (shiftControl T α)
      (measurable_shiftControl T hα) (ε (i + 1))
    have hz₀_dist : ∀ s ∈ Icc 0 δ, |z₀ s - ε (i + 1)| ≤ (hf (i + 1)).bound * s := fun s hs ↦ by
      simpa only [z₀, branchTraj_zero, sub_zero, abs_of_nonneg hs.1] using
        abs_branchTraj_sub_le (hf (i + 1)) (measurable_shiftControl T hα) (ε (i + 1))
          (hf (i + 1)).abs_le_bound hs.1 le_rfl
    have hz₀_nonneg : ∀ s ∈ Icc 0 δ, 0 ≤ z₀ s := fun s hs ↦ by
      have h1 := (abs_le.mp (hz₀_dist s hs)).1
      have h2 := mul_le_mul_of_nonneg_left hs.2 (hf (i + 1)).bound_pos.le
      linarith
    have hz₀_close : U (i + 1) (z₀ δ) ≤ gstar (i + 1) + η' := by
      have hdist : dist (z₀ δ) (ε (i + 1)) < δc := by
        rw [Real.dist_eq]; exact (hz₀_dist δ ⟨hδ.le, le_rfl⟩).trans_lt hBδ_lt
      have hb := hball (z₀ δ)
        (show -ε (i + 1) ≤ z₀ δ by linarith [hz₀_nonneg δ ⟨hδ.le, le_rfl⟩, hε (i + 1)]) hdist
      rw [Real.dist_eq] at hb
      have hUe : exitValIci lam (f (i + 1)) (ℓ (i + 1)) (hf (i + 1)) (-ε (i + 1))
          (gstar (i + 1 + 1)) (ε (i + 1)) = gstar (i + 1) := hg_fix (i + 1)
      dsimp only [U] at hb ⊢; rw [hUe] at hb; linarith [(abs_lt.mp hb).2]
    have hneV : {J : ℝ | ∃ (β : ℝ → A) (hβ : Measurable β),
        J = discountedCost lam (threeThermRunningCost ε f ℓ hf β hβ (i + 1) (z₀ δ))}.Nonempty :=
      ⟨_, fun _ ↦ Classical.arbitrary A, measurable_const, rfl⟩
    have hltV : threeThermostatVal lam ε f ℓ hf (i + 1) (z₀ δ) < V (i + 1) (z₀ δ) + η' :=
      lt_add_of_pos_right _ hη'
    rw [threeThermostatVal_def] at hltV
    rcases exists_lt_of_csInf_lt hneV hltV with ⟨_, ⟨β, hβ, rfl⟩, hJβ⟩
    let γ := glueControl (T + δ) α β
    have hγ : Measurable γ := measurable_glueControl (T + δ) hα hβ
    set w := branchTraj (f i) (hf i) γ hγ x
    have hτw : firstExitIci (-ε i) w = (T : WithTop ℝ) :=
      firstExitIci_glueControl_eq_of_eq_coe (hf i) hα hβ hτ hδ
    have hsp_γ := threeThermRunningCost_discountedCost_split hlam hε f ℓ hf hℓ γ hγ i x
    rw [threeThermEpoch_one] at hsp_γ
    change _ = match firstExitIci (-ε i) w with | ⊤ => _ | (T' : ℝ) => _ at hsp_γ
    simp only [hτw] at hsp_γ
    have hint_eq : (∫ t in (0 : ℝ)..T, Real.exp (-lam * t) * ℓ i (w t) (γ t)) =
        ∫ t in (0 : ℝ)..T, Real.exp (-lam * t) * ℓ i (y t) (α t) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hT0] at ht
      rw [show w t = y t from branchTraj_glueControl_of_le (hf i) hα hβ x ht.1 (by linarith [ht.2]),
        show γ t = α t from glueControl_of_lt (T + δ) α β (by linarith [ht.2])]
    set z := branchTraj (f (i + 1)) (hf (i + 1)) (shiftControl T γ)
      (measurable_shiftControl T hγ) (ε (i + 1))
    have hz_eq : ∀ s ∈ Icc 0 δ, z s = z₀ s :=
      branchTraj_congr_Ico (hf (i + 1)) (measurable_shiftControl T hγ)
        (measurable_shiftControl T hα) (ε (i + 1)) hδ.le fun s hs ↦ by
          rw [shiftControl_apply, shiftControl_apply]
          exact glueControl_of_lt (T + δ) α β (by linarith [hs.2])
    have hδ_le_ex : (δ : WithTop ℝ) ≤ firstExitIci (-ε (i + 1)) z := by
      rw [coe_le_firstExitIci_iff_Ico]; intro s hs
      rw [hz_eq s (Ico_subset_Icc_self hs)]
      linarith [hz₀_nonneg s (Ico_subset_Icc_self hs), hε (i + 1)]
    have hsp_δ := threeThermRunningCost_discountedCost_split_of_le_firstExit hlam hε hf hℓ hδ.le
      (shiftControl T γ) (measurable_shiftControl T hγ) (i + 1) (ε (i + 1)) hδ_le_ex
    have hI_δ : (∫ s in (0 : ℝ)..δ, Real.exp (-lam * s) *
        ℓ (i + 1) (z s) (shiftControl T γ s)) ≤ δ * M := by
      have hi := intervalIntegrable_exp_branchCost'' hlam (hf (i + 1)) (hℓ (i + 1))
        (measurable_shiftControl T hγ) (ε (i + 1)) le_rfl hδ.le
      have hle := intervalIntegral.integral_mono_on hδ.le hi intervalIntegrable_const fun s hs ↦
        (mul_le_of_le_one_left ((hℓ (i + 1)).nonneg _ _)
          (Real.exp_le_one_iff.mpr (by nlinarith [hs.1]))).trans (hM _ _ _)
      simpa [intervalIntegral.integral_const, smul_eq_mul] using hle
    have htail_β : discountedCost lam (threeThermRunningCost ε f ℓ hf
        (shiftControl δ (shiftControl T γ))
        (measurable_shiftControl δ (measurable_shiftControl T hγ)) (i + 1) (z δ)) =
        discountedCost lam (threeThermRunningCost ε f ℓ hf β hβ (i + 1) (z₀ δ)) := by
      rw [hz_eq δ ⟨hδ.le, le_rfl⟩]
      exact discountedCost_threeThermRunningCost_congr_nonneg hlam hε hf hℓ _ hβ
        (fun s hs ↦ by
          rw [shiftControl_shiftControl]; exact shiftControl_glueControl_of_nonneg _ _ _ hs)
        (i + 1) (z₀ δ)
    have hδ1 : Real.exp (-lam * δ) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hβ_nn : 0 ≤ discountedCost lam (threeThermRunningCost ε f ℓ hf β hβ (i + 1) (z₀ δ)) :=
      discountedCost_nonneg fun _ _ ↦ by rw [threeThermRunningCost_def]; exact (hℓ _).nonneg _ _
    have htail_bound : discountedCost lam (threeThermRunningCost ε f ℓ hf
        (shiftControl T γ) (measurable_shiftControl T hγ) (i + 1) (ε (i + 1))) ≤
        gstar (i + 1) + R + 3 * η' := by
      have hrem_z := hrem (i + 1) (z₀ δ) (hz₀_nonneg δ ⟨hδ.le, le_rfl⟩)
      have hmul := mul_le_of_le_one_left hβ_nn hδ1
      rw [hsp_δ, htail_β]
      dsimp only [V, U] at hrem_z hJβ hz₀_close
      linarith
    have hVle := threeThermostatVal_le_of_control (lam := lam) (ε := ε) hf hℓ γ hγ i x
    rw [hsp_γ, hint_eq] at hVle
    rw [hτ, exitCostFunctional_coe] at hJα
    have hmul_T := mul_le_mul_of_nonneg_left htail_bound (Real.exp_nonneg (-lam * T))
    rw [mul_add, mul_add] at hmul_T
    have hmul_R : Real.exp (-lam * T) * R ≤ k * R := mul_le_mul_of_nonneg_right hTk hR
    have hmul_η : Real.exp (-lam * T) * (3 * η') ≤ 3 * η' :=
      mul_le_of_le_one_left (by positivity) hT1
    dsimp only [V, U, y, η'] at hVle hJα hmul_T hmul_η ⊢
    linarith

/-- **Coupled exit-time characterization of `threeThermostatVal`**: for every branch `i : Fin 3`
and every `x ≥ -ε i`, `threeThermostatVal` equals the single-branch exit-time value function on
`[-ε i, ∞)` with boundary exit cost `threeThermostatVal ... (i + 1) (ε (i + 1))`. -/
theorem threeThermostatVal_eq_exitValIci {lam : ℝ} {ε : Fin 3 → ℝ} {f ℓ : Fin 3 → ℝ → A → ℝ}
    (hlam : 0 < lam) (hε : ∀ i, 0 < ε i)
    (hf : ∀ i, IsBranchDynamics (f i)) (hℓ : ∀ i, IsBranchCost (ℓ i))
    (hctrl : ∀ i, IsControllableAt (f i) (-ε i)) :
    ∀ i : Fin 3, ∀ x ≥ -ε i,
      threeThermostatVal lam ε f ℓ hf i x =
        exitValIci lam (f i) (ℓ i) (hf i) (-ε i)
          (threeThermostatVal lam ε f ℓ hf (i + 1) (ε (i + 1))) x := by
  have _ : Nonempty A := (hctrl 0).nonempty
  set V := threeThermostatVal lam ε f ℓ hf
  set Δmin := threeDeltaMin ε f hf
  have hΔmin : 0 < Δmin := threeDeltaMin_pos hε hf
  let q₂ : ℝ≥0 := ⟨Real.exp (-lam * Δmin), Real.exp_nonneg _⟩
  have hq₂_lt : q₂ < 1 := by
    rw [← NNReal.coe_lt_coe]; exact Real.exp_lt_one_iff.mpr (by nlinarith)
  let T : (Fin 3 → ℝ) → (Fin 3 → ℝ) :=
    fun g i ↦ exitValIci lam (f i) (ℓ i) (hf i) (-ε i) (g (i + 1)) (ε i)
  have hT_lip : LipschitzWith q₂ T := LipschitzWith.of_dist_le_mul fun g₁ g₂ ↦ by
    rw [dist_pi_le_iff (mul_nonneg q₂.coe_nonneg dist_nonneg)]
    intro i
    rw [Real.dist_eq]
    exact (abs_exitValIci_sub_le_exp_delta hlam hε hf hℓ i (g₁ (i + 1)) (g₂ (i + 1))).trans
      (mul_le_mul_of_nonneg_left (by rw [← Real.dist_eq]; exact dist_le_pi_dist g₁ g₂ (i + 1))
        q₂.coe_nonneg)
  have hT_contr : ContractingWith q₂ T := ⟨hq₂_lt, hT_lip⟩
  set gstar : Fin 3 → ℝ := hT_contr.fixedPoint T
  have hg_fix : ∀ i : Fin 3,
      exitValIci lam (f i) (ℓ i) (hf i) (-ε i) (gstar (i + 1)) (ε i) = gstar i :=
    fun i ↦ congrFun hT_contr.fixedPoint_isFixedPt i
  have hg_nn : ∀ i : Fin 3, 0 ≤ gstar i := by
    have hiter : ∀ n i, 0 ≤ (T^[n] 0) i := by
      intro n; induction n with
      | zero => intro i; simp
      | succ m ih =>
        intro i; rw [Function.iterate_succ_apply']
        exact exitValIci_nonneg (hf i) (hℓ i) (ih (i + 1))
    intro i
    exact ge_of_tendsto
      ((continuous_apply i).continuousAt.tendsto.comp (hT_contr.tendsto_iterate_fixedPoint 0))
      (Eventually.of_forall fun n ↦ hiter n i)
  let U : Fin 3 → ℝ → ℝ := fun i x ↦
    exitValIci lam (f i) (ℓ i) (hf i) (-ε i) (gstar (i + 1)) x
  have hstep_lo : ∀ (C : ℝ), 0 ≤ C → (∀ j, gstar j ≤ V j (ε j) + C) →
      ∀ (i : Fin 3) (x : ℝ), U i x ≤ V i x + if x = ε i then (q₂ : ℝ) * C else C := by
    intro C hC hIH i x
    set D := if x = ε i then (q₂ : ℝ) * C else C
    have hD0 : 0 ≤ D := by dsimp only [D]; split_ifs <;> positivity
    suffices U i x - D ≤ V i x by linarith
    rw [show V i x = threeThermostatVal lam ε f ℓ hf i x from rfl, threeThermostatVal_def]
    refine le_csInf ⟨_, fun _ ↦ Classical.arbitrary A, measurable_const, rfl⟩ ?_
    rintro _ ⟨α, hα, rfl⟩
    have hsp := threeThermRunningCost_discountedCost_split hlam hε f ℓ hf hℓ α hα i x
    rw [threeThermEpoch_one] at hsp
    have hUe := exitValIci_le_of_control (a := -ε i) (g := gstar (i + 1)) (x₀ := x)
      hlam (hf i) (hℓ i) α hα
    cases hτ : firstExitIci (-ε i) (branchTraj (f i) (hf i) α hα x) with
    | top =>
      change _ = match firstExitIci (-ε i) (branchTraj (f i) (hf i) α hα x) with
        | ⊤ => _ | (T₀ : ℝ) => _ at hsp
      simp only [hτ] at hsp hUe
      rw [exitCostFunctional_top] at hUe
      dsimp only [U]; linarith
    | coe T₀ =>
      change _ = match firstExitIci (-ε i) (branchTraj (f i) (hf i) α hα x) with
        | ⊤ => _ | (T₀ : ℝ) => _ at hsp
      simp only [hτ] at hsp hUe
      rw [exitCostFunctional_coe] at hUe
      have hT₀0 : 0 ≤ T₀ := WithTop.coe_le_coe.mp (hτ ▸ zero_le_firstExitIci _ _)
      have htail := threeThermostatVal_le_of_control (lam := lam) (ε := ε) hf hℓ
        (shiftControl T₀ α) (measurable_shiftControl T₀ hα) (i + 1) (ε (i + 1))
      have hg_le : gstar (i + 1) ≤ discountedCost lam (threeThermRunningCost ε f ℓ hf
          (shiftControl T₀ α) (measurable_shiftControl T₀ hα) (i + 1) (ε (i + 1))) + C :=
        (hIH (i + 1)).trans (by linarith)
      have hmul := mul_le_mul_of_nonneg_left hg_le (Real.exp_nonneg (-lam * T₀))
      have hexpC : Real.exp (-lam * T₀) * C ≤ D := by
        dsimp only [D]; split_ifs with hxe
        · subst hxe
          have hT₀_ge : Δmin ≤ T₀ :=
            WithTop.coe_le_coe.mp (hτ ▸ threeDeltaMin_le_firstExit hε hf α hα i)
          exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) hC
        · exact mul_le_of_le_one_left hC (Real.exp_le_one_iff.mpr (by nlinarith : -lam * T₀ ≤ 0))
      dsimp only [U]; linarith
  have hg_le_V : ∀ i : Fin 3, gstar i ≤ V i (ε i) := by
    set C₀ := max3 (fun i ↦ |gstar i|)
    have hC₀ : 0 ≤ C₀ := (abs_nonneg _).trans (le_max3 (fun i ↦ |gstar i|) 0)
    have hind : ∀ n : ℕ, ∀ i : Fin 3, gstar i ≤ V i (ε i) + (q₂ : ℝ) ^ n * C₀ := by
      intro n; induction n with
      | zero =>
        intro i; rw [pow_zero, one_mul]
        have hgi : gstar i ≤ C₀ := (le_abs_self _).trans (le_max3 (fun j ↦ |gstar j|) i)
        linarith [threeThermostatVal_nonneg (lam := lam) (ε := ε) hf hℓ (i₀ := i) (x₀ := ε i)]
      | succ m ih =>
        intro i
        have h := hstep_lo ((q₂ : ℝ) ^ m * C₀) (by positivity) ih i (ε i)
        simp only [↓reduceIte] at h
        rw [show U i (ε i) = gstar i from hg_fix i] at h; rw [pow_succ']; linarith
    intro i
    have htend : Tendsto (fun n : ℕ ↦ V i (ε i) + (q₂ : ℝ) ^ n * C₀) atTop (𝓝 (V i (ε i))) := by
      have h0 : Tendsto (fun n : ℕ ↦ (q₂ : ℝ) ^ n * C₀) atTop (𝓝 0) := by
        have h := (tendsto_pow_atTop_nhds_zero_of_lt_one q₂.coe_nonneg
          (NNReal.coe_lt_one.mpr hq₂_lt)).mul_const C₀
        rwa [zero_mul] at h
      simpa using tendsto_const_nhds.add h0
    exact ge_of_tendsto htend (Eventually.of_forall fun n ↦ hind n i)
  have hU_le_V : ∀ i : Fin 3, ∀ x : ℝ, U i x ≤ V i x := fun i x ↦ by
    have h := hstep_lo 0 le_rfl (fun j ↦ by simpa using hg_le_V j) i x
    simp only [mul_zero, ite_self, add_zero] at h; exact h
  rcases exists_uniform_cost_bound hℓ with ⟨M, hM0, hM⟩
  set Δh := min3 (fun i ↦ ε i / (hf i).bound)
  have hΔh : 0 < Δh := lt_min3 fun i ↦ div_pos (hε i) (hf i).bound_pos
  set q := Real.exp (-lam * Δh)
  have hq_lt : q < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hV_le_U_nonneg : ∀ i : Fin 3, ∀ x ≥ 0, V i x ≤ U i x := by
    have hind : ∀ N : ℕ, ∀ i : Fin 3, ∀ x ≥ 0, V i x ≤ U i x + q ^ N * (M / lam) := by
      intro N; induction N with
      | zero =>
        intro i x _
        rw [pow_zero, one_mul]
        have hVbd := threeThermostatVal_le_div hlam hε hf hℓ hM (i₀ := i) (x₀ := x)
        have hUnn := exitValIci_nonneg (lam := lam) (a := -ε i) (x₀ := x)
          (hf i) (hℓ i) (hg_nn (i + 1))
        dsimp only [V, U]; linarith
      | succ m ih =>
        intro i x hx
        have h := threeThermostatVal_le_exit_step (k := q) hlam hε hf hℓ hctrl hg_fix
          (by positivity : 0 ≤ q ^ m * (M / lam)) (Real.exp_nonneg _) ih (fun α hα T₀ hτ ↦ by
            have hd := div_le_firstExitIci_of_lipschitz (a := -ε i) (M := (hf i).bound)
              (y := branchTraj (f i) (hf i) α hα x) (hf i).bound_pos fun t ht ↦ by
                simpa only [branchTraj_zero, sub_zero, abs_of_nonneg ht] using
                  abs_branchTraj_sub_le (hf i) hα x (hf i).abs_le_bound ht le_rfl
            rw [branchTraj_zero] at hd
            have hT₀ : (x - -ε i) / (hf i).bound ≤ T₀ := WithTop.coe_le_coe.mp (hτ ▸ hd)
            have hΔ_le_T : Δh ≤ T₀ := (min3_le (fun j ↦ ε j / (hf j).bound) i).trans
              ((div_le_div_of_nonneg_right (by linarith) (hf i).bound_pos.le).trans hT₀)
            exact Real.exp_le_exp.mpr (by nlinarith))
        rw [pow_succ']; dsimp only [V, U] at h ⊢; linarith
    intro i x hx
    have htend : Tendsto (fun N : ℕ ↦ U i x + q ^ N * (M / lam)) atTop (𝓝 (U i x)) := by
      have h0 : Tendsto (fun N : ℕ ↦ q ^ N * (M / lam)) atTop (𝓝 0) := by
        have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_nonneg (-lam * Δh))
          hq_lt).mul_const (M / lam)
        rwa [zero_mul] at h
      simpa using tendsto_const_nhds.add h0
    exact ge_of_tendsto htend (Eventually.of_forall fun N ↦ hind N i x hx)
  have hV_le_U : ∀ i : Fin 3, ∀ x ≥ -ε i, V i x ≤ U i x := fun i x _ ↦ by
    have h := threeThermostatVal_le_exit_step (k := 1) (i := i) (x := x) hlam hε hf hℓ hctrl hg_fix
      le_rfl zero_le_one (fun j z hz ↦ by simpa using hV_le_U_nonneg j z hz) (fun α hα T₀ hτ ↦ by
        have hT₀0 : 0 ≤ T₀ := WithTop.coe_le_coe.mp (hτ ▸ zero_le_firstExitIci _ _)
        exact Real.exp_le_one_iff.mpr (by nlinarith))
    simpa only [mul_zero, add_zero] using h
  have hV_eq_g : ∀ i : Fin 3, V i (ε i) = gstar i := fun i ↦
    le_antisymm ((hV_le_U i (ε i) (by linarith [hε i])).trans_eq (hg_fix i)) (hg_le_V i)
  intro i x hx
  rw [hV_eq_g (i + 1)]
  exact le_antisymm (hV_le_U i x hx) (hU_le_V i x)

private lemma isExitViscositySolIci_congr {lam a g : ℝ} {H : ℝ → ℝ → ℝ} {u₁ u₂ : ℝ → ℝ}
    (hu : IsExitViscositySolIci lam H a g u₁) (heq : Set.EqOn u₁ u₂ (Set.Ici a)) :
    IsExitViscositySolIci lam H a g u₂ := by
  rw [isExitViscositySolIci_iff, isExitViscositySubsolIci_iff,
    isExitViscositySupersolIci_iff] at hu ⊢
  rcases hu with ⟨⟨hc₁, hsub₁, hbd_sub₁⟩, ⟨_, hsup₁, hbd_sup₁⟩⟩
  have hc₂ : ContinuousOn u₂ (Set.Ici a) := hc₁.congr heq.symm
  have ha : u₁ a = u₂ a := heq le_rfl
  refine ⟨⟨hc₂, hsub₁.congr (heq.mono Ioi_subset_Ici_self), fun φ hφ hmax ↦ ?_⟩,
    ⟨hc₂, hsup₁.congr (heq.mono Ioi_subset_Ici_self), fun φ hφ hmin ↦ ?_⟩⟩
  · rw [← ha]; refine hbd_sub₁ φ hφ ?_
    filter_upwards [hmax, self_mem_nhdsWithin] with x hx hxa; rwa [heq hxa, ha]
  · rw [← ha]; refine hbd_sup₁ φ hφ ?_
    filter_upwards [hmin, self_mem_nhdsWithin] with x hx hxa; rwa [heq hxa, ha]

/-- Continuity of `threeThermostatVal ... i` on `Set.Ici (-ε i)`. -/
theorem continuousOn_threeThermostatVal {lam : ℝ} {ε : Fin 3 → ℝ} {f ℓ : Fin 3 → ℝ → A → ℝ}
    (hlam : 0 < lam) (hε : ∀ i, 0 < ε i)
    (hf : ∀ i, IsBranchDynamics (f i)) (hℓ : ∀ i, IsBranchCost (ℓ i))
    (hctrl : ∀ i, IsControllableAt (f i) (-ε i)) (i : Fin 3) :
    ContinuousOn (threeThermostatVal lam ε f ℓ hf i) (Set.Ici (-ε i)) :=
  (continuousOn_exitValIci (g := threeThermostatVal lam ε f ℓ hf (i + 1) (ε (i + 1)))
    hlam (hf i) (hℓ i) (hctrl i)).congr
    fun x hx ↦ threeThermostatVal_eq_exitValIci hlam hε hf hℓ hctrl i x hx

/-- `threeThermostatVal ... i` is a viscosity solution of the coupled exit-time HJB boundary value
problem on `[-ε i, ∞)` with exit cost `threeThermostatVal ... (i + 1) (ε (i + 1))`. -/
theorem isExitViscositySolIci_threeThermostatVal {lam : ℝ} {ε : Fin 3 → ℝ}
    {f ℓ : Fin 3 → ℝ → A → ℝ} (hlam : 0 < lam) (hε : ∀ i, 0 < ε i)
    (hf : ∀ i, IsBranchDynamics (f i)) (hℓ : ∀ i, IsBranchCost (ℓ i))
    (hctrl : ∀ i, IsControllableAt (f i) (-ε i)) (i : Fin 3) :
    IsExitViscositySolIci lam (branchHamiltonian (f i) (ℓ i)) (-ε i)
      (threeThermostatVal lam ε f ℓ hf (i + 1) (ε (i + 1)))
      (threeThermostatVal lam ε f ℓ hf i) :=
  isExitViscositySolIci_congr
    (isExitViscositySolIci_exitValIci hlam (hf i) (hℓ i) (hctrl i))
    fun x hx ↦ (threeThermostatVal_eq_exitValIci hlam hε hf hℓ hctrl i x hx).symm

/-- **Proposition 4.1 (`\label{Approx3}`, `\label{RO}`)**: for any positive thresholds
`ε : Fin 3 → ℝ`, `threeThermostatVal` is the unique bounded continuous coupled cyclic exit-time
viscosity solution of the three-branch thermostatic HJB system. -/
theorem proposition_4_1_threeThermostat_hjb {lam : ℝ} {ε : Fin 3 → ℝ}
    {f ℓ : Fin 3 → ℝ → A → ℝ} (hlam : 0 < lam) (hε : ∀ i, 0 < ε i)
    (hf : ∀ i, IsBranchDynamics (f i)) (hℓ : ∀ i, IsBranchCost (ℓ i))
    (hctrl : ∀ i, IsControllableAt (f i) (-ε i)) :
    let V := threeThermostatVal lam ε f ℓ hf
    (∀ i, IsBoundedOn (Set.Ici (-ε i)) (V i)) ∧
    (∀ i, ContinuousOn (V i) (Set.Ici (-ε i))) ∧
    (∀ i, IsExitViscositySolIci lam (branchHamiltonian (f i) (ℓ i)) (-ε i)
      (V (i + 1) (ε (i + 1))) (V i)) ∧
    ∀ U : Fin 3 → ℝ → ℝ,
      (∀ i, IsBoundedOn (Set.Ici (-ε i)) (U i)) →
      (∀ i, IsExitViscositySolIci lam (branchHamiltonian (f i) (ℓ i)) (-ε i)
        (U (i + 1) (ε (i + 1))) (U i)) →
      ∀ i, Set.EqOn (U i) (V i) (Set.Ici (-ε i)) := by
  have hVb := fun i ↦ isBoundedOn_threeThermostatVal hlam hε hf hℓ i
  have hVc := fun i ↦ continuousOn_threeThermostatVal hlam hε hf hℓ hctrl i
  have hVs := fun i ↦ isExitViscositySolIci_threeThermostatVal hlam hε hf hℓ hctrl i
  exact ⟨hVb, hVc, hVs, fun U hUb hUs ↦
    coupled_threeBranch_unique hlam hε
      (fun i ↦ isRegularHamiltonian1D_branchHamiltonian (hf i) (hℓ i)) hUb hVb hUs hVs⟩

private lemma threeThermostatExtVal_eq_fun {lam : ℝ} {ε : Fin 3 → ℝ} {f ℓ : Fin 3 → ℝ → A → ℝ}
    (hf : ∀ j, IsBranchDynamics (f j)) (i : Fin 3) :
    threeThermostatExtVal lam ε f ℓ hf i =
      threeThermostatVal lam ε (fun j ↦ extendRight0 (f j)) (fun j ↦ extendRight0 (ℓ j))
        (fun j ↦ (hf j).extendRight0) i :=
  funext fun x ↦ threeThermostatExtVal_def lam ε f ℓ hf i x

/-- Coupled exit-time identity for the constancy-extended three-branch value function
`threeThermostatExtVal`. -/
theorem threeThermostatExtVal_eq_exitValIci {lam : ℝ} {ε : Fin 3 → ℝ}
    {f ℓ : Fin 3 → ℝ → A → ℝ} (hlam : 0 < lam) (hε : ∀ i, 0 < ε i)
    (hf : ∀ i, IsBranchDynamics (f i)) (hℓ : ∀ i, IsBranchCost (ℓ i))
    (hctrl : ∀ i, IsBranchControllable (f i)) :
    ∀ i : Fin 3, ∀ x ≥ -ε i,
      threeThermostatExtVal lam ε f ℓ hf i x =
        exitValIci lam (extendRight0 (f i)) (extendRight0 (ℓ i)) (hf i).extendRight0 (-ε i)
          (threeThermostatExtVal lam ε f ℓ hf (i + 1) (ε (i + 1))) x := by
  intro i x hx
  rw [threeThermostatExtVal_def, threeThermostatExtVal_def]
  exact threeThermostatVal_eq_exitValIci hlam hε (fun j ↦ (hf j).extendRight0)
    (fun j ↦ (hℓ j).extendRight0)
    (fun j ↦ IsControllableAt.extendRight0 (hctrl j) (neg_nonpos.mpr (hε j).le)) i x hx

/-- `threeThermostatExtVal` is a coupled exit-time viscosity HJB solution on every branch
`[-ε i, ∞)`. -/
theorem threeThermostatExtVal_isExitSol {lam : ℝ} {ε : Fin 3 → ℝ}
    {f ℓ : Fin 3 → ℝ → A → ℝ} (hlam : 0 < lam) (hε : ∀ i, 0 < ε i)
    (hf : ∀ i, IsBranchDynamics (f i)) (hℓ : ∀ i, IsBranchCost (ℓ i))
    (hctrl : ∀ i, IsBranchControllable (f i)) (i : Fin 3) :
    IsExitViscositySolIci lam
      (branchHamiltonian (extendRight0 (f i)) (extendRight0 (ℓ i))) (-ε i)
      (threeThermostatExtVal lam ε f ℓ hf (i + 1) (ε (i + 1)))
      (threeThermostatExtVal lam ε f ℓ hf i) := by
  rw [threeThermostatExtVal_eq_fun hf (i + 1), threeThermostatExtVal_eq_fun hf i]
  exact isExitViscositySolIci_threeThermostatVal hlam hε (fun j ↦ (hf j).extendRight0)
    (fun j ↦ (hℓ j).extendRight0)
    (fun j ↦ IsControllableAt.extendRight0 (hctrl j) (neg_nonpos.mpr (hε j).le)) i

/-- Uniform boundedness of `threeThermostatExtVal ... i` on `Set.Ici (-ε i)`. -/
theorem isBoundedOn_threeThermostatExtVal {lam : ℝ} {ε : Fin 3 → ℝ}
    {f ℓ : Fin 3 → ℝ → A → ℝ} (hlam : 0 < lam) (hε : ∀ i, 0 < ε i)
    (hf : ∀ i, IsBranchDynamics (f i)) (hℓ : ∀ i, IsBranchCost (ℓ i)) (i : Fin 3) :
    IsBoundedOn (Set.Ici (-ε i)) (threeThermostatExtVal lam ε f ℓ hf i) := by
  rw [threeThermostatExtVal_eq_fun]
  exact isBoundedOn_threeThermostatVal hlam hε (fun j ↦ (hf j).extendRight0)
    (fun j ↦ (hℓ j).extendRight0) i

/-- Continuity of `threeThermostatExtVal ... i` on `Set.Ici (-ε i)`. -/
theorem continuousOn_threeThermostatExtVal {lam : ℝ} {ε : Fin 3 → ℝ}
    {f ℓ : Fin 3 → ℝ → A → ℝ} (hlam : 0 < lam) (hε : ∀ i, 0 < ε i)
    (hf : ∀ i, IsBranchDynamics (f i)) (hℓ : ∀ i, IsBranchCost (ℓ i))
    (hctrl : ∀ i, IsBranchControllable (f i)) (i : Fin 3) :
    ContinuousOn (threeThermostatExtVal lam ε f ℓ hf i) (Set.Ici (-ε i)) := by
  rw [threeThermostatExtVal_eq_fun]
  exact continuousOn_threeThermostatVal hlam hε (fun j ↦ (hf j).extendRight0)
    (fun j ↦ (hℓ j).extendRight0)
    (fun j ↦ IsControllableAt.extendRight0 (hctrl j) (neg_nonpos.mpr (hε j).le)) i

end ThreeBranchHJB

/-! ### Section 2: Constancy-Extended Three-Branch Bounds for Section 4 -/

section ThreeBranchSection4Bounds

variable {A : Type*} [TopologicalSpace A] [MeasurableSpace A] [OpensMeasurableSpace A]

/-- State-constraint upper bound for `threeThermostatExtVal` on `[0, ∞)` whenever branch `i`
admits a nonnegative boundary velocity at `0`. -/
theorem threeThermostatExtVal_le_stateConstraintIci {lam x : ℝ} {ε : Fin 3 → ℝ}
    {f ℓ : Fin 3 → ℝ → A → ℝ} (hlam : 0 < lam) (hε : ∀ j, 0 < ε j)
    (hf : ∀ j, IsBranchDynamics (f j)) (hℓ : ∀ j, IsBranchCost (ℓ j))
    {i : Fin 3} (ha_in : ∃ u : A, 0 ≤ f i 0 u) (hx : 0 ≤ x) :
    threeThermostatExtVal lam ε f ℓ hf i x ≤ stateConstraintValIci lam (f i) (ℓ i) (hf i) 0 x := by
  rcases ha_in with ⟨u₀, hu₀⟩
  have hne : {J : ℝ | ∃ (α : ℝ → A) (hα : Measurable α),
      (∀ t ≥ 0, 0 ≤ branchTraj (f i) (hf i) α hα x t) ∧
        J = discountedCost lam (fun t ↦ ℓ i (branchTraj (f i) (hf i) α hα x t) (α t))}.Nonempty :=
    ⟨_, fun _ ↦ u₀, measurable_const, firstExitIci_eq_top_iff.mp
      (firstExitIci_eq_top_of_nonneg_control (hf i) measurable_const (fun _ _ ↦ hu₀) hx), rfl⟩
  rw [stateConstraintValIci_def]
  refine le_csInf hne ?_
  rintro _ ⟨α, hα, hadm, rfl⟩
  have htraj : ∀ t ≥ 0, branchTraj (extendRight0 (f i)) (hf i).extendRight0 α hα x t =
      branchTraj (f i) (hf i) α hα x t := fun t ht ↦ by
    symm
    refine eq_branchTraj_of_eq_add_intervalIntegral (hf i).extendRight0 hα
      (continuousOn_branchTraj (hf i) hα x) (fun r hr ↦ ?_) t ht
    rw [branchTraj_eq_add_intervalIntegral (hf i) hα x hr]
    congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hr] at hs; rw [extendRight0_of_nonneg (f i) (hadm s hs.1)]
  have htop : firstExitIci (-ε i)
      (branchTraj (extendRight0 (f i)) (hf i).extendRight0 α hα x) = ⊤ :=
    firstExitIci_eq_top_iff.mpr fun t ht ↦ by rw [htraj t ht]; linarith [hadm t ht, hε i]
  have hsp := threeThermRunningCost_discountedCost_split hlam hε
    (fun j ↦ extendRight0 (f j)) (fun j ↦ extendRight0 (ℓ j))
    (fun j ↦ (hf j).extendRight0) (fun j ↦ (hℓ j).extendRight0) α hα i x
  rw [threeThermEpoch_one] at hsp
  change _ = match firstExitIci (-ε i)
      (branchTraj (extendRight0 (f i)) (hf i).extendRight0 α hα x) with
    | ⊤ => _ | (T : ℝ) => _ at hsp
  simp only [htop] at hsp
  rw [threeThermostatExtVal_def]
  refine (threeThermostatVal_le_of_control (fun j ↦ (hf j).extendRight0)
    (fun j ↦ (hℓ j).extendRight0) α hα i x).trans ?_
  rw [hsp, discountedCost_def, discountedCost_def]
  exact le_of_eq (setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
    rw [htraj t ht.le, extendRight0_of_nonneg (ℓ i) (hadm t ht.le)])

/-- **Junction closeness across all three branches**: uniformly for small positive thresholds
`ε : Fin 3 → (0, r₀)`, the values of `threeThermostatExtVal` at `0` and at `ε i` across all
branches `i, j : Fin 3` agree up to `C * max_k ε k`. -/
theorem threeThermostatExtVal_junction_closeness {lam : ℝ} {f ℓ : Fin 3 → ℝ → A → ℝ}
    (hlam : 0 < lam) (hf : ∀ i, IsBranchDynamics (f i)) (hℓ : ∀ i, IsBranchCost (ℓ i))
    (hctrl : ∀ i, IsBranchControllable (f i)) :
    ∃ C ≥ 0, ∃ r₀ > 0, ∀ ε : Fin 3 → ℝ, (∀ i, ε i ∈ Set.Ioo 0 r₀) →
      let m := max (ε 0) (max (ε 1) (ε 2))
      let V := threeThermostatExtVal lam ε f ℓ hf
      (∀ i j : Fin 3, |V i (ε i) - V j (ε j)| ≤ C * m) ∧
      (∀ i : Fin 3, |V i 0 - V i (ε i)| ≤ C * m) ∧
      (∀ i j : Fin 3, |V i 0 - V j 0| ≤ C * m) := by
  choose a_neg _ hneg _ using fun i ↦ isBranchControllable_iff.mp (hctrl i)
  rcases exists_uniform_cost_bound hℓ with ⟨M, hM0, hM⟩
  have hreach_ex : ∀ i : Fin 3, ∃ r > 0, ∀ x y : ℝ, |x - 0| ≤ r → |y - 0| ≤ r → y ≤ x →
      ∃ T : ℝ, 0 ≤ T ∧ T ≤ 2 * |y - x| / |extendRight0 (f i) 0 (a_neg i)| ∧
        branchTraj (extendRight0 (f i)) (hf i).extendRight0 (fun _ ↦ a_neg i)
          measurable_const x T = y ∧
        ∀ t ∈ Icc 0 T, branchTraj (extendRight0 (f i)) (hf i).extendRight0 (fun _ ↦ a_neg i)
          measurable_const x t ∈ Icc y x := fun i ↦
    exists_const_control_reach_neg (hf i).extendRight0 (x₀ := 0) (a₀ := a_neg i)
      (by simpa using hneg i)
  choose r hr hsteer using hreach_ex
  set r₀ := min3 r
  have hr₀ : 0 < r₀ := lt_min3 hr
  set v_min := min3 (fun i ↦ -f i 0 (a_neg i))
  have hv_min : 0 < v_min := lt_min3 fun i ↦ neg_pos.mpr (hneg i)
  set C₁ := 2 * M / v_min
  have hC₁ : 0 ≤ C₁ := div_nonneg (mul_nonneg zero_le_two hM0) hv_min.le
  refine ⟨14 * C₁, by positivity, r₀, hr₀, fun ε hε ↦ ?_⟩
  intro m V
  have hε_pos : ∀ i, 0 < ε i := fun i ↦ (hε i).1
  have hm_ge : ∀ i : Fin 3, ε i ≤ m := fun i ↦ le_max3 ε i
  have hm0 : 0 ≤ m := (hε_pos 0).le.trans (hm_ge 0)
  set s := C₁ * m
  have hs0 : 0 ≤ s := mul_nonneg hC₁ hm0
  have hV_nn : ∀ i x, 0 ≤ V i x := fun i x ↦ by
    dsimp only [V]; rw [threeThermostatExtVal_def]
    exact threeThermostatVal_nonneg (fun j ↦ (hf j).extendRight0) (fun j ↦ (hℓ j).extendRight0)
  have hV_eq := threeThermostatExtVal_eq_exitValIci hlam hε_pos hf hℓ hctrl
  have hri : ∀ i : Fin 3, ε i ≤ r i := fun i ↦ (hε i).2.le.trans (min3_le r i)
  have hvi : ∀ i : Fin 3, v_min ≤ -f i 0 (a_neg i) := fun i ↦ min3_le (fun j ↦ -f j 0 (a_neg j)) i
  have hTM : ∀ (i : Fin 3) {T : ℝ}, T ≤ 2 * ε i / (-f i 0 (a_neg i)) → T * M ≤ s := by
    intro i T hT
    have h1 : T ≤ 2 * m / v_min := hT.trans
      ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hm_ge i) zero_le_two)
        (neg_pos.mpr (hneg i)).le).trans
        (div_le_div_of_nonneg_left (mul_nonneg zero_le_two hm0) hv_min (hvi i)))
    have h2 := mul_le_mul_of_nonneg_right h1 hM0
    dsimp only [s, C₁]; linarith [show 2 * m / v_min * M = 2 * M / v_min * m by ring]
  have hI_bound : ∀ (i : Fin 3) (x₀ T : ℝ), 0 ≤ T →
      (∫ t in (0 : ℝ)..T, Real.exp (-lam * t) * extendRight0 (ℓ i)
        (branchTraj (extendRight0 (f i)) (hf i).extendRight0 (fun _ ↦ a_neg i)
          measurable_const x₀ t) (a_neg i)) ≤ T * M := by
    intro i x₀ T hT0
    have hi := intervalIntegrable_exp_branchCost'' hlam (hf i).extendRight0 (hℓ i).extendRight0
      (α := fun _ ↦ a_neg i) measurable_const x₀ le_rfl hT0
    have hle := intervalIntegral.integral_mono_on hT0 hi intervalIntegrable_const fun t ht ↦
      (mul_le_of_le_one_left ((hℓ i).extendRight0.nonneg _ _)
        (Real.exp_le_one_iff.mpr (by nlinarith [ht.1]))).trans (by
          rw [extendRight0_apply]; exact hM i _ _)
    simpa [intervalIntegral.integral_const, smul_eq_mul] using hle
  have h_eps_zero : ∀ i : Fin 3, V i (ε i) ≤ s + V i 0 := by
    intro i
    rcases hsteer i (ε i) 0 (by simpa [abs_of_pos (hε_pos i)] using hri i)
        (by simpa using (hr i).le) (hε_pos i).le with ⟨T, hT0, hTle, hreach, hstay⟩
    have hT_bd : T ≤ 2 * ε i / (-f i 0 (a_neg i)) := by
      simpa [extendRight0_of_nonpos, abs_neg, abs_of_pos (hε_pos i), abs_of_neg (hneg i)] using hTle
    have hτ : (T : WithTop ℝ) ≤ firstExitIci (-ε i) (branchTraj (extendRight0 (f i))
        (hf i).extendRight0 (fun _ ↦ a_neg i) measurable_const (ε i)) :=
      (coe_le_firstExitIci_iff hT0 (by simpa using (by linarith [hε_pos i] : -ε i ≤ ε i))
        (continuous_branchTraj (hf i).extendRight0 measurable_const _).continuousOn).mpr
        fun t ht ↦ by linarith [(hstay t ht).1, hε_pos i]
    have hdpp := exitValIci_le_dpp (lam := lam) (a := -ε i) (g := V (i + 1) (ε (i + 1)))
      (x₀ := ε i) hlam (hf i).extendRight0 (hℓ i).extendRight0 hT0 (fun _ ↦ a_neg i)
      measurable_const
    simp only [hτ, ↓reduceIte, hreach] at hdpp
    dsimp only [V] at hdpp ⊢
    rw [hV_eq i (ε i) (by linarith [hε_pos i])]
    rw [← hV_eq i 0 (by linarith [hε_pos i])] at hdpp
    have hmul := mul_le_of_le_one_left (hV_nn i 0)
      (Real.exp_le_one_iff.mpr (by nlinarith : -lam * T ≤ 0))
    linarith [hI_bound i (ε i) T hT0, hTM i hT_bd]
  have h_zero_next : ∀ i : Fin 3, V i 0 ≤ s + V (i + 1) (ε (i + 1)) := by
    intro i
    rcases hsteer i 0 (-ε i) (by simpa using (hr i).le)
        (by simpa [abs_neg, abs_of_pos (hε_pos i)] using hri i) (by linarith [hε_pos i]) with
      ⟨T, hT0, hTle, hreach, _⟩
    have hT_bd : T ≤ 2 * ε i / (-f i 0 (a_neg i)) := by
      simpa [extendRight0_of_nonpos, abs_neg, abs_of_pos (hε_pos i), abs_of_neg (hneg i)] using hTle
    have hdpp := exitValIci_le_dpp (lam := lam) (a := -ε i) (g := V (i + 1) (ε (i + 1)))
      (x₀ := 0) hlam (hf i).extendRight0 (hℓ i).extendRight0 hT0 (fun _ ↦ a_neg i) measurable_const
    rw [← hV_eq i 0 (by linarith [hε_pos i])] at hdpp
    by_cases hτ : (T : WithTop ℝ) ≤ firstExitIci (-ε i) (branchTraj (extendRight0 (f i))
        (hf i).extendRight0 (fun _ ↦ a_neg i) measurable_const 0)
    · simp only [hτ, ↓reduceIte, hreach] at hdpp
      have hbd := exitValIci_le_datum_at_boundary (lam := lam) (a := -ε i)
        (g := V (i + 1) (ε (i + 1))) hlam (hf i).extendRight0 (hℓ i).extendRight0
        ⟨a_neg i, by rw [extendRight0_of_nonpos _ (neg_nonpos.mpr (hε_pos i).le)]; exact hneg i⟩
      have hmul := (mul_le_mul_of_nonneg_left hbd (Real.exp_nonneg (-lam * T))).trans
        (mul_le_of_le_one_left (hV_nn (i + 1) (ε (i + 1)))
          (Real.exp_le_one_iff.mpr (by nlinarith : -lam * T ≤ 0)))
      linarith [hI_bound i 0 T hT0, hTM i hT_bd]
    · simp only [hτ, ↓reduceIte] at hdpp
      push Not at hτ
      cases hex : firstExitIci (-ε i) (branchTraj (extendRight0 (f i)) (hf i).extendRight0
          (fun _ ↦ a_neg i) measurable_const 0) with
      | top => rw [hex] at hτ; exact (not_lt_of_ge le_top hτ).elim
      | coe T' =>
        rw [hex, WithTop.coe_lt_coe] at hτ
        have hT'0 : 0 ≤ T' := WithTop.coe_le_coe.mp (hex ▸ zero_le_firstExitIci _ _)
        rw [hex, exitCostFunctional_coe] at hdpp
        have hmul := mul_le_of_le_one_left (hV_nn (i + 1) (ε (i + 1)))
          (Real.exp_le_one_iff.mpr (by nlinarith : -lam * T' ≤ 0))
        linarith [hI_bound i 0 T' hT'0, hTM i (hτ.le.trans hT_bd)]
  have hcyc : ∀ i : Fin 3, V i (ε i) ≤ 2 * s + V (i + 1) (ε (i + 1)) := fun i ↦ by
    linarith [h_eps_zero i, h_zero_next i]
  have h_ee : ∀ i j : Fin 3, |V i (ε i) - V j (ε j)| ≤ 4 * s := by
    have h01 : V 0 (ε 0) ≤ 2 * s + V 1 (ε 1) := hcyc 0
    have h12 : V 1 (ε 1) ≤ 2 * s + V 2 (ε 2) := hcyc 1
    have h20 : V 2 (ε 2) ≤ 2 * s + V 0 (ε 0) := hcyc 2
    intro i j
    rcases fin3_eq i with rfl | rfl | rfl <;> rcases fin3_eq j with rfl | rfl | rfl <;>
      rw [abs_le] <;> constructor <;> linarith
  have h_0e : ∀ i : Fin 3, |V i 0 - V i (ε i)| ≤ 5 * s := fun i ↦ by
    have h1 := h_eps_zero i; have h2 := h_zero_next i
    have h3 := (abs_le.mp (h_ee (i + 1) i)).2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have h_00 : ∀ i j : Fin 3, |V i 0 - V j 0| ≤ 14 * s := fun i j ↦ by
    have h1 := h_0e i; have h2 := h_ee i j; have h3 := h_0e j
    rw [abs_sub_comm (V j 0) (V j (ε j))] at h3
    calc |V i 0 - V j 0|
        = |(V i 0 - V i (ε i)) + ((V i (ε i) - V j (ε j)) + (V j (ε j) - V j 0))| := by ring_nf
      _ ≤ |V i 0 - V i (ε i)| + |(V i (ε i) - V j (ε j)) + (V j (ε j) - V j 0)| := abs_add_le _ _
      _ ≤ |V i 0 - V i (ε i)| + (|V i (ε i) - V j (ε j)| + |V j (ε j) - V j 0|) :=
          add_le_add le_rfl (abs_add_le _ _)
      _ ≤ 14 * s := by linarith
  have h14 : 14 * C₁ * m = 14 * s := by dsimp only [s]; ring
  exact ⟨fun i j ↦ (h_ee i j).trans (by linarith),
    fun i ↦ (h_0e i).trans (by linarith), fun i j ↦ (h_00 i j).trans_eq h14.symm⟩

private lemma firstExitIci_extendRight0_const_neg {e : ℝ} {f : ℝ → A → ℝ}
    (hf : IsBranchDynamics f) (he : 0 < e) {a₀ : A} (hneg : f 0 a₀ < 0)
    (hsmall : hf.lip * e < -f 0 a₀) :
    let v := -f 0 a₀
    let y := branchTraj (extendRight0 f) hf.extendRight0 (fun _ ↦ a₀) measurable_const e
    ∃ T : ℝ, firstExitIci (-e) y = (T : WithTop ℝ) ∧
      2 * e / (v + hf.lip * e) ≤ T ∧ T ≤ 2 * e / (v - hf.lip * e) ∧
      ∀ t ∈ Icc 0 T, y t ∈ Icc (-e) e := by
  intro v y
  have hv_lo : 0 < v - hf.lip * e := sub_pos.mpr hsmall
  have hv_hi : 0 < v + hf.lip * e := by linarith [mul_pos hf.lip_pos he]
  have hvel : ∀ z ≤ e, -(v + hf.lip * e) ≤ extendRight0 f z a₀ ∧
      extendRight0 f z a₀ ≤ -(v - hf.lip * e) := fun z hz ↦ by
    rw [extendRight0_apply]
    have hmx_nn : 0 ≤ max z 0 := le_max_right z 0
    have hmx_le : max z 0 ≤ e := max_le hz he.le
    have hlip := hf.abs_sub_le_lip (max z 0) 0 a₀
    rw [sub_zero, abs_of_nonneg hmx_nn] at hlip
    have hle : |f (max z 0) a₀ - f 0 a₀| ≤ hf.lip * e :=
      hlip.trans (mul_le_mul_of_nonneg_left hmx_le hf.lip_pos.le)
    exact ⟨by linarith [(abs_le.mp hle).1], by linarith [(abs_le.mp hle).2]⟩
  have hy_le : ∀ t ≥ 0, y t ≤ e := by
    have htop := firstExitIci_eq_top_of_nonneg_control (a := -e) (x₀ := -e)
      hf.extendRight0.reflect (α := fun _ ↦ a₀) measurable_const
      (fun _ _ ↦ by simpa using (hvel e le_rfl).2.trans (neg_nonpos.mpr hv_lo.le)) le_rfl
    intro t ht
    have h1 := firstExitIci_eq_top_iff.mp htop t ht
    rw [branchTraj_reflect hf.extendRight0 measurable_const e t] at h1
    linarith
  have hi_vel : ∀ t : ℝ, IntervalIntegrable (fun s ↦ extendRight0 f (y s) a₀) volume 0 t := fun t ↦
    (hf.extendRight0.continuous_uncurry.comp
      ((continuous_branchTraj hf.extendRight0 measurable_const e).prodMk
        continuous_const)).intervalIntegrable 0 t
  have hy_int_upper : ∀ t ≥ 0, y t ≤ e - (v - hf.lip * e) * t := fun t ht ↦ by
    have hle := intervalIntegral.integral_mono_on ht (hi_vel t) intervalIntegrable_const
      fun s hs ↦ (hvel (y s) (hy_le s hs.1)).2
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle
    have hyeq := branchTraj_eq_add_intervalIntegral (α := fun _ ↦ a₀) hf.extendRight0
      measurable_const e ht
    change y t = e + ∫ s in (0 : ℝ)..t, extendRight0 f (y s) a₀ at hyeq
    linarith
  have hy_int_lower : ∀ t ≥ 0, e - (v + hf.lip * e) * t ≤ y t := fun t ht ↦ by
    have hge := intervalIntegral.integral_mono_on ht intervalIntegrable_const (hi_vel t)
      fun s hs ↦ (hvel (y s) (hy_le s hs.1)).1
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hge
    have hyeq := branchTraj_eq_add_intervalIntegral (α := fun _ ↦ a₀) hf.extendRight0
      measurable_const e ht
    change y t = e + ∫ s in (0 : ℝ)..t, extendRight0 f (y s) a₀ at hyeq
    linarith
  have hle_hi : firstExitIci (-e) y ≤ ((2 * e / (v - hf.lip * e) : ℝ) : WithTop ℝ) := by
    by_contra! hgt
    set T_hi := 2 * e / (v - hf.lip * e)
    have hThi_pos : 0 < T_hi := div_pos (by positivity) hv_lo
    have hstep : ∀ s : ℝ, T_hi < s → (s : WithTop ℝ) ≤ firstExitIci (-e) y → False := by
      intro s hs hle_s
      have hy_ge : -e ≤ y s := (coe_le_firstExitIci_iff (hThi_pos.le.trans hs.le)
        (by simpa [y] using (by linarith : -e ≤ e))
        (continuous_branchTraj hf.extendRight0 measurable_const e).continuousOn).mp hle_s s
        ⟨hThi_pos.le.trans hs.le, le_rfl⟩
      have hmul : (v - hf.lip * e) * T_hi = 2 * e := mul_div_cancel₀ _ hv_lo.ne'
      have hlt : (v - hf.lip * e) * T_hi < (v - hf.lip * e) * s := mul_lt_mul_of_pos_left hs hv_lo
      linarith [hy_int_upper s (hThi_pos.le.trans hs.le)]
    cases hex : firstExitIci (-e) y with
    | top => exact hstep (T_hi + 1) (by linarith) (by rw [hex]; exact le_top)
    | coe S =>
      rw [hex, WithTop.coe_lt_coe] at hgt
      exact hstep S hgt (by rw [hex])
  cases hτ : firstExitIci (-e) y with
  | top =>
    rw [hτ] at hle_hi
    exact absurd (WithTop.top_le_iff.mp hle_hi) WithTop.coe_ne_top
  | coe T =>
    rcases firstExitIci_eq_coe_props (continuousOn_branchTraj hf.extendRight0 measurable_const e)
        (by simpa [y] using (by linarith : -e ≤ e)) hτ with ⟨hT0, hyT, hstay⟩
    have hT_hi : T ≤ 2 * e / (v - hf.lip * e) := WithTop.coe_le_coe.mp (hτ ▸ hle_hi)
    have hT_lo : 2 * e / (v + hf.lip * e) ≤ T := by
      rw [div_le_iff₀ hv_hi]; linarith [hy_int_lower T hT0]
    exact ⟨T, rfl, hT_lo, hT_hi, fun t ht ↦ ⟨hstay t ht, hy_le t ht.1⟩⟩

private lemma fin3_sum_cyc (u : Fin 3 → ℝ) (i : Fin 3) :
    u i + u (i + 1) + u (i + 2) = u 0 + u 1 + u 2 := by
  rcases fin3_eq i with rfl | rfl | rfl
  · rfl
  · rw [show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl]; ring
  · rw [show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl]; ring

private lemma cyclic_three_exp_bound {lam : ℝ} (hlam : 0 < lam)
    {V T K : Fin 3 → ℝ} (hT : ∀ k, 0 < T k) (hK : ∀ k, 0 ≤ K k)
    (hstep : ∀ k, V k ≤ K k + Real.exp (-lam * T k) * V (k + 1)) (i : Fin 3) :
    (1 - Real.exp (-lam * (T 0 + T 1 + T 2))) * V i ≤ K 0 + K 1 + K 2 := by
  have h1 := hstep i
  have h2 := hstep (i + 1)
  have h3 := hstep (i + 2)
  rw [show i + 1 + 1 = i + 2 from by rcases fin3_eq i with rfl | rfl | rfl <;> rfl] at h2
  rw [show i + 2 + 1 = i from by rcases fin3_eq i with rfl | rfl | rfl <;> rfl] at h3
  have he1 : Real.exp (-lam * T i) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hT i])
  have he2 : Real.exp (-lam * T (i + 1)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hT (i + 1)])
  have he12 : Real.exp (-lam * T i) * Real.exp (-lam * T (i + 1)) ≤ 1 :=
    (mul_le_of_le_one_left (Real.exp_nonneg _) he1).trans he2
  have hK1 : Real.exp (-lam * T i) * K (i + 1) ≤ K (i + 1) :=
    mul_le_of_le_one_left (hK (i + 1)) he1
  have hK2 : Real.exp (-lam * T i) * Real.exp (-lam * T (i + 1)) * K (i + 2) ≤ K (i + 2) :=
    mul_le_of_le_one_left (hK (i + 2)) he12
  have hexp : Real.exp (-lam * T i) * Real.exp (-lam * T (i + 1)) *
      Real.exp (-lam * T (i + 2)) = Real.exp (-lam * (T 0 + T 1 + T 2)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1
    rw [← fin3_sum_cyc T i]; ring
  have hKs : K i + K (i + 1) + K (i + 2) = K 0 + K 1 + K 2 := fin3_sum_cyc K i
  have hm2 := mul_le_mul_of_nonneg_left h2 (Real.exp_nonneg (-lam * T i))
  have hm3 := mul_le_mul_of_nonneg_left h3
    (mul_nonneg (Real.exp_nonneg (-lam * T i)) (Real.exp_nonneg (-lam * T (i + 1))))
  have hchain : V i ≤ K i + Real.exp (-lam * T i) * K (i + 1) +
      Real.exp (-lam * T i) * Real.exp (-lam * T (i + 1)) * K (i + 2) +
      Real.exp (-lam * T i) * Real.exp (-lam * T (i + 1)) * Real.exp (-lam * T (i + 2)) * V i := by
    linarith
  rw [hexp] at hchain
  linarith

/-- **Uniform cyclic constant-control asymptotic upper bound**: for any triple `a : Fin 3 → A`
with strictly inward-exiting velocities `f i 0 (a i) < 0` and any `η > 0`, there is `r₀ > 0`
such that uniformly for ALL positive threshold triples `ε : Fin 3 → (0, r₀)`, the constancy-extended
three-branch value at `ε i` is bounded by the cycle-time weighted running cost divided by `lam`,
up to `η`. -/
theorem threeThermostatExtVal_le_cyclic_asymp {lam η : ℝ} {f ℓ : Fin 3 → ℝ → A → ℝ}
    (hlam : 0 < lam) (hf : ∀ i, IsBranchDynamics (f i)) (hℓ : ∀ i, IsBranchCost (ℓ i))
    (hctrl : ∀ i, IsBranchControllable (f i)) (a : Fin 3 → A) (ha : ∀ i, f i 0 (a i) < 0)
    (hη : 0 < η) :
    ∃ r₀ > 0, ∀ ε : Fin 3 → ℝ, (∀ i, ε i ∈ Set.Ioo 0 r₀) →
      let τ : Fin 3 → ℝ := fun i ↦ 2 * ε i / (-f i 0 (a i))
      let S := τ 0 + τ 1 + τ 2
      ∀ i : Fin 3,
        threeThermostatExtVal lam ε f ℓ hf i (ε i) ≤
          ((τ 0 * ℓ 0 0 (a 0) + τ 1 * ℓ 1 0 (a 1) + τ 2 * ℓ 2 0 (a 2)) / S) / lam + η := by
  let v : Fin 3 → ℝ := fun i ↦ -f i 0 (a i)
  have hv_pos : ∀ i, 0 < v i := fun i ↦ neg_pos.mpr (ha i)
  set v_min := min3 v
  have hv_min : 0 < v_min := lt_min3 hv_pos
  set L := max3 (fun i ↦ (hf i).lip)
  have hL : 0 < L := lt_of_lt_of_le (hf 0).lip_pos (le_max3 (fun i ↦ (hf i).lip) 0)
  rcases exists_uniform_cost_bound hℓ with ⟨M, hM0, hM⟩
  choose ω hωc hωm hω0 hω using fun i ↦ (hℓ i).exists_modulus
  have hω_ex : ∀ i : Fin 3, ∃ r > 0, ∀ s ∈ Icc 0 r, ω i s ≤ lam * η / 4 := fun i ↦ by
    rcases Metric.continuousWithinAt_iff.mp ((hωc i).continuousWithinAt le_rfl)
        (lam * η / 4) (by positivity) with ⟨r, hr, hball⟩
    refine ⟨r / 2, by positivity, fun s hs ↦ ?_⟩
    have hb := hball hs.1 (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]; linarith [hs.2])
    rw [hω0 i, Real.dist_eq, sub_zero] at hb
    exact (abs_lt.mp hb).2.le
  choose rω hrω hω_le using hω_ex
  set rω_min := min3 rω
  have hrω_min : 0 < rω_min := lt_min3 hrω
  set δ := min (1 / 4 : ℝ) (lam * η / (16 * (M + 1)))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le_q : δ ≤ 1 / 4 := min_le_left _ _
  set r₀ := min (δ * v_min / (2 * L))
    (min rω_min (v_min * η / (24 * (M + lam * η / 4 + 1))))
  have hr₀ : 0 < r₀ := lt_min (by positivity) (lt_min hrω_min (by positivity))
  refine ⟨r₀, hr₀, fun ε hε ↦ ?_⟩
  intro τ S
  have hε_pos : ∀ i, 0 < ε i := fun i ↦ (hε i).1
  have hvi : ∀ i, v_min ≤ v i := fun i ↦ min3_le v i
  have hLi : ∀ i, (hf i).lip ≤ L := fun i ↦ le_max3 (fun j ↦ (hf j).lip) i
  have hrω_i : ∀ i, ε i ≤ rω i := fun i ↦
    (hε i).2.le.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min3_le rω i)))
  have hLε : ∀ i, (hf i).lip * ε i ≤ (δ / 2) * v i := fun i ↦ by
    have h1 : ε i ≤ δ * v_min / (2 * L) := (hε i).2.le.trans (min_le_left _ _)
    have h2 : L * ε i ≤ δ * v_min / 2 := by
      have hmul := mul_le_mul_of_nonneg_left h1 hL.le
      have heq : L * (δ * v_min / (2 * L)) = δ * v_min / 2 := by field_simp [hL.ne']
      linarith
    have h3 : (hf i).lip * ε i ≤ L * ε i := mul_le_mul_of_nonneg_right (hLi i) (hε_pos i).le
    have h4 : δ * v_min / 2 ≤ (δ / 2) * v i := by nlinarith [hvi i]
    linarith
  have hT_ex : ∀ i : Fin 3, ∃ T : ℝ,
      firstExitIci (-ε i) (branchTraj (extendRight0 (f i)) (hf i).extendRight0
        (fun _ ↦ a i) measurable_const (ε i)) = (T : WithTop ℝ) ∧
      2 * ε i / (v i + (hf i).lip * ε i) ≤ T ∧ T ≤ 2 * ε i / (v i - (hf i).lip * ε i) ∧
      ∀ t ∈ Icc 0 T, branchTraj (extendRight0 (f i)) (hf i).extendRight0
        (fun _ ↦ a i) measurable_const (ε i) t ∈ Icc (-ε i) (ε i) := fun i ↦
    firstExitIci_extendRight0_const_neg (hf i) (hε_pos i) (ha i)
      (by nlinarith [hLε i, hv_pos i])
  choose T hT_ex_eq hT_lo hT_hi hT_stay using hT_ex
  have hτ_pos : ∀ i, 0 < τ i := fun i ↦ div_pos (mul_pos zero_lt_two (hε_pos i)) (hv_pos i)
  have hT_rel : ∀ i : Fin 3, (1 - δ) * τ i ≤ T i ∧ T i ≤ (1 + δ) * τ i := fun i ↦ by
    have hvp : 0 < v i + (hf i).lip * ε i := by
      have := mul_pos (hf i).lip_pos (hε_pos i); linarith [hv_pos i]
    have hvm : 0 < v i - (hf i).lip * ε i := by nlinarith [hLε i, hv_pos i]
    refine ⟨?_, ?_⟩
    · refine le_trans ?_ (hT_lo i)
      have ha1 : (1 - δ) * (v i + (hf i).lip * ε i) ≤ (1 - δ) * (v i + δ / 2 * v i) :=
        mul_le_mul_of_nonneg_left (by linarith [hLε i]) (by linarith)
      have ha2 : (1 - δ) * (1 + δ / 2) ≤ 1 := by nlinarith
      have h1 : (1 - δ) * (v i + (hf i).lip * ε i) ≤ v i :=
        ha1.trans (by nlinarith [mul_le_mul_of_nonneg_right ha2 (hv_pos i).le])
      rw [show (1 - δ) * τ i = (1 - δ) * (2 * ε i) / v i by dsimp only [τ, v]; ring,
        div_le_div_iff₀ (hv_pos i) hvp]
      nlinarith [hε_pos i]
    · refine (hT_hi i).trans ?_
      have hb1 : (1 + δ) * (v i - δ / 2 * v i) ≤ (1 + δ) * (v i - (hf i).lip * ε i) :=
        mul_le_mul_of_nonneg_left (by linarith [hLε i]) (by linarith)
      have hb2 : 1 ≤ (1 + δ) * (1 - δ / 2) := by nlinarith
      have hb3 : v i ≤ (1 + δ) * (v i - δ / 2 * v i) := by
        nlinarith [mul_le_mul_of_nonneg_right hb2 (hv_pos i).le]
      have h1 := hb3.trans hb1
      rw [show (1 + δ) * τ i = (1 + δ) * (2 * ε i) / v i by dsimp only [τ, v]; ring,
        div_le_div_iff₀ hvm (hv_pos i)]
      nlinarith [hε_pos i]
  have hT_pos : ∀ i, 0 < T i := fun i ↦ lt_of_lt_of_le (by nlinarith [hτ_pos i]) (hT_rel i).1
  let V : Fin 3 → ℝ := fun i ↦ threeThermostatExtVal lam ε f ℓ hf i (ε i)
  have hV_nn : ∀ i, 0 ≤ V i := fun i ↦ by
    dsimp only [V]; rw [threeThermostatExtVal_def]
    exact threeThermostatVal_nonneg (fun j ↦ (hf j).extendRight0) (fun j ↦ (hℓ j).extendRight0)
  let K : Fin 3 → ℝ := fun k ↦ T k * (ℓ k 0 (a k) + lam * η / 4)
  have hK_nn : ∀ k, 0 ≤ K k := fun k ↦
    mul_nonneg (hT_pos k).le (add_nonneg ((hℓ k).nonneg _ _) (by positivity))
  have hV_step : ∀ i : Fin 3, V i ≤ K i + Real.exp (-lam * T i) * V (i + 1) := by
    intro i
    have hEq := threeThermostatExtVal_eq_exitValIci hlam hε_pos hf hℓ hctrl i (ε i)
      (by linarith [hε_pos i])
    have hle := exitValIci_le_of_control (lam := lam) (a := -ε i) (g := V (i + 1))
      (x₀ := ε i) hlam (hf i).extendRight0 (hℓ i).extendRight0 (fun _ ↦ a i) measurable_const
    rw [hT_ex_eq i, exitCostFunctional_coe] at hle
    have hi := intervalIntegrable_exp_branchCost'' hlam (hf i).extendRight0 (hℓ i).extendRight0
      (α := fun _ ↦ a i) measurable_const (ε i) le_rfl (hT_pos i).le
    have hI : (∫ t in (0 : ℝ)..T i, Real.exp (-lam * t) * extendRight0 (ℓ i)
        (branchTraj (extendRight0 (f i)) (hf i).extendRight0 (fun _ ↦ a i)
          measurable_const (ε i) t) (a i)) ≤ K i := by
      have hm := intervalIntegral.integral_mono_on (hT_pos i).le hi
        (intervalIntegrable_const (c := ℓ i 0 (a i) + lam * η / 4)) fun t ht ↦ by
          set z := branchTraj (extendRight0 (f i)) (hf i).extendRight0 (fun _ ↦ a i)
            measurable_const (ε i) t
          have hmem : z ∈ Icc (-ε i) (ε i) := hT_stay i t ht
          have hℓ_bd : extendRight0 (ℓ i) z (a i) ≤ ℓ i 0 (a i) + lam * η / 4 := by
            rw [extendRight0_apply]
            have h0 := (abs_le.mp (hω i (max z 0) 0 (a i))).2
            rw [sub_zero, abs_of_nonneg (le_max_right z 0)] at h0
            have h1 := hωm i (le_max_right z 0) (hε_pos i).le (max_le hmem.2 (hε_pos i).le)
            have h2 := hω_le i (ε i) ⟨(hε_pos i).le, hrω_i i⟩
            linarith
          exact (mul_le_of_le_one_left ((hℓ i).extendRight0.nonneg _ _)
            (Real.exp_le_one_iff.mpr (by nlinarith [ht.1]))).trans hℓ_bd
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hm
      exact hm
    dsimp only [V] at hle ⊢; rw [hEq]; linarith
  set Ttot := T 0 + T 1 + T 2
  have hTtot_pos : 0 < Ttot := by linarith [hT_pos 0, hT_pos 1, hT_pos 2]
  have hcyc_V : ∀ i : Fin 3, (1 - Real.exp (-lam * Ttot)) * V i ≤ K 0 + K 1 + K 2 :=
    fun i ↦ cyclic_three_exp_bound hlam hT_pos hK_nn hV_step i
  have h1exp : lam * Ttot / (1 + lam * Ttot) ≤ 1 - Real.exp (-lam * Ttot) := by
    rw [div_le_iff₀ (by positivity : 0 < 1 + lam * Ttot)]
    have hmul := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (lam * Ttot))
      (Real.exp_nonneg (-lam * Ttot))
    rw [← Real.exp_add, show lam * Ttot + -lam * Ttot = 0 by ring, Real.exp_zero] at hmul
    linarith
  have hS_pos : 0 < S := by dsimp only [S]; linarith [hτ_pos 0, hτ_pos 1, hτ_pos 2]
  set avg_τ := (τ 0 * ℓ 0 0 (a 0) + τ 1 * ℓ 1 0 (a 1) + τ 2 * ℓ 2 0 (a 2)) / S
  have hτℓ_nn : ∀ k, 0 ≤ τ k * ℓ k 0 (a k) := fun k ↦
    mul_nonneg (hτ_pos k).le ((hℓ k).nonneg 0 (a k))
  have havg_nn : 0 ≤ avg_τ := div_nonneg (by linarith [hτℓ_nn 0, hτℓ_nn 1, hτℓ_nn 2]) hS_pos.le
  have havg_le_M : avg_τ ≤ M := by
    rw [div_le_iff₀ hS_pos]; dsimp only [S]
    linarith [mul_le_mul_of_nonneg_left (hM 0 0 (a 0)) (hτ_pos 0).le,
      mul_le_mul_of_nonneg_left (hM 1 0 (a 1)) (hτ_pos 1).le,
      mul_le_mul_of_nonneg_left (hM 2 0 (a 2)) (hτ_pos 2).le]
  have havg_T_le : (K 0 + K 1 + K 2) / Ttot ≤ avg_τ + lam * η / 2 := by
    have hnum_le : T 0 * ℓ 0 0 (a 0) + T 1 * ℓ 1 0 (a 1) + T 2 * ℓ 2 0 (a 2) ≤
        (1 + δ) * (τ 0 * ℓ 0 0 (a 0) + τ 1 * ℓ 1 0 (a 1) + τ 2 * ℓ 2 0 (a 2)) := by
      linarith [mul_le_mul_of_nonneg_right (hT_rel 0).2 ((hℓ 0).nonneg 0 (a 0)),
        mul_le_mul_of_nonneg_right (hT_rel 1).2 ((hℓ 1).nonneg 0 (a 1)),
        mul_le_mul_of_nonneg_right (hT_rel 2).2 ((hℓ 2).nonneg 0 (a 2))]
    have hden_ge : (1 - δ) * S ≤ Ttot := by
      dsimp only [S, Ttot]; linarith [(hT_rel 0).1, (hT_rel 1).1, (hT_rel 2).1]
    have hquot : (T 0 * ℓ 0 0 (a 0) + T 1 * ℓ 1 0 (a 1) + T 2 * ℓ 2 0 (a 2)) / Ttot ≤
        ((1 + δ) / (1 - δ)) * avg_τ := by
      refine ((div_le_div_of_nonneg_right hnum_le hTtot_pos.le).trans
        (div_le_div_of_nonneg_left (by nlinarith [hτℓ_nn 0, hτℓ_nn 1, hτℓ_nn 2])
          (by nlinarith) hden_ge)).trans_eq ?_
      dsimp only [avg_τ]; field_simp [(show 1 - δ ≠ 0 by linarith), hS_pos.ne']
    have hratio : (1 + δ) / (1 - δ) - 1 ≤ 4 * δ := by
      rw [sub_le_iff_le_add, div_le_iff₀ (by linarith : 0 < 1 - δ)]; nlinarith
    have h4δM : 4 * δ * M ≤ lam * η / 4 := by
      have hδ2 : δ ≤ lam * η / (16 * (M + 1)) := min_le_right _ _
      have h1 : 16 * (M + 1) * δ ≤ lam * η := by
        have := (le_div_iff₀ (by positivity : 0 < 16 * (M + 1))).mp hδ2; linarith
      nlinarith
    have hsplit_K : (K 0 + K 1 + K 2) / Ttot =
        (T 0 * ℓ 0 0 (a 0) + T 1 * ℓ 1 0 (a 1) + T 2 * ℓ 2 0 (a 2)) / Ttot + lam * η / 4 := by
      have hTne : T 0 + T 1 + T 2 ≠ 0 := hTtot_pos.ne'
      dsimp only [K, Ttot]; field_simp [hTne]; ring
    rw [hsplit_K]; nlinarith
  have hK_le_M : (K 0 + K 1 + K 2) / Ttot ≤ M + lam * η / 4 := by
    rw [div_le_iff₀ hTtot_pos]; dsimp only [K, Ttot]
    linarith [mul_le_mul_of_nonneg_left (hM 0 0 (a 0)) (hT_pos 0).le,
      mul_le_mul_of_nonneg_left (hM 1 0 (a 1)) (hT_pos 1).le,
      mul_le_mul_of_nonneg_left (hM 2 0 (a 2)) (hT_pos 2).le]
  have hTtot_le : Ttot ≤ 12 * r₀ / v_min := by
    have hTk : ∀ k : Fin 3, T k ≤ 4 * r₀ / v_min := fun k ↦ by
      have h1 : T k ≤ 2 * τ k := (hT_rel k).2.trans (by nlinarith [hτ_pos k])
      have h2 : τ k ≤ 2 * r₀ / v_min :=
        (div_le_div_of_nonneg_right (by linarith [(hε k).2]) (hv_pos k).le).trans
          (div_le_div_of_nonneg_left (by positivity) hv_min (hvi k))
      linarith [show 2 * (2 * r₀ / v_min) = 4 * r₀ / v_min by ring]
    dsimp only [Ttot]
    linarith [hTk 0, hTk 1, hTk 2,
      show 4 * r₀ / v_min + 4 * r₀ / v_min + 4 * r₀ / v_min = 12 * r₀ / v_min by ring]
  have hTtot_err : Ttot * ((K 0 + K 1 + K 2) / Ttot) ≤ η / 2 := by
    have hr_bd : r₀ ≤ v_min * η / (24 * (M + lam * η / 4 + 1)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have h1 : 12 * r₀ / v_min * (M + lam * η / 4) ≤ η / 2 := by
      have hmul : 24 * (M + lam * η / 4 + 1) * r₀ ≤ v_min * η := by
        have := (le_div_iff₀ (by positivity : 0 < 24 * (M + lam * η / 4 + 1))).mp hr_bd; linarith
      rw [div_mul_eq_mul_div, div_le_iff₀ hv_min]; nlinarith
    exact (mul_le_mul hTtot_le hK_le_M
      (div_nonneg (by linarith [hK_nn 0, hK_nn 1, hK_nn 2]) hTtot_pos.le) (by positivity)).trans h1
  intro i
  have hVi_bd : V i ≤ ((K 0 + K 1 + K 2) / Ttot) / lam + Ttot * ((K 0 + K 1 + K 2) / Ttot) := by
    have h1 := (mul_le_mul_of_nonneg_right h1exp (hV_nn i)).trans (hcyc_V i)
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 1 + lam * Ttot)] at h1
    have h2 : V i ≤ ((K 0 + K 1 + K 2) * (1 + lam * Ttot)) / (lam * Ttot) :=
      (le_div_iff₀ (by positivity : 0 < lam * Ttot)).mpr (by linarith)
    refine h2.trans_eq ?_
    field_simp [hlam.ne', hTtot_pos.ne']
  have hdiv : ((K 0 + K 1 + K 2) / Ttot) / lam ≤ avg_τ / lam + η / 2 :=
    (div_le_div_of_nonneg_right havg_T_le hlam.le).trans_eq (by field_simp [hlam.ne'])
  change V i ≤ avg_τ / lam + η; linarith

/-- **Parametric linear-barrier lower bound across all three branches**: if
`c₀ < c' < stateConstraintValIci lam (f i) (ℓ i) (hf i) 0 0` for all `i : Fin 3`, and `p i` is
the infimum negative-velocity slope at `0` for level `c'`, then uniformly for small positive
thresholds `ε : Fin 3 → (0, r₀)` satisfying `0 < ε 0 * p 0 + ε 1 * p 1 + ε 2 * p 2`, at least one
branch satisfies `c₀ < threeThermostatExtVal lam ε f ℓ hf i (ε i)`. -/
theorem threeThermostatExtVal_ge_of_weighted_sum_slopes_pos {lam c₀ c' : ℝ}
    {f ℓ : Fin 3 → ℝ → A → ℝ} (hlam : 0 < lam)
    (hf : ∀ i, IsBranchDynamics (f i)) (hℓ : ∀ i, IsBranchCost (ℓ i))
    (hctrl : ∀ i, IsBranchControllable (f i))
    (hc₀ : c₀ < c') (hc' : ∀ i, c' < stateConstraintValIci lam (f i) (ℓ i) (hf i) 0 0) :
    let p : Fin 3 → ℝ := fun i ↦
      sInf {r : ℝ | ∃ a : A, f i 0 a < 0 ∧ r = (ℓ i 0 a - lam * c') / (-f i 0 a)}
    ∃ r₀ > 0, ∀ ε : Fin 3 → ℝ, (∀ i, ε i ∈ Set.Ioo 0 r₀) →
      0 < ε 0 * p 0 + ε 1 * p 1 + ε 2 * p 2 →
      ∃ i : Fin 3, c₀ < threeThermostatExtVal lam ε f ℓ hf i (ε i) := by
  intro p
  choose ε₀ hε₀ hlin using fun i ↦ exitValIci_ext_ge_linear hlam (hf i) (hℓ i) (hctrl i) hc₀ (hc' i)
  set r₀ := min3 ε₀
  have hr₀ : 0 < r₀ := lt_min3 hε₀
  refine ⟨r₀, hr₀, fun ε hε hpos ↦ ?_⟩
  by_contra hnot
  push Not at hnot
  have hε_pos : ∀ i, 0 < ε i := fun i ↦ (hε i).1
  have hε_mem : ∀ i, ε i ∈ Set.Ioo 0 (ε₀ i) := fun i ↦ ⟨(hε i).1, (hε i).2.trans_le (min3_le ε₀ i)⟩
  have hstep : ∀ i : Fin 3,
      threeThermostatExtVal lam ε f ℓ hf (i + 1) (ε (i + 1)) + 2 * ε i * p i ≤
        threeThermostatExtVal lam ε f ℓ hf i (ε i) := fun i ↦ by
    have hEq := threeThermostatExtVal_eq_exitValIci hlam hε_pos hf hℓ hctrl i (ε i)
      (by linarith [hε_pos i])
    rw [hEq]
    exact hlin i (ε i) (hε_mem i) (threeThermostatExtVal lam ε f ℓ hf (i + 1) (ε (i + 1)))
      (hnot (i + 1))
  have h0 : threeThermostatExtVal lam ε f ℓ hf 1 (ε 1) + 2 * ε 0 * p 0 ≤
      threeThermostatExtVal lam ε f ℓ hf 0 (ε 0) := hstep 0
  have h1 : threeThermostatExtVal lam ε f ℓ hf 2 (ε 2) + 2 * ε 1 * p 1 ≤
      threeThermostatExtVal lam ε f ℓ hf 1 (ε 1) := hstep 1
  have h2 : threeThermostatExtVal lam ε f ℓ hf 0 (ε 0) + 2 * ε 2 * p 2 ≤
      threeThermostatExtVal lam ε f ℓ hf 2 (ε 2) := hstep 2
  linarith

end ThreeBranchSection4Bounds

end Papers.arxiv_1710_07160
