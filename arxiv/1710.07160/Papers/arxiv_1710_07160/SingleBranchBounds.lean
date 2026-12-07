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

public import Papers.arxiv_1710_07160.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Single-Branch Controllability, Value Bounds, Periodic Excursions, and Chattering Slopes

This module develops single-branch local controllability, trajectory monotonicity, small-time
constant-control steering, boundedness and monotonicity of state-constraint and exit-time value
functions on half-lines `[a, ∞)` and `(-∞, b]`, periodic-excursion estimates, boundary datum
equality, and chattering slope bounds for Bagagiolo and Maggistro (`arXiv:1710.07160v3`), proved
under standard Lean axioms.

## Main declarations

* `IsControllableAt`, `isControllableAt_zero_iff`, `IsControllableAt.reflect`,
  `IsControllableAt.extendRight0`, `IsControllableAt.extendLeft0`: local boundary controllability.
* `branchTraj_mono_initial`, `exists_const_control_reach`, `exists_const_control_reach_neg`:
  one-dimensional trajectory comparison and small-time constant-control steering.
* `stateConstraintValIci_nonneg`, `stateConstraintValIci_le_div`,
  `isBoundedOn_stateConstraintValIci`, `exitValIci_nonneg`, `exitValIci_le_max`,
  `isBoundedOn_exitValIci`, `exitValIci_le_stateConstraintValIci`, `exitValIci_le_of_le_datum`,
  `abs_exitValIci_sub_le`, `exitValIci_le_datum_at_boundary`, and reflected `Iic` counterparts.
* `stateConstraintValIci_le_periodic_excursion`, `exitValIci_at_boundary_eq_of_le_stateConstraint`,
  `chattering_convex_le_stateConstraint`, `branch_slope_lower_le_upper`, `branch_zero_vel_cost_gt`,
  `hamiltonian_le_zero_at_inf_neg_slope`, `exists_slope_hamiltonian_le_of_lt_stateConstraint`.

## Source correspondence

* `\label{sec:3}`, `\label{s2}`, `\label{th:sistemapprox}`, `\label{s1}`, `\label{th:2junction}`:
  single-branch value bounds, periodic-excursion estimates, boundary equality, and chattering slope
  bounds.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_1710_07160

/-! ### Section 1: Local Controllability, Monotonicity, Steering, and Value Bounds -/

section Controllability

variable {A : Type*}

/-- Local two-sided controllability of dynamics `f` at a boundary point `a : ℝ`. -/
def IsControllableAt (f : ℝ → A → ℝ) (a : ℝ) : Prop :=
  (∃ a_neg, f a a_neg < 0) ∧ (∃ a_pos, 0 < f a a_pos)

theorem isControllableAt_def (f : ℝ → A → ℝ) (a : ℝ) :
    IsControllableAt f a = ((∃ a_neg, f a a_neg < 0) ∧ (∃ a_pos, 0 < f a a_pos)) := by
  rw [IsControllableAt]

@[grind =]
theorem isControllableAt_iff {f : ℝ → A → ℝ} {a : ℝ} :
    IsControllableAt f a ↔ (∃ a_neg, f a a_neg < 0) ∧ (∃ a_pos, 0 < f a a_pos) := by
  rw [isControllableAt_def]

theorem isControllableAt_zero_iff {f : ℝ → A → ℝ} :
    IsControllableAt f 0 ↔ IsBranchControllable f := by
  rw [isControllableAt_iff, isBranchControllable_iff]
  exact ⟨fun ⟨⟨a_neg, h_neg⟩, ⟨a_pos, h_pos⟩⟩ ↦ ⟨a_neg, a_pos, h_neg, h_pos⟩,
    fun ⟨a_neg, a_pos, h_neg, h_pos⟩ ↦ ⟨⟨a_neg, h_neg⟩, ⟨a_pos, h_pos⟩⟩⟩

theorem IsControllableAt.nonempty {f : ℝ → A → ℝ} {a : ℝ} (h : IsControllableAt f a) :
    Nonempty A := by
  rcases h.1 with ⟨u, _⟩; exact ⟨u⟩

theorem IsControllableAt.reflect {f : ℝ → A → ℝ} {a : ℝ} (h : IsControllableAt f a) :
    IsControllableAt (fun x u ↦ -f (-x) u) (-a) := by
  rcases isControllableAt_iff.mp h with ⟨⟨a_neg, h_neg⟩, ⟨a_pos, h_pos⟩⟩
  exact isControllableAt_iff.mpr ⟨⟨a_pos, by simpa using h_pos⟩, ⟨a_neg, by simpa using h_neg⟩⟩

theorem IsControllableAt.extendRight0 {f : ℝ → A → ℝ} (h : IsBranchControllable f)
    {a : ℝ} (ha : a ≤ 0) : IsControllableAt (Papers.arxiv_1710_07160.extendRight0 f) a := by
  rcases isBranchControllable_iff.mp h with ⟨a_neg, a_pos, h_neg, h_pos⟩
  exact isControllableAt_iff.mpr
    ⟨⟨a_neg, by rwa [extendRight0_of_nonpos f ha]⟩, ⟨a_pos, by rwa [extendRight0_of_nonpos f ha]⟩⟩

theorem IsControllableAt.extendLeft0 {f : ℝ → A → ℝ} (h : IsBranchControllable f)
    {b : ℝ} (hb : 0 ≤ b) : IsControllableAt (Papers.arxiv_1710_07160.extendLeft0 f) b := by
  rcases isBranchControllable_iff.mp h with ⟨a_neg, a_pos, h_neg, h_pos⟩
  exact isControllableAt_iff.mpr
    ⟨⟨a_neg, by rwa [extendLeft0_of_nonneg f hb]⟩, ⟨a_pos, by rwa [extendLeft0_of_nonneg f hb]⟩⟩

end Controllability

section HelpersAndSteering

variable {A : Type*} [TopologicalSpace A] [MeasurableSpace A] [OpensMeasurableSpace A]

private lemma measurable_branchCost {f ℓ : ℝ → A → ℝ} (hf : IsBranchDynamics f)
    (hℓ : IsBranchCost ℓ) {α : ℝ → A} (hα : Measurable α) (x₀ : ℝ) :
    Measurable (fun t ↦ ℓ (branchTraj f hf α hα x₀ t) (α t)) :=
  hℓ.continuous_uncurry.measurable.comp ((continuous_branchTraj hf hα x₀).measurable.prodMk hα)

private lemma integrableOn_exp_branchCost {lam : ℝ} {f ℓ : ℝ → A → ℝ}
    (hlam : 0 < lam) (hf : IsBranchDynamics f) (hℓ : IsBranchCost ℓ)
    {α : ℝ → A} (hα : Measurable α) (x₀ : ℝ) :
    IntegrableOn (fun t ↦ Real.exp (-lam * t) * ℓ (branchTraj f hf α hα x₀ t) (α t)) (Ioi 0) := by
  rcases hℓ.exists_bound with ⟨M, _, hM⟩
  refine integrableOn_exp_neg_mul_of_bdd (M := M) hlam
    (measurable_branchCost hf hℓ hα x₀).aestronglyMeasurable fun t _ ↦ ?_
  rw [abs_of_nonneg (hℓ.nonneg _ _)]; exact hM _ _

private lemma intervalIntegrable_exp_branchCost {lam : ℝ} {f ℓ : ℝ → A → ℝ}
    (hlam : 0 < lam) (hf : IsBranchDynamics f) (hℓ : IsBranchCost ℓ)
    {α : ℝ → A} (hα : Measurable α) (x₀ : ℝ) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) :
    IntervalIntegrable (fun t ↦ Real.exp (-lam * t) * ℓ (branchTraj f hf α hα x₀ t) (α t))
      volume t₁ t₂ := by
  have hint := integrableOn_exp_branchCost hlam hf hℓ hα x₀
  rcases le_total t₁ t₂ with h | h
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le h).mpr
      (hint.mono_set fun t ht ↦ lt_of_le_of_lt ht₁ ht.1)
  · exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le h).mpr
      (hint.mono_set fun t ht ↦ lt_of_le_of_lt ht₂ ht.1)).symm

private lemma integral_exp_neg_mul_eq {lam T : ℝ} (hlam : 0 < lam) :
    (∫ t in (0 : ℝ)..T, Real.exp (-lam * t)) = (1 - Real.exp (-lam * T)) / lam := by
  have hd : ∀ t ∈ uIcc (0 : ℝ) T,
      HasDerivAt (fun s ↦ -Real.exp (-lam * s) / lam) (Real.exp (-lam * t)) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun s ↦ -Real.exp (-lam * s) / lam)
        (-(Real.exp (-lam * t) * (-lam)) / lam) t := by
      simpa using (((hasDerivAt_id t).const_mul (-lam)).exp.neg).div_const lam
    have hval : -(Real.exp (-lam * t) * (-lam)) / lam = Real.exp (-lam * t) := by
      field_simp [hlam.ne']
    rwa [hval] at h1
  have hint : IntervalIntegrable (fun s ↦ Real.exp (-lam * s)) volume 0 T :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 T
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  simp only [mul_zero, Real.exp_zero]; field_simp; ring

private lemma exitCostFunctional_ge_min_zero {lam g : ℝ} {c : ℝ → ℝ} {τ : WithTop ℝ}
    (hlam : 0 < lam) (hc : ∀ t ≥ 0, 0 ≤ c t) (hτ : ((0 : ℝ) : WithTop ℝ) ≤ τ) :
    min 0 g ≤ exitCostFunctional lam c g τ := by
  cases τ with
  | top =>
    rw [exitCostFunctional_top]
    exact (min_le_left 0 g).trans (discountedCost_nonneg fun t ht ↦ hc t ht.le)
  | coe T =>
    have hT : 0 ≤ T := WithTop.coe_le_coe.mp hτ
    have hint : 0 ≤ ∫ t in (0 : ℝ)..T, Real.exp (-lam * t) * c t :=
      intervalIntegral.integral_nonneg hT fun t ht ↦ mul_nonneg (Real.exp_nonneg _) (hc t ht.1)
    have hexp_le : Real.exp (-lam * T) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hterm : min 0 g ≤ Real.exp (-lam * T) * g := by
      rcases le_total 0 g with hg | hg
      · exact (min_le_left 0 g).trans (mul_nonneg (Real.exp_nonneg _) hg)
      · exact (min_le_right 0 g).trans (by nlinarith [Real.exp_pos (-lam * T)])
    rw [exitCostFunctional_coe]; linarith

private lemma exitCostFunctional_le_max {lam M g : ℝ} {c : ℝ → ℝ} {τ : WithTop ℝ}
    (hlam : 0 < lam) (hc : Measurable c) (hc0 : ∀ t ≥ 0, 0 ≤ c t) (hM : ∀ t ≥ 0, c t ≤ M)
    (hτ : ((0 : ℝ) : WithTop ℝ) ≤ τ) :
    exitCostFunctional lam c g τ ≤ max (M / lam) g := by
  have hM0 : 0 ≤ M := (hc0 0 le_rfl).trans (hM 0 le_rfl)
  cases τ with
  | top =>
    rw [exitCostFunctional_top]
    have habs := abs_discountedCost_le_div hlam hc.aestronglyMeasurable
      (fun t ht ↦ by rw [abs_of_nonneg (hc0 t ht.le)]; exact hM t ht.le)
    exact (le_abs_self _).trans (habs.trans (le_max_left _ _))
  | coe T =>
    have hT : 0 ≤ T := WithTop.coe_le_coe.mp hτ
    rw [exitCostFunctional_coe]
    have hint_c : IntervalIntegrable (fun t ↦ Real.exp (-lam * t) * c t) volume 0 T := by
      have hi := integrableOn_exp_neg_mul_of_bdd (M := M) hlam hc.aestronglyMeasurable
        (fun t ht ↦ by rw [abs_of_nonneg (hc0 t ht.le)]; exact hM t ht.le)
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
        (hi.mono_set Ioc_subset_Ioi_self)
    have hint_M : IntervalIntegrable (fun t ↦ Real.exp (-lam * t) * M) volume 0 T :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        continuous_const).intervalIntegrable 0 T
    have hmono := intervalIntegral.integral_mono_on hT hint_c hint_M fun t ht ↦
      mul_le_mul_of_nonneg_left (hM t ht.1) (Real.exp_nonneg _)
    rw [intervalIntegral.integral_mul_const, integral_exp_neg_mul_eq hlam] at hmono
    have he1 : Real.exp (-lam * T) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have he0 : 0 ≤ Real.exp (-lam * T) := Real.exp_nonneg _
    have hconv : (1 - Real.exp (-lam * T)) / lam * M + Real.exp (-lam * T) * g ≤
        (1 - Real.exp (-lam * T)) * max (M / lam) g + Real.exp (-lam * T) * max (M / lam) g := by
      have h1 : (1 - Real.exp (-lam * T)) / lam * M = (1 - Real.exp (-lam * T)) * (M / lam) := by
        ring
      rw [h1]
      exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith))
        (mul_le_mul_of_nonneg_left (le_max_right _ _) he0)
    linarith

private lemma firstExitIci_const_eq_zero_of_neg {f : ℝ → A → ℝ} (hf : IsBranchDynamics f)
    {a : ℝ} {a_neg : A} (hneg : f a a_neg < 0) :
    firstExitIci a (branchTraj f hf (fun _ ↦ a_neg) measurable_const a) =
      ((0 : ℝ) : WithTop ℝ) := by
  let y := branchTraj f hf (fun _ ↦ a_neg) measurable_const a
  refine le_antisymm ?_ (zero_le_firstExitIci a y)
  have hle : ∀ t : ℝ, 0 < t → firstExitIci a y ≤ (t : WithTop ℝ) := by
    intro t ht
    set v := -f a a_neg
    have hv : 0 < v := neg_pos.mpr hneg
    set t' := min t (v / (2 * hf.lip * hf.bound))
    have hden : 0 < 2 * hf.lip * hf.bound := mul_pos (mul_pos zero_lt_two hf.lip_pos) hf.bound_pos
    have ht' : 0 < t' := lt_min ht (div_pos hv hden)
    have ht'_le : t' ≤ t := min_le_left _ _
    have hy_lt : y t' < a := by
      have hint_f : IntervalIntegrable (fun s ↦ f (y s) a_neg) volume 0 t' :=
        ((hf.continuous_uncurry.comp ((continuous_branchTraj hf measurable_const a).prodMk
          continuous_const)).intervalIntegrable 0 t')
      have hle_int : (∫ s in (0 : ℝ)..t', f (y s) a_neg) ≤ ∫ _ in (0 : ℝ)..t', (-v / 2) := by
        refine intervalIntegral.integral_mono_on ht'.le hint_f intervalIntegrable_const
          fun s hs ↦ ?_
        have hys : |y s - a| ≤ hf.bound * s := by
          simpa only [branchTraj_zero, sub_zero, abs_of_nonneg hs.1] using
            abs_branchTraj_sub_le hf measurable_const a hf.abs_le_bound hs.1 le_rfl
        have hlip : |f (y s) a_neg - f a a_neg| ≤ hf.lip * (hf.bound * s) :=
          (hf.abs_sub_le_lip (y s) a a_neg).trans
            (mul_le_mul_of_nonneg_left hys hf.lip_pos.le)
        have hprod : hf.lip * (hf.bound * s) ≤ v / 2 := by
          have hs_le : s ≤ v / (2 * hf.lip * hf.bound) := hs.2.trans (min_le_right _ _)
          have h1 : s * (2 * hf.lip * hf.bound) ≤ v := (le_div_iff₀ hden).mp hs_le
          linarith
        linarith [(abs_le.mp hlip).2]
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle_int
      have hy_eq := branchTraj_eq_add_intervalIntegral (α := fun _ ↦ a_neg) hf
        measurable_const a ht'.le
      change y t' = a + ∫ s in (0 : ℝ)..t', f (y s) a_neg at hy_eq
      nlinarith
    have hex : firstExitIci a y ≤ (t' : WithTop ℝ) := by
      rw [firstExitIci_def]
      exact csInf_le ⟨((0 : ℝ) : WithTop ℝ), by
          rintro _ ⟨r, hr, rfl⟩; exact WithTop.coe_le_coe.mpr hr.1⟩
        ⟨t', ⟨ht'.le, hy_lt⟩, rfl⟩
    exact hex.trans (WithTop.coe_le_coe.mpr ht'_le)
  cases hτ : firstExitIci a y with
  | top =>
    have h1 := hle 1 zero_lt_one; rw [hτ] at h1
    exact absurd (WithTop.top_le_iff.mp h1) WithTop.coe_ne_top
  | coe T =>
    rw [WithTop.coe_le_coe]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have h1 := hle (ε : ℝ) hε; rw [hτ, WithTop.coe_le_coe] at h1; linarith

/-- One-dimensional non-crossing monotonicity of controlled Carathéodory trajectories in the
initial state. -/
theorem branchTraj_mono_initial {f : ℝ → A → ℝ} (hf : IsBranchDynamics f)
    {α : ℝ → A} (hα : Measurable α) {x₁ x₂ : ℝ} (h12 : x₁ ≤ x₂) {t : ℝ} (ht : 0 ≤ t) :
    branchTraj f hf α hα x₁ t ≤ branchTraj f hf α hα x₂ t := by
  by_contra! hlt
  let g : ℝ → ℝ := fun s ↦ branchTraj f hf α hα x₂ s - branchTraj f hf α hα x₁ s
  have hg : ContinuousOn g (Icc 0 t) :=
    ((continuous_branchTraj hf hα x₂).sub (continuous_branchTraj hf hα x₁)).continuousOn
  have hmem : (0 : ℝ) ∈ Icc (g t) (g 0) :=
    ⟨by dsimp only [g]; linarith, by dsimp only [g]; simp [h12]⟩
  rcases intermediate_value_Icc' ht hg hmem with ⟨t₀, ht₀, ht₀_eq⟩
  have heq₀ : branchTraj f hf α hα x₁ t₀ = branchTraj f hf α hα x₂ t₀ := by
    dsimp only [g] at ht₀_eq; linarith
  have hsub : 0 ≤ t - t₀ := sub_nonneg.mpr ht₀.2
  have h1 := branchTraj_add hf hα x₁ ht₀.1 hsub
  have h2 := branchTraj_add hf hα x₂ ht₀.1 hsub
  rw [add_sub_cancel, heq₀] at h1; rw [add_sub_cancel] at h2; linarith

private lemma exists_const_control_reach_bounds {f : ℝ → A → ℝ} (hf : IsBranchDynamics f)
    {a₀ : A} {x y v_lo v_hi : ℝ} (hxy : x ≤ y) (hlo : 0 < v_lo)
    (hvel : ∀ z ∈ Icc x y, v_lo ≤ f z a₀ ∧ f z a₀ ≤ v_hi) :
    ∃ T : ℝ, (y - x) / v_hi ≤ T ∧ T ≤ (y - x) / v_lo ∧
      branchTraj f hf (fun _ ↦ a₀) measurable_const x T = y ∧
      ∀ t ∈ Icc 0 T, branchTraj f hf (fun _ ↦ a₀) measurable_const x t ∈ Icc x y := by
  let z := branchTraj f hf (fun _ ↦ a₀) measurable_const x
  have hz_cont : Continuous z := continuous_branchTraj hf measurable_const x
  have hz_ge : ∀ t ≥ 0, x ≤ z t := firstExitIci_eq_top_iff.mp <|
    firstExitIci_eq_top_of_nonneg_control hf measurable_const
      (fun _ _ ↦ hlo.le.trans (hvel x ⟨le_rfl, hxy⟩).1) le_rfl
  let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ y ≤ z t}
  have hS_closed : IsClosed S := isClosed_Ici.inter (isClosed_Ici.preimage hz_cont)
  have hS_bdd : BddBelow S := ⟨0, fun _ h ↦ h.1⟩
  set Tmax := (y - x) / v_lo
  have hTmax0 : 0 ≤ Tmax := div_nonneg (sub_nonneg.mpr hxy) hlo.le
  have hS_ex : ∃ t ∈ S, t ≤ Tmax := by
    by_cases hstay : ∀ t ∈ Icc 0 Tmax, z t ≤ y
    · refine ⟨Tmax, ⟨hTmax0, ?_⟩, le_rfl⟩
      have hi : IntervalIntegrable (fun s ↦ f (z s) a₀) volume 0 Tmax :=
        (hf.continuous_uncurry.comp (hz_cont.prodMk continuous_const)).intervalIntegrable 0 Tmax
      have hge := intervalIntegral.integral_mono_on hTmax0 intervalIntegrable_const hi
        fun s hs ↦ (hvel (z s) ⟨hz_ge s hs.1, hstay s hs⟩).1
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hge
      have hzeq := branchTraj_eq_add_intervalIntegral (α := fun _ ↦ a₀) hf measurable_const x hTmax0
      change z Tmax = x + ∫ s in (0 : ℝ)..Tmax, f (z s) a₀ at hzeq
      have hmul : Tmax * v_lo = y - x := div_mul_cancel₀ _ hlo.ne'
      linarith
    · push Not at hstay; rcases hstay with ⟨t, ht, hgt⟩
      exact ⟨t, ⟨ht.1, hgt.le⟩, ht.2⟩
  rcases hS_ex with ⟨t₁, ht₁S, ht₁_le⟩
  set T := sInf S
  have hTS : T ∈ S := hS_closed.csInf_mem ⟨t₁, ht₁S⟩ hS_bdd
  have hT_le : T ≤ Tmax := (csInf_le hS_bdd ht₁S).trans ht₁_le
  have hlt_before : ∀ t ∈ Ico 0 T, z t < y := fun t ht ↦ by
    by_contra! hge; exact not_lt.mpr (csInf_le hS_bdd ⟨ht.1, hge⟩) ht.2
  have hzT : z T = y := by
    refine le_antisymm ?_ hTS.2
    rcases eq_or_lt_of_le hTS.1 with h0 | hpos
    · rw [← h0]; simpa [z] using hxy
    · have htend : Tendsto (fun n : ℕ ↦ T - T / ((n : ℝ) + 2)) atTop (𝓝 T) := by
        have h0 : Tendsto (fun n : ℕ ↦ T / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using tendsto_const_nhds.sub h0
      exact isClosed_Iic.mem_of_tendsto (hz_cont.continuousAt.tendsto.comp htend)
        (Eventually.of_forall fun n ↦ (hlt_before _ ⟨by
          have : T / ((n : ℝ) + 2) ≤ T := div_le_self hpos.le (by linarith)
          linarith, sub_lt_self T (by positivity)⟩).le)
  have hstayT : ∀ t ∈ Icc 0 T, z t ∈ Icc x y := fun t ht ↦ ⟨hz_ge t ht.1, by
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · exact hzT.le
    · exact (hlt_before t ⟨ht.1, hlt⟩).le⟩
  have hv_hi_pos : 0 < v_hi :=
    hlo.trans_le ((hvel x ⟨le_rfl, hxy⟩).1.trans (hvel x ⟨le_rfl, hxy⟩).2)
  have hT_ge : (y - x) / v_hi ≤ T := by
    rw [div_le_iff₀ hv_hi_pos]
    have hi : IntervalIntegrable (fun s ↦ f (z s) a₀) volume 0 T :=
      (hf.continuous_uncurry.comp (hz_cont.prodMk continuous_const)).intervalIntegrable 0 T
    have hle := intervalIntegral.integral_mono_on hTS.1 hi intervalIntegrable_const
      fun s hs ↦ (hvel (z s) (hstayT s hs)).2
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle
    have hzeq := branchTraj_eq_add_intervalIntegral (α := fun _ ↦ a₀) hf measurable_const x hTS.1
    change z T = x + ∫ s in (0 : ℝ)..T, f (z s) a₀ at hzeq
    linarith
  exact ⟨T, hT_ge, hT_le, hzT, hstayT⟩

/-- Small-time steering from `x` to `y` (`x ≤ y`) near `x₀` using a positive-velocity control
`f x₀ a₀ > 0`. -/
theorem exists_const_control_reach {f : ℝ → A → ℝ} (hf : IsBranchDynamics f)
    {x₀ : ℝ} {a₀ : A} (hpos : 0 < f x₀ a₀) :
    ∃ r > 0, ∀ x y : ℝ, |x - x₀| ≤ r → |y - x₀| ≤ r → x ≤ y →
      ∃ T : ℝ, 0 ≤ T ∧ T ≤ 2 * |y - x| / |f x₀ a₀| ∧
        branchTraj f hf (fun _ ↦ a₀) measurable_const x T = y ∧
        ∀ t ∈ Icc 0 T, branchTraj f hf (fun _ ↦ a₀) measurable_const x t ∈ Icc x y := by
  set r := f x₀ a₀ / (2 * hf.lip)
  have hr : 0 < r := div_pos hpos (by linarith [hf.lip_pos])
  refine ⟨r, hr, fun x y hx hy hxy ↦ ?_⟩
  have hvel : ∀ z ∈ Icc x y, f x₀ a₀ / 2 ≤ f z a₀ ∧ f z a₀ ≤ 3 * f x₀ a₀ / 2 := fun z hz ↦ by
    have hzx : |z - x₀| ≤ r := abs_le.mpr ⟨by linarith [(abs_le.mp hx).1, hz.1],
      by linarith [(abs_le.mp hy).2, hz.2]⟩
    have hlip := (hf.abs_sub_le_lip z x₀ a₀).trans (mul_le_mul_of_nonneg_left hzx hf.lip_pos.le)
    have hlr : hf.lip * r = f x₀ a₀ / 2 := by
      dsimp only [r]; field_simp [hf.lip_pos.ne']
    rw [hlr] at hlip
    exact ⟨by linarith [(abs_le.mp hlip).1], by linarith [(abs_le.mp hlip).2]⟩
  rcases exists_const_control_reach_bounds hf hxy (by positivity) hvel with
    ⟨T, hT_ge, hT_le, hreach, hstay⟩
  refine ⟨T, le_trans (div_nonneg (sub_nonneg.mpr hxy) (by positivity)) hT_ge, ?_, hreach, hstay⟩
  rw [abs_of_nonneg (sub_nonneg.mpr hxy), abs_of_pos hpos]
  exact hT_le.trans_eq (by field_simp [hpos.ne'])

/-- Small-time steering from `x` to `y` (`y ≤ x`) near `x₀` using a negative-velocity control
`f x₀ a₀ < 0`. -/
theorem exists_const_control_reach_neg {f : ℝ → A → ℝ} (hf : IsBranchDynamics f)
    {x₀ : ℝ} {a₀ : A} (hneg : f x₀ a₀ < 0) :
    ∃ r > 0, ∀ x y : ℝ, |x - x₀| ≤ r → |y - x₀| ≤ r → y ≤ x →
      ∃ T : ℝ, 0 ≤ T ∧ T ≤ 2 * |y - x| / |f x₀ a₀| ∧
        branchTraj f hf (fun _ ↦ a₀) measurable_const x T = y ∧
        ∀ t ∈ Icc 0 T, branchTraj f hf (fun _ ↦ a₀) measurable_const x t ∈ Icc y x := by
  have hpos : 0 < -f (-(-x₀)) a₀ := by simpa using hneg
  rcases exists_const_control_reach hf.reflect (x₀ := -x₀) (a₀ := a₀) hpos with ⟨r, hr, hst⟩
  refine ⟨r, hr, fun x y hx hy hyx ↦ ?_⟩
  have hx' : |-x - -x₀| ≤ r := by rw [show -x - -x₀ = -(x - x₀) by ring, abs_neg]; exact hx
  have hy' : |-y - -x₀| ≤ r := by rw [show -y - -x₀ = -(y - x₀) by ring, abs_neg]; exact hy
  rcases hst (-x) (-y) hx' hy' (neg_le_neg hyx) with ⟨T, hT0, hTle, hreach, hstay⟩
  refine ⟨T, hT0, ?_, ?_, fun t ht ↦ ?_⟩
  · simpa [show -y - -x = x - y by ring, abs_sub_comm, abs_neg] using hTle
  · rw [branchTraj_reflect hf measurable_const x T] at hreach; linarith
  · have h := hstay t ht; rw [branchTraj_reflect hf measurable_const x t] at h
    exact ⟨by linarith [h.2], by linarith [h.1]⟩

end HelpersAndSteering

section ValueBounds

variable {A : Type*} [TopologicalSpace A] [MeasurableSpace A] [OpensMeasurableSpace A]

theorem stateConstraintValIci_nonneg {lam a x₀ : ℝ} {f ℓ : ℝ → A → ℝ}
    (hf : IsBranchDynamics f) (hℓ : IsBranchCost ℓ) :
    0 ≤ stateConstraintValIci lam f ℓ hf a x₀ := by
  rw [stateConstraintValIci_def]
  refine Real.sInf_nonneg ?_
  rintro J ⟨α, hα, _, rfl⟩
  exact discountedCost_nonneg fun t _ ↦ hℓ.nonneg _ _

theorem stateConstraintValIci_le_of_admissible {lam a x₀ : ℝ} {f ℓ : ℝ → A → ℝ}
    (hf : IsBranchDynamics f) (hℓ : IsBranchCost ℓ)
    (α : ℝ → A) (hα : Measurable α) (hadm : ∀ t ≥ 0, a ≤ branchTraj f hf α hα x₀ t) :
    stateConstraintValIci lam f ℓ hf a x₀ ≤
      discountedCost lam (fun t ↦ ℓ (branchTraj f hf α hα x₀ t) (α t)) := by
  rw [stateConstraintValIci_def]
  exact csInf_le ⟨0, by
      rintro _ ⟨_, _, _, rfl⟩; exact discountedCost_nonneg fun _ _ ↦ hℓ.nonneg _ _⟩
    ⟨α, hα, hadm, rfl⟩

theorem stateConstraintValIci_le_div {lam M a x₀ : ℝ} {f ℓ : ℝ → A → ℝ}
    (hlam : 0 < lam) (hf : IsBranchDynamics f) (hℓ : IsBranchCost ℓ)
    (hM : ∀ x u, ℓ x u ≤ M) (ha_in : ∃ u : A, 0 ≤ f a u) (hx₀ : a ≤ x₀) :
    stateConstraintValIci lam f ℓ hf a x₀ ≤ M / lam := by
  rcases ha_in with ⟨u, hu⟩
  have hadm : ∀ t ≥ 0, a ≤ branchTraj f hf (fun _ ↦ u) measurable_const x₀ t :=
    firstExitIci_eq_top_iff.mp (firstExitIci_eq_top_of_nonneg_control hf measurable_const
      (fun _ _ ↦ hu) hx₀)
  refine (stateConstraintValIci_le_of_admissible hf hℓ (fun _ ↦ u) measurable_const hadm).trans ?_
  exact (le_abs_self _).trans (abs_discountedCost_le_div hlam
    (measurable_branchCost hf hℓ measurable_const x₀).aestronglyMeasurable
    fun t _ ↦ by rw [abs_of_nonneg (hℓ.nonneg _ _)]; exact hM _ _)

theorem isBoundedOn_stateConstraintValIci {lam a : ℝ} {f ℓ : ℝ → A → ℝ}
    (hlam : 0 < lam) (hf : IsBranchDynamics f) (hℓ : IsBranchCost ℓ)
    (ha_in : ∃ u : A, 0 ≤ f a u) :
    IsBoundedOn (Set.Ici a) (stateConstraintValIci lam f ℓ hf a) := by
  rcases hℓ.exists_bound with ⟨M, hM0, hM⟩
  refine isBoundedOn_iff.mpr ⟨M / lam, div_nonneg hM0 hlam.le, fun x hx ↦ ?_⟩
  rw [abs_of_nonneg (stateConstraintValIci_nonneg hf hℓ)]
  exact stateConstraintValIci_le_div hlam hf hℓ hM ha_in hx

theorem stateConstraintValIic_nonneg {lam b x₀ : ℝ} {f ℓ : ℝ → A → ℝ}
    (hf : IsBranchDynamics f) (hℓ : IsBranchCost ℓ) :
    0 ≤ stateConstraintValIic lam f ℓ hf b x₀ := by
  rw [stateConstraintValIic_eq_reflect]
  exact stateConstraintValIci_nonneg hf.reflect hℓ.reflect

theorem stateConstraintValIic_le_div {lam M b x₀ : ℝ} {f ℓ : ℝ → A → ℝ}
    (hlam : 0 < lam) (hf : IsBranchDynamics f) (hℓ : IsBranchCost ℓ)
    (hM : ∀ x u, ℓ x u ≤ M) (hb_in : ∃ u : A, f b u ≤ 0) (hx₀ : x₀ ≤ b) :
    stateConstraintValIic lam f ℓ hf b x₀ ≤ M / lam := by
  rw [stateConstraintValIic_eq_reflect]
  rcases hb_in with ⟨u, hu⟩
  exact stateConstraintValIci_le_div hlam hf.reflect hℓ.reflect (fun x a ↦ hM (-x) a)
    ⟨u, by simpa using hu⟩ (neg_le_neg hx₀)

theorem isBoundedOn_stateConstraintValIic {lam b : ℝ} {f ℓ : ℝ → A → ℝ}
    (hlam : 0 < lam) (hf : IsBranchDynamics f) (hℓ : IsBranchCost ℓ)
    (hb_in : ∃ u : A, f b u ≤ 0) :
    IsBoundedOn (Set.Iic b) (stateConstraintValIic lam f ℓ hf b) := by
  rcases hb_in with ⟨u, hu⟩
  have h := isBoundedOn_stateConstraintValIci (lam := lam) (a := -b) hlam hf.reflect hℓ.reflect
    ⟨u, by simpa using hu⟩
  rcases isBoundedOn_iff.mp h with ⟨B, hB, hle⟩
  refine isBoundedOn_iff.mpr ⟨B, hB, fun x hx ↦ ?_⟩
  rw [stateConstraintValIic_eq_reflect]; exact hle (-x) (neg_le_neg hx)

theorem exitValIci_nonneg {lam a g x₀ : ℝ} {f ℓ : ℝ → A → ℝ}
    (hf : IsBranchDynamics f) (hℓ : IsBranchCost ℓ) (hg : 0 ≤ g) :
    0 ≤ exitValIci lam f ℓ hf a g x₀ := by
  rw [exitValIci_def]
  refine Real.sInf_nonneg ?_
  rintro J ⟨α, hα, rfl⟩
  exact exitCostFunctional_nonneg (fun _ _ ↦ hℓ.nonneg _ _) hg (zero_le_firstExitIci _ _)

theorem exitValIci_le_of_control {lam a g x₀ : ℝ} {f ℓ : ℝ → A → ℝ}
    (hlam : 0 < lam) (hf : IsBranchDynamics f) (hℓ : IsBranchCost ℓ)
    (α : ℝ → A) (hα : Measurable α) :
    exitValIci lam f ℓ hf a g x₀ ≤
      exitCostFunctional lam (fun t ↦ ℓ (branchTraj f hf α hα x₀ t) (α t)) g
        (firstExitIci a (branchTraj f hf α hα x₀)) := by
  rw [exitValIci_def]
  exact csInf_le ⟨min 0 g, by
      rintro _ ⟨β, hβ, rfl⟩
      exact exitCostFunctional_ge_min_zero hlam (fun _ _ ↦ hℓ.nonneg _ _)
        (zero_le_firstExitIci _ _)⟩
    ⟨α, hα, rfl⟩

theorem exitValIci_le_max {lam M a g x₀ : ℝ} {f ℓ : ℝ → A → ℝ}
    (hlam : 0 < lam) (hf : IsBranchDynamics f) (hℓ : IsBranchCost ℓ)
    (hM0 : 0 ≤ M) (hM : ∀ x u, ℓ x u ≤ M) :
    exitValIci lam f ℓ hf a g x₀ ≤ max (M / lam) g := by
  rcases isEmpty_or_nonempty A with hE | ⟨⟨u⟩⟩
  · have hemp : {J : ℝ | ∃ (α : ℝ → A) (hα : Measurable α),
        J = exitCostFunctional lam (fun t ↦ ℓ (branchTraj f hf α hα x₀ t) (α t)) g
          (firstExitIci a (branchTraj f hf α hα x₀))} = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ ⟨α, _, _⟩ ↦ hE.false (α 0)
    rw [exitValIci_def, hemp, Real.sInf_empty]
    exact (div_nonneg hM0 hlam.le).trans (le_max_left _ _)
  · exact (exitValIci_le_of_control hlam hf hℓ (fun _ ↦ u) measurable_const).trans
      (exitCostFunctional_le_max hlam (measurable_branchCost hf hℓ measurable_const x₀)
        (fun _ _ ↦ hℓ.nonneg _ _) (fun _ _ ↦ hM _ _) (zero_le_firstExitIci _ _))

theorem isBoundedOn_exitValIci {lam a g : ℝ} {f ℓ : ℝ → A → ℝ}
    (hlam : 0 < lam) (hf : IsBranchDynamics f) (hℓ : IsBranchCost ℓ) :
    IsBoundedOn (Set.Ici a) (exitValIci lam f ℓ hf a g) := by
  rcases hℓ.exists_bound with ⟨M, hM0, hM⟩
  refine isBoundedOn_iff.mpr ⟨M / lam + |g|, by positivity, fun x _ ↦ ?_⟩
  have hup : exitValIci lam f ℓ hf a g x ≤ M / lam + |g| :=
    (exitValIci_le_max hlam hf hℓ hM0 hM).trans
      (max_le (by linarith [abs_nonneg g]) (by linarith [le_abs_self g, div_nonneg hM0 hlam.le]))
  have hlo : -(M / lam + |g|) ≤ exitValIci lam f ℓ hf a g x := by
    rcases isEmpty_or_nonempty A with hE | ⟨⟨u⟩⟩
    · have hemp : {J : ℝ | ∃ (α : ℝ → A) (hα : Measurable α),
          J = exitCostFunctional lam (fun t ↦ ℓ (branchTraj f hf α hα x t) (α t)) g
            (firstExitIci a (branchTraj f hf α hα x))} = ∅ :=
        Set.eq_empty_of_forall_notMem fun _ ⟨α, _, _⟩ ↦ hE.false (α 0)
      rw [exitValIci_def, hemp, Real.sInf_empty]; linarith [div_nonneg hM0 hlam.le, abs_nonneg g]
    · rw [exitValIci_def]
      refine le_csInf ⟨_, fun _ ↦ u, measurable_const, rfl⟩ ?_
      rintro _ ⟨α, hα, rfl⟩
      have hge := exitCostFunctional_ge_min_zero (g := g)
        (c := fun t ↦ ℓ (branchTraj f hf α hα x t) (α t)) hlam (fun _ _ ↦ hℓ.nonneg _ _)
        (zero_le_firstExitIci a (branchTraj f hf α hα x))
      have hmin : -(M / lam + |g|) ≤ min 0 g :=
        le_min (by linarith [div_nonneg hM0 hlam.le, abs_nonneg g])
          (by linarith [neg_le_abs g, div_nonneg hM0 hlam.le])
      exact hmin.trans hge
  exact abs_le.mpr ⟨hlo, hup⟩

theorem exitValIci_le_stateConstraintValIci {lam a g x₀ : ℝ} {f ℓ : ℝ → A → ℝ}
    (hlam : 0 < lam) (hf : IsBranchDynamics f) (hℓ : IsBranchCost ℓ)
    (ha_in : ∃ u : A, 0 ≤ f a u) (hx₀ : a ≤ x₀) :
    exitValIci lam f ℓ hf a g x₀ ≤ stateConstraintValIci lam f ℓ hf a x₀ := by
  rcases ha_in with ⟨u, hu⟩
  have hne : {J : ℝ | ∃ (α : ℝ → A) (hα : Measurable α),
      (∀ t ≥ 0, a ≤ branchTraj f hf α hα x₀ t) ∧
        J = discountedCost lam (fun t ↦ ℓ (branchTraj f hf α hα x₀ t) (α t))}.Nonempty :=
    ⟨_, fun _ ↦ u, measurable_const, firstExitIci_eq_top_iff.mp
      (firstExitIci_eq_top_of_nonneg_control hf measurable_const (fun _ _ ↦ hu) hx₀), rfl⟩
  rw [stateConstraintValIci_def]
  refine le_csInf hne ?_
  rintro _ ⟨α, hα, hadm, rfl⟩
  have hle := exitValIci_le_of_control (a := a) (g := g) (x₀ := x₀) hlam hf hℓ α hα
  rwa [firstExitIci_eq_top_iff.mpr hadm, exitCostFunctional_top] at hle

theorem exitValIci_le_of_le_datum {lam a g₁ g₂ x₀ : ℝ} {f ℓ : ℝ → A → ℝ}
    (hlam : 0 < lam) (hf : IsBranchDynamics f) (hℓ : IsBranchCost ℓ) (hg : g₁ ≤ g₂) :
    exitValIci lam f ℓ hf a g₁ x₀ ≤ exitValIci lam f ℓ hf a g₂ x₀ := by
  rcases isEmpty_or_nonempty A with hE | ⟨⟨u⟩⟩
  · have hemp : ∀ g, {J : ℝ | ∃ (α : ℝ → A) (hα : Measurable α),
        J = exitCostFunctional lam (fun t ↦ ℓ (branchTraj f hf α hα x₀ t) (α t)) g
          (firstExitIci a (branchTraj f hf α hα x₀))} = ∅ := fun g ↦
      Set.eq_empty_of_forall_notMem fun _ ⟨α, _, _⟩ ↦ hE.false (α 0)
    rw [exitValIci_def, exitValIci_def, hemp, hemp]
  · rw [exitValIci_def (g := g₂)]
    refine le_csInf ⟨_, fun _ ↦ u, measurable_const, rfl⟩ ?_
    rintro _ ⟨α, hα, rfl⟩
    refine (exitValIci_le_of_control hlam hf hℓ α hα).trans ?_
    cases hτ : firstExitIci a (branchTraj f hf α hα x₀) with
    | top => rw [exitCostFunctional_top, exitCostFunctional_top]
    | coe T =>
      rw [exitCostFunctional_coe, exitCostFunctional_coe]
      linarith [mul_le_mul_of_nonneg_left hg (Real.exp_nonneg (-lam * T))]

theorem abs_exitValIci_sub_le {lam a g₁ g₂ x₀ : ℝ} {f ℓ : ℝ → A → ℝ}
    (hlam : 0 < lam) (hf : IsBranchDynamics f) (hℓ : IsBranchCost ℓ) :
    |exitValIci lam f ℓ hf a g₁ x₀ - exitValIci lam f ℓ hf a g₂ x₀| ≤ |g₁ - g₂| := by
  have h1 : ∀ h₁ h₂ : ℝ,
      exitValIci lam f ℓ hf a h₁ x₀ - exitValIci lam f ℓ hf a h₂ x₀ ≤ |h₁ - h₂| := by
    intro h₁ h₂
    rcases isEmpty_or_nonempty A with hE | ⟨⟨u⟩⟩
    · have hemp : ∀ g, {J : ℝ | ∃ (α : ℝ → A) (hα : Measurable α),
          J = exitCostFunctional lam (fun t ↦ ℓ (branchTraj f hf α hα x₀ t) (α t)) g
            (firstExitIci a (branchTraj f hf α hα x₀))} = ∅ := fun g ↦
        Set.eq_empty_of_forall_notMem fun _ ⟨α, _, _⟩ ↦ hE.false (α 0)
      rw [exitValIci_def, exitValIci_def, hemp, hemp, sub_self]; exact abs_nonneg _
    · suffices exitValIci lam f ℓ hf a h₁ x₀ - |h₁ - h₂| ≤ exitValIci lam f ℓ hf a h₂ x₀ by
        linarith
      rw [exitValIci_def (g := h₂)]
      refine le_csInf ⟨_, fun _ ↦ u, measurable_const, rfl⟩ ?_
      rintro _ ⟨α, hα, rfl⟩
      have hle := exitValIci_le_of_control (a := a) (g := h₁) (x₀ := x₀) hlam hf hℓ α hα
      have hτ0 := zero_le_firstExitIci a (branchTraj f hf α hα x₀)
      cases hτ : firstExitIci a (branchTraj f hf α hα x₀) with
      | top =>
        rw [hτ, exitCostFunctional_top] at hle; rw [exitCostFunctional_top]
        linarith [abs_nonneg (h₁ - h₂)]
      | coe T =>
        rw [hτ, exitCostFunctional_coe] at hle; rw [exitCostFunctional_coe]
        have hT0 : 0 ≤ T := WithTop.coe_le_coe.mp (hτ ▸ hτ0)
        have he1 : Real.exp (-lam * T) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
        have hdiff : Real.exp (-lam * T) * (h₁ - h₂) ≤ |h₁ - h₂| :=
          (mul_le_mul_of_nonneg_left (le_abs_self _) (Real.exp_nonneg _)).trans
            (mul_le_of_le_one_left (abs_nonneg _) he1)
        linarith
  exact abs_le.mpr ⟨by have := h1 g₂ g₁; rw [abs_sub_comm] at this; linarith, h1 g₁ g₂⟩

theorem exitValIci_le_datum_at_boundary {lam a g : ℝ} {f ℓ : ℝ → A → ℝ}
    (hlam : 0 < lam) (hf : IsBranchDynamics f) (hℓ : IsBranchCost ℓ)
    (ha_out : ∃ a_neg : A, f a a_neg < 0) :
    exitValIci lam f ℓ hf a g a ≤ g := by
  rcases ha_out with ⟨a_neg, hneg⟩
  have hle := exitValIci_le_of_control (a := a) (g := g) (x₀ := a) hlam hf hℓ
    (fun _ ↦ a_neg) measurable_const
  rw [firstExitIci_const_eq_zero_of_neg hf hneg, exitCostFunctional_coe] at hle
  simpa using hle

theorem exitValIic_nonneg {lam b g x₀ : ℝ} {f ℓ : ℝ → A → ℝ}
    (hf : IsBranchDynamics f) (hℓ : IsBranchCost ℓ) (hg : 0 ≤ g) :
    0 ≤ exitValIic lam f ℓ hf b g x₀ := by
  rw [exitValIic_eq_reflect]; exact exitValIci_nonneg hf.reflect hℓ.reflect hg

theorem exitValIic_le_max {lam M b g x₀ : ℝ} {f ℓ : ℝ → A → ℝ}
    (hlam : 0 < lam) (hf : IsBranchDynamics f) (hℓ : IsBranchCost ℓ)
    (hM0 : 0 ≤ M) (hM : ∀ x u, ℓ x u ≤ M) :
    exitValIic lam f ℓ hf b g x₀ ≤ max (M / lam) g := by
  rw [exitValIic_eq_reflect]
  exact exitValIci_le_max hlam hf.reflect hℓ.reflect hM0 (fun x a ↦ hM (-x) a)

theorem isBoundedOn_exitValIic {lam b g : ℝ} {f ℓ : ℝ → A → ℝ}
    (hlam : 0 < lam) (hf : IsBranchDynamics f) (hℓ : IsBranchCost ℓ) :
    IsBoundedOn (Set.Iic b) (exitValIic lam f ℓ hf b g) := by
  rcases isBoundedOn_iff.mp (isBoundedOn_exitValIci (lam := lam) (a := -b) (g := g)
    hlam hf.reflect hℓ.reflect) with ⟨B, hB, hle⟩
  refine isBoundedOn_iff.mpr ⟨B, hB, fun x hx ↦ ?_⟩
  rw [exitValIic_eq_reflect]; exact hle (-x) (neg_le_neg hx)

theorem exitValIic_le_stateConstraintValIic {lam b g x₀ : ℝ} {f ℓ : ℝ → A → ℝ}
    (hlam : 0 < lam) (hf : IsBranchDynamics f) (hℓ : IsBranchCost ℓ)
    (hb_in : ∃ u : A, f b u ≤ 0) (hx₀ : x₀ ≤ b) :
    exitValIic lam f ℓ hf b g x₀ ≤ stateConstraintValIic lam f ℓ hf b x₀ := by
  rw [exitValIic_eq_reflect, stateConstraintValIic_eq_reflect]
  rcases hb_in with ⟨u, hu⟩
  exact exitValIci_le_stateConstraintValIci hlam hf.reflect hℓ.reflect
    ⟨u, by simpa using hu⟩ (neg_le_neg hx₀)

theorem exitValIic_le_of_le_datum {lam b g₁ g₂ x₀ : ℝ} {f ℓ : ℝ → A → ℝ}
    (hlam : 0 < lam) (hf : IsBranchDynamics f) (hℓ : IsBranchCost ℓ) (hg : g₁ ≤ g₂) :
    exitValIic lam f ℓ hf b g₁ x₀ ≤ exitValIic lam f ℓ hf b g₂ x₀ := by
  rw [exitValIic_eq_reflect, exitValIic_eq_reflect]
  exact exitValIci_le_of_le_datum hlam hf.reflect hℓ.reflect hg

theorem abs_exitValIic_sub_le {lam b g₁ g₂ x₀ : ℝ} {f ℓ : ℝ → A → ℝ}
    (hlam : 0 < lam) (hf : IsBranchDynamics f) (hℓ : IsBranchCost ℓ) :
    |exitValIic lam f ℓ hf b g₁ x₀ - exitValIic lam f ℓ hf b g₂ x₀| ≤ |g₁ - g₂| := by
  rw [exitValIic_eq_reflect, exitValIic_eq_reflect]
  exact abs_exitValIci_sub_le hlam hf.reflect hℓ.reflect

theorem exitValIic_le_datum_at_boundary {lam b g : ℝ} {f ℓ : ℝ → A → ℝ}
    (hlam : 0 < lam) (hf : IsBranchDynamics f) (hℓ : IsBranchCost ℓ)
    (hb_out : ∃ a_pos : A, 0 < f b a_pos) :
    exitValIic lam f ℓ hf b g b ≤ g := by
  rw [exitValIic_eq_reflect]
  rcases hb_out with ⟨a_pos, hpos⟩
  exact exitValIci_le_datum_at_boundary hlam hf.reflect hℓ.reflect ⟨a_pos, by simpa using hpos⟩

end ValueBounds

/-! ### Section 2: Periodic Excursions, Boundary Equality, and Chattering Slope Bounds -/

section PeriodicAndChattering

variable {A : Type*} [TopologicalSpace A] [MeasurableSpace A] [OpensMeasurableSpace A]

/-- **Periodic-excursion upper bound**: any closed trajectory excursion on `[0, T]` staying in
`[a, ∞)` with `y(0) = y(T) = a` yields a periodic admissible control bounding
`stateConstraintValIci` at `a`. -/
theorem stateConstraintValIci_le_periodic_excursion {lam a T : ℝ} {f ℓ : ℝ → A → ℝ}
    (hlam : 0 < lam) (hf : IsBranchDynamics f) (hℓ : IsBranchCost ℓ) (hT : 0 < T)
    (α : ℝ → A) (hα : Measurable α)
    (hstay : ∀ t ∈ Icc 0 T, a ≤ branchTraj f hf α hα a t)
    (hret : branchTraj f hf α hα a T = a) :
    stateConstraintValIci lam f ℓ hf a a ≤
      (∫ t in (0 : ℝ)..T, Real.exp (-lam * t) * ℓ (branchTraj f hf α hα a t) (α t)) /
        (1 - Real.exp (-lam * T)) := by
  let y := branchTraj f hf α hα a
  let α_per : ℝ → A := fun t ↦ α (t - T * (⌊t / T⌋ : ℝ))
  have hα_per : Measurable α_per := hα.comp <| measurable_id.sub <|
    measurable_const.mul ((measurable_from_top (f := (Int.cast : ℤ → ℝ))).comp
      (Int.measurable_floor.comp (measurable_id.div_const T)))
  have hper_ctrl : ∀ (n : ℕ) {s : ℝ}, s ∈ Ico 0 T → α_per ((n : ℝ) * T + s) = α s := by
    intro n s hs
    have hfl : ⌊((n : ℝ) * T + s) / T⌋ = (n : ℤ) := by
      rw [Int.floor_eq_iff]; push_cast
      have hdiv : ((n : ℝ) * T + s) / T = (n : ℝ) + s / T := by field_simp [hT.ne']
      rw [hdiv]
      exact ⟨by linarith [div_nonneg hs.1 hT.le], by linarith [(div_lt_one hT).mpr hs.2]⟩
    dsimp only [α_per]; rw [hfl]; push_cast; ring_nf
  have hα_shift : ∀ t : ℝ, α_per (T + t) = α_per t := fun t ↦ by
    have hdiv : (T + t) / T = t / T + (1 : ℤ) := by push_cast; field_simp [hT.ne']; ring
    dsimp only [α_per]; rw [hdiv, Int.floor_add_intCast]; push_cast; ring_nf
  let y_per := branchTraj f hf α_per hα_per a
  have hper_traj : ∀ (n : ℕ), ∀ s ∈ Icc 0 T, y_per ((n : ℝ) * T + s) = y s := by
    intro n; induction n with
    | zero =>
      intro s hs
      simpa only [Nat.cast_zero, zero_mul, zero_add] using
        branchTraj_congr_Ico hf hα_per hα a hT.le
          (fun r hr ↦ by simpa using hper_ctrl 0 hr) s hs
    | succ k ih =>
      intro s hs
      have hkT : y_per (((k + 1 : ℕ) : ℝ) * T) = a := by
        have h1 := ih T ⟨hT.le, le_rfl⟩
        dsimp only [y] at h1; rw [hret] at h1
        simpa only [Nat.cast_add, Nat.cast_one, add_mul, one_mul] using h1
      have hadd := branchTraj_add hf hα_per a (by positivity : 0 ≤ ((k + 1 : ℕ) : ℝ) * T) hs.1
      change y_per (((k + 1 : ℕ) : ℝ) * T + s) =
        branchTraj f hf (shiftControl (((k + 1 : ℕ) : ℝ) * T) α_per)
          (measurable_shiftControl _ hα_per) (y_per (((k + 1 : ℕ) : ℝ) * T)) s at hadd
      rw [hadd, hkT]
      exact branchTraj_congr_Ico hf (measurable_shiftControl _ hα_per) hα a hT.le
        (fun r hr ↦ by rw [shiftControl_apply]; exact hper_ctrl (k + 1) hr) s hs
  have hadm : ∀ t ≥ 0, a ≤ y_per t := fun t ht ↦ by
    set n := ⌊t / T⌋₊
    set s := t - (n : ℝ) * T
    have hs : s ∈ Icc 0 T := by
      have h0 : 0 ≤ t / T := div_nonneg ht hT.le
      have h1 : (n : ℝ) ≤ t / T := Nat.floor_le h0
      have h2 : t / T < (n : ℝ) + 1 := Nat.lt_floor_add_one (t / T)
      exact ⟨by linarith [(le_div_iff₀ hT).mp h1], by linarith [(div_lt_iff₀ hT).mp h2]⟩
    have hts : (n : ℝ) * T + s = t := by ring
    rw [← hts, hper_traj n s hs]; exact hstay s hs
  have hy_shift : ∀ s ≥ 0, y_per (T + s) = y_per s := fun s hs ↦ by
    set n := ⌊s / T⌋₊
    set r := s - (n : ℝ) * T
    have hr : r ∈ Icc 0 T := by
      have h0 : 0 ≤ s / T := div_nonneg hs hT.le
      exact ⟨by linarith [(le_div_iff₀ hT).mp (Nat.floor_le h0)],
        by linarith [(div_lt_iff₀ hT).mp (Nat.lt_floor_add_one (s / T))]⟩
    have h1 : T + s = ((n + 1 : ℕ) : ℝ) * T + r := by push_cast; ring
    have h2 : s = (n : ℝ) * T + r := by ring
    rw [h1, hper_traj (n + 1) r hr]; conv_rhs => rw [h2]; rw [hper_traj n r hr]
  have hsplit := discountedCost_split hT.le (integrableOn_exp_branchCost hlam hf hℓ hα_per a)
  have hfirst : (∫ t in (0 : ℝ)..T, Real.exp (-lam * t) * ℓ (y_per t) (α_per t)) =
      ∫ t in (0 : ℝ)..T, Real.exp (-lam * t) * ℓ (y t) (α t) := by
    refine intervalIntegral.integral_congr_ae ?_
    have hne : ∀ᵐ t : ℝ ∂volume, t ≠ T := by simp [ae_iff]
    refine hne.mono fun t htT hmem ↦ ?_
    rw [uIoc_of_le hT.le] at hmem
    have htIco : t ∈ Ico 0 T := ⟨hmem.1.le, lt_of_le_of_ne hmem.2 htT⟩
    have hy0 := hper_traj 0 t ⟨hmem.1.le, hmem.2⟩
    have hα0 := hper_ctrl 0 htIco
    simp only [Nat.cast_zero, zero_mul, zero_add] at hy0 hα0
    rw [hy0, hα0]
  have htail : discountedCost lam (fun s ↦ ℓ (y_per (T + s)) (α_per (T + s))) =
      discountedCost lam (fun s ↦ ℓ (y_per s) (α_per s)) := by
    rw [discountedCost_def, discountedCost_def]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    rw [hy_shift s hs.le, hα_shift s]
  rw [hfirst, htail] at hsplit
  have hden : 0 < 1 - Real.exp (-lam * T) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
  have hJ : discountedCost lam (fun t ↦ ℓ (y_per t) (α_per t)) =
      (∫ t in (0 : ℝ)..T, Real.exp (-lam * t) * ℓ (y t) (α t)) / (1 - Real.exp (-lam * T)) :=
    (eq_div_iff hden.ne').mpr (by linarith)
  exact (stateConstraintValIci_le_of_admissible hf hℓ α_per hα_per hadm).trans_eq hJ

theorem stateConstraintValIic_le_periodic_excursion {lam b T : ℝ} {f ℓ : ℝ → A → ℝ}
    (hlam : 0 < lam) (hf : IsBranchDynamics f) (hℓ : IsBranchCost ℓ) (hT : 0 < T)
    (α : ℝ → A) (hα : Measurable α)
    (hstay : ∀ t ∈ Icc 0 T, branchTraj f hf α hα b t ≤ b)
    (hret : branchTraj f hf α hα b T = b) :
    stateConstraintValIic lam f ℓ hf b b ≤
      (∫ t in (0 : ℝ)..T, Real.exp (-lam * t) * ℓ (branchTraj f hf α hα b t) (α t)) /
        (1 - Real.exp (-lam * T)) := by
  rw [stateConstraintValIic_eq_reflect]
  have h := stateConstraintValIci_le_periodic_excursion (a := -b) hlam hf.reflect hℓ.reflect hT α hα
    (fun t ht ↦ by rw [branchTraj_reflect hf hα b t]; exact neg_le_neg (hstay t ht))
    (by rw [branchTraj_reflect hf hα b T, hret])
  refine h.trans_eq ?_
  congr 1; exact intervalIntegral.integral_congr fun t _ ↦ by
    rw [branchTraj_reflect hf hα b t, neg_neg]

/-- Boundary-value equality for `exitValIci`: whenever `g ≤ stateConstraintValIci ... a a` and an
outward control exists at `a`, `exitValIci lam f ℓ hf a g a = g`. -/
theorem exitValIci_at_boundary_eq_of_le_stateConstraint {lam a g : ℝ} {f ℓ : ℝ → A → ℝ}
    (hlam : 0 < lam) (hf : IsBranchDynamics f) (hℓ : IsBranchCost ℓ)
    (ha_out : ∃ a_neg : A, f a a_neg < 0)
    (hg : g ≤ stateConstraintValIci lam f ℓ hf a a) :
    exitValIci lam f ℓ hf a g a = g := by
  refine le_antisymm (exitValIci_le_datum_at_boundary hlam hf hℓ ha_out) ?_
  rcases ha_out with ⟨a_neg, _⟩
  rw [exitValIci_def]
  refine le_csInf ⟨_, fun _ ↦ a_neg, measurable_const, rfl⟩ ?_
  rintro _ ⟨α, hα, rfl⟩
  let y := branchTraj f hf α hα a
  cases hτ : firstExitIci a y with
  | top =>
    rw [exitCostFunctional_top]
    exact hg.trans (stateConstraintValIci_le_of_admissible hf hℓ α hα
      (firstExitIci_eq_top_iff.mp hτ))
  | coe T =>
    rcases firstExitIci_eq_coe_props (continuousOn_branchTraj hf hα a) (by simp) hτ with
      ⟨hT0, hyT, hstay⟩
    rcases eq_or_lt_of_le hT0 with rfl | hTpos
    · rw [exitCostFunctional_coe]; simp
    · have hper := hg.trans
        (stateConstraintValIci_le_periodic_excursion hlam hf hℓ hTpos α hα hstay hyT)
      have hden : 0 < 1 - Real.exp (-lam * T) :=
        sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
      have hmul := (le_div_iff₀ hden).mp hper
      rw [exitCostFunctional_coe]; linarith

theorem exitValIic_at_boundary_eq_of_le_stateConstraint {lam b g : ℝ} {f ℓ : ℝ → A → ℝ}
    (hlam : 0 < lam) (hf : IsBranchDynamics f) (hℓ : IsBranchCost ℓ)
    (hb_out : ∃ a_pos : A, 0 < f b a_pos)
    (hg : g ≤ stateConstraintValIic lam f ℓ hf b b) :
    exitValIic lam f ℓ hf b g b = g := by
  rw [exitValIic_eq_reflect]
  rw [stateConstraintValIic_eq_reflect] at hg
  rcases hb_out with ⟨a_pos, hpos⟩
  exact exitValIci_at_boundary_eq_of_le_stateConstraint hlam hf.reflect hℓ.reflect
    ⟨a_pos, by simpa using hpos⟩ hg

/-- **Boundary chattering inequality**: for opposite-sign velocities at `0`, the convex combination
of running costs with zero net drift bounds `lam * stateConstraintValIci lam f ℓ hf 0 0`. -/
theorem chattering_convex_le_stateConstraint {lam : ℝ} {f ℓ : ℝ → A → ℝ}
    (hlam : 0 < lam) (hf : IsBranchDynamics f) (hℓ : IsBranchCost ℓ)
    {a_pos a_neg : A} (hpos : 0 < f 0 a_pos) (hneg : f 0 a_neg < 0) :
    let θ := f 0 a_pos / (f 0 a_pos - f 0 a_neg)
    lam * stateConstraintValIci lam f ℓ hf 0 0 ≤ θ * ℓ 0 a_neg + (1 - θ) * ℓ 0 a_pos := by
  intro θ
  set v_pos := f 0 a_pos
  set v_neg := -f 0 a_neg
  have hv_pos : 0 < v_pos := hpos
  have hv_neg : 0 < v_neg := neg_pos.mpr hneg
  rcases hℓ.exists_modulus with ⟨ω, hωc, hωm, hω0, hω⟩
  set c₀ := min v_pos v_neg / (2 * hf.lip)
  have hc₀ : 0 < c₀ := div_pos (lt_min hv_pos hv_neg) (by linarith [hf.lip_pos])
  let δn : ℕ → ℝ := fun n ↦ c₀ / ((n : ℝ) + 1)
  have hδn_pos : ∀ n, 0 < δn n := fun n ↦ by dsimp only [δn]; positivity
  have hδn_le : ∀ n, hf.lip * δn n ≤ min v_pos v_neg / 2 := fun n ↦ by
    have h1 : δn n ≤ c₀ := div_le_self hc₀.le (by linarith)
    calc hf.lip * δn n ≤ hf.lip * c₀ := mul_le_mul_of_nonneg_left h1 hf.lip_pos.le
      _ = min v_pos v_neg / 2 := by dsimp only [c₀]; field_simp [hf.lip_pos.ne']
  have hδn_tend : Tendsto δn atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hstep : ∀ n : ℕ, ∃ T₁ T₂ : ℝ,
      δn n / (v_pos + hf.lip * δn n) ≤ T₁ ∧ T₁ ≤ δn n / (v_pos - hf.lip * δn n) ∧
      δn n / (v_neg + hf.lip * δn n) ≤ T₂ ∧ T₂ ≤ δn n / (v_neg - hf.lip * δn n) ∧
      lam * stateConstraintValIci lam f ℓ hf 0 0 ≤
        Real.exp (lam * (T₁ + T₂)) *
          ((T₁ / (T₁ + T₂)) * (ℓ 0 a_pos + ω (δn n)) +
           (T₂ / (T₁ + T₂)) * (ℓ 0 a_neg + ω (δn n))) := by
    intro n
    set δ := δn n
    have hδ : 0 < δ := hδn_pos n
    have hLδ_pos : 0 < v_pos - hf.lip * δ := by linarith [hδn_le n, min_le_left v_pos v_neg]
    have hLδ_neg : 0 < v_neg - hf.lip * δ := by linarith [hδn_le n, min_le_right v_pos v_neg]
    have hvel_pos : ∀ z ∈ Icc 0 δ,
        v_pos - hf.lip * δ ≤ f z a_pos ∧ f z a_pos ≤ v_pos + hf.lip * δ := fun z hz ↦ by
      have h1 : |f z a_pos - f 0 a_pos| ≤ hf.lip * δ := by
        have h0 := hf.abs_sub_le_lip z 0 a_pos
        rw [sub_zero, abs_of_nonneg hz.1] at h0
        exact h0.trans (mul_le_mul_of_nonneg_left hz.2 hf.lip_pos.le)
      exact ⟨by linarith [(abs_le.mp h1).1], by linarith [(abs_le.mp h1).2]⟩
    have hvel_neg : ∀ z ∈ Icc (-δ) 0,
        v_neg - hf.lip * δ ≤ -f (-z) a_neg ∧ -f (-z) a_neg ≤ v_neg + hf.lip * δ := fun z hz ↦ by
      have h1 : |f (-z) a_neg - f 0 a_neg| ≤ hf.lip * δ := by
        have h0 := hf.abs_sub_le_lip (-z) 0 a_neg
        rw [sub_zero, abs_neg, abs_of_nonpos hz.2] at h0
        exact h0.trans (mul_le_mul_of_nonneg_left (by linarith [hz.1]) hf.lip_pos.le)
      exact ⟨by linarith [(abs_le.mp h1).2], by linarith [(abs_le.mp h1).1]⟩
    rcases exists_const_control_reach_bounds hf hδ.le hLδ_pos hvel_pos with
      ⟨T₁, hT₁_lo, hT₁_hi, hy₁T, hy₁_stay⟩
    rcases exists_const_control_reach_bounds hf.reflect (neg_nonpos.mpr hδ.le) hLδ_neg hvel_neg with
      ⟨T₂, hT₂_lo, hT₂_hi, hy₂T, hy₂_stay⟩
    have hT₁_pos : 0 < T₁ :=
      (div_pos hδ (add_pos hv_pos (mul_pos hf.lip_pos hδ))).trans_le (by simpa using hT₁_lo)
    have hT₂_pos : 0 < T₂ :=
      (div_pos hδ (add_pos hv_neg (mul_pos hf.lip_pos hδ))).trans_le (by simpa using hT₂_lo)
    have hT_pos : 0 < T₁ + T₂ := add_pos hT₁_pos hT₂_pos
    let α := glueControl T₁ (fun _ ↦ a_pos) (fun _ ↦ a_neg)
    have hα : Measurable α := measurable_glueControl T₁ measurable_const measurable_const
    let y := branchTraj f hf α hα 0
    have hy₂_ref : ∀ s, branchTraj f hf (fun _ ↦ a_neg) measurable_const δ s =
        -branchTraj (fun x a ↦ -f (-x) a) hf.reflect (fun _ ↦ a_neg) measurable_const (-δ) s :=
      fun s ↦ by rw [branchTraj_reflect hf measurable_const δ s, neg_neg]
    have hy_in : ∀ t ∈ Icc 0 (T₁ + T₂), y t ∈ Icc 0 δ := fun t ht ↦ by
      rcases le_total t T₁ with hle | hge
      · rw [show y t = _ from branchTraj_glueControl_of_le hf measurable_const measurable_const 0
          ht.1 hle]
        exact hy₁_stay t ⟨ht.1, hle⟩
      · rw [show y t = _ from branchTraj_glueControl_of_ge hf measurable_const measurable_const 0
          hT₁_pos.le hge, hy₁T, hy₂_ref]
        have hs := hy₂_stay (t - T₁) ⟨sub_nonneg.mpr hge, by linarith [ht.2]⟩
        exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hy_ret : y (T₁ + T₂) = 0 := by
      rw [show y (T₁ + T₂) = _ from branchTraj_glueControl_of_ge hf measurable_const
        measurable_const 0 hT₁_pos.le (by linarith), hy₁T, add_sub_cancel_left, hy₂_ref, hy₂T,
        neg_zero]
    have hper := stateConstraintValIci_le_periodic_excursion hlam hf hℓ hT_pos α hα
      (fun t ht ↦ (hy_in t ht).1) hy_ret
    have hi₁ := intervalIntegrable_exp_branchCost hlam hf hℓ hα 0 le_rfl hT₁_pos.le
    have hi₂ := intervalIntegrable_exp_branchCost hlam hf hℓ hα 0 hT₁_pos.le hT_pos.le
    have hsplit_int : (∫ t in (0 : ℝ)..(T₁ + T₂), Real.exp (-lam * t) * ℓ (y t) (α t)) =
        (∫ t in (0 : ℝ)..T₁, Real.exp (-lam * t) * ℓ (y t) (α t)) +
        (∫ t in T₁..(T₁ + T₂), Real.exp (-lam * t) * ℓ (y t) (α t)) :=
      (intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂).symm
    have hbound_part : ∀ (s₁ s₂ : ℝ) (u : A), 0 ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ T₁ + T₂ →
        (∀ t ∈ Ioo s₁ s₂, α t = u) →
        (∫ t in s₁..s₂, Real.exp (-lam * t) * ℓ (y t) (α t)) ≤ (s₂ - s₁) * (ℓ 0 u + ω δ) := by
      intro s₁ s₂ u hs₁ hs₁₂ hs₂ hu
      have h_int := intervalIntegrable_exp_branchCost hlam hf hℓ hα 0 hs₁ (hs₁.trans hs₁₂)
      have hle := intervalIntegral.integral_mono_ae_restrict hs₁₂ h_int
        (intervalIntegrable_const (c := ℓ 0 u + ω δ)) ?_
      · rw [intervalIntegral.integral_const, smul_eq_mul] at hle; exact hle
      · have hne : ∀ᵐ t : ℝ ∂volume, t ≠ s₁ ∧ t ≠ s₂ :=
          (by simp [ae_iff] : ∀ᵐ t : ℝ ∂volume, t ≠ s₁).and
            (by simp [ae_iff] : ∀ᵐ t : ℝ ∂volume, t ≠ s₂)
        rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
        refine hne.mono fun t ⟨ht₁, ht₂⟩ htIcc ↦ ?_
        have ht_in : t ∈ Icc 0 (T₁ + T₂) := ⟨hs₁.trans htIcc.1, htIcc.2.trans hs₂⟩
        rw [hu t ⟨lt_of_le_of_ne htIcc.1 ht₁.symm, lt_of_le_of_ne htIcc.2 ht₂⟩]
        have he1 : Real.exp (-lam * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht_in.1])
        have hℓ_le : ℓ (y t) u ≤ ℓ 0 u + ω δ := by
          have h1 := hω (y t) 0 u
          rw [sub_zero, abs_of_nonneg (hy_in t ht_in).1] at h1
          have h2 := hωm (hy_in t ht_in).1 hδ.le (hy_in t ht_in).2
          linarith [(abs_le.mp h1).2]
        exact (mul_le_of_le_one_left (hℓ.nonneg _ _) he1).trans hℓ_le
    have hI₁ := hbound_part 0 T₁ a_pos le_rfl hT₁_pos.le (by linarith)
      (fun t ht ↦ glueControl_of_lt T₁ _ _ ht.2)
    have hI₂ := hbound_part T₁ (T₁ + T₂) a_neg hT₁_pos.le (by linarith) le_rfl
      (fun t ht ↦ glueControl_of_ge T₁ _ _ ht.1.le)
    rw [sub_zero] at hI₁; rw [add_sub_cancel_left] at hI₂
    have hden_ge : lam * (T₁ + T₂) * Real.exp (-lam * (T₁ + T₂)) ≤
        1 - Real.exp (-lam * (T₁ + T₂)) := by
      have hexp := Real.add_one_le_exp (lam * (T₁ + T₂))
      have hmul := mul_le_mul_of_nonneg_right hexp (Real.exp_nonneg (-lam * (T₁ + T₂)))
      rw [← Real.exp_add, show lam * (T₁ + T₂) + -lam * (T₁ + T₂) = 0 by ring,
        Real.exp_zero] at hmul
      linarith
    have hnum_nn : 0 ≤ T₁ * (ℓ 0 a_pos + ω δ) + T₂ * (ℓ 0 a_neg + ω δ) := by
      have hω_nn : 0 ≤ ω δ := hω0 ▸ hωm le_rfl hδ.le hδ.le
      have := hℓ.nonneg 0 a_pos; have := hℓ.nonneg 0 a_neg; positivity
    have hden_pos : 0 < lam * (T₁ + T₂) * Real.exp (-lam * (T₁ + T₂)) := by positivity
    refine ⟨T₁, T₂, by simpa using hT₁_lo, by simpa using hT₁_hi,
      by simpa using hT₂_lo, by simpa using hT₂_hi, ?_⟩
    have hfrac : lam * stateConstraintValIci lam f ℓ hf 0 0 ≤
        lam * ((T₁ * (ℓ 0 a_pos + ω δ) + T₂ * (ℓ 0 a_neg + ω δ)) /
          (lam * (T₁ + T₂) * Real.exp (-lam * (T₁ + T₂)))) := by
      refine mul_le_mul_of_nonneg_left (hper.trans ?_) hlam.le
      rw [hsplit_int]
      exact (div_le_div_of_nonneg_right (add_le_add hI₁ hI₂) (hden_pos.trans_le hden_ge).le).trans
        (div_le_div_of_nonneg_left hnum_nn hden_pos hden_ge)
    refine hfrac.trans_eq ?_
    field_simp [hlam.ne', hT_pos.ne', (Real.exp_pos _).ne']
    rw [mul_assoc, ← Real.exp_add, show -(lam * (T₁ + T₂)) + lam * (T₁ + T₂) = 0 by ring,
      Real.exp_zero, mul_one]
  choose T₁ T₂ hT₁_lo hT₁_hi hT₂_lo hT₂_hi hineq using hstep
  have hq₁ : Tendsto (fun n ↦ T₁ n / δn n) atTop (𝓝 (1 / v_pos)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun n ↦ 1 / (v_pos + hf.lip * δn n))
      (h := fun n ↦ 1 / (v_pos - hf.lip * δn n)) ?_ ?_ (fun n ↦ ?_) (fun n ↦ ?_)
    · simpa [one_div] using ((tendsto_const_nhds.add (hδn_tend.const_mul hf.lip)).inv₀
        (by simpa using hv_pos.ne'))
    · simpa [one_div] using ((tendsto_const_nhds.sub (hδn_tend.const_mul hf.lip)).inv₀
        (by simpa using hv_pos.ne'))
    · rw [le_div_iff₀ (hδn_pos n)]; simpa [one_div, inv_mul_eq_div] using hT₁_lo n
    · rw [div_le_iff₀ (hδn_pos n)]; simpa [one_div, inv_mul_eq_div] using hT₁_hi n
  have hq₂ : Tendsto (fun n ↦ T₂ n / δn n) atTop (𝓝 (1 / v_neg)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun n ↦ 1 / (v_neg + hf.lip * δn n))
      (h := fun n ↦ 1 / (v_neg - hf.lip * δn n)) ?_ ?_ (fun n ↦ ?_) (fun n ↦ ?_)
    · simpa [one_div] using ((tendsto_const_nhds.add (hδn_tend.const_mul hf.lip)).inv₀
        (by simpa using hv_neg.ne'))
    · simpa [one_div] using ((tendsto_const_nhds.sub (hδn_tend.const_mul hf.lip)).inv₀
        (by simpa using hv_neg.ne'))
    · rw [le_div_iff₀ (hδn_pos n)]; simpa [one_div, inv_mul_eq_div] using hT₂_lo n
    · rw [div_le_iff₀ (hδn_pos n)]; simpa [one_div, inv_mul_eq_div] using hT₂_hi n
  have hT₁_zero : Tendsto T₁ atTop (𝓝 0) := by
    simpa using (hq₁.mul hδn_tend).congr fun n ↦ div_mul_cancel₀ _ (hδn_pos n).ne'
  have hT₂_zero : Tendsto T₂ atTop (𝓝 0) := by
    simpa using (hq₂.mul hδn_tend).congr fun n ↦ div_mul_cancel₀ _ (hδn_pos n).ne'
  have hsum_ne : (1 / v_pos + 1 / v_neg : ℝ) ≠ 0 := by positivity
  have hsum_v : f 0 a_pos - f 0 a_neg ≠ 0 := by linarith
  have hw₁ : Tendsto (fun n ↦ T₁ n / (T₁ n + T₂ n)) atTop (𝓝 (1 - θ)) := by
    have h0 := hq₁.div (hq₁.add hq₂) hsum_ne
    have h : Tendsto (fun n ↦ T₁ n / (T₁ n + T₂ n)) atTop
        (𝓝 ((1 / v_pos) / (1 / v_pos + 1 / v_neg))) := h0.congr fun n ↦ by
      change (T₁ n / δn n) / (T₁ n / δn n + T₂ n / δn n) = T₁ n / (T₁ n + T₂ n)
      have hdn := (hδn_pos n).ne'; field_simp [hdn]
    have hlim : (1 / v_pos) / (1 / v_pos + 1 / v_neg) = 1 - θ := by
      have h1 : (1 / v_pos) / (1 / v_pos + 1 / v_neg) = v_neg / (v_pos + v_neg) := by
        field_simp [hv_pos.ne', hv_neg.ne', (add_pos hv_pos hv_neg).ne']; ring
      rw [h1]; dsimp only [θ, v_pos, v_neg]
      rw [show f 0 a_pos + -f 0 a_neg = f 0 a_pos - f 0 a_neg by ring]
      field_simp [hsum_v]; ring
    rwa [hlim] at h
  have hw₂ : Tendsto (fun n ↦ T₂ n / (T₁ n + T₂ n)) atTop (𝓝 θ) := by
    have h0 := hq₂.div (hq₁.add hq₂) hsum_ne
    have h : Tendsto (fun n ↦ T₂ n / (T₁ n + T₂ n)) atTop
        (𝓝 ((1 / v_neg) / (1 / v_pos + 1 / v_neg))) := h0.congr fun n ↦ by
      change (T₂ n / δn n) / (T₁ n / δn n + T₂ n / δn n) = T₂ n / (T₁ n + T₂ n)
      have hdn := (hδn_pos n).ne'; field_simp [hdn]
    have hlim : (1 / v_neg) / (1 / v_pos + 1 / v_neg) = θ := by
      have h1 : (1 / v_neg) / (1 / v_pos + 1 / v_neg) = v_pos / (v_pos + v_neg) := by
        field_simp [hv_pos.ne', hv_neg.ne', (add_pos hv_pos hv_neg).ne']; ring
      rw [h1]; dsimp only [θ, v_pos, v_neg]
      rw [show f 0 a_pos + -f 0 a_neg = f 0 a_pos - f 0 a_neg by ring]
    rwa [hlim] at h
  have hω_zero : Tendsto (fun n ↦ ω (δn n)) atTop (𝓝 0) := by
    rw [← hω0]
    exact (hωc.continuousWithinAt le_rfl).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hδn_tend, Eventually.of_forall fun n ↦ (hδn_pos n).le⟩)
  have hexp_one : Tendsto (fun n ↦ Real.exp (lam * (T₁ n + T₂ n))) atTop (𝓝 1) := by
    have h0 : Tendsto (fun n ↦ lam * (T₁ n + T₂ n)) atTop (𝓝 0) := by
      simpa using (hT₁_zero.add hT₂_zero).const_mul lam
    simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp h0
  have hrhs : Tendsto (fun n ↦ Real.exp (lam * (T₁ n + T₂ n)) *
      ((T₁ n / (T₁ n + T₂ n)) * (ℓ 0 a_pos + ω (δn n)) +
       (T₂ n / (T₁ n + T₂ n)) * (ℓ 0 a_neg + ω (δn n)))) atTop
      (𝓝 (θ * ℓ 0 a_neg + (1 - θ) * ℓ 0 a_pos)) := by
    have h := hexp_one.mul ((hw₁.mul (tendsto_const_nhds (x := ℓ 0 a_pos) |>.add hω_zero)).add
      (hw₂.mul (tendsto_const_nhds (x := ℓ 0 a_neg) |>.add hω_zero)))
    simpa [add_comm] using h
  exact ge_of_tendsto' hrhs hineq

theorem branch_slope_lower_le_upper {lam c' : ℝ} {f ℓ : ℝ → A → ℝ}
    (hlam : 0 < lam) (hf : IsBranchDynamics f) (hℓ : IsBranchCost ℓ)
    (hc' : c' < stateConstraintValIci lam f ℓ hf 0 0)
    {a_pos a_neg : A} (hpos : 0 < f 0 a_pos) (hneg : f 0 a_neg < 0) :
    (lam * c' - ℓ 0 a_pos) / f 0 a_pos ≤ (ℓ 0 a_neg - lam * c') / (-f 0 a_neg) := by
  have hchat := chattering_convex_le_stateConstraint hlam hf hℓ hpos hneg
  dsimp only at hchat
  have hv_pos : 0 < f 0 a_pos := hpos
  have hv_neg : 0 < -f 0 a_neg := neg_pos.mpr hneg
  have hsum : 0 < f 0 a_pos - f 0 a_neg := by linarith
  have hlc : lam * c' ≤
      f 0 a_pos / (f 0 a_pos - f 0 a_neg) * ℓ 0 a_neg +
        (1 - f 0 a_pos / (f 0 a_pos - f 0 a_neg)) * ℓ 0 a_pos :=
    (mul_lt_mul_of_pos_left hc' hlam).le.trans hchat
  have hmul := mul_le_mul_of_nonneg_left hlc hsum.le
  have hsimp : (f 0 a_pos - f 0 a_neg) *
      (f 0 a_pos / (f 0 a_pos - f 0 a_neg) * ℓ 0 a_neg +
        (1 - f 0 a_pos / (f 0 a_pos - f 0 a_neg)) * ℓ 0 a_pos) =
      f 0 a_pos * ℓ 0 a_neg + (-f 0 a_neg) * ℓ 0 a_pos := by
    field_simp [hsum.ne']; ring
  rw [hsimp] at hmul
  rw [div_le_div_iff₀ hv_pos hv_neg]; linarith

theorem branch_zero_vel_cost_gt {lam c' : ℝ} {f ℓ : ℝ → A → ℝ}
    (hlam : 0 < lam) (hf : IsBranchDynamics f) (hℓ : IsBranchCost ℓ)
    (hc' : c' < stateConstraintValIci lam f ℓ hf 0 0)
    {a : A} (ha0 : f 0 a = 0) : lam * c' < ℓ 0 a := by
  have hadm : ∀ t ≥ 0, (0 : ℝ) ≤ branchTraj f hf (fun _ ↦ a) measurable_const 0 t :=
    fun t ht ↦ by rw [branchTraj_const_of_zero hf ha0 ht]
  have hle := stateConstraintValIci_le_of_admissible (lam := lam) hf hℓ (fun _ ↦ a)
    measurable_const hadm
  have hcost : discountedCost lam (fun t ↦ ℓ (branchTraj f hf (fun _ ↦ a) measurable_const 0 t) a) =
      ℓ 0 a / lam := by
    rw [← discountedCost_const hlam (ℓ 0 a), discountedCost_def, discountedCost_def]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [branchTraj_const_of_zero hf ha0 ht.le]
  rw [hcost] at hle
  have hlt := mul_lt_mul_of_pos_left (hc'.trans_le hle) hlam
  rwa [mul_div_cancel₀ _ hlam.ne'] at hlt

/-- At the infimum slope `R` over negative-velocity controls, `lam * c' + H(0, R) ≤ 0`. -/
theorem hamiltonian_le_zero_at_inf_neg_slope {lam c' : ℝ} {f ℓ : ℝ → A → ℝ}
    (hlam : 0 < lam) (hf : IsBranchDynamics f) (hℓ : IsBranchCost ℓ)
    (hctrl : IsBranchControllable f) (hc' : c' < stateConstraintValIci lam f ℓ hf 0 0) :
    let S := {r : ℝ | ∃ a : A, f 0 a < 0 ∧ r = (ℓ 0 a - lam * c') / (-f 0 a)}
    BddBelow S ∧ (∀ a : A, f 0 a < 0 → sInf S ≤ (ℓ 0 a - lam * c') / (-f 0 a)) ∧
      lam * c' + branchHamiltonian f ℓ 0 (sInf S) ≤ 0 := by
  intro S
  rcases isBranchControllable_iff.mp hctrl with ⟨a_neg, a_pos, hneg, hpos⟩
  have hne : S.Nonempty := ⟨_, a_neg, hneg, rfl⟩
  have hbdd : BddBelow S := ⟨(lam * c' - ℓ 0 a_pos) / f 0 a_pos, by
    rintro _ ⟨a, ha, rfl⟩; exact branch_slope_lower_le_upper hlam hf hℓ hc' hpos ha⟩
  have hle_neg : ∀ a : A, f 0 a < 0 → sInf S ≤ (ℓ 0 a - lam * c') / (-f 0 a) :=
    fun a ha ↦ csInf_le hbdd ⟨a, ha, rfl⟩
  have _ : Nonempty A := ⟨a_neg⟩
  refine ⟨hbdd, hle_neg, ?_⟩
  suffices branchHamiltonian f ℓ 0 (sInf S) ≤ -(lam * c') by linarith
  rw [branchHamiltonian_le_iff hf hℓ]
  intro a
  rcases lt_trichotomy (f 0 a) 0 with ha_neg | ha_zero | ha_pos
  · have h1 := (le_div_iff₀ (neg_pos.mpr ha_neg)).mp (hle_neg a ha_neg)
    linarith
  · rw [ha_zero]; linarith [branch_zero_vel_cost_gt hlam hf hℓ hc' ha_zero]
  · have hlb : (lam * c' - ℓ 0 a) / f 0 a ≤ sInf S :=
      le_csInf hne (by
        rintro _ ⟨b, hb, rfl⟩; exact branch_slope_lower_le_upper hlam hf hℓ hc' ha_pos hb)
    have h1 := (div_le_iff₀ ha_pos).mp hlb
    linarith

theorem exists_slope_hamiltonian_le_of_lt_stateConstraint {lam c' : ℝ} {f ℓ : ℝ → A → ℝ}
    (hlam : 0 < lam) (hf : IsBranchDynamics f) (hℓ : IsBranchCost ℓ)
    (hctrl : IsBranchControllable f) (hc' : c' < stateConstraintValIci lam f ℓ hf 0 0) :
    ∃ p : ℝ, lam * c' + branchHamiltonian f ℓ 0 p ≤ 0 :=
  ⟨_, (hamiltonian_le_zero_at_inf_neg_slope hlam hf hℓ hctrl hc').2.2⟩

end PeriodicAndChattering


end Papers.arxiv_1710_07160
