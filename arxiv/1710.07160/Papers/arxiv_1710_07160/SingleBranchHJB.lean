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
public import Papers.arxiv_1710_07160.SingleBranchBounds
public import Papers.arxiv_1710_07160.SingleBranchDPP
public import Papers.arxiv_1710_07160.ViscosityComparison

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Single-Branch Viscosity HJB Characterization and Linear Barrier Lower Bounds

This module establishes the viscosity Hamilton–Jacobi–Bellman (HJB) characterization of
single-branch state-constraint and exit-time value functions on half-lines `[a, ∞)` and
`(-∞, b]`, the uniform convergence of constancy-extended shifted state-constraint value functions
as `ε → 0⁺`, and the linear barrier lower bounds needed for thermostatic switching estimates in
Bagagiolo and Maggistro (`arXiv:1710.07160v3`), proved under standard Lean axioms.

## Main declarations

* `inward_subsol_at_zero_of_dpp`: inward-control viscosity subsolution inequality from the local
  dynamic programming principle.
* `isViscositySubsolOn_stateConstraintValIci`, `isViscositySupersolOn_stateConstraintValIci`,
  `isViscositySubsolOn_stateConstraintValIci_of_forall_nonneg`,
  `isViscositySupersolOn_stateConstraintValIci_of_forall_nonneg`, and reflected `Iic`
  counterparts: state-constraint viscosity HJB characterization.
* `isExitViscositySolIci_exitValIci`, `isExitViscositySolIic_exitValIic`,
  `exitValIci_eq_stateConstraintValIci_of_ge`, `exitValIic_eq_stateConstraintValIic_of_ge`:
  exit-time viscosity HJB characterization and coincidence with the state-constraint value
  function when the exit cost dominates the boundary state-constraint value.
* `stateConstraintValIci_ext_eq_of_forall_nonneg`, `stateConstraintValIic_ext_eq_of_forall_nonpos`,
  `tendstoUniformlyOn_stateConstraintValIci_ext`, `stateConstraintValIci_ext_tendsto_zero`,
  `tendstoUniformlyOn_stateConstraintValIic_ext`, `stateConstraintValIic_ext_tendsto_zero`,
  `tendstoUniformlyOn_stateConstraintValIci_ext_of_forall_nonneg`,
  `tendstoUniformlyOn_stateConstraintValIic_ext_of_forall_nonpos`:
  convergence of constancy-extended shifted state-constraint values as `ε → 0⁺`.
* `exitValIci_ext_ge_linear`, `exitValIic_ext_ge_linear`: linear barrier lower bounds on
  single-branch exit-time value functions across `[-ε, ε]`.

## Source correspondence

* `\label{th:sistemapprox}`, `\label{s1}`, `\label{th:2junction}`, `\label{s2}`,
  `\label{condizionesottsoludynentranti}`: single-branch viscosity HJB characterization, shifted
  state-constraint convergence, and linear barrier estimates.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_1710_07160

/-! ### Section 1: Viscosity HJB Characterization of Single-Branch Value Functions -/

section SingleBranchHJB

variable {A : Type*} [TopologicalSpace A] [MeasurableSpace A] [OpensMeasurableSpace A]

private lemma integral_exp_neg_mul {lam T : ℝ} (hlam : 0 < lam) :
    (∫ t in (0 : ℝ)..T, Real.exp (-lam * t)) = (1 - Real.exp (-lam * T)) / lam := by
  have hd : ∀ t ∈ uIcc (0 : ℝ) T,
      HasDerivAt (fun s ↦ -Real.exp (-lam * s) / lam) (Real.exp (-lam * t)) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun s ↦ -Real.exp (-lam * s) / lam)
        (-(Real.exp (-lam * t) * (-lam)) / lam) t := by
      simpa using (((hasDerivAt_id t).const_mul (-lam)).exp.neg).div_const lam
    have hval : -(Real.exp (-lam * t) * (-lam)) / lam = Real.exp (-lam * t) := by
      field_simp [hlam.ne']
    rwa [hval] at h1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 T)]
  simp only [mul_zero, Real.exp_zero]; field_simp; ring

private lemma integrableOn_exp_branchCost' {lam : ℝ} {f ℓ : ℝ → A → ℝ}
    (hlam : 0 < lam) (hf : IsBranchDynamics f) (hℓ : IsBranchCost ℓ)
    {α : ℝ → A} (hα : Measurable α) (x₀ : ℝ) :
    IntegrableOn (fun t ↦ Real.exp (-lam * t) * ℓ (branchTraj f hf α hα x₀ t) (α t)) (Ioi 0) := by
  rcases hℓ.exists_bound with ⟨M, _, hM⟩
  have hm : Measurable (fun t ↦ ℓ (branchTraj f hf α hα x₀ t) (α t)) :=
    hℓ.continuous_uncurry.measurable.comp ((continuous_branchTraj hf hα x₀).measurable.prodMk hα)
  exact integrableOn_exp_neg_mul_of_bdd (M := M) hlam hm.aestronglyMeasurable fun t _ ↦ by
    rw [abs_of_nonneg (hℓ.nonneg _ _)]; exact hM _ _

private lemma intervalIntegrable_exp_branchCost' {lam a b : ℝ} {f ℓ : ℝ → A → ℝ}
    (hlam : 0 < lam) (hf : IsBranchDynamics f) (hℓ : IsBranchCost ℓ)
    {α : ℝ → A} (hα : Measurable α) (x₀ : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun t ↦ Real.exp (-lam * t) * ℓ (branchTraj f hf α hα x₀ t) (α t))
      volume a b :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
    ((integrableOn_exp_branchCost' hlam hf hℓ hα x₀).mono_set fun _ ht ↦ lt_of_le_of_lt ha ht.1)

private lemma branchTraj_ac_and_ae_hasDerivAt {f : ℝ → A → ℝ} (hf : IsBranchDynamics f)
    {α : ℝ → A} (hα : Measurable α) (x₀ : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    AbsolutelyContinuousOnInterval (branchTraj f hf α hα x₀) a b ∧
      ∀ᵐ t ∂volume.restrict (Icc a b),
        HasDerivAt (branchTraj f hf α hα x₀) (f (branchTraj f hf α hα x₀ t) (α t)) t := by
  have hb : 0 ≤ b := ha.trans hab
  have hint : IntegrableOn (fun s ↦ f (branchTraj f hf α hα x₀ s) (α s)) (Icc 0 b) :=
    (isCaratheodoryLipschitzOn_control hf hα hf.abs_sub_le_lip hb).integrableOn_comp
      (continuous_branchTraj hf hα x₀).continuousOn
  have hfull := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    (x := branchTraj f hf α hα x₀) hb hint).mpr fun t ht ↦ by
      rw [branchTraj_zero]; exact branchTraj_eq_add_intervalIntegral hf hα x₀ ht.1
  have hsub : Icc a b ⊆ Icc 0 b := Icc_subset_Icc_left ha
  refine ⟨hfull.1.mono (by rw [uIcc_of_le hab, uIcc_of_le hb]; exact hsub),
    ae_restrict_of_ae_restrict_of_subset hsub hfull.2⟩

private lemma exp_mul_comp_branchTraj_sub_eq {lam a b x₀ : ℝ} {f : ℝ → A → ℝ} {φ : ℝ → ℝ}
    (hf : IsBranchDynamics f) (hφ : ContDiff ℝ 1 φ) {α : ℝ → A} (hα : Measurable α)
    (ha : 0 ≤ a) (hab : a ≤ b) :
    Real.exp (-lam * b) * φ (branchTraj f hf α hα x₀ b) -
      Real.exp (-lam * a) * φ (branchTraj f hf α hα x₀ a) =
      ∫ t in a..b, Real.exp (-lam * t) *
        (-lam * φ (branchTraj f hf α hα x₀ t) +
          deriv φ (branchTraj f hf α hα x₀ t) * f (branchTraj f hf α hα x₀ t) (α t)) := by
  let y := branchTraj f hf α hα x₀
  rcases branchTraj_ac_and_ae_hasDerivAt hf hα x₀ ha hab with ⟨hy_ac, hy_deriv⟩
  set R := hf.bound * (b - a)
  let Kset := Icc (y a - R) (y a + R)
  have hmaps : MapsTo y (uIcc a b) Kset := fun t ht ↦ by
    rw [uIcc_of_le hab] at ht
    have hdist := abs_branchTraj_sub_le hf hα x₀ hf.abs_le_bound (ha.trans ht.1) ha
    rw [abs_of_nonneg (sub_nonneg.mpr ht.1)] at hdist
    have hle : hf.bound * (t - a) ≤ R :=
      mul_le_mul_of_nonneg_left (by linarith [ht.2]) hf.bound_pos.le
    exact ⟨by linarith [(abs_le.mp (hdist.trans hle)).1],
      by linarith [(abs_le.mp (hdist.trans hle)).2]⟩
  have hR0 : 0 ≤ R := mul_nonneg hf.bound_pos.le (sub_nonneg.mpr hab)
  have hK_ne : Kset.Nonempty := ⟨y a, by dsimp only [Kset]; exact ⟨by linarith, by linarith⟩⟩
  rcases isCompact_Icc.exists_isMaxOn hK_ne
      (continuous_nnNorm.comp hφ.continuous_deriv_one).continuousOn with ⟨z₀, _, hz₀_max⟩
  have hφ_lip : LipschitzOnWith ‖deriv φ z₀‖₊ φ Kset :=
    (convex_Icc _ _).lipschitzOnWith_of_nnNorm_deriv_le
      (fun _ _ ↦ (hφ.differentiable one_ne_zero).differentiableAt) fun _ hx ↦ hz₀_max hx
  have hg_ac : AbsolutelyContinuousOnInterval (fun t ↦ Real.exp (-lam * t) * φ (y t)) a b :=
    (((contDiff_const.mul contDiff_id).exp.contDiffOn).absolutelyContinuousOnInterval).mul
      (hφ_lip.comp_absolutelyContinuousOnInterval hmaps hy_ac)
  rw [← hg_ac.integral_deriv_eq_sub]
  refine intervalIntegral.integral_congr_ae ?_
  rw [ae_restrict_iff' measurableSet_Icc] at hy_deriv
  refine hy_deriv.mono fun t ht hmem ↦ ?_
  rw [uIoc_of_le hab] at hmem
  have hd_comp : HasDerivAt (fun s ↦ φ (y s)) (deriv φ (y t) * f (y t) (α t)) t :=
    ((hφ.differentiable one_ne_zero).differentiableAt.hasDerivAt).comp t (ht ⟨hmem.1.le, hmem.2⟩)
  have hd_exp : HasDerivAt (fun s ↦ Real.exp (-lam * s)) (Real.exp (-lam * t) * (-lam)) t := by
    simpa using ((hasDerivAt_id t).const_mul (-lam)).exp
  have hd_prod : HasDerivAt (fun s ↦ Real.exp (-lam * s) * φ (y s))
      (Real.exp (-lam * t) * (-lam) * φ (y t) +
        Real.exp (-lam * t) * (deriv φ (y t) * f (y t) (α t))) t := hd_exp.mul hd_comp
  rw [hd_prod.deriv]; ring

private lemma intervalIntegrable_exp_deriv_comp {lam a b x₀ : ℝ} {f : ℝ → A → ℝ} {φ : ℝ → ℝ}
    (hf : IsBranchDynamics f) (hφ : ContDiff ℝ 1 φ) {α : ℝ → A} (hα : Measurable α)
    (hab : a ≤ b) :
    IntervalIntegrable (fun t ↦ Real.exp (-lam * t) *
      (-lam * φ (branchTraj f hf α hα x₀ t) +
        deriv φ (branchTraj f hf α hα x₀ t) * f (branchTraj f hf α hα x₀ t) (α t)))
      volume a b := by
  let y := branchTraj f hf α hα x₀
  have hcont_c : Continuous (fun t ↦ Real.exp (-lam * t) * (-lam * φ (y t))) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (continuous_const.mul (hφ.continuous.comp (continuous_branchTraj hf hα x₀)))
  let cfun : ℝ → ℝ := fun t ↦ Real.exp (-lam * t) * deriv φ (y t)
  have hcfun_cont : Continuous cfun :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (hφ.continuous_deriv_one.comp (continuous_branchTraj hf hα x₀))
  have hmeas_f : Measurable (fun t ↦ cfun t * f (y t) (α t)) :=
    hcfun_cont.measurable.mul
      (hf.continuous_uncurry.measurable.comp
        ((continuous_branchTraj hf hα x₀).measurable.prodMk hα))
  rcases isCompact_Icc.exists_isMaxOn ⟨a, le_rfl, hab⟩ hcfun_cont.abs.continuousOn with
    ⟨t_m, _, ht_m⟩
  have hi_f : IntervalIntegrable (fun t ↦ cfun t * f (y t) (α t)) volume a b := by
    refine (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr ?_
    refine (integrableOn_const (C := |cfun t_m| * hf.bound) (hs := measure_Icc_lt_top.ne)).mono'
      hmeas_f.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (ht_m ht) (hf.abs_le_bound _ _) (abs_nonneg _) (abs_nonneg _)
  exact ((hcont_c.intervalIntegrable a b).add hi_f).congr fun t _ ↦ by dsimp only [cfun, y]; ring

private lemma subsol_ineq_at_of_const_dpp {lam x₀ : ℝ} {f ℓ : ℝ → A → ℝ} {v φ : ℝ → ℝ}
    (hf : IsBranchDynamics f) (hℓ : IsBranchCost ℓ) (hφ : ContDiff ℝ 1 φ) {a₀ : A}
    (hmax : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      v (branchTraj f hf (fun _ ↦ a₀) measurable_const x₀ t) -
        φ (branchTraj f hf (fun _ ↦ a₀) measurable_const x₀ t) ≤ v x₀ - φ x₀)
    (hdpp : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      v x₀ ≤ (∫ s in (0 : ℝ)..t,
        Real.exp (-lam * s) * ℓ (branchTraj f hf (fun _ ↦ a₀) measurable_const x₀ s) a₀) +
        Real.exp (-lam * t) * v (branchTraj f hf (fun _ ↦ a₀) measurable_const x₀ t)) :
    lam * v x₀ - f x₀ a₀ * deriv φ x₀ - ℓ x₀ a₀ ≤ 0 := by
  let y := branchTraj f hf (fun _ ↦ a₀) measurable_const x₀
  have hy_cont : Continuous y := continuous_branchTraj hf measurable_const x₀
  have hfy_cont : Continuous (fun s ↦ f (y s) a₀) :=
    hf.continuous_uncurry.comp (hy_cont.prodMk continuous_const)
  have hℓy_cont : Continuous (fun s ↦ Real.exp (-lam * s) * ℓ (y s) a₀) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (hℓ.continuous_uncurry.comp (hy_cont.prodMk continuous_const))
  have hdy : HasDerivWithinAt y (f x₀ a₀) (Ici 0) 0 := by
    have h0 : HasDerivAt (fun t ↦ ∫ s in (0 : ℝ)..t, f (y s) a₀) (f (y 0) a₀) 0 :=
      intervalIntegral.integral_hasDerivAt_right (hfy_cont.intervalIntegrable 0 0)
        hfy_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hfy_cont.continuousAt
    have h1 : HasDerivAt (fun t ↦ x₀ + ∫ s in (0 : ℝ)..t, f (y s) a₀) (f x₀ a₀) 0 := by
      simpa [y] using h0.const_add x₀
    exact h1.hasDerivWithinAt.congr (fun t ht ↦ branchTraj_eq_add_intervalIntegral hf
      measurable_const x₀ ht) (by simp [y])
  have hdI : HasDerivWithinAt (fun t ↦ ∫ s in (0 : ℝ)..t, Real.exp (-lam * s) * ℓ (y s) a₀)
      (ℓ x₀ a₀) (Ici 0) 0 := by
    have h1 := intervalIntegral.integral_hasDerivAt_right (hℓy_cont.intervalIntegrable 0 0)
      hℓy_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hℓy_cont.continuousAt
    simpa [y] using h1.hasDerivWithinAt
  have hdexp : HasDerivWithinAt (fun t ↦ Real.exp (-lam * t)) (-lam) (Ici 0) 0 := by
    have h1 : HasDerivAt (fun t ↦ Real.exp (-lam * t)) (Real.exp (-lam * 0) * (-lam)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (-lam)).exp
    simpa using h1.hasDerivWithinAt
  have hdφ : HasDerivAt φ (deriv φ x₀) (y 0) := by
    rw [show y 0 = x₀ from branchTraj_zero hf measurable_const x₀]
    exact (hφ.differentiable one_ne_zero).differentiableAt.hasDerivAt
  let G : ℝ → ℝ := fun t ↦
    (∫ s in (0 : ℝ)..t, Real.exp (-lam * s) * ℓ (y s) a₀) +
      Real.exp (-lam * t) * (v x₀ - φ x₀) + Real.exp (-lam * t) * φ (y t)
  have hdG : HasDerivWithinAt G (ℓ x₀ a₀ - lam * v x₀ + deriv φ x₀ * f x₀ a₀) (Ici 0) 0 := by
    have h1 : HasDerivWithinAt G
        (ℓ x₀ a₀ + -lam * (v x₀ - φ x₀) +
          (-lam * φ (y 0) + Real.exp (-lam * 0) * (deriv φ x₀ * f x₀ a₀))) (Ici 0) 0 :=
      (hdI.add (hdexp.mul_const (v x₀ - φ x₀))).add
        (hdexp.mul (hdφ.comp_hasDerivWithinAt 0 hdy))
    convert h1 using 1
    rw [show y 0 = x₀ from branchTraj_zero hf measurable_const x₀]
    simp only [mul_zero, Real.exp_zero, one_mul]; ring
  have hG0 : G 0 = v x₀ := by simp [G, y]
  have hdiff_eq : Ioi (0 : ℝ) \ {0} = Ioi 0 :=
    Set.sdiff_singleton_eq_self (notMem_Ioi.mpr le_rfl)
  have htend : Tendsto (fun t : ℝ ↦ (G t - G 0) / t) (𝓝[>] 0)
      (𝓝 (ℓ x₀ a₀ - lam * v x₀ + deriv φ x₀ * f x₀ a₀)) := by
    have h := hasDerivWithinAt_iff_tendsto_slope.mp (hdG.mono Ioi_subset_Ici_self)
    rw [hdiff_eq] at h
    exact h.congr fun t ↦ by simp [slope_def_field]
  have hnonneg : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ (G t - G 0) / t := by
    filter_upwards [hmax, hdpp, self_mem_nhdsWithin] with t ht_max ht_dpp (ht_pos : 0 < t)
    have h1 : Real.exp (-lam * t) * v (y t) ≤ Real.exp (-lam * t) * (v x₀ - φ x₀ + φ (y t)) :=
      mul_le_mul_of_nonneg_left (by linarith) (Real.exp_nonneg _)
    have hG_ge : G 0 ≤ G t := by rw [hG0]; dsimp only [G, y] at ht_dpp h1 ⊢; linarith
    exact div_nonneg (sub_nonneg.mpr hG_ge) ht_pos.le
  linarith [ge_of_tendsto htend hnonneg]

/-- **Inward-control viscosity subsolution inequality from DPP** (`(55)`,
`\label{condizionesottsoludynentranti}`): if `v - φ` has a local maximum on `[a, ∞)` at `a` and `v`
satisfies the small-time upper dynamic programming inequality for an inward constant control
`a₀ : A` (`0 ≤ f a a₀`), then `lam * v a - f a a₀ * deriv φ a - ℓ a a₀ ≤ 0`. -/
theorem inward_subsol_at_zero_of_dpp {lam a : ℝ} {f ℓ : ℝ → A → ℝ} {v φ : ℝ → ℝ}
    (hf : IsBranchDynamics f) (hℓ : IsBranchCost ℓ) (hφ : ContDiff ℝ 1 φ)
    (hmax : IsLocalMaxOn (fun x ↦ v x - φ x) (Set.Ici a) a)
    {a₀ : A} (ha₀ : 0 ≤ f a a₀)
    (hdpp : ∃ δ > 0, ∀ t ∈ Set.Ioo 0 δ,
      v a ≤ (∫ s in (0 : ℝ)..t,
        Real.exp (-lam * s) * ℓ (branchTraj f hf (fun _ ↦ a₀) measurable_const a s) a₀) +
        Real.exp (-lam * t) * v (branchTraj f hf (fun _ ↦ a₀) measurable_const a t)) :
    lam * v a - f a a₀ * deriv φ a - ℓ a a₀ ≤ 0 := by
  let y := branchTraj f hf (fun _ ↦ a₀) measurable_const a
  have hy_in : ∀ t ≥ 0, a ≤ y t := firstExitIci_eq_top_iff.mp
    (firstExitIci_eq_top_of_nonneg_control hf measurable_const (fun _ _ ↦ ha₀) le_rfl)
  have hy_tend : Tendsto y (𝓝[>] 0) (𝓝[Set.Ici a] a) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_of_mem self_mem_nhdsWithin fun t ht ↦
      hy_in t (le_of_lt ht)⟩
    have hc : Tendsto y (𝓝 (0 : ℝ)) (𝓝 a) := by
      simpa [y] using (continuous_branchTraj hf (α := fun _ ↦ a₀) measurable_const a).tendsto 0
    exact hc.mono_left nhdsWithin_le_nhds
  rcases hdpp with ⟨δ, hδ, hdpp⟩
  exact subsol_ineq_at_of_const_dpp hf hℓ hφ (hy_tend.eventually hmax)
    (eventually_of_mem (Ioo_mem_nhdsGT hδ) hdpp)

private lemma branchTraj_const_tendsto_Ioi {a x₀ : ℝ} {f : ℝ → A → ℝ}
    (hf : IsBranchDynamics f) (hx₀ : a < x₀) (a₀ : A) :
    Tendsto (branchTraj f hf (fun _ ↦ a₀) measurable_const x₀) (𝓝[>] 0) (𝓝[Set.Ioi a] x₀) ∧
      ∀ t ∈ Ioo 0 ((x₀ - a) / hf.bound),
        ∀ s ∈ Icc 0 t, a < branchTraj f hf (fun _ ↦ a₀) measurable_const x₀ s := by
  have hstay : ∀ t ∈ Ioo 0 ((x₀ - a) / hf.bound),
      ∀ s ∈ Icc 0 t, a < branchTraj f hf (fun _ ↦ a₀) measurable_const x₀ s := by
    intro t ht s hs
    have h1 := abs_branchTraj_sub_le hf (α := fun _ ↦ a₀) measurable_const x₀ hf.abs_le_bound
      hs.1 le_rfl
    rw [branchTraj_zero, sub_zero, abs_of_nonneg hs.1] at h1
    have h2 : hf.bound * s ≤ hf.bound * t := mul_le_mul_of_nonneg_left hs.2 hf.bound_pos.le
    have h3 : hf.bound * t < x₀ - a := by have := (lt_div_iff₀ hf.bound_pos).mp ht.2; linarith
    linarith [(abs_le.mp h1).1]
  refine ⟨tendsto_nhdsWithin_iff.mpr ⟨?_,
      eventually_of_mem (Ioo_mem_nhdsGT (div_pos (sub_pos.mpr hx₀) hf.bound_pos))
        fun t ht ↦ hstay t ht t ⟨ht.1.le, le_rfl⟩⟩, hstay⟩
  have hc : Tendsto (branchTraj f hf (fun _ ↦ a₀) measurable_const x₀) (𝓝 (0 : ℝ)) (𝓝 x₀) := by
    simpa using (continuous_branchTraj hf (α := fun _ ↦ a₀) measurable_const x₀).tendsto 0
  exact hc.mono_left nhdsWithin_le_nhds

private lemma supersol_ineq_of_dpp {lam x₀ : ℝ} {Ω : Set ℝ}
    {f ℓ : ℝ → A → ℝ} {v φ : ℝ → ℝ}
    (hlam : 0 < lam) (hf : IsBranchDynamics f) (hℓ : IsBranchCost ℓ)
    (hφ : ContDiff ℝ 1 φ) (hmin : IsLocalMinOn (fun x ↦ v x - φ x) Ω x₀)
    (hdpp : ∃ T₀ > 0, ∃ δ₀ > 0, ∀ T ∈ Set.Ioo 0 T₀, ∀ δ ∈ Set.Ioo 0 δ₀,
      ∃ (α : ℝ → A) (hα : Measurable α),
        branchTraj f hf α hα x₀ T ∈ Ω ∧
        (∫ t in (0 : ℝ)..T, Real.exp (-lam * t) * ℓ (branchTraj f hf α hα x₀ t) (α t)) +
          Real.exp (-lam * T) * v (branchTraj f hf α hα x₀ T) ≤ v x₀ + δ) :
    0 ≤ lam * v x₀ + branchHamiltonian f ℓ x₀ (deriv φ x₀) := by
  by_contra! hneg
  set η := -(lam * v x₀ + branchHamiltonian f ℓ x₀ (deriv φ x₀))
  have hη : 0 < η := neg_pos.mpr hneg
  rcases hℓ.exists_modulus with ⟨ω, hωc, _, hω0, hω⟩
  let err : ℝ → ℝ := fun x ↦
    lam * |φ x - φ x₀| + hf.lip * |x - x₀| * |deriv φ x| +
      hf.bound * |deriv φ x - deriv φ x₀| + ω |x - x₀|
  have herr_tend : Tendsto err (𝓝 x₀) (𝓝 0) := by
    have h1 : Tendsto (fun x ↦ lam * |φ x - φ x₀|) (𝓝 x₀) (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul ((hφ.continuous.tendsto x₀).sub_const (φ x₀)).abs)
    have h2 : Tendsto (fun x ↦ hf.lip * |x - x₀| * |deriv φ x|) (𝓝 x₀) (𝓝 0) := by
      have ha : Tendsto (fun x ↦ hf.lip * |x - x₀|) (𝓝 x₀) (𝓝 0) := by
        simpa using tendsto_const_nhds.mul ((continuous_id.tendsto x₀).sub_const x₀).abs
      simpa using ha.mul (hφ.continuous_deriv_one.tendsto x₀).abs
    have h3 : Tendsto (fun x ↦ hf.bound * |deriv φ x - deriv φ x₀|) (𝓝 x₀) (𝓝 0) := by
      simpa using tendsto_const_nhds.mul
        ((hφ.continuous_deriv_one.tendsto x₀).sub_const (deriv φ x₀)).abs
    have h4 : Tendsto (fun x ↦ ω |x - x₀|) (𝓝 x₀) (𝓝 0) := by
      rw [← hω0]
      refine (hωc.continuousWithinAt le_rfl).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨?_,
        Eventually.of_forall fun _ ↦ abs_nonneg _⟩)
      simpa using ((continuous_id.tendsto x₀).sub_const x₀).abs
    simpa [err] using ((h1.add h2).add h3).add h4
  rcases Metric.eventually_nhds_iff.mp ((Metric.tendsto_nhds.mp herr_tend (η / 2)
      (by positivity)).and (eventually_nhdsWithin_iff.mp hmin)) with ⟨r, hr, hr_props⟩
  rcases hdpp with ⟨T₀, hT₀, δ₀, hδ₀, hdpp⟩
  set T := min (T₀ / 2) (r / (2 * hf.bound))
  have hT_pos : 0 < T := lt_min (by positivity) (div_pos hr (by linarith [hf.bound_pos]))
  have hBT_lt : hf.bound * T < r := by
    have h1 := mul_le_mul_of_nonneg_left (min_le_right (T₀ / 2) (r / (2 * hf.bound)))
      hf.bound_pos.le
    have h2 : hf.bound * (r / (2 * hf.bound)) = r / 2 := by field_simp [hf.bound_pos.ne']
    linarith
  have h1e_pos : 0 < 1 - Real.exp (-lam * T) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
  set δ := min (δ₀ / 2) ((η / 4) * (1 - Real.exp (-lam * T)) / lam)
  rcases hdpp T ⟨hT_pos, (min_le_left _ _).trans_lt (by linarith)⟩
      δ ⟨lt_min (by positivity) (by positivity), (min_le_left _ _).trans_lt (by linarith)⟩ with
    ⟨α, hα, hyT_mem, hdpp_le⟩
  let y := branchTraj f hf α hα x₀
  let ψ : ℝ → ℝ := fun x ↦ φ x + (v x₀ - φ x₀)
  have hψ : ContDiff ℝ 1 ψ := hφ.add contDiff_const
  have hdψ : ∀ x, deriv ψ x = deriv φ x := fun _ ↦ deriv_add_const _
  have hy_ball : ∀ t ∈ Icc 0 T, dist (y t) x₀ < r := fun t ht ↦ by
    rw [Real.dist_eq]
    have h1 := abs_branchTraj_sub_le hf hα x₀ hf.abs_le_bound ht.1 le_rfl
    rw [branchTraj_zero, sub_zero, abs_of_nonneg ht.1] at h1
    exact (h1.trans (mul_le_mul_of_nonneg_left ht.2 hf.bound_pos.le)).trans_lt hBT_lt
  have hψT_le : ψ (y T) ≤ v (y T) := by
    have hmin_T := (hr_props (hy_ball T ⟨hT_pos.le, le_rfl⟩)).2 hyT_mem
    dsimp only [ψ]; linarith
  have hibp := exp_mul_comp_branchTraj_sub_eq (lam := lam) (x₀ := x₀) hf hψ hα le_rfl hT_pos.le
  simp only [mul_zero, Real.exp_zero, one_mul, branchTraj_zero] at hibp
  have hψ0 : ψ x₀ = v x₀ := by simp [ψ]
  rw [hψ0] at hibp
  have hpt : ∀ t ∈ Icc 0 T,
      Real.exp (-lam * t) * (η / 2) ≤
        Real.exp (-lam * t) * ℓ (y t) (α t) +
          Real.exp (-lam * t) * (-lam * ψ (y t) + deriv ψ (y t) * f (y t) (α t)) := by
    intro t ht
    have herr_lt : err (y t) < η / 2 := by
      have h := (hr_props (hy_ball t ht)).1; rw [Real.dist_eq, sub_zero] at h; exact (abs_lt.mp h).2
    have hbase : lam * v x₀ - f x₀ (α t) * deriv φ x₀ - ℓ x₀ (α t) ≤ -η := by
      linarith [le_branchHamiltonian hf hℓ x₀ (deriv φ x₀) (α t)]
    have h1 : lam * (φ (y t) - φ x₀) ≤ lam * |φ (y t) - φ x₀| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) hlam.le
    have h2 : -(f (y t) (α t) - f x₀ (α t)) * deriv φ (y t) ≤
        hf.lip * |y t - x₀| * |deriv φ (y t)| := by
      refine (le_abs_self _).trans ?_; rw [abs_mul, abs_neg]
      exact mul_le_mul_of_nonneg_right (hf.abs_sub_le_lip (y t) x₀ (α t)) (abs_nonneg _)
    have h3 : -f x₀ (α t) * (deriv φ (y t) - deriv φ x₀) ≤
        hf.bound * |deriv φ (y t) - deriv φ x₀| := by
      refine (le_abs_self _).trans ?_; rw [abs_mul, abs_neg]
      exact mul_le_mul_of_nonneg_right (hf.abs_le_bound x₀ (α t)) (abs_nonneg _)
    have h4 : -(ℓ (y t) (α t) - ℓ x₀ (α t)) ≤ ω |y t - x₀| := by
      rw [neg_sub, abs_sub_comm]; exact (le_abs_self _).trans (hω x₀ (y t) (α t))
    have hcore : η / 2 ≤ ℓ (y t) (α t) + (-lam * ψ (y t) + deriv ψ (y t) * f (y t) (α t)) := by
      rw [hdψ]; dsimp only [ψ, err] at herr_lt ⊢; linarith
    linarith [mul_le_mul_of_nonneg_left hcore (Real.exp_nonneg (-lam * t))]
  have hi_l : IntervalIntegrable (fun t ↦ Real.exp (-lam * t) * (η / 2)) volume 0 T :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      continuous_const).intervalIntegrable 0 T
  have hi_ℓ := intervalIntegrable_exp_branchCost' hlam hf hℓ hα x₀ le_rfl hT_pos.le
  have hi_d := intervalIntegrable_exp_deriv_comp (lam := lam) (x₀ := x₀) hf hψ hα hT_pos.le
  have hint_le := intervalIntegral.integral_mono_on hT_pos.le hi_l (hi_ℓ.add hi_d) hpt
  rw [intervalIntegral.integral_add hi_ℓ hi_d, ← hibp, intervalIntegral.integral_mul_const,
    integral_exp_neg_mul hlam] at hint_le
  have hmul_ψ : Real.exp (-lam * T) * ψ (y T) ≤ Real.exp (-lam * T) * v (y T) :=
    mul_le_mul_of_nonneg_left hψT_le (Real.exp_nonneg _)
  change Real.exp (-lam * T) * ψ (y T) ≤ Real.exp (-lam * T) * v (y T) at hmul_ψ
  have hδ_le : δ ≤ (η / 4) * (1 - Real.exp (-lam * T)) / lam := min_le_right _ _
  have hpos_gap : 0 < (η / 4) * (1 - Real.exp (-lam * T)) / lam := by positivity
  have hLHS : (1 - Real.exp (-lam * T)) / lam * (η / 2) =
      2 * ((η / 4) * (1 - Real.exp (-lam * T)) / lam) := by ring
  dsimp only [y] at hint_le hmul_ψ
  linarith

private lemma isViscositySubsolOn_stateConstraintValIci_aux {lam a : ℝ} {f ℓ : ℝ → A → ℝ}
    (hlam : 0 < lam) (hf : IsBranchDynamics f) (hℓ : IsBranchCost ℓ)
    (ha_in : ∃ u : A, 0 ≤ f a u)
    (hcont : ContinuousOn (stateConstraintValIci lam f ℓ hf a) (Set.Ici a)) :
    IsViscositySubsolOn lam (branchHamiltonian f ℓ) (Set.Ioi a)
      (stateConstraintValIci lam f ℓ hf a) := by
  have _ : Nonempty A := by rcases ha_in with ⟨u, _⟩; exact ⟨u⟩
  refine isViscositySubsolOn_iff.mpr ⟨hcont.mono Ioi_subset_Ici_self, fun x₀ hx₀ φ hφ hmax ↦ ?_⟩
  suffices branchHamiltonian f ℓ x₀ (deriv φ x₀) ≤ -(lam * stateConstraintValIci lam f ℓ hf a x₀) by
    linarith
  rw [branchHamiltonian_le_iff hf hℓ]
  intro a₀
  rcases branchTraj_const_tendsto_Ioi hf hx₀ a₀ with ⟨hy_tend, hstay⟩
  have hdpp : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      stateConstraintValIci lam f ℓ hf a x₀ ≤
        (∫ s in (0 : ℝ)..t, Real.exp (-lam * s) *
          ℓ (branchTraj f hf (fun _ ↦ a₀) measurable_const x₀ s) a₀) +
        Real.exp (-lam * t) * stateConstraintValIci lam f ℓ hf a
          (branchTraj f hf (fun _ ↦ a₀) measurable_const x₀ t) :=
    eventually_of_mem (Ioo_mem_nhdsGT (div_pos (sub_pos.mpr hx₀) hf.bound_pos)) fun t ht ↦
      stateConstraintValIci_le_dpp hlam hf hℓ ha_in ht.1.le (fun _ ↦ a₀) measurable_const
        fun s hs ↦ (hstay t ht s hs).le
  linarith [subsol_ineq_at_of_const_dpp hf hℓ hφ (hy_tend.eventually hmax) hdpp]

private lemma isViscositySupersolOn_stateConstraintValIci_aux {lam a : ℝ} {f ℓ : ℝ → A → ℝ}
    (hlam : 0 < lam) (hf : IsBranchDynamics f) (hℓ : IsBranchCost ℓ)
    (ha_in : ∃ u : A, 0 ≤ f a u)
    (hcont : ContinuousOn (stateConstraintValIci lam f ℓ hf a) (Set.Ici a)) :
    IsViscositySupersolOn lam (branchHamiltonian f ℓ) (Set.Ici a)
      (stateConstraintValIci lam f ℓ hf a) := by
  have _ : Nonempty A := by rcases ha_in with ⟨u, _⟩; exact ⟨u⟩
  refine isViscositySupersolOn_iff.mpr ⟨hcont, fun x₀ hx₀ φ hφ hmin ↦ ?_⟩
  refine supersol_ineq_of_dpp hlam hf hℓ hφ hmin
    ⟨1, zero_lt_one, 1, zero_lt_one, fun T hT δ hδ ↦ ?_⟩
  rcases stateConstraintValIci_ge_dpp hlam hf hℓ ha_in hx₀ hT.1.le hδ.1 with ⟨α, hα, hadm, hdpp⟩
  exact ⟨α, hα, hadm T hT.1.le, hdpp⟩

/-- `stateConstraintValIci` is a viscosity subsolution of `lam u + H(x, u') ≤ 0` on `(a, ∞)`
under inward controllability `∃ u, 0 < f a u`. -/
theorem isViscositySubsolOn_stateConstraintValIci {lam a : ℝ} {f ℓ : ℝ → A → ℝ}
    (hlam : 0 < lam) (hf : IsBranchDynamics f) (hℓ : IsBranchCost ℓ)
    (ha_in : ∃ u : A, 0 < f a u) :
    IsViscositySubsolOn lam (branchHamiltonian f ℓ) (Set.Ioi a)
      (stateConstraintValIci lam f ℓ hf a) :=
  isViscositySubsolOn_stateConstraintValIci_aux hlam hf hℓ
    (by rcases ha_in with ⟨u, hu⟩; exact ⟨u, hu.le⟩)
    (continuousOn_stateConstraintValIci hlam hf hℓ ha_in)

/-- `stateConstraintValIci` is a viscosity supersolution of `lam u + H(x, u') ≥ 0` on `[a, ∞)`
under inward controllability `∃ u, 0 < f a u`. -/
theorem isViscositySupersolOn_stateConstraintValIci {lam a : ℝ} {f ℓ : ℝ → A → ℝ}
    (hlam : 0 < lam) (hf : IsBranchDynamics f) (hℓ : IsBranchCost ℓ)
    (ha_in : ∃ u : A, 0 < f a u) :
    IsViscositySupersolOn lam (branchHamiltonian f ℓ) (Set.Ici a)
      (stateConstraintValIci lam f ℓ hf a) :=
  isViscositySupersolOn_stateConstraintValIci_aux hlam hf hℓ
    (by rcases ha_in with ⟨u, hu⟩; exact ⟨u, hu.le⟩)
    (continuousOn_stateConstraintValIci hlam hf hℓ ha_in)

/-- `stateConstraintValIci` is a viscosity subsolution on `(a, ∞)` when all controls point inward
at `a` (`∀ u, 0 ≤ f a u`). -/
theorem isViscositySubsolOn_stateConstraintValIci_of_forall_nonneg [Nonempty A]
    {lam a : ℝ} {f ℓ : ℝ → A → ℝ} (hlam : 0 < lam) (hf : IsBranchDynamics f) (hℓ : IsBranchCost ℓ)
    (hfa : ∀ u : A, 0 ≤ f a u) :
    IsViscositySubsolOn lam (branchHamiltonian f ℓ) (Set.Ioi a)
      (stateConstraintValIci lam f ℓ hf a) :=
  isViscositySubsolOn_stateConstraintValIci_aux hlam hf hℓ ⟨Classical.arbitrary A, hfa _⟩
    (continuousOn_stateConstraintValIci_of_forall_nonneg hlam hf hℓ hfa)

/-- `stateConstraintValIci` is a viscosity supersolution on `[a, ∞)` when all controls point
inward at `a` (`∀ u, 0 ≤ f a u`). -/
theorem isViscositySupersolOn_stateConstraintValIci_of_forall_nonneg [Nonempty A]
    {lam a : ℝ} {f ℓ : ℝ → A → ℝ} (hlam : 0 < lam) (hf : IsBranchDynamics f) (hℓ : IsBranchCost ℓ)
    (hfa : ∀ u : A, 0 ≤ f a u) :
    IsViscositySupersolOn lam (branchHamiltonian f ℓ) (Set.Ici a)
      (stateConstraintValIci lam f ℓ hf a) :=
  isViscositySupersolOn_stateConstraintValIci_aux hlam hf hℓ ⟨Classical.arbitrary A, hfa _⟩
    (continuousOn_stateConstraintValIci_of_forall_nonneg hlam hf hℓ hfa)

omit [TopologicalSpace A] [MeasurableSpace A] [OpensMeasurableSpace A] in
private lemma reflect_branchHamiltonian_eq (f ℓ : ℝ → A → ℝ) :
    (fun x p ↦ branchHamiltonian (fun y a ↦ -f (-y) a) (fun y a ↦ ℓ (-y) a) (-x) (-p)) =
      branchHamiltonian f ℓ := by
  ext x p; rw [branchHamiltonian_reflect, neg_neg, neg_neg]

private lemma preimage_neg_Ioi (b : ℝ) : (fun x : ℝ ↦ -x) ⁻¹' Set.Ioi (-b) = Set.Iio b := by
  ext x; simp

private lemma preimage_neg_Ici (b : ℝ) : (fun x : ℝ ↦ -x) ⁻¹' Set.Ici (-b) = Set.Iic b := by
  ext x; simp

/-- `stateConstraintValIic` is a viscosity subsolution of `lam u + H(x, u') ≤ 0` on `(-∞, b)`
under inward controllability `∃ u, f b u < 0`. -/
theorem isViscositySubsolOn_stateConstraintValIic {lam b : ℝ} {f ℓ : ℝ → A → ℝ}
    (hlam : 0 < lam) (hf : IsBranchDynamics f) (hℓ : IsBranchCost ℓ)
    (hb_in : ∃ u : A, f b u < 0) :
    IsViscositySubsolOn lam (branchHamiltonian f ℓ) (Set.Iio b)
      (stateConstraintValIic lam f ℓ hf b) := by
  rcases hb_in with ⟨u, hu⟩
  have h := (isViscositySubsolOn_stateConstraintValIci (a := -b) hlam hf.reflect hℓ.reflect
    ⟨u, by simpa using hu⟩).reflect
  rw [preimage_neg_Ioi, reflect_branchHamiltonian_eq] at h
  exact h.congr fun x _ ↦ (stateConstraintValIic_eq_reflect lam f ℓ hf b x).symm

/-- `stateConstraintValIic` is a viscosity supersolution of `lam u + H(x, u') ≥ 0` on `(-∞, b]`
under inward controllability `∃ u, f b u < 0`. -/
theorem isViscositySupersolOn_stateConstraintValIic {lam b : ℝ} {f ℓ : ℝ → A → ℝ}
    (hlam : 0 < lam) (hf : IsBranchDynamics f) (hℓ : IsBranchCost ℓ)
    (hb_in : ∃ u : A, f b u < 0) :
    IsViscositySupersolOn lam (branchHamiltonian f ℓ) (Set.Iic b)
      (stateConstraintValIic lam f ℓ hf b) := by
  rcases hb_in with ⟨u, hu⟩
  have h := (isViscositySupersolOn_stateConstraintValIci (a := -b) hlam hf.reflect hℓ.reflect
    ⟨u, by simpa using hu⟩).reflect
  rw [preimage_neg_Ici, reflect_branchHamiltonian_eq] at h
  exact h.congr fun x _ ↦ (stateConstraintValIic_eq_reflect lam f ℓ hf b x).symm

/-- `stateConstraintValIic` is a viscosity subsolution on `(-∞, b)` when all controls point inward
at `b` (`∀ u, f b u ≤ 0`). -/
theorem isViscositySubsolOn_stateConstraintValIic_of_forall_nonpos [Nonempty A]
    {lam b : ℝ} {f ℓ : ℝ → A → ℝ} (hlam : 0 < lam) (hf : IsBranchDynamics f) (hℓ : IsBranchCost ℓ)
    (hfb : ∀ u : A, f b u ≤ 0) :
    IsViscositySubsolOn lam (branchHamiltonian f ℓ) (Set.Iio b)
      (stateConstraintValIic lam f ℓ hf b) := by
  have h := (isViscositySubsolOn_stateConstraintValIci_of_forall_nonneg (a := -b) hlam hf.reflect
    hℓ.reflect (fun u ↦ by simpa using hfb u)).reflect
  rw [preimage_neg_Ioi, reflect_branchHamiltonian_eq] at h
  exact h.congr fun x _ ↦ (stateConstraintValIic_eq_reflect lam f ℓ hf b x).symm

/-- `stateConstraintValIic` is a viscosity supersolution on `(-∞, b]` when all controls point
inward at `b` (`∀ u, f b u ≤ 0`). -/
theorem isViscositySupersolOn_stateConstraintValIic_of_forall_nonpos [Nonempty A]
    {lam b : ℝ} {f ℓ : ℝ → A → ℝ} (hlam : 0 < lam) (hf : IsBranchDynamics f) (hℓ : IsBranchCost ℓ)
    (hfb : ∀ u : A, f b u ≤ 0) :
    IsViscositySupersolOn lam (branchHamiltonian f ℓ) (Set.Iic b)
      (stateConstraintValIic lam f ℓ hf b) := by
  have h := (isViscositySupersolOn_stateConstraintValIci_of_forall_nonneg (a := -b) hlam hf.reflect
    hℓ.reflect (fun u ↦ by simpa using hfb u)).reflect
  rw [preimage_neg_Ici, reflect_branchHamiltonian_eq] at h
  exact h.congr fun x _ ↦ (stateConstraintValIic_eq_reflect lam f ℓ hf b x).symm

/-- **Exit-time viscosity HJB characterization on `[a, ∞)`**: under local controllability at `a`,
`exitValIci lam f ℓ hf a g` is a viscosity solution of the exit-time HJB boundary value problem on
`[a, ∞)` with exit cost `g`. -/
theorem isExitViscositySolIci_exitValIci {lam a g : ℝ} {f ℓ : ℝ → A → ℝ}
    (hlam : 0 < lam) (hf : IsBranchDynamics f) (hℓ : IsBranchCost ℓ)
    (hctrl : IsControllableAt f a) :
    IsExitViscositySolIci lam (branchHamiltonian f ℓ) a g (exitValIci lam f ℓ hf a g) := by
  have _ : Nonempty A := hctrl.nonempty
  have hcont := continuousOn_exitValIci (g := g) hlam hf hℓ hctrl
  rw [isExitViscositySolIci_iff, isExitViscositySubsolIci_iff, isExitViscositySupersolIci_iff]
  refine ⟨⟨hcont, ?_, ?_⟩, ⟨hcont, ?_, ?_⟩⟩
  · refine isViscositySubsolOn_iff.mpr ⟨hcont.mono Ioi_subset_Ici_self, fun x₀ hx₀ φ hφ hmax ↦ ?_⟩
    suffices branchHamiltonian f ℓ x₀ (deriv φ x₀) ≤ -(lam * exitValIci lam f ℓ hf a g x₀) by
      linarith
    rw [branchHamiltonian_le_iff hf hℓ]
    intro a₀
    rcases branchTraj_const_tendsto_Ioi hf hx₀ a₀ with ⟨hy_tend, hstay⟩
    have hdpp : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        exitValIci lam f ℓ hf a g x₀ ≤
          (∫ s in (0 : ℝ)..t, Real.exp (-lam * s) *
            ℓ (branchTraj f hf (fun _ ↦ a₀) measurable_const x₀ s) a₀) +
          Real.exp (-lam * t) * exitValIci lam f ℓ hf a g
            (branchTraj f hf (fun _ ↦ a₀) measurable_const x₀ t) := by
      refine eventually_of_mem (Ioo_mem_nhdsGT (div_pos (sub_pos.mpr hx₀) hf.bound_pos))
        fun t ht ↦ ?_
      have hτ : (t : WithTop ℝ) ≤
          firstExitIci a (branchTraj f hf (fun _ ↦ a₀) measurable_const x₀) :=
        coe_le_firstExitIci_iff_Ico.mpr fun s hs ↦ (hstay t ht s ⟨hs.1, hs.2.le⟩).le
      have h := exitValIci_le_dpp (a := a) (g := g) (x₀ := x₀) hlam hf hℓ ht.1.le
        (fun _ ↦ a₀) measurable_const
      simpa [hτ] using h
    linarith [subsol_ineq_at_of_const_dpp hf hℓ hφ (hy_tend.eventually hmax) hdpp]
  · intro _ _ _
    have hbd := exitValIci_le_datum_at_boundary (g := g) hlam hf hℓ
      (isControllableAt_iff.mp hctrl).1
    exact min_le_of_right_le (by linarith)
  · refine isViscositySupersolOn_iff.mpr ⟨hcont.mono Ioi_subset_Ici_self,
      fun x₀ hx₀ φ hφ hmin ↦ ?_⟩
    set T₀ := (x₀ - a) / hf.bound
    refine supersol_ineq_of_dpp hlam hf hℓ hφ hmin
      ⟨T₀, div_pos (sub_pos.mpr hx₀) hf.bound_pos, 1, zero_lt_one, fun T hT δ hδ ↦ ?_⟩
    rcases exitValIci_ge_dpp (a := a) (g := g) (x₀ := x₀) hlam hf hℓ hT.1.le hδ.1 with
      ⟨α, hα, hdpp⟩
    have hτ : (T : WithTop ℝ) ≤ firstExitIci a (branchTraj f hf α hα x₀) :=
      (WithTop.coe_le_coe.mpr hT.2.le).trans (by
        simpa using div_le_firstExitIci_of_lipschitz (a := a)
          (y := branchTraj f hf α hα x₀) hf.bound_pos fun s hs ↦ by
            simpa [abs_of_nonneg hs] using abs_branchTraj_sub_le hf hα x₀ hf.abs_le_bound hs le_rfl)
    have hyT : a < branchTraj f hf α hα x₀ T := by
      have h1 := abs_branchTraj_sub_le hf hα x₀ hf.abs_le_bound hT.1.le le_rfl
      rw [branchTraj_zero, sub_zero, abs_of_nonneg hT.1.le] at h1
      have h2 : hf.bound * T < x₀ - a := by have := (lt_div_iff₀ hf.bound_pos).mp hT.2; linarith
      linarith [(abs_le.mp h1).1]
    simp only [hτ, ↓reduceIte] at hdpp
    exact ⟨α, hα, hyT, hdpp⟩
  · intro φ hφ hmin
    by_cases hlt : exitValIci lam f ℓ hf a g a < g
    · refine le_max_of_le_left ?_
      set γ := g - exitValIci lam f ℓ hf a g a
      have hγ : 0 < γ := sub_pos.mpr hlt
      have hev : ∀ᶠ t : ℝ in 𝓝 0, exitValIci lam f ℓ hf a g a + γ / 2 < Real.exp (-lam * t) * g :=
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
          continuous_const).continuousAt.tendsto.eventually
          (Ioi_mem_nhds (by change exitValIci lam f ℓ hf a g a + γ / 2 < Real.exp (-lam * 0) * g
                            simp only [mul_zero, Real.exp_zero, one_mul]; linarith))
      rcases Metric.eventually_nhds_iff.mp hev with ⟨T₀, hT₀, hT₀_gt⟩
      refine supersol_ineq_of_dpp hlam hf hℓ hφ hmin
        ⟨T₀, hT₀, γ / 2, by positivity, fun T hT δ hδ ↦ ?_⟩
      rcases exitValIci_ge_dpp (a := a) (g := g) (x₀ := a) hlam hf hℓ hT.1.le hδ.1 with
        ⟨α, hα, hdpp⟩
      have hτ : (T : WithTop ℝ) ≤ firstExitIci a (branchTraj f hf α hα a) := by
        by_contra hnot
        simp only [hnot, ↓reduceIte] at hdpp
        push Not at hnot
        cases hex : firstExitIci a (branchTraj f hf α hα a) with
        | top => rw [hex] at hnot; exact (not_lt_of_ge le_top hnot).elim
        | coe t' =>
          rw [hex, WithTop.coe_lt_coe] at hnot
          have ht'0 : 0 ≤ t' := WithTop.coe_le_coe.mp (hex ▸ zero_le_firstExitIci _ _)
          have hgt := hT₀_gt (show dist t' 0 < T₀ by
            rw [Real.dist_eq, sub_zero, abs_of_nonneg ht'0]; exact hnot.trans hT.2)
          rw [hex, exitCostFunctional_coe] at hdpp
          have hint_nn : 0 ≤ ∫ t in (0 : ℝ)..t',
              Real.exp (-lam * t) * ℓ (branchTraj f hf α hα a t) (α t) :=
            intervalIntegral.integral_nonneg ht'0 fun _ _ ↦
              mul_nonneg (Real.exp_nonneg _) (hℓ.nonneg _ _)
          linarith [hδ.2]
      have hyT : a ≤ branchTraj f hf α hα a T := (coe_le_firstExitIci_iff hT.1.le (by simp)
        (continuous_branchTraj hf hα a).continuousOn).mp hτ T ⟨hT.1.le, le_rfl⟩
      simp only [hτ, ↓reduceIte] at hdpp
      exact ⟨α, hα, hyT, hdpp⟩
    · exact le_max_of_le_right (by linarith)

/-- **Exit-time viscosity HJB characterization on `(-∞, b]`**: under local controllability at `b`,
`exitValIic lam f ℓ hf b g` is a viscosity solution of the exit-time HJB boundary value problem on
`(-∞, b]` with exit cost `g`. -/
theorem isExitViscositySolIic_exitValIic {lam b g : ℝ} {f ℓ : ℝ → A → ℝ}
    (hlam : 0 < lam) (hf : IsBranchDynamics f) (hℓ : IsBranchCost ℓ)
    (hctrl : IsControllableAt f b) :
    IsExitViscositySolIic lam (branchHamiltonian f ℓ) b g (exitValIic lam f ℓ hf b g) := by
  have href := isExitViscositySolIci_exitValIci (a := -b) (g := g) hlam hf.reflect hℓ.reflect
    hctrl.reflect
  rw [isExitViscositySolIci_iff, isExitViscositySubsolIci_iff,
    isExitViscositySupersolIci_iff] at href
  rcases href with ⟨⟨_, href_sub_int, href_sub_bd⟩, ⟨_, href_sup_int, href_sup_bd⟩⟩
  have hcont := continuousOn_exitValIic (g := g) hlam hf hℓ hctrl
  have hsub_int : IsViscositySubsolOn lam (branchHamiltonian f ℓ) (Set.Iio b)
      (exitValIic lam f ℓ hf b g) := by
    have h := href_sub_int.reflect; rw [preimage_neg_Ioi, reflect_branchHamiltonian_eq] at h
    exact h.congr fun x _ ↦ (exitValIic_eq_reflect lam f ℓ hf b g x).symm
  have hsup_int : IsViscositySupersolOn lam (branchHamiltonian f ℓ) (Set.Iio b)
      (exitValIic lam f ℓ hf b g) := by
    have h := href_sup_int.reflect; rw [preimage_neg_Ioi, reflect_branchHamiltonian_eq] at h
    exact h.congr fun x _ ↦ (exitValIic_eq_reflect lam f ℓ hf b g x).symm
  have hd_neg : ∀ {φ : ℝ → ℝ}, ContDiff ℝ 1 φ → deriv (fun y ↦ φ (-y)) (-b) = -deriv φ b := by
    intro φ hφ
    have hdφ : HasDerivAt φ (deriv φ b) (- -b) := by
      rw [neg_neg]; exact (hφ.differentiable one_ne_zero).differentiableAt.hasDerivAt
    have hdψ : HasDerivAt (fun y ↦ φ (-y)) (deriv φ b * -1) (-b) :=
      hdφ.comp (-b) (hasDerivAt_neg (-b))
    simpa using hdψ.deriv
  have ht : Tendsto (fun y : ℝ ↦ -y) (𝓝 (-b)) (𝓝 b) := by simpa using continuous_neg.tendsto (-b)
  rw [isExitViscositySolIic_iff, isExitViscositySubsolIic_iff, isExitViscositySupersolIic_iff]
  refine ⟨⟨hcont, hsub_int, fun φ hφ hmax ↦ ?_⟩, ⟨hcont, hsup_int, fun φ hφ hmin ↦ ?_⟩⟩
  · have hmax' : IsLocalMaxOn (fun y ↦ exitValIci lam (fun z a ↦ -f (-z) a)
        (fun z a ↦ ℓ (-z) a) hf.reflect (-b) g y - φ (-y)) (Set.Ici (-b)) (-b) := by
      filter_upwards [nhdsWithin_le_nhds (ht.eventually (eventually_nhdsWithin_iff.mp hmax)),
        self_mem_nhdsWithin] with y hy (hyb : -b ≤ y)
      have h1 := hy (show -y ≤ b by linarith)
      rw [exitValIic_eq_reflect, exitValIic_eq_reflect, neg_neg] at h1; simpa using h1
    have hbd := href_sub_bd (fun y ↦ φ (-y)) (hφ.comp contDiff_neg) hmax'
    rwa [hd_neg hφ, branchHamiltonian_reflect, neg_neg, neg_neg, ← exitValIic_eq_reflect] at hbd
  · have hmin' : IsLocalMinOn (fun y ↦ exitValIci lam (fun z a ↦ -f (-z) a)
        (fun z a ↦ ℓ (-z) a) hf.reflect (-b) g y - φ (-y)) (Set.Ici (-b)) (-b) := by
      filter_upwards [nhdsWithin_le_nhds (ht.eventually (eventually_nhdsWithin_iff.mp hmin)),
        self_mem_nhdsWithin] with y hy (hyb : -b ≤ y)
      have h1 := hy (show -y ≤ b by linarith)
      rw [exitValIic_eq_reflect, exitValIic_eq_reflect, neg_neg] at h1; simpa using h1
    have hbd := href_sup_bd (fun y ↦ φ (-y)) (hφ.comp contDiff_neg) hmin'
    rwa [hd_neg hφ, branchHamiltonian_reflect, neg_neg, neg_neg, ← exitValIic_eq_reflect] at hbd

/-- Whenever the exit datum `g` satisfies `stateConstraintValIci lam f ℓ hf a a ≤ g`, the
exit-time value function coincides with the state-constraint value function on `[a, ∞)`. -/
theorem exitValIci_eq_stateConstraintValIci_of_ge {lam a g : ℝ} {f ℓ : ℝ → A → ℝ}
    (hlam : 0 < lam) (hf : IsBranchDynamics f) (hℓ : IsBranchCost ℓ)
    (ha_in : ∃ u : A, 0 ≤ f a u) (hg : stateConstraintValIci lam f ℓ hf a a ≤ g) :
    ∀ x ≥ a, exitValIci lam f ℓ hf a g x = stateConstraintValIci lam f ℓ hf a x := by
  intro x hx
  refine le_antisymm (exitValIci_le_stateConstraintValIci hlam hf hℓ ha_in hx) ?_
  rcases ha_in with ⟨u₀, hu₀⟩
  rw [exitValIci_def]
  refine le_csInf ⟨_, fun _ ↦ u₀, measurable_const, rfl⟩ ?_
  rintro _ ⟨α, hα, rfl⟩
  cases hτ : firstExitIci a (branchTraj f hf α hα x) with
  | top =>
    rw [exitCostFunctional_top]
    exact stateConstraintValIci_le_of_admissible hf hℓ α hα (firstExitIci_eq_top_iff.mp hτ)
  | coe T =>
    rcases firstExitIci_eq_coe_props (continuousOn_branchTraj hf hα x) (by simpa using hx) hτ
      with ⟨hT0, hyT, hstay⟩
    have hdpp := stateConstraintValIci_le_dpp hlam hf hℓ ⟨u₀, hu₀⟩ hT0 α hα hstay
    rw [hyT] at hdpp
    rw [exitCostFunctional_coe]
    linarith [mul_le_mul_of_nonneg_left hg (Real.exp_nonneg (-lam * T))]

/-- Reflected counterpart of `exitValIci_eq_stateConstraintValIci_of_ge` on `(-∞, b]`. -/
theorem exitValIic_eq_stateConstraintValIic_of_ge {lam b g : ℝ} {f ℓ : ℝ → A → ℝ}
    (hlam : 0 < lam) (hf : IsBranchDynamics f) (hℓ : IsBranchCost ℓ)
    (hb_in : ∃ u : A, f b u ≤ 0) (hg : stateConstraintValIic lam f ℓ hf b b ≤ g) :
    ∀ x ≤ b, exitValIic lam f ℓ hf b g x = stateConstraintValIic lam f ℓ hf b x := by
  intro x hx
  rw [exitValIic_eq_reflect, stateConstraintValIic_eq_reflect]
  rw [stateConstraintValIic_eq_reflect] at hg
  rcases hb_in with ⟨u, hu⟩
  exact exitValIci_eq_stateConstraintValIci_of_ge hlam hf.reflect hℓ.reflect
    ⟨u, by simpa using hu⟩ hg (-x) (neg_le_neg hx)

end SingleBranchHJB

/-! ### Section 2: Convergence of Shifted State-Constraint Values and Linear Barrier Bounds -/

section ShiftedConvergenceAndBarrier

variable {A : Type*} [TopologicalSpace A] [MeasurableSpace A] [OpensMeasurableSpace A]

/-- When all controls point inward at `0` (`∀ u, 0 ≤ f 0 u`), the constancy-extended shifted
state-constraint value function on `[-ε, ∞)` agrees identically on `[0, ∞)` with
`stateConstraintValIci lam f ℓ hf 0`. -/
theorem stateConstraintValIci_ext_eq_of_forall_nonneg {lam ε x : ℝ} {f ℓ : ℝ → A → ℝ}
    (hf : IsBranchDynamics f) (hfa : ∀ u : A, 0 ≤ f 0 u) (hε : 0 ≤ ε) (hx : 0 ≤ x) :
    stateConstraintValIci lam (extendRight0 f) (extendRight0 ℓ) hf.extendRight0 (-ε) x =
      stateConstraintValIci lam f ℓ hf 0 x := by
  have htraj : ∀ (α : ℝ → A) (hα : Measurable α) (t : ℝ), 0 ≤ t →
      branchTraj (extendRight0 f) hf.extendRight0 α hα x t = branchTraj f hf α hα x t := by
    intro α hα t ht
    have hnn : ∀ s ≥ 0, 0 ≤ branchTraj f hf α hα x s :=
      firstExitIci_eq_top_iff.mp (firstExitIci_eq_top_of_forall_nonneg hf hfa hx α hα)
    symm
    refine eq_branchTraj_of_eq_add_intervalIntegral hf.extendRight0 hα
      (continuousOn_branchTraj hf hα x) (fun r hr ↦ ?_) t ht
    rw [branchTraj_eq_add_intervalIntegral hf hα x hr]
    congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hr] at hs; rw [extendRight0_of_nonneg f (hnn s hs.1)]
  rw [stateConstraintValIci_def, stateConstraintValIci_def]
  congr 1; ext J
  refine exists_congr fun α ↦ exists_congr fun hα ↦ ?_
  have hnn : ∀ t ≥ 0, 0 ≤ branchTraj f hf α hα x t :=
    firstExitIci_eq_top_iff.mp (firstExitIci_eq_top_of_forall_nonneg hf hfa hx α hα)
  have hcost : discountedCost lam
        (fun t ↦ extendRight0 ℓ (branchTraj (extendRight0 f) hf.extendRight0 α hα x t) (α t)) =
      discountedCost lam (fun t ↦ ℓ (branchTraj f hf α hα x t) (α t)) := by
    rw [discountedCost_def, discountedCost_def]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [htraj α hα t ht.le, extendRight0_of_nonneg ℓ (hnn t ht.le)]
  rw [hcost]
  exact and_congr_left fun _ ↦ ⟨fun _ ↦ hnn, fun h t ht ↦ by
    rw [htraj α hα t ht]; linarith [h t ht]⟩

private lemma stateConstraintValIci_congr {lam a x : ℝ} {f₁ f₂ ℓ₁ ℓ₂ : ℝ → A → ℝ}
    (hf₁ : IsBranchDynamics f₁) (hf₂ : IsBranchDynamics f₂) (hf : f₁ = f₂) (hℓ : ℓ₁ = ℓ₂) :
    stateConstraintValIci lam f₁ ℓ₁ hf₁ a x = stateConstraintValIci lam f₂ ℓ₂ hf₂ a x := by
  subst hf; subst hℓ; rfl

private lemma exitValIci_congr {lam a g x : ℝ} {f₁ f₂ ℓ₁ ℓ₂ : ℝ → A → ℝ}
    (hf₁ : IsBranchDynamics f₁) (hf₂ : IsBranchDynamics f₂) (hf : f₁ = f₂) (hℓ : ℓ₁ = ℓ₂) :
    exitValIci lam f₁ ℓ₁ hf₁ a g x = exitValIci lam f₂ ℓ₂ hf₂ a g x := by
  subst hf; subst hℓ; rfl

omit [TopologicalSpace A] [MeasurableSpace A] [OpensMeasurableSpace A] in
private lemma extendLeft0_reflect_eq (g : ℝ → A → ℝ) :
    (fun x a ↦ extendLeft0 g (-x) a) = extendRight0 (fun x a ↦ g (-x) a) := by
  ext x a; simp only [extendLeft0_apply, extendRight0_apply]; congr 1
  rcases le_total x 0 with hx | hx
  · rw [max_eq_right hx, min_eq_right (neg_nonneg.mpr hx), neg_zero]
  · rw [max_eq_left hx, min_eq_left (neg_nonpos.mpr hx)]

omit [TopologicalSpace A] [MeasurableSpace A] [OpensMeasurableSpace A] in
private lemma extendLeft0_neg_reflect_eq (f : ℝ → A → ℝ) :
    (fun x a ↦ -extendLeft0 f (-x) a) = extendRight0 (fun x a ↦ -f (-x) a) := by
  ext x a; simp only [extendLeft0_apply, extendRight0_apply]; congr 2
  rcases le_total x 0 with hx | hx
  · rw [max_eq_right hx, min_eq_right (neg_nonneg.mpr hx), neg_zero]
  · rw [max_eq_left hx, min_eq_left (neg_nonpos.mpr hx)]

/-- Reflected counterpart of `stateConstraintValIci_ext_eq_of_forall_nonneg` on `(-∞, 0]`. -/
theorem stateConstraintValIic_ext_eq_of_forall_nonpos {lam ε x : ℝ} {f ℓ : ℝ → A → ℝ}
    (hf : IsBranchDynamics f) (hfb : ∀ u : A, f 0 u ≤ 0) (hε : 0 ≤ ε) (hx : x ≤ 0) :
    stateConstraintValIic lam (extendLeft0 f) (extendLeft0 ℓ) hf.extendLeft0 ε x =
      stateConstraintValIic lam f ℓ hf 0 x := by
  rw [stateConstraintValIic_eq_reflect, stateConstraintValIic_eq_reflect, neg_zero]
  rw [stateConstraintValIci_congr hf.extendLeft0.reflect hf.reflect.extendRight0
    (extendLeft0_neg_reflect_eq f) (extendLeft0_reflect_eq ℓ)]
  exact stateConstraintValIci_ext_eq_of_forall_nonneg (lam := lam) (ε := ε) (x := -x)
    (ℓ := fun y a ↦ ℓ (-y) a) hf.reflect (fun u ↦ by simpa using hfb u) hε (neg_nonneg.mpr hx)

/-- Uniform convergence (in fact eventual equality) of `stateConstraintValIci` for `extendRight0`
on `[0, ∞)` when all controls point inward at `0` (`∀ u, 0 ≤ f 0 u`). -/
theorem tendstoUniformlyOn_stateConstraintValIci_ext_of_forall_nonneg {lam : ℝ} {f ℓ : ℝ → A → ℝ}
    (hf : IsBranchDynamics f) (hfa : ∀ u : A, 0 ≤ f 0 u) :
    TendstoUniformlyOn
      (fun ε x ↦ stateConstraintValIci lam (extendRight0 f) (extendRight0 ℓ) hf.extendRight0 (-ε) x)
      (stateConstraintValIci lam f ℓ hf 0) (𝓝[>] 0) (Set.Ici 0) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro η hη
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε) x (hx : 0 ≤ x)
  rw [stateConstraintValIci_ext_eq_of_forall_nonneg hf hfa hε.le hx, dist_self]; exact hη

/-- Uniform convergence (in fact eventual equality) of `stateConstraintValIic` for `extendLeft0`
on `(-∞, 0]` when all controls point inward at `0` (`∀ u, f 0 u ≤ 0`). -/
theorem tendstoUniformlyOn_stateConstraintValIic_ext_of_forall_nonpos {lam : ℝ} {f ℓ : ℝ → A → ℝ}
    (hf : IsBranchDynamics f) (hfb : ∀ u : A, f 0 u ≤ 0) :
    TendstoUniformlyOn
      (fun ε x ↦ stateConstraintValIic lam (extendLeft0 f) (extendLeft0 ℓ) hf.extendLeft0 ε x)
      (stateConstraintValIic lam f ℓ hf 0) (𝓝[>] 0) (Set.Iic 0) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro η hη
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε) x (hx : x ≤ 0)
  rw [stateConstraintValIic_ext_eq_of_forall_nonpos hf hfb hε.le hx, dist_self]; exact hη

private lemma stateConstraintValIci_ext_le_zero {lam ε x : ℝ} {f ℓ : ℝ → A → ℝ}
    (hf : IsBranchDynamics f) (hℓ : IsBranchCost ℓ)
    (ha_in : ∃ u : A, 0 ≤ f 0 u) (hε : 0 ≤ ε) (hx : 0 ≤ x) :
    stateConstraintValIci lam (extendRight0 f) (extendRight0 ℓ) hf.extendRight0 (-ε) x ≤
      stateConstraintValIci lam f ℓ hf 0 x := by
  rcases ha_in with ⟨u₀, hu₀⟩
  have hne : {J : ℝ | ∃ (α : ℝ → A) (hα : Measurable α),
      (∀ t ≥ 0, 0 ≤ branchTraj f hf α hα x t) ∧
        J = discountedCost lam (fun t ↦ ℓ (branchTraj f hf α hα x t) (α t))}.Nonempty :=
    ⟨_, fun _ ↦ u₀, measurable_const, firstExitIci_eq_top_iff.mp
      (firstExitIci_eq_top_of_nonneg_control hf measurable_const (fun _ _ ↦ hu₀) hx), rfl⟩
  rw [stateConstraintValIci_def (a := 0)]
  refine le_csInf hne ?_
  rintro _ ⟨α, hα, hadm, rfl⟩
  have htraj : ∀ t ≥ 0, branchTraj (extendRight0 f) hf.extendRight0 α hα x t =
      branchTraj f hf α hα x t := by
    intro t ht; symm
    refine eq_branchTraj_of_eq_add_intervalIntegral hf.extendRight0 hα
      (continuousOn_branchTraj hf hα x) (fun r hr ↦ ?_) t ht
    rw [branchTraj_eq_add_intervalIntegral hf hα x hr]
    congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hr] at hs; rw [extendRight0_of_nonneg f (hadm s hs.1)]
  have hadm_ext : ∀ t ≥ 0, -ε ≤ branchTraj (extendRight0 f) hf.extendRight0 α hα x t :=
    fun t ht ↦ by rw [htraj t ht]; linarith [hadm t ht]
  refine (stateConstraintValIci_le_of_admissible (lam := lam) hf.extendRight0 hℓ.extendRight0
    α hα hadm_ext).trans_eq ?_
  rw [discountedCost_def, discountedCost_def]
  exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
    rw [htraj t ht.le, extendRight0_of_nonneg ℓ (hadm t ht.le)]

private lemma exp_mul_traj_diff_ge_or_le {ε z₀ t₁ : ℝ} {f : ℝ → A → ℝ}
    (hf : IsBranchDynamics f) {α : ℝ → A} (hα : Measurable α) (hε : 0 < ε) (ht₁ : 0 ≤ t₁)
    (hy_ge : ∀ t ≥ 0, -ε ≤ branchTraj (extendRight0 f) hf.extendRight0 α hα 0 t)
    (hgap : ∀ t ∈ Icc 0 t₁,
      ε ≤ branchTraj f hf α hα z₀ t - branchTraj (extendRight0 f) hf.extendRight0 α hα 0 t) :
    z₀ ≤ Real.exp (hf.lip * t₁) *
        (branchTraj f hf α hα z₀ t₁ - branchTraj (extendRight0 f) hf.extendRight0 α hα 0 t₁) ∧
      Real.exp (-hf.lip * t₁) *
        (branchTraj f hf α hα z₀ t₁ - branchTraj (extendRight0 f) hf.extendRight0 α hα 0 t₁) ≤
        z₀ := by
  let y := branchTraj (extendRight0 f) hf.extendRight0 α hα 0
  let z := branchTraj f hf α hα z₀
  set L := hf.lip
  rcases branchTraj_ac_and_ae_hasDerivAt hf hα z₀ le_rfl ht₁ with ⟨hz_ac, hz_d⟩
  rcases branchTraj_ac_and_ae_hasDerivAt hf.extendRight0 hα 0 le_rfl ht₁ with ⟨hy_ac, hy_d⟩
  have hdiff_bd : ∀ t ∈ Icc 0 t₁,
      |f (z t) (α t) - extendRight0 f (y t) (α t)| ≤ L * (z t - y t) := by
    intro t ht
    have hgt : ε ≤ z t - y t := hgap t ht
    have hge_y : -ε ≤ y t := hy_ge t ht.1
    have hz_ge_m : max (y t) 0 ≤ z t := max_le (by linarith) (by linarith)
    have hlip := hf.abs_sub_le_lip (z t) (max (y t) 0) (α t)
    rw [abs_of_nonneg (sub_nonneg.mpr hz_ge_m)] at hlip
    rw [extendRight0_apply]
    exact hlip.trans (mul_le_mul_of_nonneg_left (by linarith [le_max_left (y t) 0]) hf.lip_pos.le)
  have hmono : ∀ (c : ℝ),
      (∀ t ∈ Icc 0 t₁, 0 ≤ c * (z t - y t) + (f (z t) (α t) - extendRight0 f (y t) (α t))) →
      z₀ ≤ Real.exp (c * t₁) * (z t₁ - y t₁) := by
    intro c hc
    have hh_ac : AbsolutelyContinuousOnInterval (fun t ↦ Real.exp (c * t) * (z t - y t)) 0 t₁ :=
      (((contDiff_const.mul contDiff_id).exp.contDiffOn).absolutelyContinuousOnInterval).mul
        (hz_ac.sub hy_ac)
    have hftc := hh_ac.integral_deriv_eq_sub
    simp only [mul_zero, Real.exp_zero, one_mul, show z 0 = z₀ from branchTraj_zero hf hα z₀,
      show y 0 = 0 from branchTraj_zero hf.extendRight0 hα 0, sub_zero] at hftc
    have hnn : 0 ≤ ∫ t in (0 : ℝ)..t₁, deriv (fun s ↦ Real.exp (c * s) * (z s - y s)) t := by
      refine intervalIntegral.integral_nonneg_of_ae_restrict ht₁ ?_
      rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
      rw [ae_restrict_iff' measurableSet_Icc] at hz_d hy_d
      refine (hz_d.and hy_d).mono fun t ⟨hdz, hdy⟩ ht ↦ ?_
      have hd_exp : HasDerivAt (fun s ↦ Real.exp (c * s)) (Real.exp (c * t) * c) t := by
        simpa using ((hasDerivAt_id t).const_mul c).exp
      have hd_h : HasDerivAt (fun s ↦ Real.exp (c * s) * (z s - y s))
          (Real.exp (c * t) * c * (z t - y t) +
            Real.exp (c * t) * (f (z t) (α t) - extendRight0 f (y t) (α t))) t :=
        hd_exp.mul ((hdz ht).sub (hdy ht))
      rw [Pi.zero_apply, hd_h.deriv]
      linarith [mul_nonneg (Real.exp_nonneg (c * t)) (hc t ht)]
    linarith
  refine ⟨hmono L fun t ht ↦ by linarith [(abs_le.mp (hdiff_bd t ht)).1], ?_⟩
  have hh_ac : AbsolutelyContinuousOnInterval (fun t ↦ Real.exp (-L * t) * (z t - y t)) 0 t₁ :=
    (((contDiff_const.mul contDiff_id).exp.contDiffOn).absolutelyContinuousOnInterval).mul
      (hz_ac.sub hy_ac)
  have hftc := hh_ac.integral_deriv_eq_sub
  simp only [mul_zero, Real.exp_zero, one_mul, show z 0 = z₀ from branchTraj_zero hf hα z₀,
    show y 0 = 0 from branchTraj_zero hf.extendRight0 hα 0, sub_zero] at hftc
  have hneg_nn : 0 ≤ ∫ t in (0 : ℝ)..t₁, -(deriv (fun s ↦ Real.exp (-L * s) * (z s - y s)) t) := by
    refine intervalIntegral.integral_nonneg_of_ae_restrict ht₁ ?_
    rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    rw [ae_restrict_iff' measurableSet_Icc] at hz_d hy_d
    refine (hz_d.and hy_d).mono fun t ⟨hdz, hdy⟩ ht ↦ ?_
    have hd_exp : HasDerivAt (fun s ↦ Real.exp (-L * s)) (Real.exp (-L * t) * (-L)) t := by
      simpa using ((hasDerivAt_id t).const_mul (-L)).exp
    have hd_h : HasDerivAt (fun s ↦ Real.exp (-L * s) * (z s - y s))
        (Real.exp (-L * t) * (-L) * (z t - y t) +
          Real.exp (-L * t) * (f (z t) (α t) - extendRight0 f (y t) (α t))) t :=
      hd_exp.mul ((hdz ht).sub (hdy ht))
    rw [Pi.zero_apply, hd_h.deriv]
    have hcore : -L * (z t - y t) + (f (z t) (α t) - extendRight0 f (y t) (α t)) ≤ 0 := by
      linarith [(abs_le.mp (hdiff_bd t ht)).2]
    linarith [mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg (-L * t)) hcore]
  rw [intervalIntegral.integral_neg] at hneg_nn; linarith

private lemma shifted_traj_gap_bounds {ε T : ℝ} {f : ℝ → A → ℝ}
    (hf : IsBranchDynamics f) {α : ℝ → A} (hα : Measurable α)
    (hε : 0 < ε) (hT : 0 ≤ T)
    (hy_ge : ∀ t ≥ 0, -ε ≤ branchTraj (extendRight0 f) hf.extendRight0 α hα 0 t) :
    let y := branchTraj (extendRight0 f) hf.extendRight0 α hα 0
    let z := branchTraj f hf α hα (2 * ε * Real.exp (hf.lip * T))
    ∀ t ∈ Icc 0 T, ε < z t - y t ∧ 0 < z t ∧
      z t - max (y t) 0 ≤ 2 * ε * Real.exp (2 * hf.lip * T) := by
  intro y z
  set L := hf.lip
  set z₀ := 2 * ε * Real.exp (L * T)
  have hL : 0 < L := hf.lip_pos
  have hz₀_gt : ε < z₀ := by
    have h1 : 1 ≤ Real.exp (L * T) := Real.one_le_exp (mul_nonneg hL.le hT); nlinarith
  have hgt_all : ∀ t ∈ Icc 0 T, ε < z t - y t := by
    by_contra hnot; push Not at hnot
    let S := {t : ℝ | t ∈ Icc 0 T ∧ z t - y t ≤ ε}
    have hS_ne : S.Nonempty := by rcases hnot with ⟨t, ht, hle⟩; exact ⟨t, ht, hle⟩
    have hS_closed : IsClosed S := isClosed_Icc.inter
      (isClosed_Iic.preimage ((continuous_branchTraj hf hα z₀).sub
        (continuous_branchTraj hf.extendRight0 hα 0)))
    have hS_bdd : BddBelow S := ⟨0, fun _ h ↦ h.1.1⟩
    set t₁ := sInf S
    have ht₁_mem : t₁ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have hgap : ∀ t ∈ Icc 0 t₁, ε ≤ z t - y t := fun t ht ↦ by
      rcases eq_or_lt_of_le ht.2 with rfl | hlt
      · by_contra! hlt_e
        rcases Metric.continuousOn_iff.mp
            ((continuous_branchTraj hf hα z₀).sub
              (continuous_branchTraj hf.extendRight0 hα 0)).continuousOn t₁ ht₁_mem.1
            (ε - (z t₁ - y t₁)) (by linarith) with ⟨δ, hδ, hball⟩
        have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁_mem.1.1 fun h0 ↦ by
          have := ht₁_mem.2; rw [← h0] at this
          simp only [y, z, branchTraj_zero, sub_zero] at this; linarith
        set s := max 0 (t₁ - δ / 2)
        have hs_lt : s < t₁ := max_lt ht₁_pos (by linarith)
        have hs_mem : s ∈ Icc 0 T := ⟨le_max_left _ _, hs_lt.le.trans ht₁_mem.1.2⟩
        have hd : dist s t₁ < δ := by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs_lt)]; linarith [le_max_right 0 (t₁ - δ / 2)]
        have hcl : |(z s - y s) - (z t₁ - y t₁)| < ε - (z t₁ - y t₁) := by
          have hb := hball s hs_mem hd
          rwa [Real.dist_eq] at hb
        linarith [csInf_le hS_bdd (show s ∈ S from ⟨hs_mem, by linarith [(abs_lt.mp hcl).2]⟩)]
      · by_contra! hlt_e
        exact not_lt.mpr (csInf_le hS_bdd ⟨⟨ht.1, ht.2.trans ht₁_mem.1.2⟩, hlt_e.le⟩) hlt
    have hbd := (exp_mul_traj_diff_ge_or_le hf hα hε ht₁_mem.1.1 hy_ge hgap).1
    have hexp_le : Real.exp (L * t₁) ≤ Real.exp (L * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht₁_mem.1.2 hL.le)
    have hge2 : 2 * ε ≤ z t₁ - y t₁ := by nlinarith [Real.exp_pos (L * t₁)]
    linarith [ht₁_mem.2]
  intro t ht
  have hgt_t := hgt_all t ht
  refine ⟨hgt_t, by linarith [hy_ge t ht.1], ?_⟩
  have hle_z₀ := (exp_mul_traj_diff_ge_or_le hf hα hε ht.1 hy_ge
    fun s hs ↦ (hgt_all s ⟨hs.1, hs.2.trans ht.2⟩).le).2
  have hmul := mul_le_mul_of_nonneg_left hle_z₀ (Real.exp_nonneg (L * t))
  have hcancel : Real.exp (L * t) * (Real.exp (-L * t) * (z t - y t)) = z t - y t := by
    rw [← mul_assoc, ← Real.exp_add, show L * t + -L * t = 0 by ring, Real.exp_zero, one_mul]
  change Real.exp (L * t) * (Real.exp (-L * t) * (z t - y t)) ≤ Real.exp (L * t) * z₀ at hmul
  rw [hcancel] at hmul
  have hexp_prod : Real.exp (L * t) * z₀ ≤ 2 * ε * Real.exp (2 * L * T) := by
    have h1 : Real.exp (L * t) ≤ Real.exp (L * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hL.le)
    calc Real.exp (L * t) * (2 * ε * Real.exp (L * T))
        ≤ Real.exp (L * T) * (2 * ε * Real.exp (L * T)) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 2 * ε * (Real.exp (L * T) * Real.exp (L * T)) := by ring
      _ = 2 * ε * Real.exp (2 * L * T) := by rw [← Real.exp_add]; ring_nf
  linarith [le_max_left (y t) 0]

private lemma stateConstraintValIci_ext_zero_tendsto {lam : ℝ} {f ℓ : ℝ → A → ℝ}
    (hlam : 0 < lam) (hf : IsBranchDynamics f) (hℓ : IsBranchCost ℓ)
    (ha_in : ∃ u : A, 0 < f 0 u) :
    Tendsto (fun ε ↦
      stateConstraintValIci lam (extendRight0 f) (extendRight0 ℓ) hf.extendRight0 (-ε) 0)
      (𝓝[>] 0) (𝓝 (stateConstraintValIci lam f ℓ hf 0 0)) := by
  rcases ha_in with ⟨u₀, hu₀⟩
  rcases hℓ.exists_bound with ⟨M, _, hM⟩
  rcases hℓ.exists_modulus with ⟨ω, hωc, hωm, hω0, hω⟩
  rw [Metric.tendsto_nhds]; intro η hη
  have hT_tend : Tendsto (fun T : ℝ ↦ Real.exp (-lam * T) * (M / lam)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun T : ℝ ↦ -lam * T) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hlam) tendsto_id
    simpa using (Real.tendsto_exp_atBot.comp h1).mul_const (M / lam)
  rcases ((hT_tend.eventually (Iio_mem_nhds (by positivity : 0 < η / 4))).and
    (eventually_gt_atTop (0 : ℝ))).exists with ⟨T, hTtail, hT⟩
  have hcont0 := (continuousOn_stateConstraintValIci hlam hf hℓ ⟨u₀, hu₀⟩).continuousWithinAt
    (le_refl (0 : ℝ))
  rcases Metric.continuousWithinAt_iff.mp hcont0 (η / 4) (by positivity) with ⟨δc, hδc, hball_c⟩
  rcases Metric.continuousWithinAt_iff.mp (hωc.continuousWithinAt le_rfl) (lam * (η / 4))
      (by positivity) with ⟨δω, hδω, hball_ω⟩
  set C1 := 2 * Real.exp (hf.lip * T)
  set C2 := 2 * Real.exp (2 * hf.lip * T)
  set ε₀ := min (δc / C1) (δω / C2)
  have hε₀ : 0 < ε₀ := lt_min (div_pos hδc (by positivity)) (div_pos hδω (by positivity))
  refine eventually_of_mem (Ioo_mem_nhdsGT hε₀) fun ε hε ↦ ?_
  rw [Real.dist_eq]
  have hup := stateConstraintValIci_ext_le_zero (lam := lam) hf hℓ ⟨u₀, hu₀.le⟩ hε.1.le le_rfl
  set z₀ := 2 * ε * Real.exp (hf.lip * T)
  have hz₀_pos : 0 < z₀ := mul_pos (mul_pos zero_lt_two hε.1) (Real.exp_pos _)
  have hc_close : stateConstraintValIci lam f ℓ hf 0 0 ≤
      stateConstraintValIci lam f ℓ hf 0 z₀ + η / 4 := by
    have hz₀_lt : z₀ < δc := by
      have h2 := (lt_div_iff₀ (by positivity : 0 < C1)).mp (hε.2.trans_le (min_le_left _ _))
      dsimp only [z₀, C1] at h2 ⊢; linarith
    have h := hball_c hz₀_pos.le (by rw [Real.dist_eq, sub_zero, abs_of_pos hz₀_pos]; exact hz₀_lt)
    rw [Real.dist_eq] at h; linarith [(abs_lt.mp h).1]
  have harg_pos : 0 < 2 * ε * Real.exp (2 * hf.lip * T) :=
    mul_pos (mul_pos zero_lt_two hε.1) (Real.exp_pos _)
  set W := ω (2 * ε * Real.exp (2 * hf.lip * T))
  have hω_lt : W / lam < η / 4 := by
    have h2 : 2 * ε * Real.exp (2 * hf.lip * T) < δω := by
      have := (lt_div_iff₀ (by positivity : 0 < C2)).mp (hε.2.trans_le (min_le_right _ _))
      dsimp only [C2] at this; linarith
    have h3 := hball_ω (show 2 * ε * Real.exp (2 * hf.lip * T) ∈ Ici 0 from harg_pos.le)
      (by rw [Real.dist_eq, sub_zero, abs_of_pos harg_pos]; exact h2)
    rw [hω0, Real.dist_eq, sub_zero] at h3
    exact (div_lt_iff₀ hlam).mpr (by linarith [(abs_lt.mp h3).2])
  have hne : {J : ℝ | ∃ (α : ℝ → A) (hα : Measurable α),
      (∀ t ≥ 0, -ε ≤ branchTraj (extendRight0 f) hf.extendRight0 α hα 0 t) ∧
        J = discountedCost lam (fun t ↦ extendRight0 ℓ
          (branchTraj (extendRight0 f) hf.extendRight0 α hα 0 t) (α t))}.Nonempty :=
    ⟨_, fun _ ↦ u₀, measurable_const, firstExitIci_eq_top_iff.mp
      (firstExitIci_eq_top_of_nonneg_control hf.extendRight0 measurable_const
        (fun _ _ ↦ by rw [extendRight0_of_nonpos f (neg_nonpos.mpr hε.1.le)]; exact hu₀.le)
        (by linarith [hε.1])), rfl⟩
  have hlo : stateConstraintValIci lam f ℓ hf 0 z₀ - η / 2 ≤
      stateConstraintValIci lam (extendRight0 f) (extendRight0 ℓ) hf.extendRight0 (-ε) 0 := by
    rw [stateConstraintValIci_def (f := extendRight0 f)]
    refine le_csInf hne ?_
    rintro _ ⟨α, hα, hadm, rfl⟩
    let y := branchTraj (extendRight0 f) hf.extendRight0 α hα 0
    let z := branchTraj f hf α hα z₀
    have hgap := shifted_traj_gap_bounds hf hα hε.1 hT.le hadm
    have hdpp := stateConstraintValIci_le_dpp hlam hf hℓ ⟨u₀, hu₀.le⟩ hT.le α hα
      (fun t ht ↦ (hgap t ht).2.1.le)
    have hVT_le := stateConstraintValIci_le_div hlam hf hℓ hM ⟨u₀, hu₀.le⟩
      (hgap T ⟨hT.le, le_rfl⟩).2.1.le
    have htail_lt : Real.exp (-lam * T) * stateConstraintValIci lam f ℓ hf 0 (z T) < η / 4 :=
      (mul_le_mul_of_nonneg_left hVT_le (Real.exp_nonneg _)).trans_lt hTtail
    have hi_z := intervalIntegrable_exp_branchCost' hlam hf hℓ hα z₀ le_rfl hT.le
    have hi_y_all := integrableOn_exp_branchCost' hlam hf.extendRight0 hℓ.extendRight0 hα 0
    have hi_y := intervalIntegrable_exp_branchCost' hlam hf.extendRight0 hℓ.extendRight0 hα 0
      le_rfl hT.le
    have hi_W : IntervalIntegrable (fun t ↦ Real.exp (-lam * t) * W) volume 0 T :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        continuous_const).intervalIntegrable 0 T
    have hdiff_le : (∫ t in (0 : ℝ)..T, Real.exp (-lam * t) * ℓ (z t) (α t)) -
        (∫ t in (0 : ℝ)..T, Real.exp (-lam * t) * extendRight0 ℓ (y t) (α t)) ≤ W / lam := by
      rw [← intervalIntegral.integral_sub hi_z hi_y]
      have h1 : (∫ t in (0 : ℝ)..T, (Real.exp (-lam * t) * ℓ (z t) (α t) -
          Real.exp (-lam * t) * extendRight0 ℓ (y t) (α t))) ≤
          ∫ t in (0 : ℝ)..T, Real.exp (-lam * t) * W := by
        refine intervalIntegral.integral_mono_on hT.le (hi_z.sub hi_y) hi_W fun t ht ↦ ?_
        have hgt : ε < z t - y t ∧ 0 < z t ∧
            z t - max (y t) 0 ≤ 2 * ε * Real.exp (2 * hf.lip * T) := hgap t ht
        have hz_ge_m : max (y t) 0 ≤ z t := max_le (by linarith [hgt.1, hε.1]) hgt.2.1.le
        have hℓ_diff : ℓ (z t) (α t) - extendRight0 ℓ (y t) (α t) ≤ W := by
          rw [extendRight0_apply]
          have h0 := (abs_le.mp (hω (z t) (max (y t) 0) (α t))).2
          rw [abs_of_nonneg (sub_nonneg.mpr hz_ge_m)] at h0
          exact h0.trans (hωm (sub_nonneg.mpr hz_ge_m) harg_pos.le hgt.2.2)
        linarith [mul_le_mul_of_nonneg_left hℓ_diff (Real.exp_nonneg (-lam * t))]
      refine h1.trans ?_
      rw [intervalIntegral.integral_mul_const, integral_exp_neg_mul hlam]
      have hW_nn : 0 ≤ W := hω0 ▸ hωm le_rfl harg_pos.le harg_pos.le
      have hfrac : (1 - Real.exp (-lam * T)) / lam ≤ 1 / lam :=
        div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-lam * T)]) hlam.le
      calc (1 - Real.exp (-lam * T)) / lam * W ≤ (1 / lam) * W :=
            mul_le_mul_of_nonneg_right hfrac hW_nn
        _ = W / lam := by ring
    have hsp := discountedCost_split hT.le hi_y_all
    have htail_y : 0 ≤ Real.exp (-lam * T) *
        discountedCost lam (fun s ↦ extendRight0 ℓ (y (T + s)) (α (T + s))) :=
      mul_nonneg (Real.exp_nonneg _) (discountedCost_nonneg fun _ _ ↦ hℓ.extendRight0.nonneg _ _)
    linarith
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- Uniform convergence on `[0, ∞)` of the constancy-extended shifted state-constraint value
functions `stateConstraintValIci lam (extendRight0 f) (extendRight0 ℓ) hf.extendRight0 (-ε)` to
`stateConstraintValIci lam f ℓ hf 0` as `ε → 0⁺`. -/
theorem tendstoUniformlyOn_stateConstraintValIci_ext {lam : ℝ} {f ℓ : ℝ → A → ℝ}
    (hlam : 0 < lam) (hf : IsBranchDynamics f) (hℓ : IsBranchCost ℓ)
    (ha_in : ∃ u : A, 0 < f 0 u) :
    TendstoUniformlyOn
      (fun ε x ↦ stateConstraintValIci lam (extendRight0 f) (extendRight0 ℓ) hf.extendRight0 (-ε) x)
      (stateConstraintValIci lam f ℓ hf 0) (𝓝[>] 0) (Set.Ici 0) := by
  rcases ha_in with ⟨u₀, hu₀⟩
  have hV0_cont := continuousOn_stateConstraintValIci hlam hf hℓ ⟨u₀, hu₀⟩
  have hV0_bdd := isBoundedOn_stateConstraintValIci hlam hf hℓ ⟨u₀, hu₀.le⟩
  have hV0_sub := isViscositySubsolOn_stateConstraintValIci hlam hf hℓ ⟨u₀, hu₀⟩
  have hH := isRegularHamiltonian1D_branchHamiltonian hf hℓ
  rw [Metric.tendstoUniformlyOn_iff]; intro η hη
  have ht0 := Metric.tendsto_nhds.mp
    (stateConstraintValIci_ext_zero_tendsto hlam hf hℓ ⟨u₀, hu₀⟩) η hη
  filter_upwards [ht0, self_mem_nhdsWithin] with ε hε0 (hε_pos : 0 < ε) x (hx : 0 ≤ x)
  have hε_in : ∃ u : A, 0 < extendRight0 f (-ε) u :=
    ⟨u₀, by rw [extendRight0_of_nonpos f (neg_nonpos.mpr hε_pos.le)]; exact hu₀⟩
  have hVε_sup_full := isViscositySupersolOn_stateConstraintValIci (a := -ε) hlam
    hf.extendRight0 hℓ.extendRight0 hε_in
  have hsub_ioi : Set.Ioi (0 : ℝ) ⊆ Set.Ici (-ε) := fun y hy ↦ show -ε ≤ y by
    have : (0 : ℝ) < y := hy; linarith
  have hVε_sup_ext := hVε_sup_full.mono_open hsub_ioi isOpen_Ioi
  have hVε_sup : IsViscositySupersolOn lam (branchHamiltonian f ℓ) (Set.Ioi 0)
      (stateConstraintValIci lam (extendRight0 f) (extendRight0 ℓ) hf.extendRight0 (-ε)) := by
    refine isViscositySupersolOn_iff.mpr ⟨hVε_sup_ext.continuousOn, fun x₀ hx₀ φ hφ hmin ↦ ?_⟩
    have h := hVε_sup_ext.supersol_ineq hx₀ hφ hmin
    rwa [branchHamiltonian_extendRight0_of_nonneg f ℓ (le_of_lt hx₀)] at h
  have hVε_cont : ContinuousOn
      (stateConstraintValIci lam (extendRight0 f) (extendRight0 ℓ) hf.extendRight0 (-ε))
      (Set.Ici 0) :=
    hVε_sup_full.continuousOn.mono fun y (hy : 0 ≤ y) ↦ show -ε ≤ y by linarith
  have hVε_bdd : IsBoundedOn (Set.Ici 0)
      (stateConstraintValIci lam (extendRight0 f) (extendRight0 ℓ) hf.extendRight0 (-ε)) := by
    rcases isBoundedOn_iff.mp (isBoundedOn_stateConstraintValIci (a := -ε) hlam hf.extendRight0
      hℓ.extendRight0
      ⟨u₀, by rw [extendRight0_of_nonpos f (neg_nonpos.mpr hε_pos.le)]; exact hu₀.le⟩)
      with ⟨B, hB, hle⟩
    exact isBoundedOn_iff.mpr ⟨B, hB, fun y (hy : 0 ≤ y) ↦ hle y (show -ε ≤ y by linarith)⟩
  have hcomp := sub_le_max_zero_sub_Ici hlam hH hV0_cont hVε_cont hV0_bdd hVε_bdd hV0_sub hVε_sup
    x hx
  have hle_x := stateConstraintValIci_ext_le_zero (lam := lam) hf hℓ ⟨u₀, hu₀.le⟩ hε_pos.le hx
  have hle0 := stateConstraintValIci_ext_le_zero (lam := lam) hf hℓ ⟨u₀, hu₀.le⟩ hε_pos.le le_rfl
  rw [Real.dist_eq] at hε0 ⊢
  rw [abs_of_nonneg (sub_nonneg.mpr hle_x)]
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle0)] at hε0
  rw [max_eq_right (sub_nonneg.mpr hle0)] at hcomp
  exact hcomp.trans_lt hε0

/-- Diagonal limit `stateConstraintValIci (-ε) ε → stateConstraintValIci 0 0` as `ε → 0⁺`. -/
theorem stateConstraintValIci_ext_tendsto_zero {lam : ℝ} {f ℓ : ℝ → A → ℝ}
    (hlam : 0 < lam) (hf : IsBranchDynamics f) (hℓ : IsBranchCost ℓ)
    (ha_in : ∃ u : A, 0 < f 0 u) :
    Tendsto (fun ε ↦
      stateConstraintValIci lam (extendRight0 f) (extendRight0 ℓ) hf.extendRight0 (-ε) ε)
      (𝓝[>] 0) (𝓝 (stateConstraintValIci lam f ℓ hf 0 0)) := by
  have hunif := tendstoUniformlyOn_stateConstraintValIci_ext hlam hf hℓ ha_in
  have hcont := (continuousOn_stateConstraintValIci hlam hf hℓ ha_in).continuousWithinAt
    (le_refl (0 : ℝ))
  have ht_id : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝[Set.Ici 0] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_id.mono_left nhdsWithin_le_nhds)
      (eventually_of_mem self_mem_nhdsWithin fun _ h ↦ le_of_lt h)
  have hV0_ε : Tendsto (fun ε : ℝ ↦ stateConstraintValIci lam f ℓ hf 0 ε) (𝓝[>] 0)
      (𝓝 (stateConstraintValIci lam f ℓ hf 0 0)) := hcont.tendsto.comp ht_id
  rw [Metric.tendsto_nhds]; intro η hη
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif (η / 2) (by positivity),
    Metric.tendsto_nhds.mp hV0_ε (η / 2) (by positivity), self_mem_nhdsWithin] with ε h1 h2
      (hε : 0 < ε)
  have hd1 := h1 ε hε.le; rw [dist_comm] at hd1
  exact (dist_triangle _ (stateConstraintValIci lam f ℓ hf 0 ε) _).trans_lt (by linarith)

/-- Reflected counterpart of `tendstoUniformlyOn_stateConstraintValIci_ext` on `(-∞, 0]`. -/
theorem tendstoUniformlyOn_stateConstraintValIic_ext {lam : ℝ} {f ℓ : ℝ → A → ℝ}
    (hlam : 0 < lam) (hf : IsBranchDynamics f) (hℓ : IsBranchCost ℓ)
    (hb_in : ∃ u : A, f 0 u < 0) :
    TendstoUniformlyOn
      (fun ε x ↦ stateConstraintValIic lam (extendLeft0 f) (extendLeft0 ℓ) hf.extendLeft0 ε x)
      (stateConstraintValIic lam f ℓ hf 0) (𝓝[>] 0) (Set.Iic 0) := by
  rcases hb_in with ⟨u, hu⟩
  have h := tendstoUniformlyOn_stateConstraintValIci_ext (lam := lam) hlam hf.reflect hℓ.reflect
    ⟨u, by simpa using hu⟩
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢; intro η hη
  filter_upwards [h η hη] with ε hε x hx
  have h1 := hε (-x) (neg_nonneg.mpr hx)
  rw [stateConstraintValIic_eq_reflect, stateConstraintValIic_eq_reflect, neg_zero]
  rwa [stateConstraintValIci_congr hf.extendLeft0.reflect hf.reflect.extendRight0
    (extendLeft0_neg_reflect_eq f) (extendLeft0_reflect_eq ℓ)]

/-- Reflected diagonal limit `stateConstraintValIic ε (-ε) → stateConstraintValIic 0 0` as
`ε → 0⁺`. -/
theorem stateConstraintValIic_ext_tendsto_zero {lam : ℝ} {f ℓ : ℝ → A → ℝ}
    (hlam : 0 < lam) (hf : IsBranchDynamics f) (hℓ : IsBranchCost ℓ)
    (hb_in : ∃ u : A, f 0 u < 0) :
    Tendsto (fun ε ↦
      stateConstraintValIic lam (extendLeft0 f) (extendLeft0 ℓ) hf.extendLeft0 ε (-ε))
      (𝓝[>] 0) (𝓝 (stateConstraintValIic lam f ℓ hf 0 0)) := by
  rcases hb_in with ⟨u, hu⟩
  have h := stateConstraintValIci_ext_tendsto_zero (lam := lam) hlam hf.reflect hℓ.reflect
    ⟨u, by simpa using hu⟩
  rw [stateConstraintValIic_eq_reflect, neg_zero]
  refine h.congr fun ε ↦ ?_
  rw [stateConstraintValIic_eq_reflect, neg_neg]
  exact (stateConstraintValIci_congr hf.extendLeft0.reflect hf.reflect.extendRight0
    (extendLeft0_neg_reflect_eq f) (extendLeft0_reflect_eq ℓ)).symm

/-- **Linear barrier lower bound on `[−ε, ∞)`**: for
`c₀ < c' < stateConstraintValIci lam f ℓ hf 0 0` and the infimum negative-velocity slope `p*`,
eventually for small `ε > 0` and every `g ≤ c₀`,
`g + 2 * ε * p* ≤ exitValIci lam (extendRight0 f) (extendRight0 ℓ) hf.extendRight0 (-ε) g ε`. -/
theorem exitValIci_ext_ge_linear {lam c₀ c' : ℝ} {f ℓ : ℝ → A → ℝ}
    (hlam : 0 < lam) (hf : IsBranchDynamics f) (hℓ : IsBranchCost ℓ)
    (hctrl : IsBranchControllable f)
    (hc₀ : c₀ < c') (hc' : c' < stateConstraintValIci lam f ℓ hf 0 0) :
    let p_star := sInf {r : ℝ | ∃ a : A, f 0 a < 0 ∧ r = (ℓ 0 a - lam * c') / (-f 0 a)}
    ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo 0 ε₀, ∀ g : ℝ, g ≤ c₀ →
      g + 2 * ε * p_star ≤
        exitValIci lam (extendRight0 f) (extendRight0 ℓ) hf.extendRight0 (-ε) g ε := by
  intro p_star
  rcases isBranchControllable_iff.mp hctrl with ⟨a_neg, a_pos, _, hpos⟩
  have hH_le : lam * c' + branchHamiltonian f ℓ 0 p_star ≤ 0 :=
    (hamiltonian_le_zero_at_inf_neg_slope hlam hf hℓ hctrl hc').2.2
  rcases hℓ.exists_modulus with ⟨ω, hωc, hωm, hω0, hω⟩
  have hgap : 0 < lam * (c' - c₀) := mul_pos hlam (sub_pos.mpr hc₀)
  have h_id_gt : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h1_tend : Tendsto (fun ε : ℝ ↦
      lam * |p_star| * (2 * ε) + hf.lip * |p_star| * ε + ω ε) (𝓝[>] 0) (𝓝 0) := by
    have hA : Tendsto (fun ε : ℝ ↦ lam * |p_star| * (2 * ε)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (h_id_gt.const_mul (2 : ℝ)).const_mul (lam * |p_star|)
    have hB : Tendsto (fun ε : ℝ ↦ hf.lip * |p_star| * ε) (𝓝[>] 0) (𝓝 0) := by
      simpa using h_id_gt.const_mul (hf.lip * |p_star|)
    have hC : Tendsto ω (𝓝[>] 0) (𝓝 0) := by
      have h0 := (hωc.continuousWithinAt (le_refl (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_mono (0 : ℝ) Ioi_subset_Ici_self)
      rwa [hω0] at h0
    simpa using (hA.add hB).add hC
  have hev1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      lam * |p_star| * (2 * ε) + hf.lip * |p_star| * ε + ω ε ≤ lam * (c' - c₀) :=
    (h1_tend.eventually (Iio_mem_nhds hgap)).mono fun _ h ↦ h.le
  have h2_tend : Tendsto (fun ε : ℝ ↦
      stateConstraintValIci lam (extendRight0 f) (extendRight0 ℓ) hf.extendRight0 (-ε) ε -
        (c₀ + 2 * ε * p_star)) (𝓝[>] 0)
      (𝓝 (stateConstraintValIci lam f ℓ hf 0 0 - c₀)) := by
    have hlin : Tendsto (fun ε : ℝ ↦ c₀ + 2 * ε * p_star) (𝓝[>] 0) (𝓝 c₀) := by
      simpa using tendsto_const_nhds.add ((h_id_gt.const_mul (2 : ℝ)).mul_const p_star)
    exact (stateConstraintValIci_ext_tendsto_zero hlam hf hℓ ⟨a_pos, hpos⟩).sub hlin
  have hev2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      c₀ + 2 * ε * p_star ≤
        stateConstraintValIci lam (extendRight0 f) (extendRight0 ℓ) hf.extendRight0 (-ε) ε :=
    (h2_tend.eventually
      (Ioi_mem_nhds (by linarith : 0 < stateConstraintValIci lam f ℓ hf 0 0 - c₀))).mono
      fun _ h ↦ by linarith
  rcases Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp (hev1.and hev2)) with
    ⟨ε₀, hε₀, hε₀_prop⟩
  refine ⟨ε₀, hε₀, fun ε hε g hg ↦ ?_⟩
  rcases hε₀_prop (show dist ε 0 < ε₀ by rw [Real.dist_eq, sub_zero, abs_of_pos hε.1]; exact hε.2)
    hε.1 with ⟨hsmall, hsc_ge⟩
  have hham_loc : ∀ x ∈ Icc (-ε) ε, ∀ a : A,
      lam * (g + p_star * (x + ε)) - extendRight0 f x a * p_star - extendRight0 ℓ x a ≤ 0 := by
    intro x hx a
    have h0 : lam * c' - f 0 a * p_star - ℓ 0 a ≤ 0 := by
      linarith [le_branchHamiltonian hf hℓ 0 p_star a]
    have hmx_nn : 0 ≤ max x 0 := le_max_right x 0
    have hmx_le : max x 0 ≤ ε := max_le hx.2 hε.1.le
    have h1 : lam * (p_star * (x + ε)) ≤ lam * |p_star| * (2 * ε) := by
      have h1a : p_star * (x + ε) ≤ |p_star| * (2 * ε) :=
        (le_abs_self _).trans (by
          rw [abs_mul, abs_of_nonneg (by linarith [hx.1] : 0 ≤ x + ε)]
          exact mul_le_mul_of_nonneg_left (by linarith [hx.2]) (abs_nonneg _))
      linarith [mul_le_mul_of_nonneg_left h1a hlam.le]
    have h2 : -(extendRight0 f x a - f 0 a) * p_star ≤ hf.lip * |p_star| * ε := by
      refine (le_abs_self _).trans ?_; rw [abs_mul, abs_neg, extendRight0_apply]
      have hlip := hf.abs_sub_le_lip (max x 0) 0 a
      rw [sub_zero, abs_of_nonneg hmx_nn] at hlip
      calc |f (max x 0) a - f 0 a| * |p_star| ≤ (hf.lip * ε) * |p_star| :=
            mul_le_mul_of_nonneg_right
              (hlip.trans (mul_le_mul_of_nonneg_left hmx_le hf.lip_pos.le)) (abs_nonneg _)
        _ = hf.lip * |p_star| * ε := by ring
    have h3 : -(extendRight0 ℓ x a - ℓ 0 a) ≤ ω ε := by
      rw [extendRight0_apply, neg_sub]
      have h0ℓ := (abs_le.mp (hω 0 (max x 0) a)).2
      rw [zero_sub, abs_neg, abs_of_nonneg hmx_nn] at h0ℓ
      exact h0ℓ.trans (hωm hmx_nn hε.1.le hmx_le)
    linarith [mul_le_mul_of_nonneg_left hg hlam.le]
  rw [exitValIci_def]
  refine le_csInf ⟨_, fun _ ↦ a_neg, measurable_const, rfl⟩ ?_
  rintro _ ⟨α, hα, rfl⟩
  let y := branchTraj (extendRight0 f) hf.extendRight0 α hα ε
  cases hτ : firstExitIci (-ε) y with
  | top =>
    rw [exitCostFunctional_top]
    linarith [stateConstraintValIci_le_of_admissible (lam := lam) hf.extendRight0 hℓ.extendRight0
      α hα (firstExitIci_eq_top_iff.mp hτ)]
  | coe T =>
    rcases firstExitIci_eq_coe_props (continuousOn_branchTraj hf.extendRight0 hα ε)
        (by simpa [y] using (by linarith [hε.1] : -ε ≤ ε)) hτ with ⟨hT0, hyT, hstay⟩
    have hyT' : y T = -ε := hyT
    let S := {t : ℝ | t ∈ Icc 0 T ∧ ε ≤ y t}
    have hS_closed : IsClosed S :=
      isClosed_Icc.inter (isClosed_Ici.preimage (continuous_branchTraj hf.extendRight0 hα ε))
    have hS_bdd : BddAbove S := ⟨T, fun _ h ↦ h.1.2⟩
    set t_last := sSup S
    have ht_mem : t_last ∈ S := hS_closed.csSup_mem ⟨0, ⟨le_rfl, hT0⟩, by simp [y]⟩ hS_bdd
    have hyt_last : y t_last = ε := by
      refine le_antisymm ?_ ht_mem.2; by_contra! hgt
      have ht_lt_T : t_last < T := lt_of_le_of_ne ht_mem.1.2 fun heq ↦ by
        rw [heq, hyT'] at hgt; linarith [hε.1]
      rcases Metric.continuousOn_iff.mp (continuous_branchTraj hf.extendRight0 hα ε).continuousOn
          t_last ht_mem.1 (y t_last - ε) (by linarith) with ⟨δ, hδ, hball⟩
      set s := min T (t_last + δ / 2)
      have hs_gt : t_last < s := lt_min ht_lt_T (by linarith)
      have hs_icc : s ∈ Icc 0 T := ⟨ht_mem.1.1.trans hs_gt.le, min_le_left _ _⟩
      have hd : dist s t_last < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs_gt)]
        linarith [min_le_right T (t_last + δ / 2)]
      have hcl := hball s hs_icc hd; rw [Real.dist_eq] at hcl
      linarith [le_csSup hS_bdd (show s ∈ S from ⟨hs_icc, by linarith [(abs_lt.mp hcl).1]⟩)]
    have hy_band : ∀ t ∈ Icc t_last T, y t ∈ Icc (-ε) ε := fun t ht ↦
      ⟨hstay t ⟨ht_mem.1.1.trans ht.1, ht.2⟩, by
        rcases eq_or_lt_of_le ht.1 with rfl | hlt
        · exact hyt_last.le
        · by_contra! hgt
          exact not_le.mpr hlt (le_csSup hS_bdd ⟨⟨ht_mem.1.1.trans ht.1, ht.2⟩, hgt.le⟩)⟩
    have hdpp_first := stateConstraintValIci_le_dpp (a := -ε) (x₀ := ε) hlam hf.extendRight0
      hℓ.extendRight0
      ⟨a_pos, by rw [extendRight0_of_nonpos f (neg_nonpos.mpr hε.1.le)]; exact hpos.le⟩
      ht_mem.1.1 α hα (fun t ht ↦ hstay t ⟨ht.1, ht.2.trans ht_mem.1.2⟩)
    change stateConstraintValIci lam (extendRight0 f) (extendRight0 ℓ) hf.extendRight0 (-ε) ε ≤
        (∫ t in (0 : ℝ)..t_last, Real.exp (-lam * t) * extendRight0 ℓ (y t) (α t)) +
          Real.exp (-lam * t_last) *
            stateConstraintValIci lam (extendRight0 f) (extendRight0 ℓ) hf.extendRight0 (-ε)
              (y t_last) at hdpp_first
    rw [hyt_last] at hdpp_first
    have hpart1 : (1 - Real.exp (-lam * t_last)) * (g + 2 * ε * p_star) ≤
        ∫ t in (0 : ℝ)..t_last, Real.exp (-lam * t) * extendRight0 ℓ (y t) (α t) := by
      have h1e : 0 ≤ 1 - Real.exp (-lam * t_last) :=
        sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [ht_mem.1.1]))
      linarith [mul_le_mul_of_nonneg_left (show g + 2 * ε * p_star ≤
        stateConstraintValIci lam (extendRight0 f) (extendRight0 ℓ) hf.extendRight0 (-ε) ε by
          linarith) h1e]
    let φ : ℝ → ℝ := fun x ↦ g + p_star * (x + ε)
    have hφ : ContDiff ℝ 1 φ :=
      contDiff_const.add (contDiff_const.mul (contDiff_id.add contDiff_const))
    have hdφ : ∀ x, deriv φ x = p_star := fun x ↦ by
      have hd : HasDerivAt φ (p_star * 1) x := by
        simpa [φ] using (((hasDerivAt_id x).add_const ε).const_mul p_star).const_add g
      simpa using hd.deriv
    have hibp := exp_mul_comp_branchTraj_sub_eq (lam := lam) (x₀ := ε) hf.extendRight0 hφ hα
      ht_mem.1.1 ht_mem.1.2
    have hi_ℓ1 := intervalIntegrable_exp_branchCost' hlam hf.extendRight0 hℓ.extendRight0 hα ε
      le_rfl ht_mem.1.1
    have hi_ℓ2 := intervalIntegrable_exp_branchCost' hlam hf.extendRight0 hℓ.extendRight0 hα ε
      ht_mem.1.1 ht_mem.1.2
    have hi_d := intervalIntegrable_exp_deriv_comp (lam := lam) (x₀ := ε) hf.extendRight0 hφ hα
      ht_mem.1.2
    have hpart2_int : (∫ t in t_last..T, -(Real.exp (-lam * t) * extendRight0 ℓ (y t) (α t))) ≤
        ∫ t in t_last..T, Real.exp (-lam * t) *
          (-lam * φ (y t) + deriv φ (y t) * extendRight0 f (y t) (α t)) := by
      refine intervalIntegral.integral_mono_on ht_mem.1.2 hi_ℓ2.neg hi_d fun t ht ↦ ?_
      rw [hdφ]
      have hcore : -extendRight0 ℓ (y t) (α t) ≤
          -lam * φ (y t) + p_star * extendRight0 f (y t) (α t) := by
        dsimp only [φ]; linarith [hham_loc (y t) (hy_band t ht) (α t)]
      linarith [mul_le_mul_of_nonneg_left hcore (Real.exp_nonneg (-lam * t))]
    rw [intervalIntegral.integral_neg, ← hibp] at hpart2_int
    change -(∫ t in t_last..T, Real.exp (-lam * t) * extendRight0 ℓ (y t) (α t)) ≤
      Real.exp (-lam * T) * φ (y T) - Real.exp (-lam * t_last) * φ (y t_last) at hpart2_int
    rw [hyT', hyt_last] at hpart2_int
    have hφ_neg : φ (-ε) = g := by simp [φ]
    have hφ_pos : φ ε = g + 2 * ε * p_star := by dsimp only [φ]; ring
    rw [hφ_neg, hφ_pos] at hpart2_int
    have hadj := intervalIntegral.integral_add_adjacent_intervals hi_ℓ1 hi_ℓ2
    rw [exitCostFunctional_coe]
    linarith

/-- Reflected linear barrier lower bound on `(-∞, ε]` for `extendLeft0`. -/
theorem exitValIic_ext_ge_linear {lam c₀ c' : ℝ} {f ℓ : ℝ → A → ℝ}
    (hlam : 0 < lam) (hf : IsBranchDynamics f) (hℓ : IsBranchCost ℓ)
    (hctrl : IsBranchControllable f)
    (hc₀ : c₀ < c') (hc' : c' < stateConstraintValIic lam f ℓ hf 0 0) :
    let q_star := sInf {r : ℝ | ∃ a : A, 0 < f 0 a ∧ r = (ℓ 0 a - lam * c') / (f 0 a)}
    ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo 0 ε₀, ∀ g : ℝ, g ≤ c₀ →
      g + 2 * ε * q_star ≤
        exitValIic lam (extendLeft0 f) (extendLeft0 ℓ) hf.extendLeft0 ε g (-ε) := by
  intro q_star
  rw [stateConstraintValIic_eq_reflect, neg_zero] at hc'
  rcases exitValIci_ext_ge_linear hlam hf.reflect hℓ.reflect hctrl.reflect hc₀ hc' with
    ⟨ε₀, hε₀, hbound⟩
  have hq : sInf {r : ℝ | ∃ a : A, -f (-0) a < 0 ∧ r = (ℓ (-0) a - lam * c') / -(-f (-0) a)} =
      q_star := by
    dsimp only [q_star]; congr 1; ext r
    exact exists_congr fun a ↦ by simp only [neg_zero, neg_lt_zero, neg_neg]
  rw [hq] at hbound
  refine ⟨ε₀, hε₀, fun ε hε g hg ↦ ?_⟩
  have h := hbound ε hε g hg
  rw [exitValIic_eq_reflect, neg_neg]
  rwa [exitValIci_congr hf.extendLeft0.reflect hf.reflect.extendRight0
    (extendLeft0_neg_reflect_eq f) (extendLeft0_reflect_eq ℓ)]

end ShiftedConvergenceAndBarrier

end Papers.arxiv_1710_07160
