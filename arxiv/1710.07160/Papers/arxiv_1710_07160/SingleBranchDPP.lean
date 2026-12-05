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

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Single-Branch Dynamic Programming Principles and Continuity

This module proves the dynamic programming principles and continuity of single-branch
state-constraint and exit-time value functions on half-lines `[a, ∞)` and `(-∞, b]` for
Bagagiolo and Maggistro (`arXiv:1710.07160v1`) under standard Lean axioms.

## Main declarations

* `stateConstraintValIci_le_dpp`, `stateConstraintValIci_ge_dpp`, `exitValIci_le_dpp`,
  `exitValIci_ge_dpp`, and reflected `Iic` counterparts.
* `continuousOn_stateConstraintValIci_of_forall_nonneg`, `continuousOn_stateConstraintValIci`,
  `continuousOn_exitValIci`, and reflected `Iic` counterparts.

## Source correspondence

* `\label{sec:3}`, `\label{th:sistemapprox}`, `\label{th:2junction}`: single-branch DPP and
  continuity of `stateConstraintValIci`/`Iic` and `exitValIci`/`Iic`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_1710_07160

/-! ### Section 3: Dynamic Programming Principles and Continuity -/

section DPPAndContinuity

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
    have hT0 : 0 ≤ T := WithTop.coe_le_coe.mp hτ
    rw [exitCostFunctional_coe]
    have hI : 0 ≤ ∫ t in (0 : ℝ)..T, Real.exp (-lam * t) * c t :=
      intervalIntegral.integral_nonneg hT0 fun t ht ↦
        mul_nonneg (Real.exp_nonneg _) (hc t ht.1)
    have he1 : Real.exp (-lam * T) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hterm : min 0 g ≤ Real.exp (-lam * T) * g := by
      rcases le_or_gt 0 g with hg | hg
      · exact (min_le_left 0 g).trans (mul_nonneg (Real.exp_nonneg _) hg)
      · exact (min_le_right 0 g).trans (by nlinarith)
    linarith

/-- Upper dynamic programming inequality for `stateConstraintValIci`. -/
theorem stateConstraintValIci_le_dpp {lam a x₀ T : ℝ} {f ℓ : ℝ → A → ℝ}
    (hlam : 0 < lam) (hf : IsBranchDynamics f) (hℓ : IsBranchCost ℓ)
    (ha_in : ∃ u : A, 0 ≤ f a u) (hT : 0 ≤ T)
    (α : ℝ → A) (hα : Measurable α)
    (hstay : ∀ t ∈ Icc 0 T, a ≤ branchTraj f hf α hα x₀ t) :
    stateConstraintValIci lam f ℓ hf a x₀ ≤
      (∫ t in (0 : ℝ)..T, Real.exp (-lam * t) * ℓ (branchTraj f hf α hα x₀ t) (α t)) +
        Real.exp (-lam * T) * stateConstraintValIci lam f ℓ hf a (branchTraj f hf α hα x₀ T) := by
  let y := branchTraj f hf α hα x₀
  set I := ∫ t in (0 : ℝ)..T, Real.exp (-lam * t) * ℓ (y t) (α t)
  have hne : {J : ℝ | ∃ (β : ℝ → A) (hβ : Measurable β),
      (∀ t ≥ 0, a ≤ branchTraj f hf β hβ (y T) t) ∧
        J = discountedCost lam (fun t ↦ ℓ (branchTraj f hf β hβ (y T) t) (β t))}.Nonempty := by
    rcases ha_in with ⟨u, hu⟩
    exact ⟨_, fun _ ↦ u, measurable_const, firstExitIci_eq_top_iff.mp
      (firstExitIci_eq_top_of_nonneg_control hf measurable_const (fun _ _ ↦ hu)
        (hstay T ⟨hT, le_rfl⟩)), rfl⟩
  suffices (stateConstraintValIci lam f ℓ hf a x₀ - I) / Real.exp (-lam * T) ≤
      stateConstraintValIci lam f ℓ hf a (y T) by
    have := (div_le_iff₀ (Real.exp_pos (-lam * T))).mp this; linarith
  rw [stateConstraintValIci_def (x₀ := y T)]
  refine le_csInf hne ?_
  rintro _ ⟨β, hβ, hadmβ, rfl⟩
  let γ := glueControl T α β
  have hγ : Measurable γ := measurable_glueControl T hα hβ
  let w := branchTraj f hf γ hγ x₀
  have hadmγ : ∀ t ≥ 0, a ≤ w t := fun t ht ↦ by
    rcases le_total t T with hle | hge
    · rw [show w t = y t from branchTraj_glueControl_of_le hf hα hβ x₀ ht hle]
      exact hstay t ⟨ht, hle⟩
    · rw [show w t = branchTraj f hf β hβ (y T) (t - T) from
        branchTraj_glueControl_of_ge hf hα hβ x₀ hT hge]
      exact hadmβ (t - T) (sub_nonneg.mpr hge)
  have hle := stateConstraintValIci_le_of_admissible (lam := lam) hf hℓ γ hγ hadmγ
  have hsp := discountedCost_split hT (integrableOn_exp_branchCost hlam hf hℓ hγ x₀)
  have h1 : (∫ t in (0 : ℝ)..T, Real.exp (-lam * t) * ℓ (w t) (γ t)) = I := by
    refine intervalIntegral.integral_congr_ae ?_
    have hneT : ∀ᵐ t : ℝ ∂volume, t ≠ T := by simp [ae_iff]
    refine hneT.mono fun t htT hmem ↦ ?_
    rw [uIoc_of_le hT] at hmem
    rw [show w t = y t from branchTraj_glueControl_of_le hf hα hβ x₀ hmem.1.le hmem.2]
    dsimp only [γ]
    rw [glueControl_of_lt T α β (lt_of_le_of_ne hmem.2 htT)]
  have h2 : discountedCost lam (fun s ↦ ℓ (w (T + s)) (γ (T + s))) =
      discountedCost lam (fun s ↦ ℓ (branchTraj f hf β hβ (y T) s) (β s)) := by
    rw [discountedCost_def, discountedCost_def]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    have hs0 : 0 ≤ s := (Set.mem_Ioi.mp hs).le
    rw [show w (T + s) = branchTraj f hf β hβ (y T) s by
        simpa using branchTraj_glueControl_of_ge hf hα hβ x₀ hT (le_add_of_nonneg_right hs0)]
    dsimp only [γ]
    rw [glueControl_of_ge T α β (le_add_of_nonneg_right hs0), add_sub_cancel_left]
  rw [h1, h2] at hsp
  rw [div_le_iff₀ (Real.exp_pos (-lam * T))]; linarith

/-- Lower dynamic programming inequality for `stateConstraintValIci`. -/
theorem stateConstraintValIci_ge_dpp {lam a x₀ T δ : ℝ} {f ℓ : ℝ → A → ℝ}
    (hlam : 0 < lam) (hf : IsBranchDynamics f) (hℓ : IsBranchCost ℓ)
    (ha_in : ∃ u : A, 0 ≤ f a u) (hx₀ : a ≤ x₀) (hT : 0 ≤ T) (hδ : 0 < δ) :
    ∃ (α : ℝ → A) (hα : Measurable α),
      (∀ t ≥ 0, a ≤ branchTraj f hf α hα x₀ t) ∧
      (∫ t in (0 : ℝ)..T, Real.exp (-lam * t) * ℓ (branchTraj f hf α hα x₀ t) (α t)) +
        Real.exp (-lam * T) * stateConstraintValIci lam f ℓ hf a (branchTraj f hf α hα x₀ T) ≤
          stateConstraintValIci lam f ℓ hf a x₀ + δ := by
  rcases ha_in with ⟨u, hu⟩
  have hne : {J : ℝ | ∃ (α : ℝ → A) (hα : Measurable α),
      (∀ t ≥ 0, a ≤ branchTraj f hf α hα x₀ t) ∧
        J = discountedCost lam (fun t ↦ ℓ (branchTraj f hf α hα x₀ t) (α t))}.Nonempty :=
    ⟨_, fun _ ↦ u, measurable_const, firstExitIci_eq_top_iff.mp
      (firstExitIci_eq_top_of_nonneg_control hf measurable_const (fun _ _ ↦ hu) hx₀), rfl⟩
  have hlt : stateConstraintValIci lam f ℓ hf a x₀ < stateConstraintValIci lam f ℓ hf a x₀ + δ :=
    lt_add_of_pos_right _ hδ
  rw [stateConstraintValIci_def] at hlt
  rcases exists_lt_of_csInf_lt hne hlt with ⟨_, ⟨α, hα, hadm, rfl⟩, hJlt⟩
  refine ⟨α, hα, hadm, ?_⟩
  have hsp := discountedCost_split hT (integrableOn_exp_branchCost hlam hf hℓ hα x₀)
  have hadm_sh : ∀ s ≥ 0, a ≤ branchTraj f hf (shiftControl T α) (measurable_shiftControl T hα)
      (branchTraj f hf α hα x₀ T) s := fun s hs ↦ by
    rw [← branchTraj_add hf hα x₀ hT hs]; exact hadm (T + s) (add_nonneg hT hs)
  have htail := stateConstraintValIci_le_of_admissible (lam := lam) hf hℓ
    (shiftControl T α) (measurable_shiftControl T hα) hadm_sh
  have htail_eq : discountedCost lam (fun s ↦ ℓ (branchTraj f hf α hα x₀ (T + s)) (α (T + s))) =
      discountedCost lam (fun s ↦ ℓ (branchTraj f hf (shiftControl T α)
        (measurable_shiftControl T hα) (branchTraj f hf α hα x₀ T) s) (shiftControl T α s)) := by
    rw [discountedCost_def, discountedCost_def]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    rw [branchTraj_add hf hα x₀ hT hs.le, shiftControl_apply]
  rw [htail_eq] at hsp
  have := mul_le_mul_of_nonneg_left htail (Real.exp_nonneg (-lam * T))
  rw [← stateConstraintValIci_def] at hJlt
  linarith

/-- Upper dynamic programming inequality for `exitValIci`. -/
theorem exitValIci_le_dpp {lam a g x₀ T : ℝ} {f ℓ : ℝ → A → ℝ}
    (hlam : 0 < lam) (hf : IsBranchDynamics f) (hℓ : IsBranchCost ℓ) (hT : 0 ≤ T)
    (α : ℝ → A) (hα : Measurable α) :
    let y := branchTraj f hf α hα x₀
    let τ := firstExitIci a y
    exitValIci lam f ℓ hf a g x₀ ≤
      if (T : WithTop ℝ) ≤ τ then
        (∫ t in (0 : ℝ)..T, Real.exp (-lam * t) * ℓ (y t) (α t)) +
          Real.exp (-lam * T) * exitValIci lam f ℓ hf a g (y T)
      else
        exitCostFunctional lam (fun t ↦ ℓ (y t) (α t)) g τ := by
  intro y τ
  by_cases hle : (T : WithTop ℝ) ≤ τ
  · simp only [hle, ↓reduceIte]
    set I := ∫ t in (0 : ℝ)..T, Real.exp (-lam * t) * ℓ (y t) (α t)
    suffices (exitValIci lam f ℓ hf a g x₀ - I) / Real.exp (-lam * T) ≤
        exitValIci lam f ℓ hf a g (y T) by
      have := (div_le_iff₀ (Real.exp_pos (-lam * T))).mp this; linarith
    rw [exitValIci_def (x₀ := y T)]
    refine le_csInf ⟨_, α, hα, rfl⟩ ?_
    rintro _ ⟨β, hβ, rfl⟩
    let γ := glueControl T α β
    have hγ : Measurable γ := measurable_glueControl T hα hβ
    let w := branchTraj f hf γ hγ x₀
    have hw_stay : (T : WithTop ℝ) ≤ firstExitIci a w := by
      rw [coe_le_firstExitIci_iff_Ico]; intro r hr
      rw [show w r = y r from branchTraj_glueControl_of_le hf hα hβ x₀ hr.1 hr.2.le]
      exact coe_le_firstExitIci_iff_Ico.mp hle r hr
    have hw_tail : ∀ s ≥ 0, w (T + s) = branchTraj f hf β hβ (y T) s := fun s hs ↦ by
      simpa using branchTraj_glueControl_of_ge hf hα hβ x₀ hT (by linarith : T ≤ T + s)
    have hτw : firstExitIci a w =
        (T : WithTop ℝ) + firstExitIci a (branchTraj f hf β hβ (y T)) := by
      rw [firstExitIci_eq_add_of_le hT hw_stay]
      congr 1; rw [firstExitIci_def, firstExitIci_def]
      congr 2; ext s; exact and_congr_right fun hs ↦ by rw [hw_tail s hs]
    have hJ := exitValIci_le_of_control (a := a) (g := g) (x₀ := x₀) hlam hf hℓ γ hγ
    have hadd := exitCostFunctional_add (g := g) hT
      (zero_le_firstExitIci a (branchTraj f hf β hβ (y T)))
      (integrableOn_exp_branchCost hlam hf hℓ hγ x₀)
    have h1 : (∫ t in (0 : ℝ)..T, Real.exp (-lam * t) * ℓ (w t) (γ t)) = I := by
      refine intervalIntegral.integral_congr_ae ?_
      have hneT : ∀ᵐ t : ℝ ∂volume, t ≠ T := by simp [ae_iff]
      refine hneT.mono fun t htT hmem ↦ ?_
      rw [uIoc_of_le hT] at hmem
      rw [show w t = y t from branchTraj_glueControl_of_le hf hα hβ x₀ hmem.1.le hmem.2]
      dsimp only [γ]
      rw [glueControl_of_lt T α β (lt_of_le_of_ne hmem.2 htT)]
    have h2 : exitCostFunctional lam (fun s ↦ ℓ (w (T + s)) (γ (T + s))) g
        (firstExitIci a (branchTraj f hf β hβ (y T))) =
        exitCostFunctional lam (fun s ↦ ℓ (branchTraj f hf β hβ (y T) s) (β s)) g
        (firstExitIci a (branchTraj f hf β hβ (y T))) := by
      have hfg : ∀ s ≥ 0, ℓ (w (T + s)) (γ (T + s)) = ℓ (branchTraj f hf β hβ (y T) s) (β s) :=
        fun s hs ↦ by
          rw [hw_tail s hs]; dsimp only [γ]
          rw [glueControl_of_ge T α β (le_add_of_nonneg_right hs), add_sub_cancel_left]
      cases hτ₂ : firstExitIci a (branchTraj f hf β hβ (y T)) with
      | top =>
        rw [exitCostFunctional_top, exitCostFunctional_top, discountedCost_def, discountedCost_def]
        exact setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ by rw [hfg s hs.le]
      | coe S =>
        have hS0 : 0 ≤ S := WithTop.coe_le_coe.mp (hτ₂ ▸ zero_le_firstExitIci _ _)
        rw [exitCostFunctional_coe, exitCostFunctional_coe]
        congr 1; exact intervalIntegral.integral_congr fun s hs ↦ by
          rw [uIcc_of_le hS0] at hs; rw [hfg s hs.1]
    rw [hτw] at hJ; rw [h1, h2] at hadd
    rw [div_le_iff₀ (Real.exp_pos (-lam * T))]; linarith
  · simp only [hle, ↓reduceIte]; exact exitValIci_le_of_control hlam hf hℓ α hα

/-- Lower dynamic programming inequality for `exitValIci`. -/
theorem exitValIci_ge_dpp [Nonempty A] {lam a g x₀ T δ : ℝ} {f ℓ : ℝ → A → ℝ}
    (hlam : 0 < lam) (hf : IsBranchDynamics f) (hℓ : IsBranchCost ℓ) (hT : 0 ≤ T) (hδ : 0 < δ) :
    ∃ (α : ℝ → A) (hα : Measurable α),
      let y := branchTraj f hf α hα x₀
      let τ := firstExitIci a y
      (if (T : WithTop ℝ) ≤ τ then
        (∫ t in (0 : ℝ)..T, Real.exp (-lam * t) * ℓ (y t) (α t)) +
          Real.exp (-lam * T) * exitValIci lam f ℓ hf a g (y T)
      else
        exitCostFunctional lam (fun t ↦ ℓ (y t) (α t)) g τ) ≤
        exitValIci lam f ℓ hf a g x₀ + δ := by
  have hne : {J : ℝ | ∃ (α : ℝ → A) (hα : Measurable α),
      J = exitCostFunctional lam (fun t ↦ ℓ (branchTraj f hf α hα x₀ t) (α t)) g
        (firstExitIci a (branchTraj f hf α hα x₀))}.Nonempty :=
    ⟨_, fun _ ↦ Classical.arbitrary A, measurable_const, rfl⟩
  have hlt : exitValIci lam f ℓ hf a g x₀ < exitValIci lam f ℓ hf a g x₀ + δ :=
    lt_add_of_pos_right _ hδ
  rw [exitValIci_def] at hlt
  rcases exists_lt_of_csInf_lt hne hlt with ⟨_, ⟨α, hα, rfl⟩, hJlt⟩
  rw [← exitValIci_def] at hJlt
  refine ⟨α, hα, ?_⟩
  dsimp only
  set y := branchTraj f hf α hα x₀
  by_cases hle : (T : WithTop ℝ) ≤ firstExitIci a y
  · simp only [hle, ↓reduceIte]
    let z := branchTraj f hf (shiftControl T α) (measurable_shiftControl T hα) (y T)
    have hzy : ∀ s ≥ 0, y (T + s) = z s := fun s hs ↦ branchTraj_add hf hα x₀ hT hs
    have hτ : firstExitIci a y = (T : WithTop ℝ) + firstExitIci a z := by
      rw [firstExitIci_eq_add_of_le hT hle]
      congr 1; rw [firstExitIci_def, firstExitIci_def]
      congr 2; ext s; exact and_congr_right fun hs ↦ by rw [hzy s hs]
    have hadd := exitCostFunctional_add (g := g) hT (zero_le_firstExitIci a z)
      (integrableOn_exp_branchCost hlam hf hℓ hα x₀)
    have h2 : exitCostFunctional lam (fun s ↦ ℓ (y (T + s)) (α (T + s))) g (firstExitIci a z) =
        exitCostFunctional lam (fun s ↦ ℓ (z s) (shiftControl T α s)) g (firstExitIci a z) := by
      cases hτz : firstExitIci a z with
      | top =>
        rw [exitCostFunctional_top, exitCostFunctional_top, discountedCost_def, discountedCost_def]
        exact setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ by
          rw [hzy s hs.le, shiftControl_apply]
      | coe S =>
        have hS0 : 0 ≤ S := WithTop.coe_le_coe.mp (hτz ▸ zero_le_firstExitIci a z)
        rw [exitCostFunctional_coe, exitCostFunctional_coe]
        congr 1; exact intervalIntegral.integral_congr fun s hs ↦ by
          rw [uIcc_of_le hS0] at hs; rw [hzy s hs.1, shiftControl_apply]
    have hval := exitValIci_le_of_control (a := a) (g := g) (x₀ := y T) hlam hf hℓ
      (shiftControl T α) (measurable_shiftControl T hα)
    rw [hτ] at hJlt; rw [h2] at hadd
    linarith [mul_le_mul_of_nonneg_left hval (Real.exp_nonneg (-lam * T))]
  · simp only [hle, ↓reduceIte]; exact hJlt.le

private lemma abs_integral_branchCost_sub_le {lam T : ℝ} {f ℓ : ℝ → A → ℝ} {ω : ℝ → ℝ}
    (hlam : 0 < lam) (hf : IsBranchDynamics f) (hℓ : IsBranchCost ℓ)
    (hωm : MonotoneOn ω (Ici 0)) (hω : ∀ x y u, |ℓ x u - ℓ y u| ≤ ω |x - y|)
    (α : ℝ → A) (hα : Measurable α) (x₁ x₂ : ℝ) (hT : 0 ≤ T) :
    |(∫ t in (0 : ℝ)..T, Real.exp (-lam * t) * ℓ (branchTraj f hf α hα x₁ t) (α t)) -
      (∫ t in (0 : ℝ)..T, Real.exp (-lam * t) * ℓ (branchTraj f hf α hα x₂ t) (α t))| ≤
        ω (|x₁ - x₂| * Real.exp (hf.lip * T)) / lam := by
  have hi₁ := intervalIntegrable_exp_branchCost hlam hf hℓ hα x₁ le_rfl hT
  have hi₂ := intervalIntegrable_exp_branchCost hlam hf hℓ hα x₂ le_rfl hT
  rw [← intervalIntegral.integral_sub hi₁ hi₂, ← Real.norm_eq_abs]
  have hconst_i : IntervalIntegrable
      (fun t ↦ Real.exp (-lam * t) * ω (|x₁ - x₂| * Real.exp (hf.lip * T))) volume 0 T :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      continuous_const).intervalIntegrable 0 T
  have hbound : ‖∫ t in (0 : ℝ)..T, (Real.exp (-lam * t) * ℓ (branchTraj f hf α hα x₁ t) (α t) -
      Real.exp (-lam * t) * ℓ (branchTraj f hf α hα x₂ t) (α t))‖ ≤
      ∫ t in (0 : ℝ)..T, Real.exp (-lam * t) * ω (|x₁ - x₂| * Real.exp (hf.lip * T)) := by
    refine intervalIntegral.norm_integral_le_of_norm_le hT (Eventually.of_forall fun t ht ↦ ?_)
      hconst_i
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul_of_nonneg_left ((hω _ _ _).trans ?_) (Real.exp_nonneg _)
    have hgr := (abs_branchTraj_sub_branchTraj_le hf hα hf.abs_sub_le_lip x₁ x₂ ht.1.le).trans
      (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hf.lip_pos.le)) (abs_nonneg _))
    exact hωm (abs_nonneg _) (mul_nonneg (abs_nonneg _) (Real.exp_nonneg _)) hgr
  refine hbound.trans ?_
  rw [intervalIntegral.integral_mul_const, integral_exp_neg_mul_eq hlam]
  have hω_nn : 0 ≤ ω (|x₁ - x₂| * Real.exp (hf.lip * T)) := by
    have := (abs_nonneg (ℓ 0 (α 0) - ℓ 0 (α 0))).trans (hω 0 0 (α 0))
    rw [sub_self, abs_zero] at this
    exact this.trans (hωm le_rfl (mul_nonneg (abs_nonneg _) (Real.exp_nonneg _))
      (mul_nonneg (abs_nonneg _) (Real.exp_nonneg _)))
  have hfrac : (1 - Real.exp (-lam * T)) / lam ≤ 1 / lam :=
    div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-lam * T)]) hlam.le
  calc (1 - Real.exp (-lam * T)) / lam * ω (|x₁ - x₂| * Real.exp (hf.lip * T))
      ≤ (1 / lam) * ω (|x₁ - x₂| * Real.exp (hf.lip * T)) :=
        mul_le_mul_of_nonneg_right hfrac hω_nn
    _ = ω (|x₁ - x₂| * Real.exp (hf.lip * T)) / lam := by ring

private lemma exists_cutoff_exp_lt {lam C ε : ℝ} (hlam : 0 < lam) (_hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ T > 0, Real.exp (-lam * T) * C < ε := by
  have ht : Tendsto (fun T : ℝ ↦ Real.exp (-lam * T) * C) atTop (𝓝 0) := by
    have h1 : Tendsto (fun T : ℝ ↦ -lam * T) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hlam) tendsto_id
    simpa using (Real.tendsto_exp_atBot.comp h1).mul_const C
  rcases (ht.eventually (Iio_mem_nhds hε)).and (eventually_gt_atTop (0 : ℝ)) |>.exists with
    ⟨T, hlt, hpos⟩
  exact ⟨T, hpos, hlt⟩

private lemma exists_pos_modulus_lt {ω : ℝ → ℝ} (hωc : ContinuousOn ω (Ici 0)) (hω0 : ω 0 = 0)
    {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∃ δ > 0, ∀ d : ℝ, 0 ≤ d → d ≤ δ → ω (d * C) < ε := by
  rcases Metric.continuousWithinAt_iff.mp (hωc.continuousWithinAt le_rfl) ε hε with ⟨η, hη, hball⟩
  refine ⟨η / (2 * C), by positivity, fun d hd0 hdδ ↦ ?_⟩
  have h1 : d * C < η := by
    have hle := mul_le_mul_of_nonneg_right hdδ hC.le
    have heq : η / (2 * C) * C = η / 2 := by field_simp [hC.ne']
    linarith
  have h2 := hball (show d * C ∈ Ici 0 from mul_nonneg hd0 hC.le)
    (by rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hd0 hC.le)]; exact h1)
  rw [hω0, Real.dist_eq, sub_zero] at h2
  exact (abs_lt.mp h2).2

/-- Continuity of `stateConstraintValIci` on `[a, ∞)` when all controls are inward at `a`. -/
theorem continuousOn_stateConstraintValIci_of_forall_nonneg {lam a : ℝ} {f ℓ : ℝ → A → ℝ}
    (hlam : 0 < lam) (hf : IsBranchDynamics f) (hℓ : IsBranchCost ℓ)
    (hfa : ∀ u : A, 0 ≤ f a u) :
    ContinuousOn (stateConstraintValIci lam f ℓ hf a) (Set.Ici a) := by
  rcases isEmpty_or_nonempty A with hE | ⟨⟨u₀⟩⟩
  · refine (continuousOn_const (c := (0 : ℝ))).congr fun x _ ↦ ?_
    have hemp : {J : ℝ | ∃ (α : ℝ → A) (hα : Measurable α),
        (∀ t ≥ 0, a ≤ branchTraj f hf α hα x t) ∧
          J = discountedCost lam (fun t ↦ ℓ (branchTraj f hf α hα x t) (α t))} = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ ⟨α, _, _, _⟩ ↦ hE.false (α 0)
    rw [stateConstraintValIci_def, hemp, Real.sInf_empty]
  · rw [Metric.continuousOn_iff]; intro x₀ hx₀ ε hε
    rcases hℓ.exists_bound with ⟨M, hM0, hM⟩
    rcases hℓ.exists_modulus with ⟨ω, hωc, hωm, hω0, hω⟩
    rcases exists_cutoff_exp_lt hlam (div_nonneg hM0 hlam.le) (by positivity : 0 < ε / 4) with
      ⟨T, hT, hTtail⟩
    rcases exists_pos_modulus_lt hωc hω0 (Real.exp_pos (hf.lip * T))
      (by positivity : 0 < lam * (ε / 4)) with ⟨δ, hδ, hδ_ω⟩
    have hone : ∀ x₁ x₂ : ℝ, a ≤ x₁ → a ≤ x₂ → |x₁ - x₂| < δ →
        stateConstraintValIci lam f ℓ hf a x₁ ≤
          stateConstraintValIci lam f ℓ hf a x₂ + 3 * ε / 4 := by
      intro x₁ x₂ hx₁ hx₂ hdist
      have hne : {J : ℝ | ∃ (α : ℝ → A) (hα : Measurable α),
          (∀ t ≥ 0, a ≤ branchTraj f hf α hα x₂ t) ∧
            J = discountedCost lam (fun t ↦ ℓ (branchTraj f hf α hα x₂ t) (α t))}.Nonempty :=
        ⟨_, fun _ ↦ u₀, measurable_const, firstExitIci_eq_top_iff.mp
          (firstExitIci_eq_top_of_forall_nonneg hf hfa hx₂ _ measurable_const), rfl⟩
      have hlt : stateConstraintValIci lam f ℓ hf a x₂ <
          stateConstraintValIci lam f ℓ hf a x₂ + ε / 4 := lt_add_of_pos_right _ (by positivity)
      rw [stateConstraintValIci_def] at hlt
      rcases exists_lt_of_csInf_lt hne hlt with ⟨_, ⟨α, hα, _, rfl⟩, hJlt⟩
      rw [← stateConstraintValIci_def] at hJlt
      have hadm₁ : ∀ t ≥ 0, a ≤ branchTraj f hf α hα x₁ t :=
        firstExitIci_eq_top_iff.mp (firstExitIci_eq_top_of_forall_nonneg hf hfa hx₁ α hα)
      have hle₁ := stateConstraintValIci_le_of_admissible (lam := lam) hf hℓ α hα hadm₁
      have hsp₁ := discountedCost_split hT.le (integrableOn_exp_branchCost hlam hf hℓ hα x₁)
      have hsp₂ := discountedCost_split hT.le (integrableOn_exp_branchCost hlam hf hℓ hα x₂)
      have hfin :=
        (abs_le.mp (abs_integral_branchCost_sub_le hlam hf hℓ hωm hω α hα x₁ x₂ hT.le)).2
      have hωlt : ω (|x₁ - x₂| * Real.exp (hf.lip * T)) / lam < ε / 4 := by
        have h := hδ_ω |x₁ - x₂| (abs_nonneg _) hdist.le
        exact (div_lt_iff₀ hlam).mpr (by linarith)
      have htail₁ : discountedCost lam
          (fun s ↦ ℓ (branchTraj f hf α hα x₁ (T + s)) (α (T + s))) ≤ M / lam :=
        (le_abs_self _).trans (abs_discountedCost_le_div hlam
          ((measurable_branchCost hf hℓ hα x₁).comp
            (measurable_const.add measurable_id)).aestronglyMeasurable
          fun t _ ↦ by rw [abs_of_nonneg (hℓ.nonneg _ _)]; exact hM _ _)
      have htail₂ : 0 ≤ discountedCost lam
          (fun s ↦ ℓ (branchTraj f hf α hα x₂ (T + s)) (α (T + s))) :=
        discountedCost_nonneg fun _ _ ↦ hℓ.nonneg _ _
      have h1 : Real.exp (-lam * T) * discountedCost lam
          (fun s ↦ ℓ (branchTraj f hf α hα x₁ (T + s)) (α (T + s))) < ε / 4 :=
        (mul_le_mul_of_nonneg_left htail₁ (Real.exp_nonneg _)).trans_lt hTtail
      have h2 : 0 ≤ Real.exp (-lam * T) * discountedCost lam
          (fun s ↦ ℓ (branchTraj f hf α hα x₂ (T + s)) (α (T + s))) :=
        mul_nonneg (Real.exp_nonneg _) htail₂
      linarith
    refine ⟨δ, hδ, fun x hx hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    exact abs_lt.mpr ⟨by linarith [hone x₀ x hx₀ hx (by rwa [abs_sub_comm])],
      by linarith [hone x x₀ hx hx₀ hdist]⟩

/-- Continuity of `stateConstraintValIci` on `[a, ∞)` under inward controllability
`∃ a_pos, 0 < f a a_pos`. -/
theorem continuousOn_stateConstraintValIci {lam a : ℝ} {f ℓ : ℝ → A → ℝ}
    (hlam : 0 < lam) (hf : IsBranchDynamics f) (hℓ : IsBranchCost ℓ)
    (ha_in : ∃ a_pos : A, 0 < f a a_pos) :
    ContinuousOn (stateConstraintValIci lam f ℓ hf a) (Set.Ici a) := by
  rcases ha_in with ⟨a_pos, hpos⟩
  rcases hℓ.exists_bound with ⟨M, hM0, hM⟩
  rcases hℓ.exists_modulus with ⟨ω, hωc, hωm, hω0, hω⟩
  rcases exists_const_control_reach hf hpos with ⟨r, hr, hsteer⟩
  rw [Metric.continuousOn_iff]; intro x₀ hx₀ ε hε
  rcases exists_cutoff_exp_lt hlam (div_nonneg hM0 hlam.le) (by positivity : 0 < ε / 4) with
    ⟨T, hT, hTtail⟩
  rcases exists_pos_modulus_lt hωc hω0 (Real.exp_pos (hf.lip * T))
    (by positivity : 0 < lam * (ε / 4)) with ⟨δ₁, hδ₁, hδ₁_ω⟩
  set C_st := (2 * M / f a a_pos + 1) * Real.exp (hf.lip * T)
  have hCst : 0 < C_st := by positivity
  set δ := min δ₁ (min (r / Real.exp (hf.lip * T)) ((ε / 4) / C_st))
  have hδ : 0 < δ := lt_min hδ₁ (lt_min (div_pos hr (Real.exp_pos _)) (by positivity))
  have hpair : ∀ x₁ x₂ : ℝ, a ≤ x₁ → x₁ ≤ x₂ → x₂ - x₁ < δ →
      |stateConstraintValIci lam f ℓ hf a x₁ - stateConstraintValIci lam f ℓ hf a x₂| ≤
        3 * ε / 4 := by
    intro x₁ x₂ hx₁ h12 hdiff
    have hx₂ : a ≤ x₂ := hx₁.trans h12
    have hdist : |x₁ - x₂| < δ := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h12)]; exact hdiff
    have hωlt : ω (|x₁ - x₂| * Real.exp (hf.lip * T)) / lam < ε / 4 := by
      have h := hδ₁_ω |x₁ - x₂| (abs_nonneg _) (hdist.le.trans (min_le_left _ _))
      exact (div_lt_iff₀ hlam).mpr (by linarith)
    have hgr_r : |x₁ - x₂| * Real.exp (hf.lip * T) ≤ r := by
      have h1 : |x₁ - x₂| ≤ r / Real.exp (hf.lip * T) :=
        hdist.le.trans ((min_le_right _ _).trans (min_le_left _ _))
      exact (le_div_iff₀ (Real.exp_pos _)).mp h1
    have hup : stateConstraintValIci lam f ℓ hf a x₂ ≤
        stateConstraintValIci lam f ℓ hf a x₁ + 3 * ε / 4 := by
      have hne : {J : ℝ | ∃ (α : ℝ → A) (hα : Measurable α),
          (∀ t ≥ 0, a ≤ branchTraj f hf α hα x₁ t) ∧
            J = discountedCost lam (fun t ↦ ℓ (branchTraj f hf α hα x₁ t) (α t))}.Nonempty :=
        ⟨_, fun _ ↦ a_pos, measurable_const, firstExitIci_eq_top_iff.mp
          (firstExitIci_eq_top_of_nonneg_control hf measurable_const (fun _ _ ↦ hpos.le) hx₁), rfl⟩
      have hlt : stateConstraintValIci lam f ℓ hf a x₁ <
          stateConstraintValIci lam f ℓ hf a x₁ + ε / 4 := lt_add_of_pos_right _ (by positivity)
      rw [stateConstraintValIci_def] at hlt
      rcases exists_lt_of_csInf_lt hne hlt with ⟨_, ⟨α, hα, hadm₁, rfl⟩, hJlt⟩
      rw [← stateConstraintValIci_def] at hJlt
      have hadm₂ : ∀ t ≥ 0, a ≤ branchTraj f hf α hα x₂ t := fun t ht ↦
        (hadm₁ t ht).trans (branchTraj_mono_initial hf hα h12 ht)
      have hle₂ := stateConstraintValIci_le_of_admissible (lam := lam) hf hℓ α hα hadm₂
      have hsp₁ := discountedCost_split hT.le (integrableOn_exp_branchCost hlam hf hℓ hα x₁)
      have hsp₂ := discountedCost_split hT.le (integrableOn_exp_branchCost hlam hf hℓ hα x₂)
      have hfin := (abs_le.mp (abs_integral_branchCost_sub_le hlam hf hℓ hωm hω α hα x₂ x₁ hT.le)).2
      rw [abs_sub_comm x₂ x₁] at hfin
      have htail₂ : Real.exp (-lam * T) * discountedCost lam
          (fun s ↦ ℓ (branchTraj f hf α hα x₂ (T + s)) (α (T + s))) < ε / 4 :=
        (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (abs_discountedCost_le_div hlam
          ((measurable_branchCost hf hℓ hα x₂).comp
            (measurable_const.add measurable_id)).aestronglyMeasurable
          fun t _ ↦ by
            simp only [Function.comp_apply, abs_of_nonneg (hℓ.nonneg _ _)]
            exact hM _ _))
          (Real.exp_nonneg _)).trans_lt hTtail
      have htail₁ : 0 ≤ Real.exp (-lam * T) * discountedCost lam
          (fun s ↦ ℓ (branchTraj f hf α hα x₁ (T + s)) (α (T + s))) :=
        mul_nonneg (Real.exp_nonneg _) (discountedCost_nonneg fun _ _ ↦ hℓ.nonneg _ _)
      linarith
    have hlo : stateConstraintValIci lam f ℓ hf a x₁ ≤
        stateConstraintValIci lam f ℓ hf a x₂ + 3 * ε / 4 := by
      have hne : {J : ℝ | ∃ (α : ℝ → A) (hα : Measurable α),
          (∀ t ≥ 0, a ≤ branchTraj f hf α hα x₂ t) ∧
            J = discountedCost lam (fun t ↦ ℓ (branchTraj f hf α hα x₂ t) (α t))}.Nonempty :=
        ⟨_, fun _ ↦ a_pos, measurable_const, firstExitIci_eq_top_iff.mp
          (firstExitIci_eq_top_of_nonneg_control hf measurable_const (fun _ _ ↦ hpos.le) hx₂), rfl⟩
      have hlt : stateConstraintValIci lam f ℓ hf a x₂ <
          stateConstraintValIci lam f ℓ hf a x₂ + ε / 4 := lt_add_of_pos_right _ (by positivity)
      rw [stateConstraintValIci_def] at hlt
      rcases exists_lt_of_csInf_lt hne hlt with ⟨_, ⟨α, hα, hadm₂, rfl⟩, hJlt⟩
      rw [← stateConstraintValIci_def] at hJlt
      let y₁ := branchTraj f hf α hα x₁
      let y₂ := branchTraj f hf α hα x₂
      by_cases hstayT : (T : WithTop ℝ) ≤ firstExitIci a y₁
      · have hstay_icc : ∀ t ∈ Icc 0 T, a ≤ y₁ t :=
          (coe_le_firstExitIci_iff hT.le (by simpa [y₁] using hx₁)
            (continuous_branchTraj hf hα x₁).continuousOn).mp hstayT
        have hdpp := stateConstraintValIci_le_dpp hlam hf hℓ ⟨a_pos, hpos.le⟩ hT.le α hα hstay_icc
        have hV_le := stateConstraintValIci_le_div hlam hf hℓ hM ⟨a_pos, hpos.le⟩
          (hstay_icc T ⟨hT.le, le_rfl⟩)
        have hsp₂ := discountedCost_split hT.le (integrableOn_exp_branchCost hlam hf hℓ hα x₂)
        have hfin :=
          (abs_le.mp (abs_integral_branchCost_sub_le hlam hf hℓ hωm hω α hα x₁ x₂ hT.le)).2
        have htail₂ : 0 ≤ Real.exp (-lam * T) * discountedCost lam
            (fun s ↦ ℓ (y₂ (T + s)) (α (T + s))) :=
          mul_nonneg (Real.exp_nonneg _) (discountedCost_nonneg fun _ _ ↦ hℓ.nonneg _ _)
        have h1 : Real.exp (-lam * T) * stateConstraintValIci lam f ℓ hf a (y₁ T) < ε / 4 :=
          (mul_le_mul_of_nonneg_left hV_le (Real.exp_nonneg _)).trans_lt hTtail
        linarith
      · push Not at hstayT
        cases hτ : firstExitIci a y₁ with
        | top => rw [hτ] at hstayT; exact (not_lt_of_ge le_top hstayT).elim
        | coe t' =>
          rw [hτ, WithTop.coe_lt_coe] at hstayT
          rcases firstExitIci_eq_coe_props (continuousOn_branchTraj hf hα x₁)
            (by simpa [y₁] using hx₁) hτ with ⟨ht'0, hyt', hstay_t'⟩
          have hy₂_ge : a ≤ y₂ t' := hadm₂ t' ht'0
          have hy₂_dist : |y₂ t' - a| ≤ |x₁ - x₂| * Real.exp (hf.lip * T) := by
            rw [← hyt', abs_sub_comm]
            exact (abs_branchTraj_sub_branchTraj_le hf hα hf.abs_sub_le_lip x₁ x₂ ht'0).trans
              (mul_le_mul_of_nonneg_left
                (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hstayT.le hf.lip_pos.le))
                (abs_nonneg _))
          rcases hsteer a (y₂ t') (by simp [hr.le]) (hy₂_dist.trans hgr_r) hy₂_ge with
            ⟨s', hs'0, hs'le, hreach, hstay_s'⟩
          have hdpp₁ := stateConstraintValIci_le_dpp hlam hf hℓ ⟨a_pos, hpos.le⟩ ht'0 α hα hstay_t'
          rw [hyt'] at hdpp₁
          have hdpp₂ := stateConstraintValIci_le_dpp (x₀ := a) hlam hf hℓ ⟨a_pos, hpos.le⟩ hs'0
            (fun _ ↦ a_pos) measurable_const (fun t ht ↦ (hstay_s' t ht).1)
          rw [hreach] at hdpp₂
          have hI_s' : (∫ t in (0 : ℝ)..s', Real.exp (-lam * t) *
              ℓ (branchTraj f hf (fun _ ↦ a_pos) measurable_const a t) a_pos) ≤ s' * M := by
            have hi := intervalIntegrable_exp_branchCost (α := fun _ ↦ a_pos) hlam hf hℓ
              measurable_const a le_rfl hs'0
            have hle := intervalIntegral.integral_mono_on hs'0 hi intervalIntegrable_const
              fun t ht ↦ (mul_le_of_le_one_left (hℓ.nonneg _ _)
                (Real.exp_le_one_iff.mpr (by nlinarith [ht.1]))).trans (hM _ _)
            simpa [intervalIntegral.integral_const, smul_eq_mul] using hle
          have hs'M : s' * M ≤ ε / 4 := by
            rw [abs_of_pos hpos] at hs'le
            have h1 : s' * M ≤ (2 * M / f a a_pos) * (|x₁ - x₂| * Real.exp (hf.lip * T)) := by
              have h2 := mul_le_mul_of_nonneg_right
                (hs'le.trans (div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hy₂_dist (by norm_num : (0 : ℝ) ≤ 2)) hpos.le)) hM0
              exact h2.trans_eq (by ring)
            have h2 : |x₁ - x₂| * C_st ≤ ε / 4 :=
              (le_div_iff₀ hCst).mp (hdist.le.trans ((min_le_right _ _).trans (min_le_right _ _)))
            have h3 : (2 * M / f a a_pos) * (|x₁ - x₂| * Real.exp (hf.lip * T)) ≤
                |x₁ - x₂| * C_st := by
              dsimp only [C_st]; nlinarith [abs_nonneg (x₁ - x₂), Real.exp_pos (hf.lip * T)]
            exact (h1.trans h3).trans h2
          have hfin := (abs_le.mp (abs_integral_branchCost_sub_le hlam hf hℓ hωm hω α hα x₁ x₂
            ht'0)).2
          have hfin_lt : ω (|x₁ - x₂| * Real.exp (hf.lip * t')) / lam < ε / 4 :=
            (div_le_div_of_nonneg_right (hωm (mul_nonneg (abs_nonneg _) (Real.exp_nonneg _))
              (mul_nonneg (abs_nonneg _) (Real.exp_nonneg _))
              (mul_le_mul_of_nonneg_left
                (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hstayT.le hf.lip_pos.le))
                (abs_nonneg _))) hlam.le).trans_lt hωlt
          have hsp₂ := discountedCost_split ht'0 (integrableOn_exp_branchCost hlam hf hℓ hα x₂)
          have htail_le : stateConstraintValIci lam f ℓ hf a (y₂ t') ≤
              discountedCost lam (fun s ↦ ℓ (y₂ (t' + s)) (α (t' + s))) := by
            have hadm_sh : ∀ s ≥ 0, a ≤ branchTraj f hf (shiftControl t' α)
                (measurable_shiftControl t' hα) (y₂ t') s := fun s hs ↦ by
              rw [← branchTraj_add hf hα x₂ ht'0 hs]; exact hadm₂ (t' + s) (add_nonneg ht'0 hs)
            refine (stateConstraintValIci_le_of_admissible hf hℓ _ _ hadm_sh).trans_eq ?_
            rw [discountedCost_def, discountedCost_def]
            exact setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ by
              rw [← branchTraj_add hf hα x₂ ht'0 hs.le, shiftControl_apply]
          have he_s' : Real.exp (-lam * s') ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
          have he_t' : Real.exp (-lam * t') ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
          have hV_nn := stateConstraintValIci_nonneg (lam := lam) (a := a) (x₀ := y₂ t') hf hℓ
          have hcomb : stateConstraintValIci lam f ℓ hf a a ≤
              s' * M + discountedCost lam (fun s ↦ ℓ (y₂ (t' + s)) (α (t' + s))) := by
            have h1 := mul_le_of_le_one_left hV_nn he_s'
            linarith
          have hmul := mul_le_mul_of_nonneg_left hcomb (Real.exp_nonneg (-lam * t'))
          have hms : Real.exp (-lam * t') * (s' * M) ≤ s' * M :=
            mul_le_of_le_one_left (mul_nonneg hs'0 hM0) he_t'
          linarith
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  refine ⟨δ, hδ, fun x hx hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  rcases le_total x x₀ with hle | hge
  · have hlt : x₀ - x < δ := by rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at hdist
    exact (hpair x x₀ hx hle hlt).trans_lt (by linarith)
  · rw [abs_sub_comm]
    have hlt : x - x₀ < δ := by rwa [abs_of_nonneg (sub_nonneg.mpr hge)] at hdist
    exact (hpair x₀ x hx₀ hge hlt).trans_lt (by linarith)

private lemma exitCostFunctional_ge_split_dpp {lam a g x₀ t' : ℝ} {f ℓ : ℝ → A → ℝ}
    (hlam : 0 < lam) (hf : IsBranchDynamics f) (hℓ : IsBranchCost ℓ)
    (α : ℝ → A) (hα : Measurable α) (ht'0 : 0 ≤ t')
    (hle : (t' : WithTop ℝ) ≤ firstExitIci a (branchTraj f hf α hα x₀)) :
    (∫ t in (0 : ℝ)..t', Real.exp (-lam * t) * ℓ (branchTraj f hf α hα x₀ t) (α t)) +
      Real.exp (-lam * t') * exitValIci lam f ℓ hf a g (branchTraj f hf α hα x₀ t') ≤
        exitCostFunctional lam (fun t ↦ ℓ (branchTraj f hf α hα x₀ t) (α t)) g
          (firstExitIci a (branchTraj f hf α hα x₀)) := by
  let y := branchTraj f hf α hα x₀
  let z := branchTraj f hf (shiftControl t' α) (measurable_shiftControl t' hα) (y t')
  have hzy : ∀ s ≥ 0, y (t' + s) = z s := fun s hs ↦ branchTraj_add hf hα x₀ ht'0 hs
  have hτ : firstExitIci a y = (t' : WithTop ℝ) + firstExitIci a z := by
    rw [firstExitIci_eq_add_of_le ht'0 hle]
    congr 1; rw [firstExitIci_def, firstExitIci_def]
    congr 2; ext s; exact and_congr_right fun hs ↦ by
      change y (t' + s) < a ↔ z s < a; rw [hzy s hs]
  have hadd := exitCostFunctional_add (g := g) ht'0 (zero_le_firstExitIci a z)
    (integrableOn_exp_branchCost hlam hf hℓ hα x₀)
  have h2 : exitCostFunctional lam (fun s ↦ ℓ (y (t' + s)) (α (t' + s))) g (firstExitIci a z) =
      exitCostFunctional lam (fun s ↦ ℓ (z s) (shiftControl t' α s)) g (firstExitIci a z) := by
    cases hτz : firstExitIci a z with
    | top =>
      rw [exitCostFunctional_top, exitCostFunctional_top, discountedCost_def, discountedCost_def]
      exact setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ by
        rw [hzy s hs.le, shiftControl_apply]
    | coe S =>
      have hS0 : 0 ≤ S := WithTop.coe_le_coe.mp (hτz ▸ zero_le_firstExitIci a z)
      rw [exitCostFunctional_coe, exitCostFunctional_coe]
      congr 1; exact intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le hS0] at hs; rw [hzy s hs.1, shiftControl_apply]
  have hval := exitValIci_le_of_control (a := a) (g := g) (x₀ := y t') hlam hf hℓ
    (shiftControl t' α) (measurable_shiftControl t' hα)
  change (∫ t in (0 : ℝ)..t', Real.exp (-lam * t) * ℓ (y t) (α t)) +
    Real.exp (-lam * t') * exitValIci lam f ℓ hf a g (y t') ≤
      exitCostFunctional lam (fun t ↦ ℓ (y t) (α t)) g (firstExitIci a y)
  rw [hτ, hadd, h2]
  linarith [mul_le_mul_of_nonneg_left hval (Real.exp_nonneg (-lam * t'))]

private lemma exitValIci_bdd {lam a g M : ℝ} {f ℓ : ℝ → A → ℝ}
    (hlam : 0 < lam) (hf : IsBranchDynamics f) (hℓ : IsBranchCost ℓ)
    (hM0 : 0 ≤ M) (hM : ∀ x u, ℓ x u ≤ M) (a_pos : A) (x : ℝ) :
    |exitValIci lam f ℓ hf a g x| ≤ M / lam + |g| := by
  have hup : exitValIci lam f ℓ hf a g x ≤ M / lam + |g| :=
    (exitValIci_le_max hlam hf hℓ hM0 hM (a := a) (g := g) (x₀ := x)).trans
      (max_le (by linarith [abs_nonneg g]) (by linarith [le_abs_self g, div_nonneg hM0 hlam.le]))
  have hlo : -(M / lam + |g|) ≤ exitValIci lam f ℓ hf a g x := by
    rw [exitValIci_def]
    refine le_csInf ⟨_, fun _ ↦ a_pos, measurable_const, rfl⟩ ?_
    rintro _ ⟨α, hα, rfl⟩
    exact (le_min (by linarith [div_nonneg hM0 hlam.le, abs_nonneg g])
      (by linarith [neg_le_abs g, div_nonneg hM0 hlam.le])).trans
      (exitCostFunctional_ge_min_zero hlam (fun _ _ ↦ hℓ.nonneg _ _) (zero_le_firstExitIci _ _))
  exact abs_le.mpr ⟨hlo, hup⟩

private lemma firstExitIci_mono_initial {a x₁ x₂ : ℝ} {f : ℝ → A → ℝ}
    (hf : IsBranchDynamics f) {α : ℝ → A} (hα : Measurable α) (h12 : x₁ ≤ x₂) :
    firstExitIci a (branchTraj f hf α hα x₁) ≤ firstExitIci a (branchTraj f hf α hα x₂) := by
  by_cases h2 : ∃ t ≥ 0, branchTraj f hf α hα x₂ t < a
  · rcases h2 with ⟨t₀, ht₀, hyt₀⟩
    rw [firstExitIci_def, firstExitIci_def]
    refine csInf_le_csInf ⟨((0 : ℝ) : WithTop ℝ), ?_⟩ ⟨(t₀ : WithTop ℝ), t₀, ⟨ht₀, hyt₀⟩, rfl⟩ ?_
    · rintro _ ⟨s, hs, rfl⟩; exact WithTop.coe_le_coe.mpr hs.1
    · rintro _ ⟨t, ⟨ht0, hyt⟩, rfl⟩
      exact ⟨t, ⟨ht0, (branchTraj_mono_initial hf hα h12 ht0).trans_lt hyt⟩, rfl⟩
  · have htop : firstExitIci a (branchTraj f hf α hα x₂) = ⊤ :=
      firstExitIci_eq_top_iff.mpr fun t ht ↦ not_lt.mp fun hlt ↦ h2 ⟨t, ht, hlt⟩
    rw [htop]; exact le_top

private lemma exitValIci_left_le_right {lam a g M T rp ε x₁ x₂ : ℝ} {f ℓ : ℝ → A → ℝ}
    {ω : ℝ → ℝ} {a_pos : A}
    (hlam : 0 < lam) (hf : IsBranchDynamics f) (hℓ : IsBranchCost ℓ)
    (hM0 : 0 ≤ M) (hM : ∀ x u, ℓ x u ≤ M)
    (hωm : MonotoneOn ω (Ici 0)) (hω : ∀ x y u, |ℓ x u - ℓ y u| ≤ ω |x - y|)
    (hpos : 0 < f a a_pos) (hrp : 0 < rp)
    (hsteer_p : ∀ x y : ℝ, |x - a| ≤ rp → |y - a| ≤ rp → x ≤ y →
      ∃ s : ℝ, 0 ≤ s ∧ s ≤ 2 * |y - x| / |f a a_pos| ∧
        branchTraj f hf (fun _ ↦ a_pos) measurable_const x s = y ∧
        ∀ t ∈ Icc 0 s, branchTraj f hf (fun _ ↦ a_pos) measurable_const x t ∈ Icc x y)
    (hε : 0 < ε) (hT : 0 < T)
    (hTtail : Real.exp (-lam * T) * (2 * (M / lam + |g|)) < ε / 4)
    (hωlt : ω (|x₁ - x₂| * Real.exp (hf.lip * T)) / lam < ε / 4)
    (hgr_r : |x₁ - x₂| * Real.exp (hf.lip * T) ≤ rp)
    (hst_bd : ∀ s' : ℝ, 0 ≤ s' →
      s' ≤ 2 * (|x₁ - x₂| * Real.exp (hf.lip * T)) / f a a_pos →
      s' * (M + lam * (M / lam + |g|)) ≤ ε / 4)
    (hx₁ : a ≤ x₁) (h12 : x₁ ≤ x₂) :
    exitValIci lam f ℓ hf a g x₁ ≤ exitValIci lam f ℓ hf a g x₂ + 3 * ε / 4 := by
  set B := M / lam + |g|
  have hB : 0 ≤ B := by positivity
  have hx₂ : a ≤ x₂ := hx₁.trans h12
  have hV_bdd : ∀ x, |exitValIci lam f ℓ hf a g x| ≤ B :=
    exitValIci_bdd hlam hf hℓ hM0 hM a_pos
  have hne₂ : {J : ℝ | ∃ (α : ℝ → A) (hα : Measurable α),
      J = exitCostFunctional lam (fun t ↦ ℓ (branchTraj f hf α hα x₂ t) (α t)) g
        (firstExitIci a (branchTraj f hf α hα x₂))}.Nonempty :=
    ⟨_, fun _ ↦ a_pos, measurable_const, rfl⟩
  have hlt₂ : exitValIci lam f ℓ hf a g x₂ < exitValIci lam f ℓ hf a g x₂ + ε / 4 :=
    lt_add_of_pos_right _ (by positivity)
  rw [exitValIci_def] at hlt₂
  rcases exists_lt_of_csInf_lt hne₂ hlt₂ with ⟨_, ⟨α, hα, rfl⟩, hJ₂⟩
  rw [← exitValIci_def] at hJ₂
  have hτ_le := firstExitIci_mono_initial (a := a) hf hα h12
  by_cases hstay₁ : (T : WithTop ℝ) ≤ firstExitIci a (branchTraj f hf α hα x₁)
  · have hstay₂ : (T : WithTop ℝ) ≤ firstExitIci a (branchTraj f hf α hα x₂) :=
      hstay₁.trans hτ_le
    have hdpp₁ := exitValIci_le_dpp (a := a) (g := g) (x₀ := x₁) hlam hf hℓ hT.le α hα
    simp only [hstay₁, ↓reduceIte] at hdpp₁
    have hsp₂ := exitCostFunctional_ge_split_dpp (a := a) (g := g) (x₀ := x₂) hlam hf hℓ
      α hα hT.le hstay₂
    have hfin := (abs_le.mp (abs_integral_branchCost_sub_le hlam hf hℓ hωm hω α hα x₁ x₂
      hT.le)).2
    have htail : Real.exp (-lam * T) * (exitValIci lam f ℓ hf a g (branchTraj f hf α hα x₁ T) -
        exitValIci lam f ℓ hf a g (branchTraj f hf α hα x₂ T)) < ε / 4 := by
      have hd : exitValIci lam f ℓ hf a g (branchTraj f hf α hα x₁ T) -
          exitValIci lam f ℓ hf a g (branchTraj f hf α hα x₂ T) ≤ 2 * B := by
        linarith [(abs_le.mp (hV_bdd (branchTraj f hf α hα x₁ T))).2,
          (abs_le.mp (hV_bdd (branchTraj f hf α hα x₂ T))).1]
      exact (mul_le_mul_of_nonneg_left hd (Real.exp_nonneg _)).trans_lt hTtail
    linarith
  · push Not at hstay₁
    cases hτ₁ : firstExitIci a (branchTraj f hf α hα x₁) with
    | top => rw [hτ₁] at hstay₁; exact (not_lt_of_ge le_top hstay₁).elim
    | coe t' =>
      rw [hτ₁, WithTop.coe_lt_coe] at hstay₁
      rcases firstExitIci_eq_coe_props (continuousOn_branchTraj hf hα x₁)
        (by simpa using hx₁) hτ₁ with ⟨ht'0, hyt', _⟩
      have ht'_le_τ₂ : (t' : WithTop ℝ) ≤ firstExitIci a (branchTraj f hf α hα x₂) :=
        hτ₁ ▸ hτ_le
      have hy₂_ge : a ≤ branchTraj f hf α hα x₂ t' :=
        (coe_le_firstExitIci_iff ht'0 (by simpa using hx₂)
          (continuous_branchTraj hf hα x₂).continuousOn).mp ht'_le_τ₂ t' ⟨ht'0, le_rfl⟩
      have hy₂_dist : |branchTraj f hf α hα x₂ t' - a| ≤ |x₁ - x₂| * Real.exp (hf.lip * T) := by
        rw [← hyt', abs_sub_comm]
        exact (abs_branchTraj_sub_branchTraj_le hf hα hf.abs_sub_le_lip x₁ x₂ ht'0).trans
          (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hstay₁.le hf.lip_pos.le))
            (abs_nonneg _))
      rcases hsteer_p a (branchTraj f hf α hα x₂ t') (by simp [hrp.le])
        (hy₂_dist.trans hgr_r) hy₂_ge with ⟨s', hs'0, hs'le, hreach, hstay_s'⟩
      have hdpp₁ := exitValIci_le_dpp (a := a) (g := g) (x₀ := x₁) hlam hf hℓ ht'0 α hα
      have hle_t' : (t' : WithTop ℝ) ≤ firstExitIci a (branchTraj f hf α hα x₁) := hτ₁ ▸ le_rfl
      simp only [hle_t', ↓reduceIte, hyt'] at hdpp₁
      have hdpp_s := exitValIci_le_dpp (a := a) (g := g) (x₀ := a) hlam hf hℓ hs'0
        (fun _ ↦ a_pos) measurable_const
      have hs'_le_ex : (s' : WithTop ℝ) ≤ firstExitIci a
          (branchTraj f hf (fun _ ↦ a_pos) measurable_const a) :=
        (coe_le_firstExitIci_iff hs'0 (by simp)
          (continuous_branchTraj hf measurable_const a).continuousOn).mpr
          fun t ht ↦ (hstay_s' t ht).1
      simp only [hs'_le_ex, ↓reduceIte, hreach] at hdpp_s
      have hI_s' : (∫ t in (0 : ℝ)..s', Real.exp (-lam * t) *
          ℓ (branchTraj f hf (fun _ ↦ a_pos) measurable_const a t) a_pos) ≤ s' * M := by
        have hi := intervalIntegrable_exp_branchCost (α := fun _ ↦ a_pos) hlam hf hℓ
          measurable_const a le_rfl hs'0
        have hle := intervalIntegral.integral_mono_on hs'0 hi intervalIntegrable_const
          fun t ht ↦ (mul_le_of_le_one_left (hℓ.nonneg _ _)
            (Real.exp_le_one_iff.mpr (by nlinarith [ht.1]))).trans (hM _ _)
        simpa [intervalIntegral.integral_const, smul_eq_mul] using hle
      have hV_diff : Real.exp (-lam * s') * exitValIci lam f ℓ hf a g (branchTraj f hf α hα x₂ t') -
          exitValIci lam f ℓ hf a g (branchTraj f hf α hα x₂ t') ≤ lam * s' * B := by
        have h1_exp : 1 - Real.exp (-lam * s') ≤ lam * s' := by
          linarith [Real.add_one_le_exp (-lam * s')]
        have hle1 : Real.exp (-lam * s') ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
        have h1 : (Real.exp (-lam * s') - 1) *
            exitValIci lam f ℓ hf a g (branchTraj f hf α hα x₂ t') ≤
            (1 - Real.exp (-lam * s')) * B := by
          nlinarith [(abs_le.mp (hV_bdd (branchTraj f hf α hα x₂ t'))).1]
        have h2 := mul_le_mul_of_nonneg_right h1_exp hB
        linarith
      have hs'bd : s' * (M + lam * B) ≤ ε / 4 := by
        refine hst_bd s' hs'0 ?_
        rw [abs_of_pos hpos] at hs'le
        exact hs'le.trans (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hy₂_dist (by norm_num : (0 : ℝ) ≤ 2)) hpos.le)
      have hVa_le : exitValIci lam f ℓ hf a g a ≤
          exitValIci lam f ℓ hf a g (branchTraj f hf α hα x₂ t') + ε / 4 := by linarith
      have hsp₂ := exitCostFunctional_ge_split_dpp (a := a) (g := g) (x₀ := x₂) hlam hf hℓ
        α hα ht'0 ht'_le_τ₂
      have hω_t' : ω (|x₁ - x₂| * Real.exp (hf.lip * t')) / lam < ε / 4 := by
        have hmono : ω (|x₁ - x₂| * Real.exp (hf.lip * t')) ≤
            ω (|x₁ - x₂| * Real.exp (hf.lip * T)) :=
          hωm (mul_nonneg (abs_nonneg _) (Real.exp_nonneg _))
            (mul_nonneg (abs_nonneg _) (Real.exp_nonneg _)) (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hstay₁.le hf.lip_pos.le))
            (abs_nonneg _))
        exact (div_le_div_of_nonneg_right hmono hlam.le).trans_lt hωlt
      have hfin := (abs_le.mp (abs_integral_branchCost_sub_le hlam hf hℓ hωm hω α hα x₁ x₂
        ht'0)).2
      have het'1 : Real.exp (-lam * t') ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have he_mul : Real.exp (-lam * t') * exitValIci lam f ℓ hf a g a ≤
          Real.exp (-lam * t') * exitValIci lam f ℓ hf a g (branchTraj f hf α hα x₂ t') +
            ε / 4 := by
        have h1 := mul_le_mul_of_nonneg_left hVa_le (Real.exp_nonneg (-lam * t'))
        have h2 : Real.exp (-lam * t') * (ε / 4) ≤ ε / 4 :=
          mul_le_of_le_one_left (by positivity) het'1
        linarith
      linarith

private lemma exitValIci_right_le_left {lam a g M T rn ε x₁ x₂ : ℝ} {f ℓ : ℝ → A → ℝ}
    {ω : ℝ → ℝ} {a_neg : A}
    (hlam : 0 < lam) (hf : IsBranchDynamics f) (hℓ : IsBranchCost ℓ)
    (hM0 : 0 ≤ M) (hM : ∀ x u, ℓ x u ≤ M)
    (hωm : MonotoneOn ω (Ici 0)) (hω : ∀ x y u, |ℓ x u - ℓ y u| ≤ ω |x - y|)
    (hneg : f a a_neg < 0) (hrn : 0 < rn)
    (hsteer_n : ∀ x y : ℝ, |x - a| ≤ rn → |y - a| ≤ rn → y ≤ x →
      ∃ s : ℝ, 0 ≤ s ∧ s ≤ 2 * |y - x| / |f a a_neg| ∧
        branchTraj f hf (fun _ ↦ a_neg) measurable_const x s = y ∧
        ∀ t ∈ Icc 0 s, branchTraj f hf (fun _ ↦ a_neg) measurable_const x t ∈ Icc y x)
    (hε : 0 < ε) (hT : 0 < T)
    (hTtail : Real.exp (-lam * T) * (2 * (M / lam + |g|)) < ε / 4)
    (hωlt : ω (|x₁ - x₂| * Real.exp (hf.lip * T)) / lam < ε / 4)
    (hgr_r : |x₁ - x₂| * Real.exp (hf.lip * T) ≤ rn)
    (hst_bd : ∀ s' : ℝ, 0 ≤ s' →
      s' ≤ 2 * (|x₁ - x₂| * Real.exp (hf.lip * T)) / (-f a a_neg) →
      s' * (M + lam * (M / lam + |g|)) ≤ ε / 4)
    (hx₁ : a ≤ x₁) (h12 : x₁ ≤ x₂) :
    exitValIci lam f ℓ hf a g x₂ ≤ exitValIci lam f ℓ hf a g x₁ + 3 * ε / 4 := by
  set B := M / lam + |g|
  have hB : 0 ≤ B := by positivity
  have hx₂ : a ≤ x₂ := hx₁.trans h12
  have hV_bdd : ∀ x, |exitValIci lam f ℓ hf a g x| ≤ B :=
    exitValIci_bdd hlam hf hℓ hM0 hM a_neg
  have hne₁ : {J : ℝ | ∃ (α : ℝ → A) (hα : Measurable α),
      J = exitCostFunctional lam (fun t ↦ ℓ (branchTraj f hf α hα x₁ t) (α t)) g
        (firstExitIci a (branchTraj f hf α hα x₁))}.Nonempty :=
    ⟨_, fun _ ↦ a_neg, measurable_const, rfl⟩
  have hlt₁ : exitValIci lam f ℓ hf a g x₁ < exitValIci lam f ℓ hf a g x₁ + ε / 4 :=
    lt_add_of_pos_right _ (by positivity)
  rw [exitValIci_def] at hlt₁
  rcases exists_lt_of_csInf_lt hne₁ hlt₁ with ⟨_, ⟨α, hα, rfl⟩, hJ₁⟩
  rw [← exitValIci_def] at hJ₁
  have hτ_le := firstExitIci_mono_initial (a := a) hf hα h12
  by_cases hstay₁ : (T : WithTop ℝ) ≤ firstExitIci a (branchTraj f hf α hα x₁)
  · have hstay₂ : (T : WithTop ℝ) ≤ firstExitIci a (branchTraj f hf α hα x₂) :=
      hstay₁.trans hτ_le
    have hdpp₂ := exitValIci_le_dpp (a := a) (g := g) (x₀ := x₂) hlam hf hℓ hT.le α hα
    simp only [hstay₂, ↓reduceIte] at hdpp₂
    have hsp₁ := exitCostFunctional_ge_split_dpp (a := a) (g := g) (x₀ := x₁) hlam hf hℓ
      α hα hT.le hstay₁
    have hfin := (abs_le.mp (abs_integral_branchCost_sub_le hlam hf hℓ hωm hω α hα x₁ x₂
      hT.le)).1
    have htail : Real.exp (-lam * T) * (exitValIci lam f ℓ hf a g (branchTraj f hf α hα x₂ T) -
        exitValIci lam f ℓ hf a g (branchTraj f hf α hα x₁ T)) < ε / 4 := by
      have hd : exitValIci lam f ℓ hf a g (branchTraj f hf α hα x₂ T) -
          exitValIci lam f ℓ hf a g (branchTraj f hf α hα x₁ T) ≤ 2 * B := by
        linarith [(abs_le.mp (hV_bdd (branchTraj f hf α hα x₂ T))).2,
          (abs_le.mp (hV_bdd (branchTraj f hf α hα x₁ T))).1]
      exact (mul_le_mul_of_nonneg_left hd (Real.exp_nonneg _)).trans_lt hTtail
    linarith
  · push Not at hstay₁
    cases hτ₁ : firstExitIci a (branchTraj f hf α hα x₁) with
    | top => rw [hτ₁] at hstay₁; exact (not_lt_of_ge le_top hstay₁).elim
    | coe t' =>
      rw [hτ₁, WithTop.coe_lt_coe] at hstay₁
      rcases firstExitIci_eq_coe_props (continuousOn_branchTraj hf hα x₁)
        (by simpa using hx₁) hτ₁ with ⟨ht'0, hyt', _⟩
      have ht'_le_τ₂ : (t' : WithTop ℝ) ≤ firstExitIci a (branchTraj f hf α hα x₂) :=
        hτ₁ ▸ hτ_le
      have hy₂_ge : a ≤ branchTraj f hf α hα x₂ t' :=
        (coe_le_firstExitIci_iff ht'0 (by simpa using hx₂)
          (continuous_branchTraj hf hα x₂).continuousOn).mp ht'_le_τ₂ t' ⟨ht'0, le_rfl⟩
      have hy₂_dist : |branchTraj f hf α hα x₂ t' - a| ≤ |x₁ - x₂| * Real.exp (hf.lip * T) := by
        rw [← hyt', abs_sub_comm]
        exact (abs_branchTraj_sub_branchTraj_le hf hα hf.abs_sub_le_lip x₁ x₂ ht'0).trans
          (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hstay₁.le hf.lip_pos.le))
            (abs_nonneg _))
      rcases hsteer_n (branchTraj f hf α hα x₂ t') a (hy₂_dist.trans hgr_r)
        (by simp [hrn.le]) hy₂_ge with ⟨s', hs'0, hs'le, hreach, hstay_s'⟩
      have hdpp₂ := exitValIci_le_dpp (a := a) (g := g) (x₀ := x₂) hlam hf hℓ ht'0 α hα
      simp only [ht'_le_τ₂, ↓reduceIte] at hdpp₂
      have hdpp_s := exitValIci_le_dpp (a := a) (g := g) (x₀ := branchTraj f hf α hα x₂ t')
        hlam hf hℓ hs'0 (fun _ ↦ a_neg) measurable_const
      have hs'_le_ex : (s' : WithTop ℝ) ≤ firstExitIci a
          (branchTraj f hf (fun _ ↦ a_neg) measurable_const (branchTraj f hf α hα x₂ t')) :=
        (coe_le_firstExitIci_iff hs'0 (by simpa using hy₂_ge)
          (continuous_branchTraj hf measurable_const _).continuousOn).mpr
          fun t ht ↦ (hstay_s' t ht).1
      simp only [hs'_le_ex, ↓reduceIte, hreach] at hdpp_s
      have hVa_le_g : exitValIci lam f ℓ hf a g a ≤ g :=
        exitValIci_le_datum_at_boundary hlam hf hℓ ⟨a_neg, hneg⟩
      have hI_s' : (∫ t in (0 : ℝ)..s', Real.exp (-lam * t) *
          ℓ (branchTraj f hf (fun _ ↦ a_neg) measurable_const
            (branchTraj f hf α hα x₂ t') t) a_neg) ≤ s' * M := by
        have hi := intervalIntegrable_exp_branchCost (α := fun _ ↦ a_neg) hlam hf hℓ
          measurable_const (branchTraj f hf α hα x₂ t') le_rfl hs'0
        have hle := intervalIntegral.integral_mono_on hs'0 hi intervalIntegrable_const
          fun t ht ↦ (mul_le_of_le_one_left (hℓ.nonneg _ _)
            (Real.exp_le_one_iff.mpr (by nlinarith [ht.1]))).trans (hM _ _)
        simpa [intervalIntegral.integral_const, smul_eq_mul] using hle
      have hg_diff : Real.exp (-lam * s') * g - g ≤ lam * s' * B := by
        have h1_exp : 1 - Real.exp (-lam * s') ≤ lam * s' := by
          linarith [Real.add_one_le_exp (-lam * s')]
        have hle1 : Real.exp (-lam * s') ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
        have hg_lo : -B ≤ g := by linarith [neg_le_abs g, div_nonneg hM0 hlam.le]
        have h1 : (Real.exp (-lam * s') - 1) * g ≤ (1 - Real.exp (-lam * s')) * B := by nlinarith
        have h2 := mul_le_mul_of_nonneg_right h1_exp hB
        linarith
      have hs'bd : s' * (M + lam * B) ≤ ε / 4 := by
        refine hst_bd s' hs'0 ?_
        rw [abs_of_neg hneg, abs_sub_comm] at hs'le
        exact hs'le.trans (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hy₂_dist (by norm_num : (0 : ℝ) ≤ 2)) (neg_pos.mpr hneg).le)
      have hVy₂_le : exitValIci lam f ℓ hf a g (branchTraj f hf α hα x₂ t') ≤ g + ε / 4 := by
        have hmul := mul_le_mul_of_nonneg_left hVa_le_g (Real.exp_nonneg (-lam * s'))
        linarith
      rw [hτ₁, exitCostFunctional_coe] at hJ₁
      have hω_t' : ω (|x₁ - x₂| * Real.exp (hf.lip * t')) / lam < ε / 4 := by
        have hmono : ω (|x₁ - x₂| * Real.exp (hf.lip * t')) ≤
            ω (|x₁ - x₂| * Real.exp (hf.lip * T)) :=
          hωm (mul_nonneg (abs_nonneg _) (Real.exp_nonneg _))
            (mul_nonneg (abs_nonneg _) (Real.exp_nonneg _)) (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hstay₁.le hf.lip_pos.le))
            (abs_nonneg _))
        exact (div_le_div_of_nonneg_right hmono hlam.le).trans_lt hωlt
      have hfin := (abs_le.mp (abs_integral_branchCost_sub_le hlam hf hℓ hωm hω α hα x₁ x₂
        ht'0)).1
      have het'1 : Real.exp (-lam * t') ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have he_mul : Real.exp (-lam * t') *
          exitValIci lam f ℓ hf a g (branchTraj f hf α hα x₂ t') ≤
          Real.exp (-lam * t') * g + ε / 4 := by
        have h1 := mul_le_mul_of_nonneg_left hVy₂_le (Real.exp_nonneg (-lam * t'))
        have h2 : Real.exp (-lam * t') * (ε / 4) ≤ ε / 4 :=
          mul_le_of_le_one_left (by positivity) het'1
        linarith
      linarith

/-- Continuity of `exitValIci` on `[a, ∞)` under local controllability `IsControllableAt f a`. -/
theorem continuousOn_exitValIci {lam a g : ℝ} {f ℓ : ℝ → A → ℝ}
    (hlam : 0 < lam) (hf : IsBranchDynamics f) (hℓ : IsBranchCost ℓ)
    (hctrl : IsControllableAt f a) :
    ContinuousOn (exitValIci lam f ℓ hf a g) (Set.Ici a) := by
  rcases isControllableAt_iff.mp hctrl with ⟨⟨a_neg, hneg⟩, ⟨a_pos, hpos⟩⟩
  rcases hℓ.exists_bound with ⟨M, hM0, hM⟩
  rcases hℓ.exists_modulus with ⟨ω, hωc, hωm, hω0, hω⟩
  rcases exists_const_control_reach hf hpos with ⟨rp, hrp, hsteer_p⟩
  rcases exists_const_control_reach_neg hf hneg with ⟨rn, hrn, hsteer_n⟩
  set r := min rp rn
  have hr : 0 < r := lt_min hrp hrn
  set B := M / lam + |g|
  have hB : 0 ≤ B := by positivity
  rw [Metric.continuousOn_iff]; intro x₀ hx₀ ε hε
  rcases exists_cutoff_exp_lt hlam (by positivity : 0 ≤ 2 * B) (by positivity : 0 < ε / 4) with
    ⟨T, hT, hTtail⟩
  rcases exists_pos_modulus_lt hωc hω0 (Real.exp_pos (hf.lip * T))
    (by positivity : 0 < lam * (ε / 4)) with ⟨δ₁, hδ₁, hδ₁_ω⟩
  set v_min := min (f a a_pos) (-f a a_neg)
  have hv_min : 0 < v_min := lt_min hpos (neg_pos.mpr hneg)
  set C_st := (2 * (M + lam * B) / v_min + 1) * Real.exp (hf.lip * T)
  have hCst : 0 < C_st := by positivity
  set δ := min δ₁ (min (r / Real.exp (hf.lip * T)) ((ε / 4) / C_st))
  have hδ : 0 < δ := lt_min hδ₁ (lt_min (div_pos hr (Real.exp_pos _)) (by positivity))
  have hpair : ∀ x₁ x₂ : ℝ, a ≤ x₁ → x₁ ≤ x₂ → x₂ - x₁ < δ →
      |exitValIci lam f ℓ hf a g x₁ - exitValIci lam f ℓ hf a g x₂| ≤ 3 * ε / 4 := by
    intro x₁ x₂ hx₁ h12 hdiff
    have hdist : |x₁ - x₂| < δ := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h12)]; exact hdiff
    have hωlt : ω (|x₁ - x₂| * Real.exp (hf.lip * T)) / lam < ε / 4 := by
      have h := hδ₁_ω |x₁ - x₂| (abs_nonneg _) (hdist.le.trans (min_le_left _ _))
      exact (div_lt_iff₀ hlam).mpr (by linarith)
    have hgr_r : |x₁ - x₂| * Real.exp (hf.lip * T) ≤ r :=
      (le_div_iff₀ (Real.exp_pos _)).mp
        (hdist.le.trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hst_bd : ∀ s' : ℝ, 0 ≤ s' → s' ≤ 2 * (|x₁ - x₂| * Real.exp (hf.lip * T)) / v_min →
        s' * (M + lam * B) ≤ ε / 4 := fun s' _ hs' ↦ by
      have h1 : s' * (M + lam * B) ≤
          (2 * (M + lam * B) / v_min) * (|x₁ - x₂| * Real.exp (hf.lip * T)) :=
        (mul_le_mul_of_nonneg_right hs' (by positivity)).trans_eq (by ring)
      have h2 : |x₁ - x₂| * C_st ≤ ε / 4 :=
        (le_div_iff₀ hCst).mp (hdist.le.trans ((min_le_right _ _).trans (min_le_right _ _)))
      have h3 : (2 * (M + lam * B) / v_min) * (|x₁ - x₂| * Real.exp (hf.lip * T)) ≤
          |x₁ - x₂| * C_st := by
        dsimp only [C_st]; nlinarith [abs_nonneg (x₁ - x₂), Real.exp_pos (hf.lip * T)]
      exact (h1.trans h3).trans h2
    have hlo := exitValIci_left_le_right hlam hf hℓ hM0 hM hωm hω hpos hrp hsteer_p hε hT hTtail
      hωlt (hgr_r.trans (min_le_left _ _))
      (fun s' hs'0 hs' ↦ hst_bd s' hs'0 (hs'.trans (div_le_div_of_nonneg_left (by positivity)
        hv_min (min_le_left _ _)))) hx₁ h12
    have hhi := exitValIci_right_le_left hlam hf hℓ hM0 hM hωm hω hneg hrn hsteer_n hε hT hTtail
      hωlt (hgr_r.trans (min_le_right _ _))
      (fun s' hs'0 hs' ↦ hst_bd s' hs'0 (hs'.trans (div_le_div_of_nonneg_left (by positivity)
        hv_min (min_le_right _ _)))) hx₁ h12
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  refine ⟨δ, hδ, fun x hx hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  rcases le_total x x₀ with hle | hge
  · have hlt : x₀ - x < δ := by rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at hdist
    exact (hpair x x₀ hx hle hlt).trans_lt (by linarith)
  · rw [abs_sub_comm]
    have hlt : x - x₀ < δ := by rwa [abs_of_nonneg (sub_nonneg.mpr hge)] at hdist
    exact (hpair x₀ x hx₀ hge hlt).trans_lt (by linarith)

/-- Continuity of `stateConstraintValIic` on `(-∞, b]` when all controls point inward at `b`. -/
theorem continuousOn_stateConstraintValIic_of_forall_nonpos {lam b : ℝ} {f ℓ : ℝ → A → ℝ}
    (hlam : 0 < lam) (hf : IsBranchDynamics f) (hℓ : IsBranchCost ℓ)
    (hnonpos : ∀ u : A, f b u ≤ 0) :
    ContinuousOn (stateConstraintValIic lam f ℓ hf b) (Set.Iic b) := by
  have hc := continuousOn_stateConstraintValIci_of_forall_nonneg (a := -b) hlam hf.reflect
    hℓ.reflect (fun u ↦ by simpa using hnonpos u)
  refine (hc.comp continuous_neg.continuousOn fun x hx ↦ ?_).congr fun x _ ↦ ?_
  · exact neg_le_neg hx
  · exact stateConstraintValIic_eq_reflect lam f ℓ hf b x

/-- Continuity of `stateConstraintValIic` on `(-∞, b]` under local controllability at `b`. -/
theorem continuousOn_stateConstraintValIic {lam b : ℝ} {f ℓ : ℝ → A → ℝ}
    (hlam : 0 < lam) (hf : IsBranchDynamics f) (hℓ : IsBranchCost ℓ)
    (hctrl : IsControllableAt f b) :
    ContinuousOn (stateConstraintValIic lam f ℓ hf b) (Set.Iic b) := by
  have hc := continuousOn_stateConstraintValIci (a := -b) hlam hf.reflect hℓ.reflect
    (isControllableAt_iff.mp hctrl.reflect).2
  refine (hc.comp continuous_neg.continuousOn fun x hx ↦ ?_).congr fun x _ ↦ ?_
  · exact neg_le_neg hx
  · exact stateConstraintValIic_eq_reflect lam f ℓ hf b x

/-- Continuity of `exitValIic` on `(-∞, b]` under local controllability `IsControllableAt f b`. -/
theorem continuousOn_exitValIic {lam b g : ℝ} {f ℓ : ℝ → A → ℝ}
    (hlam : 0 < lam) (hf : IsBranchDynamics f) (hℓ : IsBranchCost ℓ)
    (hctrl : IsControllableAt f b) :
    ContinuousOn (exitValIic lam f ℓ hf b g) (Set.Iic b) := by
  have hc := continuousOn_exitValIci (a := -b) (g := g) hlam hf.reflect hℓ.reflect hctrl.reflect
  refine (hc.comp continuous_neg.continuousOn fun x hx ↦ ?_).congr fun x _ ↦ ?_
  · exact neg_le_neg hx
  · exact exitValIic_eq_reflect lam f ℓ hf b g x

end DPPAndContinuity

end Papers.arxiv_1710_07160

