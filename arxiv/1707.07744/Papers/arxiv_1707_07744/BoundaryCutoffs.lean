module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Can Zhang, "Quantitative unique
   continuation for the heat equation with Coulomb potentials", arXiv:1707.07744v1,
   https://arxiv.org/abs/1707.07744. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1707_07744.Defs
public import Papers.arxiv_1707_07744.ParabolicHardy
public import PaperLib.Analysis.PDE.DirichletHeatCutoff

import Papers.arxiv_1707_07744.FrequencyEnergy
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Annulus Cutoff, Forcing Continuity, and Localized Forcing Bounds (`Eqs. (3.15)–(3.16)`)

Supporting cutoff construction, localized weighted-energy lower bounds, and forcing estimates
for Section 3.2 (`Lemma 6`, `Eq. (3.13)`) of Can Zhang's *Quantitative
unique continuation for the heat equation with Coulomb potentials* (`arXiv:1707.07744v1`,
`main.tex:990–1033`) on `EuclideanSpace ℝ (Fin n)` (`3 ≤ n`) under standard Lean axioms:

* **Smooth annulus cutoff and `L²` forcing continuity** (`exists_annulus_cutoff`,
  `continuousOn_cutoffForcingLp`): radial smooth cutoff `ψ` equal to `1` on
  `closedBall x₀ ((1 + 3 * δ / 2) * R)` and supported in `ball x₀ ((1 + 2 * δ) * R)`, with
  uniform gradient/Laplacian bounds and continuity of `cutoffForcingLp`.
* **Localized backward energy lower bound and forcing bounds `Eq. (3.15)`, `Eq. (3.16)`**
  (`weightedEnergy_shift_lower`, `forcing_bilinear_bound`, `forcing_sq_bound`): combining the
  backward energy bound (Lemma 5) with parabolic Hardy and Coulomb estimates (Lemmas 2–3) on
  `Ω ∩ B_{(1+2δ)R}(x₀)`.
-/

public section

noncomputable section

namespace Papers.arxiv_1707_07744

open Bornology Filter InnerProductSpace Laplacian MeasureTheory Metric Set TauCeti
  TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal Topology

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

/-! ### Smooth Annulus Cutoff and Localized Forcing Continuity -/

section CutoffAndContinuity

private lemma finrank_ge3 {n : ℕ} (hn : 3 ≤ n) :
    3 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
  simpa [finrank_euclideanSpace_fin] using hn

private lemma norm_fderiv_fderiv_le_norm_fderiv_grad {n : ℕ}
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖fderiv ℝ (fderiv ℝ ψ) x‖ ≤ ‖fderiv ℝ (∇ ψ) x‖ := by
  let E := EuclideanSpace ℝ (Fin n)
  let L : E →L[ℝ] StrongDual ℝ E :=
    (InnerProductSpace.toDual ℝ E).toLinearIsometry.toContinuousLinearMap
  have heq : fderiv ℝ ψ = fun y ↦ L (∇ ψ y) := by
    funext y
    simp only [L, _root_.gradient, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.apply_symm_apply]
  have hgrad_cd : ContDiff ℝ ∞ (∇ ψ) := by
    have hf : ContDiff ℝ ∞ (fderiv ℝ ψ) := hψ.fderiv_right (by simp)
    exact (InnerProductSpace.toDual ℝ
      E).symm.toLinearIsometry.toContinuousLinearMap.contDiff.comp hf
  have hcomp : HasFDerivAt (fun y ↦ L (∇ ψ y)) (L.comp (fderiv ℝ (∇ ψ) x)) x :=
    L.hasFDerivAt.comp x ((hgrad_cd.differentiable (by simp) x).hasFDerivAt)
  rw [heq, hcomp.fderiv]
  refine (ContinuousLinearMap.opNorm_comp_le L (fderiv ℝ (∇ ψ) x)).trans ?_
  have hL : ‖L‖ ≤ 1 := LinearIsometry.norm_toContinuousLinearMap_le _
  exact (mul_le_mul_of_nonneg_right hL (norm_nonneg _)).trans_eq (one_mul _)

/-- Smooth annulus cutoff `ψ` equal to `1` on `closedBall x₀ ((1 + 3 * δ / 2) * R)` and
supported inside `ball x₀ ((1 + 2 * δ) * R)`, with uniform `C²` bounds. -/
theorem exists_annulus_cutoff {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n))
    {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ) :
    ∃ (c_cut : ℝ) (ψ : EuclideanSpace ℝ (Fin n) → ℝ),
      0 ≤ c_cut ∧ ContDiff ℝ ∞ ψ ∧ range ψ ⊆ Icc 0 1 ∧
      EqOn ψ 1 (closedBall x₀ ((1 + 3 * δ / 2) * R)) ∧
      tsupport ψ ⊆ ball x₀ ((1 + 2 * δ) * R) ∧
      (∀ x, |ψ x| ≤ 1) ∧
      (∀ x, ‖∇ ψ x‖ ≤ 4 * c_cut / (δ * R)) ∧
      (∀ x, |Δ ψ x| ≤ 16 * (n : ℝ) * c_cut / (δ * R) ^ 2) ∧
      (∀ x ∈ ball x₀ ((1 + 3 * δ / 2) * R), ∇ ψ x = 0 ∧ Δ ψ x = 0) := by
  obtain ⟨c_cut, hc_cut, hcut⟩ :=
    TauCeti.exists_forall_contDiff_cutoff_closedBall (E := EuclideanSpace ℝ (Fin n))
  let r_in := (1 + 3 * δ / 2) * R
  let r_out := (1 + 7 * δ / 4) * R
  have hr_in0 : 0 ≤ r_in := by positivity
  have hr_lt : r_in < r_out := by dsimp [r_in, r_out]; nlinarith
  obtain ⟨ψ, hψ, hψ_range, hψ_one, hψ_ts, hgrad, hhess⟩ := hcut x₀ hr_in0 hr_lt
  have hgap : r_out - r_in = δ * R / 4 := by dsimp [r_in, r_out]; ring
  refine ⟨c_cut, ψ, hc_cut, hψ, hψ_range, hψ_one, ?_, ?_, ?_, ?_, ?_⟩
  · exact hψ_ts.trans (closedBall_subset_ball (by dsimp [r_out]; nlinarith))
  · intro x
    have h01 := hψ_range (mem_range_self x)
    rw [abs_of_nonneg h01.1]
    exact h01.2
  · intro x
    have hgx := hgrad x
    rw [hgap] at hgx
    exact hgx.trans_eq (by field_simp [hδ.ne', hR.ne'])
  · intro x
    have hΔ := (TauCeti.norm_laplacian_le ψ x).trans
      (mul_le_mul_of_nonneg_left (norm_fderiv_fderiv_le_norm_fderiv_grad hψ x)
        (Nat.cast_nonneg _))
    rw [Real.norm_eq_abs, finrank_euclideanSpace_fin] at hΔ
    have hhx := hhess x
    rw [hgap] at hhx
    calc |Δ ψ x| ≤ (n : ℝ) * ‖fderiv ℝ (∇ ψ) x‖ := hΔ
      _ ≤ (n : ℝ) * (c_cut / (δ * R / 4) ^ 2) :=
          mul_le_mul_of_nonneg_left hhx (Nat.cast_nonneg _)
      _ = 16 * (n : ℝ) * c_cut / (δ * R) ^ 2 := by
          field_simp [hδ.ne', hR.ne']; ring
  · intro x hx
    have hev : ψ =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) :=
      Filter.mem_of_superset (isOpen_ball.mem_nhds hx)
        fun y hy ↦ hψ_one (ball_subset_closedBall hy)
    refine ⟨?_, ?_⟩
    · rw [_root_.gradient, hev.fderiv_eq, fderiv_const_apply, map_zero]
    · rw [(laplacian_congr_nhds hev).eq_of_nhds, laplacian_const, Pi.zero_apply]

/-- Integrability of `(g ·)^2` on `Ω` for `g ∈ L²(Ω)`. -/
theorem integrable_sq_on {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (g : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    Integrable (fun x ↦ (g x) ^ 2)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
  have h := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).mp (Lp.memLp g)
  exact h.congr (.of_forall fun x ↦ by dsimp only; rw [Real.norm_eq_abs, sq_abs])

private lemma norm_sq_eq_integral_sq {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (g : Lp F 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    ‖g‖ ^ 2 = ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖g x‖ ^ 2 := by
  simpa using (MeasureTheory.Lp.integral_norm_sq_eq_norm_sq g).symm

private lemma sq_sub_three_le (a b c : ℝ) :
    (a - b - c) ^ 2 ≤ 3 * a ^ 2 + 3 * b ^ 2 + 3 * c ^ 2 := by
  nlinarith [sq_nonneg (a + b), sq_nonneg (a + c), sq_nonneg (b - c)]

private lemma valueL_sub_ae {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (w₁ w₂ : TauCeti.W1p0 volume Ω 2) :
    (TauCeti.W1p0.valueL (mu := volume) (Omega := Ω) (p := 2) (w₁ - w₂) :
        EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))]
      fun x ↦ TauCeti.W1p.value (w₁ : TauCeti.W1p volume Ω 2) x -
        TauCeti.W1p.value (w₂ : TauCeti.W1p volume Ω 2) x := by
  have h1 : TauCeti.W1p0.valueL (mu := volume) (Omega := Ω) (p := 2) (w₁ - w₂) =
      TauCeti.W1p.value (w₁ : TauCeti.W1p volume Ω 2) -
        TauCeti.W1p.value (w₂ : TauCeti.W1p volume Ω 2) := by
    rw [map_sub, TauCeti.W1p0.valueL_apply, TauCeti.W1p0.valueL_apply]
  rw [h1]
  exact Lp.coeFn_sub _ _

private lemma w1p0GradL_sub_ae {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (w₁ w₂ : TauCeti.W1p0 volume Ω 2) :
    (w1p0GradL Ω (w₁ - w₂) : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))]
      fun x ↦ TauCeti.W1p.gradient (w₁ : TauCeti.W1p volume Ω 2) x -
        TauCeti.W1p.gradient (w₂ : TauCeti.W1p volume Ω 2) x := by
  have h1 : w1p0GradL Ω (w₁ - w₂) =
      TauCeti.W1p.gradient (w₁ : TauCeti.W1p volume Ω 2) -
        TauCeti.W1p.gradient (w₂ : TauCeti.W1p volume Ω 2) := by
    rw [map_sub, w1p0GradL_apply, w1p0GradL_apply]
  rw [h1]
  exact Lp.coeFn_sub _ _

private lemma cutoff_pt_diff_sq_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M ψx Δψx g₁ g₂ dg v₁ v₂ dv : ℝ} {gradψx gw₁ gw₂ dgw : E}
    (hM : 0 ≤ M) (hψ : |ψx| ≤ M) (hgrad : ‖gradψx‖ ≤ M) (hΔ : |Δψx| ≤ M)
    (hdg : dg = g₁ - g₂) (hdv : dv = v₁ - v₂) (hdgw : dgw = gw₁ - gw₂) :
    ((ψx * g₁ - 2 * ⟪gradψx, gw₁⟫_ℝ - Δψx * v₁) -
      (ψx * g₂ - 2 * ⟪gradψx, gw₂⟫_ℝ - Δψx * v₂)) ^ 2 ≤
      3 * M ^ 2 * dg ^ 2 + 12 * M ^ 2 * ‖dgw‖ ^ 2 + 3 * M ^ 2 * dv ^ 2 := by
  have hdiff : (ψx * g₁ - 2 * ⟪gradψx, gw₁⟫_ℝ - Δψx * v₁) -
      (ψx * g₂ - 2 * ⟪gradψx, gw₂⟫_ℝ - Δψx * v₂) =
      ψx * dg - 2 * ⟪gradψx, dgw⟫_ℝ - Δψx * dv := by
    rw [hdg, hdv, hdgw, inner_sub_right]; ring
  rw [hdiff]
  have hsq := sq_sub_three_le (ψx * dg) (2 * ⟪gradψx, dgw⟫_ℝ) (Δψx * dv)
  have h1 : (ψx * dg) ^ 2 ≤ M ^ 2 * dg ^ 2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right
      (sq_le_sq.mpr (by rw [abs_of_nonneg hM]; exact hψ)) (sq_nonneg _)
  have h2 : (2 * ⟪gradψx, dgw⟫_ℝ) ^ 2 ≤ 4 * M ^ 2 * ‖dgw‖ ^ 2 := by
    have hcs : |⟪gradψx, dgw⟫_ℝ| ≤ M * ‖dgw‖ :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hgrad (norm_nonneg _))
    have hsq2 : ⟪gradψx, dgw⟫_ℝ ^ 2 ≤ M ^ 2 * ‖dgw‖ ^ 2 := by
      simpa [mul_pow, abs_mul, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hcs 2
    nlinarith
  have h3 : (Δψx * dv) ^ 2 ≤ M ^ 2 * dv ^ 2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right
      (sq_le_sq.mpr (by rw [abs_of_nonneg hM]; exact hΔ)) (sq_nonneg _)
  linarith

private lemma subset_setIntegral_norm_sq_le_norm_sq {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    {Ω Ω_B : Opens (EuclideanSpace ℝ (Fin n))}
    (hsub : (Ω_B : Set (EuclideanSpace ℝ (Fin n))) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (g : Lp F 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    ∫ x in (Ω_B : Set (EuclideanSpace ℝ (Fin n))), ‖g x‖ ^ 2 ≤ ‖g‖ ^ 2 := by
  rw [norm_sq_eq_integral_sq Ω g]
  exact setIntegral_mono_set
    ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).mp (Lp.memLp g))
    (.of_forall fun _ ↦ sq_nonneg _) hsub.eventuallySubset

private lemma subset_setIntegral_sq_le_norm_sq {n : ℕ}
    {Ω Ω_B : Opens (EuclideanSpace ℝ (Fin n))}
    (hsub : (Ω_B : Set (EuclideanSpace ℝ (Fin n))) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (g : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    ∫ x in (Ω_B : Set (EuclideanSpace ℝ (Fin n))), (g x) ^ 2 ≤ ‖g‖ ^ 2 := by
  have heq : ∫ x in (Ω_B : Set (EuclideanSpace ℝ (Fin n))), (g x) ^ 2 =
      ∫ x in (Ω_B : Set (EuclideanSpace ℝ (Fin n))), ‖g x‖ ^ 2 :=
    integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [Real.norm_eq_abs, sq_abs])
  rw [heq]
  exact subset_setIntegral_norm_sq_le_norm_sq hsub g

private lemma cutoffForcingLp_sub_ae_sq {n : ℕ}
    {Ω B : Opens (EuclideanSpace ℝ (Fin n))} {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) {M : ℝ} (hM : 0 ≤ M)
    (hψM : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), |ψ x| ≤ M)
    (hgradM : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖∇ ψ x‖ ≤ M)
    (hΔM : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), |Δ ψ x| ≤ M)
    (g₁ g₂ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (w₁ w₂ : TauCeti.W1p0 volume Ω 2) :
    (fun x ↦ (cutoffForcingLp Ω B hψ hM hψM hgradM hΔM g₁ w₁ x -
        cutoffForcingLp Ω B hψ hM hψM hgradM hΔM g₂ w₂ x) ^ 2) ≤ᵐ[
      volume.restrict ((Ω ⊓ B : Opens (EuclideanSpace ℝ (Fin n))) :
        Set (EuclideanSpace ℝ (Fin n)))]
      fun x ↦ 3 * M ^ 2 * ((g₁ - g₂) x) ^ 2 +
        12 * M ^ 2 * ‖w1p0GradL Ω (w₁ - w₂) x‖ ^ 2 +
        3 * M ^ 2 * (TauCeti.W1p0.valueL (w₁ - w₂) x) ^ 2 := by
  have hsub : ((Ω ⊓ B : Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))) ⊆
      (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
    SetLike.coe_subset_coe.mpr (inf_le_left : Ω ⊓ B ≤ Ω)
  have hle : volume.restrict ((Ω ⊓ B : Opens (EuclideanSpace ℝ (Fin n))) :
        Set (EuclideanSpace ℝ (Fin n))) ≤
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
    Measure.restrict_mono (μ := volume) hsub le_rfl
  have hmono := ae_mono hle
  filter_upwards [coeFn_cutoffForcingLp_ae Ω B hψ hM hψM hgradM hΔM g₁ w₁,
    coeFn_cutoffForcingLp_ae Ω B hψ hM hψM hgradM hΔM g₂ w₂,
    (Lp.coeFn_sub g₁ g₂).filter_mono hmono,
    (w1p0GradL_sub_ae w₁ w₂).filter_mono hmono,
    (valueL_sub_ae w₁ w₂).filter_mono hmono,
    ae_restrict_mem ((Ω ⊓ B : Opens (EuclideanSpace ℝ (Fin n))).isOpen.measurableSet)]
    with x hf1 hf2 hdg hgrad hval hx
  have hsub_pt :
      cutoffForcingLp Ω B hψ hM hψM hgradM hΔM g₁ w₁ x -
          cutoffForcingLp Ω B hψ hM hψM hgradM hΔM g₂ w₂ x =
        (ψ x * g₁ x - 2 * ⟪∇ ψ x, TauCeti.W1p.gradient (w₁ : TauCeti.W1p volume Ω 2) x⟫_ℝ -
            Δ ψ x * TauCeti.W1p.value (w₁ : TauCeti.W1p volume Ω 2) x) -
          (ψ x * g₂ x - 2 * ⟪∇ ψ x, TauCeti.W1p.gradient (w₂ : TauCeti.W1p volume Ω 2) x⟫_ℝ -
            Δ ψ x * TauCeti.W1p.value (w₂ : TauCeti.W1p volume Ω 2) x) :=
    congrArg₂ Sub.sub hf1 hf2
  rw [hsub_pt]
  exact cutoff_pt_diff_sq_le hM (hψM x (hsub hx)) (hgradM x (hsub hx)) (hΔM x (hsub hx))
    (by rw [hdg, Pi.sub_apply]) hval hgrad

private lemma cutoffForcingLp_sub_norm_sq_le {n : ℕ}
    {Ω B : Opens (EuclideanSpace ℝ (Fin n))} {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) {M : ℝ} (hM : 0 ≤ M)
    (hψM : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), |ψ x| ≤ M)
    (hgradM : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖∇ ψ x‖ ≤ M)
    (hΔM : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), |Δ ψ x| ≤ M)
    (g₁ g₂ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (w₁ w₂ : TauCeti.W1p0 volume Ω 2) :
    ‖cutoffForcingLp Ω B hψ hM hψM hgradM hΔM g₁ w₁ -
        cutoffForcingLp Ω B hψ hM hψM hgradM hΔM g₂ w₂‖ ^ 2 ≤
      3 * M ^ 2 * ‖g₁ - g₂‖ ^ 2 +
        12 * M ^ 2 * ‖w1p0GradL Ω (w₁ - w₂)‖ ^ 2 +
        3 * M ^ 2 * ‖TauCeti.W1p0.valueL (w₁ - w₂)‖ ^ 2 := by
  let Ω_B := Ω ⊓ B
  have hsub : (Ω_B : Set (EuclideanSpace ℝ (Fin n))) ⊆
      (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
    SetLike.coe_subset_coe.mpr (inf_le_left : Ω ⊓ B ≤ Ω)
  have hle : volume.restrict (Ω_B : Set (EuclideanSpace ℝ (Fin n))) ≤
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
    Measure.restrict_mono (μ := volume) hsub le_rfl
  let f₁ := cutoffForcingLp Ω B hψ hM hψM hgradM hΔM g₁ w₁
  let f₂ := cutoffForcingLp Ω B hψ hM hψM hgradM hΔM g₂ w₂
  have hlhs : ‖f₁ - f₂‖ ^ 2 =
      ∫ x in (Ω_B : Set (EuclideanSpace ℝ (Fin n))), (f₁ x - f₂ x) ^ 2 := by
    have hnorm := norm_sq_eq_integral_sq Ω_B (f₁ - f₂)
    rw [hnorm]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub f₁ f₂] with x hx
    rw [hx, Pi.sub_apply, Real.norm_eq_abs, sq_abs]
  let dg := g₁ - g₂
  let dv := TauCeti.W1p0.valueL (w₁ - w₂)
  let dgrad := w1p0GradL Ω (w₁ - w₂)
  have hi_g : Integrable (fun x ↦ (dg x) ^ 2)
      (volume.restrict (Ω_B : Set (EuclideanSpace ℝ (Fin n)))) :=
    (integrable_sq_on Ω dg).mono_measure hle
  have hi_v : Integrable (fun x ↦ (dv x) ^ 2)
      (volume.restrict (Ω_B : Set (EuclideanSpace ℝ (Fin n)))) :=
    (integrable_sq_on Ω dv).mono_measure hle
  have hi_grad : Integrable (fun x ↦ ‖dgrad x‖ ^ 2)
      (volume.restrict (Ω_B : Set (EuclideanSpace ℝ (Fin n)))) :=
    ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable dgrad)).mp
      (Lp.memLp dgrad)).mono_measure hle
  have hi_f : Integrable (fun x ↦ (f₁ x - f₂ x) ^ 2)
      (volume.restrict (Ω_B : Set (EuclideanSpace ℝ (Fin n)))) := by
    have h := integrable_sq_on Ω_B (f₁ - f₂)
    refine h.congr ?_
    filter_upwards [Lp.coeFn_sub f₁ f₂] with x hx
    rw [hx, Pi.sub_apply]
  have hi12 : Integrable (fun x ↦ 3 * M ^ 2 * (dg x) ^ 2 + 12 * M ^ 2 * ‖dgrad x‖ ^ 2)
      (volume.restrict (Ω_B : Set (EuclideanSpace ℝ (Fin n)))) :=
    (hi_g.const_mul _).add (hi_grad.const_mul _)
  have hi_rhs : Integrable (fun x ↦ 3 * M ^ 2 * (dg x) ^ 2 +
      12 * M ^ 2 * ‖dgrad x‖ ^ 2 + 3 * M ^ 2 * (dv x) ^ 2)
      (volume.restrict (Ω_B : Set (EuclideanSpace ℝ (Fin n)))) :=
    hi12.add (hi_v.const_mul _)
  have hint := integral_mono_ae hi_f hi_rhs
    (cutoffForcingLp_sub_ae_sq hψ hM hψM hgradM hΔM g₁ g₂ w₁ w₂)
  rw [integral_add hi12 (hi_v.const_mul _),
    integral_add (hi_g.const_mul _) (hi_grad.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul] at hint
  have hg_bd := subset_setIntegral_sq_le_norm_sq hsub dg
  have hv_bd := subset_setIntegral_sq_le_norm_sq hsub dv
  have hgrad_bd := subset_setIntegral_norm_sq_le_norm_sq hsub dgrad
  rw [hlhs]
  exact hint.trans (by
    have hM2 : 0 ≤ M ^ 2 := sq_nonneg M
    nlinarith [hg_bd, hv_bd, hgrad_bd])

/-- Continuity on `s` of `t ↦ cutoffForcingLp Ω B ... (g t) (w t)` when `g` and `w` are
continuous on `s`. -/
theorem continuousOn_cutoffForcingLp {n : ℕ}
    {Ω B : Opens (EuclideanSpace ℝ (Fin n))} {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) {M : ℝ} (hM : 0 ≤ M)
    (hψM : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), |ψ x| ≤ M)
    (hgradM : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖∇ ψ x‖ ≤ M)
    (hΔM : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), |Δ ψ x| ≤ M) {s : Set ℝ}
    {g : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    {w : ℝ → TauCeti.W1p0 volume Ω 2} (hg : ContinuousOn g s) (hw : ContinuousOn w s) :
    ContinuousOn
      (fun t ↦ cutoffForcingLp Ω B hψ hM hψM hgradM hΔM (g t) (w t)) s := by
  have hgw : ContinuousOn (w1p0GradL Ω ∘ w) s :=
    (w1p0GradL Ω).continuous.comp_continuousOn hw
  have hvw : ContinuousOn (TauCeti.W1p0.valueL ∘ w) s :=
    TauCeti.W1p0.valueL.continuous.comp_continuousOn hw
  rw [Metric.continuousOn_iff]
  intro t₀ ht₀ ε hε
  let K := 3 * M ^ 2 + 12 * M ^ 2 + 3 * M ^ 2 + 1
  have hK : 0 < K := by positivity
  let η := Real.sqrt (ε ^ 2 / K)
  have hη : 0 < η := Real.sqrt_pos.mpr (div_pos (sq_pos_of_pos hε) hK)
  obtain ⟨δg, hδg, hgd⟩ := Metric.continuousOn_iff.mp hg t₀ ht₀ η hη
  obtain ⟨δ1, hδ1, h1d⟩ := Metric.continuousOn_iff.mp hgw t₀ ht₀ η hη
  obtain ⟨δ2, hδ2, h2d⟩ := Metric.continuousOn_iff.mp hvw t₀ ht₀ η hη
  refine ⟨min δg (min δ1 δ2), lt_min hδg (lt_min hδ1 hδ2), fun t ht hdist ↦ ?_⟩
  have dg_lt : ‖g t - g t₀‖ < η :=
    dist_eq_norm (g t) (g t₀) ▸ hgd t ht (lt_of_lt_of_le hdist (min_le_left _ _))
  have d1_lt : ‖w1p0GradL Ω (w t - w t₀)‖ < η := by
    rw [map_sub, ← dist_eq_norm]
    exact h1d t ht (lt_of_lt_of_le hdist (le_trans (min_le_right _ _) (min_le_left _ _)))
  have d2_lt : ‖TauCeti.W1p0.valueL (w t - w t₀)‖ < η := by
    rw [map_sub, ← dist_eq_norm]
    exact h2d t ht (lt_of_lt_of_le hdist (le_trans (min_le_right _ _) (min_le_right _ _)))
  have hsq_bd := cutoffForcingLp_sub_norm_sq_le (B := B) hψ hM hψM hgradM hΔM
    (g t) (g t₀) (w t) (w t₀)
  have hη_sq : η ^ 2 = ε ^ 2 / K := Real.sq_sqrt (div_nonneg (sq_nonneg _) hK.le)
  have hdg2 : ‖g t - g t₀‖ ^ 2 ≤ η ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) dg_lt.le 2
  have hd12 : ‖w1p0GradL Ω (w t - w t₀)‖ ^ 2 ≤ η ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) d1_lt.le 2
  have hd22 : ‖TauCeti.W1p0.valueL (w t - w t₀)‖ ^ 2 ≤ η ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) d2_lt.le 2
  have hM2 : 0 ≤ M ^ 2 := sq_nonneg M
  have hnorm_sq : ‖cutoffForcingLp Ω B hψ hM hψM hgradM hΔM (g t) (w t) -
      cutoffForcingLp Ω B hψ hM hψM hgradM hΔM (g t₀) (w t₀)‖ ^ 2 < ε ^ 2 := by
    calc _ ≤ 3 * M ^ 2 * η ^ 2 + 12 * M ^ 2 * η ^ 2 + 3 * M ^ 2 * η ^ 2 :=
          hsq_bd.trans (by nlinarith [hdg2, hd12, hd22])
      _ = (3 * M ^ 2 + 12 * M ^ 2 + 3 * M ^ 2) * (ε ^ 2 / K) := by rw [hη_sq]; ring
      _ < K * (ε ^ 2 / K) := mul_lt_mul_of_pos_right (by dsimp [K]; linarith) (by positivity)
      _ = ε ^ 2 := mul_div_cancel₀ _ hK.ne'
  rw [dist_eq_norm]
  exact lt_of_pow_lt_pow_left₀ 2 hε.le hnorm_sq

end CutoffAndContinuity

/-! ### Energy Lower Bounds, Exponent Cancellation, and `Eq. (3.15)` / `Eq. (3.16)` -/

section ForcingAndEnergyBounds

private lemma one_div_mul_exp_neg_seven_halves_le_one {h₀ : ℝ} (hh₀ : 0 < h₀) :
    (1 / h₀) * Real.exp (-(7 / 2) / h₀) ≤ 1 := by
  have h1 : 1 / h₀ ≤ Real.exp (1 / h₀) := by linarith [Real.add_one_le_exp (1 / h₀)]
  have h2 : (1 / h₀) * Real.exp (-1 / h₀) ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-1 / h₀)).le
    have hcan : Real.exp (1 / h₀) * Real.exp (-1 / h₀) = 1 := by
      rw [← Real.exp_add]; simp [neg_div]
    exact hmul.trans_eq hcan
  have hexp : Real.exp (-(7 / 2) / h₀) ≤ Real.exp (-1 / h₀) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by norm_num) hh₀.le)
  exact (mul_le_mul_of_nonneg_left hexp (by positivity)).trans h2

private lemma exp_neg_seven_halves_le_one {h₀ : ℝ} (hh₀ : 0 < h₀) :
    Real.exp (-(7 / 2) / h₀) ≤ 1 :=
  Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by norm_num) hh₀.le)

/-- Weighted energy lower bound on `Ω ⊓ B` induced by the backward energy estimate on
`Ω ∩ ball x₀ ((1 + δ) * R)`. -/
theorem weightedEnergy_shift_lower {n : ℕ}
    {Ω B : Opens (EuclideanSpace ℝ (Fin n))} (x₀ : EuclideanSpace ℝ (Fin n))
    {R δ T' lam t₁ C_b h₀ s : ℝ} (hR : 0 < R) (hδ : 0 < δ) (hC_b : 0 < C_b)
    (hs : 0 < T' - s + lam)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hψ_one : EqOn ψ 1 (closedBall x₀ ((1 + 3 * δ / 2) * R)))
    {u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    {z_shift : ℝ → Lp ℝ 2
      (volume.restrict ((Ω ⊓ B : Opens (EuclideanSpace ℝ (Fin n))) :
        Set (EuclideanSpace ℝ (Fin n))))}
    (hz_ae : z_shift s =ᵐ[volume.restrict
        ((Ω ⊓ B : Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)))]
      fun x ↦ ψ x * u (t₁ + s) x)
    (hB_sub : ball x₀ ((1 + δ) * R) ⊆ (B : Set (EuclideanSpace ℝ (Fin n))))
    (hback : ‖u 0‖ ^ 2 ≤ C_b * Real.exp (1 / h₀) *
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))) ∩ ball x₀ ((1 + δ) * R),
        (u (t₁ + s) x) ^ 2) :
    C_b⁻¹ * Real.exp (-1 / h₀) * ‖u 0‖ ^ 2 *
        ((T' - s + lam) ^ (-(n : ℝ) / 2) *
          Real.exp (-((1 + δ) * R) ^ 2 / (4 * (T' - s + lam)))) ≤
      weightedEnergy (Ω ⊓ B) T' lam x₀ z_shift s := by
  let Ω_B := Ω ⊓ B
  let S := (Ω : Set (EuclideanSpace ℝ (Fin n))) ∩ ball x₀ ((1 + δ) * R)
  have hS_sub : S ⊆ (Ω_B : Set (EuclideanSpace ℝ (Fin n))) :=
    fun x hx ↦ ⟨hx.1, hB_sub hx.2⟩
  have hS_meas : MeasurableSet S := Ω.isOpen.measurableSet.inter measurableSet_ball
  have hint_S : Integrable (fun x ↦ (u (t₁ + s) x) ^ 2) (volume.restrict S) :=
    (integrable_sq_on Ω (u (t₁ + s))).mono_measure
      (Measure.restrict_mono inter_subset_left le_rfl)
  have hint_H : Integrable (fun x ↦ (z_shift s x) ^ 2 * backwardCaloricAt n T' lam x₀ x s)
      (volume.restrict (Ω_B : Set (EuclideanSpace ℝ (Fin n)))) := by
    have h1 := integrable_sq_on Ω_B (z_shift s)
    refine (h1.const_mul ((T' - s + lam) ^ (-(n : ℝ) / 2))).mono'
      ((h1.aestronglyMeasurable.mul (contDiff_backwardCaloricAt n T' lam x₀
        s).continuous.aestronglyMeasurable)) (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (backwardCaloricAt_pos hs x₀ x).le),
      mul_comm]
    exact mul_le_mul_of_nonneg_right (backwardCaloricAt_le hs x₀ x) (sq_nonneg _)
  let wt := (T' - s + lam) ^ (-(n : ℝ) / 2) *
    Real.exp (-((1 + δ) * R) ^ 2 / (4 * (T' - s + lam)))
  have hwt_pos : 0 < wt := mul_pos (Real.rpow_pos_of_pos hs _) (Real.exp_pos _)
  have hS_lb : wt * ∫ x in S, (u (t₁ + s) x) ^ 2 ≤
      ∫ x in S, (z_shift s x) ^ 2 * backwardCaloricAt n T' lam x₀ x s := by
    rw [← integral_const_mul]
    refine integral_mono_ae (hint_S.const_mul wt)
      (hint_H.mono_measure (Measure.restrict_mono hS_sub le_rfl)) ?_
    have hmono : ae (volume.restrict S) ≤
        ae (volume.restrict (Ω_B : Set (EuclideanSpace ℝ (Fin n)))) :=
      ae_mono (Measure.restrict_mono hS_sub le_rfl)
    filter_upwards [hz_ae.filter_mono hmono, ae_restrict_mem hS_meas] with x hzx hxS
    have hx_ball : ‖x - x₀‖ < (1 + δ) * R := by simpa [dist_eq_norm] using hxS.2
    have hx_in : x ∈ closedBall x₀ ((1 + 3 * δ / 2) * R) := by
      rw [mem_closedBall, dist_eq_norm]
      nlinarith only [hx_ball, hR, hδ]
    have hψ1 : ψ x = 1 := hψ_one hx_in
    have hz_eq : (z_shift s x) ^ 2 = (u (t₁ + s) x) ^ 2 := by rw [hzx, hψ1, one_mul]
    have hsq : ‖x - x₀‖ ^ 2 ≤ ((1 + δ) * R) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hx_ball.le 2
    have hexp : Real.exp (-((1 + δ) * R) ^ 2 / (4 * (T' - s + lam))) ≤
        Real.exp (-‖x - x₀‖ ^ 2 / (4 * (T' - s + lam))) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hsq) (by positivity))
    have hG_lb : wt ≤ backwardCaloricAt n T' lam x₀ x s := by
      rw [backwardCaloricAt_apply]
      exact mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg hs.le _)
    rw [hz_eq]
    exact (mul_le_mul_of_nonneg_right hG_lb (sq_nonneg _)).trans_eq (mul_comm _ _)
  have hS_le_H : ∫ x in S, (z_shift s x) ^ 2 * backwardCaloricAt n T' lam x₀ x s ≤
      weightedEnergy Ω_B T' lam x₀ z_shift s := by
    rw [weightedEnergy_def]
    exact setIntegral_mono_set hint_H
      (.of_forall fun x ↦ mul_nonneg (sq_nonneg _) (backwardCaloricAt_pos hs x₀ x).le)
      hS_sub.eventuallySubset
  have hIS_lb : C_b⁻¹ * Real.exp (-1 / h₀) * ‖u 0‖ ^ 2 ≤ ∫ x in S, (u (t₁ + s) x) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hback
      (by positivity : 0 ≤ C_b⁻¹ * Real.exp (-1 / h₀))
    have hcan : C_b⁻¹ * Real.exp (-1 / h₀) * (C_b * Real.exp (1 / h₀)) = 1 := by
      rw [show (-1 : ℝ) / h₀ = -(1 / h₀) from by ring, Real.exp_neg]
      field_simp [hC_b.ne', (Real.exp_pos (1 / h₀)).ne']
    rwa [← mul_assoc, hcan, one_mul] at h1
  calc C_b⁻¹ * Real.exp (-1 / h₀) * ‖u 0‖ ^ 2 * wt
      ≤ (∫ x in S, (u (t₁ + s) x) ^ 2) * wt :=
        mul_le_mul_of_nonneg_right hIS_lb hwt_pos.le
    _ = wt * ∫ x in S, (u (t₁ + s) x) ^ 2 := mul_comm _ _
    _ ≤ weightedEnergy Ω_B T' lam x₀ z_shift s := hS_lb.trans hS_le_H

private lemma annulus_exponent_gap_le {R δ h₀ s_rem : ℝ}
    (hR : 0 < R) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hh₀ : 0 < h₀) (hs_pos : 0 < s_rem)
    (hs_ub : s_rem ≤ δ ^ 2 * R ^ 2 / 8 * h₀) :
    1 / h₀ - (((1 + 3 * δ / 2) * R) ^ 2 - ((1 + δ) * R) ^ 2) / (4 * s_rem) ≤
      -(7 / 2) / h₀ := by
  have hpoly : (9 / 4 : ℝ) * δ ^ 2 * R ^ 2 ≤
      ((1 + 3 * δ / 2) * R) ^ 2 - ((1 + δ) * R) ^ 2 := by
    have hid : ((1 + 3 * δ / 2) * R) ^ 2 - ((1 + δ) * R) ^ 2 =
        (δ + (5 / 4) * δ ^ 2) * R ^ 2 := by ring
    have hδ2 : δ ^ 2 ≤ δ := by nlinarith only [hδ, hδ1]
    rw [hid]
    have h94 : (9 / 4 : ℝ) * δ ^ 2 ≤ δ + (5 / 4) * δ ^ 2 := by linarith only [hδ2]
    exact mul_le_mul_of_nonneg_right h94 (sq_nonneg R)
  have hpoly0 : 0 ≤ ((1 + 3 * δ / 2) * R) ^ 2 - ((1 + δ) * R) ^ 2 :=
    (by positivity : (0 : ℝ) ≤ (9 / 4 : ℝ) * δ ^ 2 * R ^ 2).trans hpoly
  have hden : 4 * s_rem ≤ δ ^ 2 * R ^ 2 / 2 * h₀ := by linarith only [hs_ub]
  have hdiv : (9 / 2 : ℝ) / h₀ ≤
      (((1 + 3 * δ / 2) * R) ^ 2 - ((1 + δ) * R) ^ 2) / (4 * s_rem) := by
    have h1 : (9 / 4 : ℝ) * δ ^ 2 * R ^ 2 / (δ ^ 2 * R ^ 2 / 2 * h₀) ≤
        (((1 + 3 * δ / 2) * R) ^ 2 - ((1 + δ) * R) ^ 2) / (4 * s_rem) :=
      div_le_div₀ hpoly0 hpoly (by positivity) hden
    have h2 : (9 / 4 : ℝ) * δ ^ 2 * R ^ 2 / (δ ^ 2 * R ^ 2 / 2 * h₀) = (9 / 2 : ℝ) / h₀ := by
      field_simp [hδ.ne', hR.ne', hh₀.ne']; ring
    rwa [h2] at h1
  have hsum_eq : (9 / 2 : ℝ) / h₀ = 1 / h₀ - -(7 / 2) / h₀ := by ring
  linarith only [hdiv, hsum_eq]

private lemma annulus_backwardCaloricAt_div_le {n : ℕ}
    {Ω B : Opens (EuclideanSpace ℝ (Fin n))} (x₀ : EuclideanSpace ℝ (Fin n))
    {R δ T' lam t₁ C_b h₀ s : ℝ} (hR : 0 < R) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hC_b : 0 < C_b) (hh₀ : 0 < h₀) (hs_pos : 0 < T' - s + lam)
    (hs_ub : T' - s + lam ≤ δ ^ 2 * R ^ 2 / 8 * h₀)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hψ_one : EqOn ψ 1 (closedBall x₀ ((1 + 3 * δ / 2) * R)))
    {u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    {z_shift : ℝ → Lp ℝ 2
      (volume.restrict ((Ω ⊓ B : Opens (EuclideanSpace ℝ (Fin n))) :
        Set (EuclideanSpace ℝ (Fin n))))}
    (hz_ae : z_shift s =ᵐ[volume.restrict
        ((Ω ⊓ B : Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)))]
      fun x ↦ ψ x * u (t₁ + s) x)
    (hB_sub : ball x₀ ((1 + δ) * R) ⊆ (B : Set (EuclideanSpace ℝ (Fin n))))
    (hback : ‖u 0‖ ^ 2 ≤ C_b * Real.exp (1 / h₀) *
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))) ∩ ball x₀ ((1 + δ) * R),
        (u (t₁ + s) x) ^ 2)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ ball x₀ ((1 + 3 * δ / 2) * R)) :
    backwardCaloricAt n T' lam x₀ x s * ‖u 0‖ ^ 2 ≤
      C_b * Real.exp (-(7 / 2) / h₀) * weightedEnergy (Ω ⊓ B) T' lam x₀ z_shift s := by
  have hH := weightedEnergy_shift_lower x₀ hR hδ hC_b hs_pos hψ_one hz_ae hB_sub hback
  have hdist : (1 + 3 * δ / 2) * R ≤ ‖x - x₀‖ := by
    rw [mem_ball, dist_eq_norm, not_lt] at hx
    exact hx
  have hsq : ((1 + 3 * δ / 2) * R) ^ 2 ≤ ‖x - x₀‖ ^ 2 :=
    pow_le_pow_left₀ (by positivity) hdist 2
  have hG_ub : backwardCaloricAt n T' lam x₀ x s ≤
      (T' - s + lam) ^ (-(n : ℝ) / 2) *
        Real.exp (-((1 + 3 * δ / 2) * R) ^ 2 / (4 * (T' - s + lam))) := by
    rw [backwardCaloricAt_apply]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.rpow_nonneg hs_pos.le _)
    exact div_le_div_of_nonneg_right (neg_le_neg hsq) (by positivity)
  have hexp_ratio :
      (T' - s + lam) ^ (-(n : ℝ) / 2) *
          Real.exp (-((1 + 3 * δ / 2) * R) ^ 2 / (4 * (T' - s + lam))) =
        Real.exp (-(((1 + 3 * δ / 2) * R) ^ 2 - ((1 + δ) * R) ^ 2) /
            (4 * (T' - s + lam))) *
          ((T' - s + lam) ^ (-(n : ℝ) / 2) *
            Real.exp (-((1 + δ) * R) ^ 2 / (4 * (T' - s + lam)))) := by
    have he : Real.exp (-(((1 + 3 * δ / 2) * R) ^ 2 - ((1 + δ) * R) ^ 2) /
          (4 * (T' - s + lam))) *
        Real.exp (-((1 + δ) * R) ^ 2 / (4 * (T' - s + lam))) =
        Real.exp (-((1 + 3 * δ / 2) * R) ^ 2 / (4 * (T' - s + lam))) := by
      rw [← Real.exp_add]; congr 1; ring
    calc _ = (T' - s + lam) ^ (-(n : ℝ) / 2) *
          (Real.exp (-(((1 + 3 * δ / 2) * R) ^ 2 - ((1 + δ) * R) ^ 2) /
              (4 * (T' - s + lam))) *
            Real.exp (-((1 + δ) * R) ^ 2 / (4 * (T' - s + lam)))) := by rw [he]
      _ = _ := by ring
  have hgap := annulus_exponent_gap_le hR hδ hδ1 hh₀ hs_pos hs_ub
  have hmul1 : backwardCaloricAt n T' lam x₀ x s * ‖u 0‖ ^ 2 ≤
      C_b * Real.exp (1 / h₀) *
        Real.exp (-(((1 + 3 * δ / 2) * R) ^ 2 - ((1 + δ) * R) ^ 2) /
          (4 * (T' - s + lam))) *
        weightedEnergy (Ω ⊓ B) T' lam x₀ z_shift s := by
    have hH' : ‖u 0‖ ^ 2 *
        ((T' - s + lam) ^ (-(n : ℝ) / 2) *
          Real.exp (-((1 + δ) * R) ^ 2 / (4 * (T' - s + lam)))) ≤
        C_b * Real.exp (1 / h₀) * weightedEnergy (Ω ⊓ B) T' lam x₀ z_shift s := by
      have hm := mul_le_mul_of_nonneg_left hH (mul_pos hC_b (Real.exp_pos (1 / h₀))).le
      have hcan : C_b * Real.exp (1 / h₀) * (C_b⁻¹ * Real.exp (-1 / h₀)) = 1 := by
        rw [show (-1 : ℝ) / h₀ = -(1 / h₀) from by ring, Real.exp_neg]
        field_simp [hC_b.ne', (Real.exp_pos (1 / h₀)).ne']
      calc _ = (C_b * Real.exp (1 / h₀) * (C_b⁻¹ * Real.exp (-1 / h₀))) * (‖u 0‖ ^ 2 *
            ((T' - s + lam) ^ (-(n : ℝ) / 2) *
              Real.exp (-((1 + δ) * R) ^ 2 / (4 * (T' - s + lam))))) := by rw [hcan, one_mul]
        _ = C_b * Real.exp (1 / h₀) * (C_b⁻¹ * Real.exp (-1 / h₀) * ‖u 0‖ ^ 2 *
            ((T' - s + lam) ^ (-(n : ℝ) / 2) *
              Real.exp (-((1 + δ) * R) ^ 2 / (4 * (T' - s + lam))))) := by ring
        _ ≤ _ := hm
    calc backwardCaloricAt n T' lam x₀ x s * ‖u 0‖ ^ 2
        ≤ ((T' - s + lam) ^ (-(n : ℝ) / 2) *
            Real.exp (-((1 + 3 * δ / 2) * R) ^ 2 / (4 * (T' - s + lam)))) * ‖u 0‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hG_ub (sq_nonneg _)
      _ = Real.exp (-(((1 + 3 * δ / 2) * R) ^ 2 - ((1 + δ) * R) ^ 2) /
            (4 * (T' - s + lam))) *
            (‖u 0‖ ^ 2 * ((T' - s + lam) ^ (-(n : ℝ) / 2) *
              Real.exp (-((1 + δ) * R) ^ 2 / (4 * (T' - s + lam))))) := by
          rw [hexp_ratio]; ring
      _ ≤ Real.exp (-(((1 + 3 * δ / 2) * R) ^ 2 - ((1 + δ) * R) ^ 2) /
            (4 * (T' - s + lam))) *
            (C_b * Real.exp (1 / h₀) * weightedEnergy (Ω ⊓ B) T' lam x₀ z_shift s) :=
          mul_le_mul_of_nonneg_left hH' (Real.exp_pos _).le
      _ = _ := by ring
  have hexp_le : C_b * Real.exp (1 / h₀) *
      Real.exp (-(((1 + 3 * δ / 2) * R) ^ 2 - ((1 + δ) * R) ^ 2) / (4 * (T' - s + lam))) ≤
      C_b * Real.exp (-(7 / 2) / h₀) := by
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC_b.le
    have hadd_eq : 1 / h₀ + -(((1 + 3 * δ / 2) * R) ^ 2 - ((1 + δ) * R) ^ 2) /
          (4 * (T' - s + lam)) =
        1 / h₀ - (((1 + 3 * δ / 2) * R) ^ 2 - ((1 + δ) * R) ^ 2) / (4 * (T' - s + lam)) := by
      ring
    linarith only [hgap, hadd_eq]
  have hH_nn : 0 ≤ weightedEnergy (Ω ⊓ B) T' lam x₀ z_shift s :=
    weightedEnergy_nonneg (Ω ⊓ B) hs_pos x₀ z_shift
  exact hmul1.trans (mul_le_mul_of_nonneg_right hexp_le hH_nn)

private lemma four_k_sq_mul_le {n : ℕ} (hn : 3 ≤ n) (k : ℝ) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) :
    k ^ 2 / hardyMuStar n * t ≤ 4 * k ^ 2 := by
  have hk_le : k ^ 2 / hardyMuStar n ≤ 4 * k ^ 2 := by
    rw [hardyMuStar_apply]
    have h3 : (1 : ℝ) ≤ (n : ℝ) - 2 := by
      have : (3 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hmu : (1 / 4 : ℝ) ≤ ((n : ℝ) - 2) ^ 2 / 4 := by nlinarith
    have hdiv : k ^ 2 / (((n : ℝ) - 2) ^ 2 / 4) ≤ k ^ 2 / (1 / 4) :=
      div_le_div_of_nonneg_left (sq_nonneg k) (by norm_num) hmu
    linarith only [hdiv]
  exact (mul_le_mul_of_nonneg_right hk_le ht0).trans
    (mul_le_of_le_one_right (by positivity) ht1)

private lemma u_norm_and_grad_le_4k {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {k T t : ℝ} (hT : 0 < T) (hT1 : T ≤ 1)
    (ht_lb : T / 2 ≤ t) (ht_ub : t ≤ T)
    {u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (hu_norm : ‖u t‖ ^ 2 ≤ Real.exp (k ^ 2 / hardyMuStar n * t) * ‖u 0‖ ^ 2)
    (hu_grad : ‖TauCeti.W1p.gradient
      (dirichletHeatLift Ω u t : TauCeti.W1p volume Ω 2)‖ ^ 2 ≤
      2 * (1 + t⁻¹) * Real.exp (k ^ 2 / hardyMuStar n * t) * ‖u 0‖ ^ 2) :
    ‖u t‖ ^ 2 ≤ Real.exp (4 * k ^ 2) * ‖u 0‖ ^ 2 ∧
    ‖TauCeti.W1p.gradient (dirichletHeatLift Ω u t : TauCeti.W1p volume Ω 2)‖ ^ 2 ≤
      (6 / T) * Real.exp (4 * k ^ 2) * ‖u 0‖ ^ 2 := by
  have ht_pos : 0 < t := lt_of_lt_of_le (half_pos hT) ht_lb
  have hexp_t : Real.exp (k ^ 2 / hardyMuStar n * t) ≤ Real.exp (4 * k ^ 2) :=
    Real.exp_le_exp.mpr (four_k_sq_mul_le hn k ht_pos.le (ht_ub.trans hT1))
  refine ⟨hu_norm.trans (mul_le_mul_of_nonneg_right hexp_t (sq_nonneg _)), ?_⟩
  have ht_inv : t⁻¹ ≤ 2 / T := by
    rw [inv_eq_one_div, div_le_div_iff₀ ht_pos hT]; linarith
  have h1_T : 1 ≤ 1 / T := one_le_one_div hT hT1
  have h2_T : (2 : ℝ) ≤ 2 / T := by
    rw [show (2 : ℝ) / T = 2 * (1 / T) by ring]; linarith
  have h2_bd : 2 * (1 + t⁻¹) ≤ 6 / T := by
    have h6 : (6 : ℝ) / T = 2 / T + 2 * (2 / T) := by ring
    linarith
  calc _ ≤ 2 * (1 + t⁻¹) * Real.exp (k ^ 2 / hardyMuStar n * t) * ‖u 0‖ ^ 2 := hu_grad
    _ ≤ (6 / T) * Real.exp (4 * k ^ 2) * ‖u 0‖ ^ 2 := by gcongr

private lemma forcing_bilinear_pt_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x : E} {k G_bd L_bd B_cut ψx Δψx zx fx utx Gx : ℝ} {gradψx gutx : E}
    (hG_bd : 0 ≤ G_bd) (hL_bd : 0 ≤ L_bd) (hB_cut : 0 ≤ B_cut) (hGx_nn : 0 ≤ Gx)
    (hψ_1 : |ψx| ≤ 1) (hψ_grad : ‖gradψx‖ ≤ G_bd) (hψ_lap : |Δψx| ≤ L_bd)
    (hf : fx = ψx * (k / ‖x‖ * utx) - 2 * ⟪gradψx, gutx⟫_ℝ - Δψx * utx)
    (hz : zx = ψx * utx)
    (hcut_zero_or_le : (gradψx = 0 ∧ Δψx = 0) ∨ Gx ≤ B_cut) :
    zx * fx * Gx ≤
      |k| * (zx ^ 2 / ‖x‖) * Gx +
        B_cut * ((G_bd + L_bd) * utx ^ 2 + G_bd * ‖gutx‖ ^ 2) := by
  have hsplit : zx * fx =
      (k / ‖x‖) * zx ^ 2 + (-2 * zx * ⟪gradψx, gutx⟫_ℝ - Δψx * zx * utx) := by
    have h1 : ψx * (k / ‖x‖ * utx) = k / ‖x‖ * zx := by rw [hz]; ring
    rw [hf, h1]; ring
  have hc1 : (k / ‖x‖) * zx ^ 2 * Gx ≤ |k| * (zx ^ 2 / ‖x‖) * Gx := by
    have hka : k / ‖x‖ * zx ^ 2 ≤ |k| * (zx ^ 2 / ‖x‖) := by
      rw [show k / ‖x‖ * zx ^ 2 = k * (zx ^ 2 / ‖x‖) by ring]
      exact mul_le_mul_of_nonneg_right (le_abs_self k)
        (div_nonneg (sq_nonneg _) (norm_nonneg _))
    exact mul_le_mul_of_nonneg_right hka hGx_nn
  have hc2 : (-2 * zx * ⟪gradψx, gutx⟫_ℝ - Δψx * zx * utx) * Gx ≤
      B_cut * ((G_bd + L_bd) * utx ^ 2 + G_bd * ‖gutx‖ ^ 2) := by
    rcases hcut_zero_or_le with ⟨hg0, hΔ0⟩ | hG_div
    · simp only [hg0, hΔ0, inner_zero_left, mul_zero, zero_mul, sub_self]
      exact mul_nonneg hB_cut (add_nonneg (mul_nonneg (add_nonneg hG_bd hL_bd) (sq_nonneg _))
        (mul_nonneg hG_bd (sq_nonneg _)))
    · have hz_le : |zx| ≤ |utx| := by
        rw [hz, abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) hψ_1
      have hgrad_bd : |2 * zx * ⟪gradψx, gutx⟫_ℝ| ≤ G_bd * (utx ^ 2 + ‖gutx‖ ^ 2) := by
        have hcs : |⟪gradψx, gutx⟫_ℝ| ≤ G_bd * ‖gutx‖ :=
          (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hψ_grad (norm_nonneg _))
        calc |2 * zx * ⟪gradψx, gutx⟫_ℝ|
            = 2 * |zx| * |⟪gradψx, gutx⟫_ℝ| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          _ ≤ 2 * |utx| * (G_bd * ‖gutx‖) := by gcongr
          _ = G_bd * (2 * |utx| * ‖gutx‖) := by ring
          _ ≤ G_bd * (utx ^ 2 + ‖gutx‖ ^ 2) := by
              refine mul_le_mul_of_nonneg_left ?_ hG_bd
              nlinarith [sq_nonneg (|utx| - ‖gutx‖), sq_abs utx]
      have hlap_bd : |Δψx * zx * utx| ≤ L_bd * utx ^ 2 := by
        calc |Δψx * zx * utx|
            = |Δψx| * |zx| * |utx| := by rw [abs_mul, abs_mul]
          _ ≤ L_bd * |utx| * |utx| := by gcongr
          _ = L_bd * utx ^ 2 := by rw [mul_assoc, ← sq, sq_abs]
      have hcut_le : -2 * zx * ⟪gradψx, gutx⟫_ℝ - Δψx * zx * utx ≤
          (G_bd + L_bd) * utx ^ 2 + G_bd * ‖gutx‖ ^ 2 := by
        have h1 : -2 * zx * ⟪gradψx, gutx⟫_ℝ ≤ |2 * zx * ⟪gradψx, gutx⟫_ℝ| :=
          (neg_le_abs _).trans_eq' (by ring)
        have h2 : -(Δψx * zx * utx) ≤ |Δψx * zx * utx| := neg_le_abs _
        linarith only [h1, h2, hgrad_bd, hlap_bd]
      calc (-2 * zx * ⟪gradψx, gutx⟫_ℝ - Δψx * zx * utx) * Gx
          ≤ ((G_bd + L_bd) * utx ^ 2 + G_bd * ‖gutx‖ ^ 2) * Gx :=
            mul_le_mul_of_nonneg_right hcut_le hGx_nn
        _ ≤ ((G_bd + L_bd) * utx ^ 2 + G_bd * ‖gutx‖ ^ 2) * B_cut :=
            mul_le_mul_of_nonneg_left hG_div (by positivity)
        _ = _ := by ring
  rw [hsplit, add_mul]
  exact add_le_add hc1 hc2

private lemma forcing_bilinear_rem_int {n : ℕ}
    {Ω Ω_B : Opens (EuclideanSpace ℝ (Fin n))}
    (hsub : (Ω_B : Set (EuclideanSpace ℝ (Fin n))) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {k T C_b h₀ G_bd L_bd H : ℝ} (hC_b : 0 < C_b) (hh₀ : 0 < h₀) (hh₀T : h₀ < T)
    (hG_bd : 0 ≤ G_bd) (hL_bd : 0 ≤ L_bd) (hH_nn : 0 ≤ H)
    {u0 ut : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))} (hu0 : u0 ≠ 0)
    (gut : Lp (EuclideanSpace ℝ (Fin n)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (hu_4k : ‖ut‖ ^ 2 ≤ Real.exp (4 * k ^ 2) * ‖u0‖ ^ 2)
    (hg_4k : ‖gut‖ ^ 2 ≤ (6 / T) * Real.exp (4 * k ^ 2) * ‖u0‖ ^ 2) :
    ∫ x in (Ω_B : Set (EuclideanSpace ℝ (Fin n))),
        (C_b * Real.exp (-(7 / 2) / h₀) / ‖u0‖ ^ 2 * H) *
          ((G_bd + L_bd) * (ut x) ^ 2 + G_bd * ‖gut x‖ ^ 2) ≤
      C_b * Real.exp (4 * k ^ 2) * (7 * G_bd + L_bd) * H := by
  let B_cut := C_b * Real.exp (-(7 / 2) / h₀) / ‖u0‖ ^ 2 * H
  have hB_cut_nn : 0 ≤ B_cut := by positivity
  have hGL_nn : 0 ≤ G_bd + L_bd := add_nonneg hG_bd hL_bd
  have hle : volume.restrict (Ω_B : Set (EuclideanSpace ℝ (Fin n))) ≤
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
    Measure.restrict_mono (μ := volume) hsub le_rfl
  have hi_u2 : Integrable (fun x ↦ (ut x) ^ 2)
      (volume.restrict (Ω_B : Set (EuclideanSpace ℝ (Fin n)))) :=
    (integrable_sq_on Ω ut).mono_measure hle
  have hi_g2 : Integrable (fun x ↦ ‖gut x‖ ^ 2)
      (volume.restrict (Ω_B : Set (EuclideanSpace ℝ (Fin n)))) :=
    ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable gut)).mp
      (Lp.memLp gut)).mono_measure hle
  have h1 : ∫ x in (Ω_B : Set (EuclideanSpace ℝ (Fin n))),
        B_cut * ((G_bd + L_bd) * (ut x) ^ 2 + G_bd * ‖gut x‖ ^ 2) =
      B_cut * ((G_bd + L_bd) * (∫ x in (Ω_B : Set (EuclideanSpace ℝ (Fin n))), (ut x) ^ 2) +
        G_bd * (∫ x in (Ω_B : Set (EuclideanSpace ℝ (Fin n))), ‖gut x‖ ^ 2)) := by
    rw [integral_const_mul, integral_add (hi_u2.const_mul _) (hi_g2.const_mul _),
      integral_const_mul, integral_const_mul]
  have hu_int := subset_setIntegral_sq_le_norm_sq hsub ut
  have hg_int := subset_setIntegral_norm_sq_le_norm_sq hsub gut
  have hu0_pos : 0 < ‖u0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu0)
  have h6T : (6 / T) ≤ 6 / h₀ := div_le_div_of_nonneg_left (by norm_num) hh₀ hh₀T.le
  have hexp_abs : (1 / h₀) * Real.exp (-(7 / 2) / h₀) ≤ 1 :=
    one_div_mul_exp_neg_seven_halves_le_one hh₀
  have hexp_le1 : Real.exp (-(7 / 2) / h₀) ≤ 1 := exp_neg_seven_halves_le_one hh₀
  calc ∫ x in (Ω_B : Set (EuclideanSpace ℝ (Fin n))),
        B_cut * ((G_bd + L_bd) * (ut x) ^ 2 + G_bd * ‖gut x‖ ^ 2)
      = B_cut * ((G_bd + L_bd) * (∫ x in (Ω_B : Set (EuclideanSpace ℝ (Fin n))), (ut x) ^ 2) +
          G_bd * (∫ x in (Ω_B : Set (EuclideanSpace ℝ (Fin n))), ‖gut x‖ ^ 2)) := h1
    _ ≤ B_cut * ((G_bd + L_bd) * (Real.exp (4 * k ^ 2) * ‖u0‖ ^ 2) +
          G_bd * ((6 / T) * Real.exp (4 * k ^ 2) * ‖u0‖ ^ 2)) := by
        gcongr
        · exact hu_int.trans hu_4k
        · exact hg_int.trans hg_4k
    _ ≤ B_cut * ((G_bd + L_bd) * (Real.exp (4 * k ^ 2) * ‖u0‖ ^ 2) +
          G_bd * ((6 / h₀) * Real.exp (4 * k ^ 2) * ‖u0‖ ^ 2)) := by gcongr
    _ = C_b * Real.exp (4 * k ^ 2) * ((G_bd + L_bd) * Real.exp (-(7 / 2) / h₀) +
          6 * G_bd * ((1 / h₀) * Real.exp (-(7 / 2) / h₀))) * H := by
        dsimp [B_cut]; field_simp [hu0_pos.ne']
    _ ≤ C_b * Real.exp (4 * k ^ 2) * ((G_bd + L_bd) * 1 + 6 * G_bd * 1) * H := by gcongr
    _ = C_b * Real.exp (4 * k ^ 2) * (7 * G_bd + L_bd) * H := by ring

/-- Bilinear forcing estimate `Eq. (3.15)` for the localized cutoff solution `z = ψ u`. -/
theorem forcing_bilinear_bound {n : ℕ} (hn : 3 ≤ n)
    {Ω B : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_B : IsBounded
      ((Ω ⊓ B : Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))))
    (x₀ : EuclideanSpace ℝ (Fin n)) {k T R δ T' lam t₁ C_b h₀ G_bd L_bd Mψ s : ℝ}
    (hT : 0 < T) (hT1 : T ≤ 1) (hR : 0 < R) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hC_b : 0 < C_b) (hh₀ : 0 < h₀) (hh₀T : h₀ < T) (hG_bd : 0 ≤ G_bd) (hL_bd : 0 ≤ L_bd)
    (hMψ : 0 ≤ Mψ) (hs_pos : 0 < T' - s + lam) (hs_ub : T' - s + lam ≤ δ ^ 2 * R ^ 2 / 8 * h₀)
    (ht_lb : T / 2 ≤ t₁ + s) (ht_ub : t₁ + s ≤ T)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψM : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), |ψ x| ≤ Mψ)
    (hgradM : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖∇ ψ x‖ ≤ Mψ)
    (hΔM : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), |Δ ψ x| ≤ Mψ)
    (hψ_1 : ∀ x, |ψ x| ≤ 1) (hψ_one : EqOn ψ 1 (closedBall x₀ ((1 + 3 * δ / 2) * R)))
    (hψ_grad : ∀ x, ‖∇ ψ x‖ ≤ G_bd) (hψ_lap : ∀ x, |Δ ψ x| ≤ L_bd)
    (hψ_zero : ∀ x ∈ ball x₀ ((1 + 3 * δ / 2) * R), ∇ ψ x = 0 ∧ Δ ψ x = 0)
    {u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    {z_shift : ℝ → Lp ℝ 2
      (volume.restrict ((Ω ⊓ B : Opens (EuclideanSpace ℝ (Fin n))) :
        Set (EuclideanSpace ℝ (Fin n))))}
    (zV_shift : ℝ → TauCeti.W1p0 volume (Ω ⊓ B) 2)
    (hzV_eq : TauCeti.W1p0.valueL (zV_shift s) = z_shift s)
    (hz_ae : z_shift s =ᵐ[volume.restrict
        ((Ω ⊓ B : Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)))]
      fun x ↦ ψ x * u (t₁ + s) x)
    (hB_sub : ball x₀ ((1 + δ) * R) ⊆ (B : Set (EuclideanSpace ℝ (Fin n))))
    (hu0 : u 0 ≠ 0)
    (hback : ‖u 0‖ ^ 2 ≤ C_b * Real.exp (1 / h₀) *
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))) ∩ ball x₀ ((1 + δ) * R),
        (u (t₁ + s) x) ^ 2)
    (hu_norm : ‖u (t₁ + s)‖ ^ 2 ≤ Real.exp (k ^ 2 / hardyMuStar n * (t₁ + s)) * ‖u 0‖ ^ 2)
    (hu_grad : ‖TauCeti.W1p.gradient
      (dirichletHeatLift Ω u (t₁ + s) : TauCeti.W1p volume Ω 2)‖ ^ 2 ≤
      2 * (1 + (t₁ + s)⁻¹) * Real.exp (k ^ 2 / hardyMuStar n * (t₁ + s)) * ‖u 0‖ ^ 2)
    (hu_val : TauCeti.W1p0.valueL (dirichletHeatLift Ω u (t₁ + s)) = u (t₁ + s)) :
    (∫ x in ((Ω ⊓ B : Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))),
        z_shift s x *
          cutoffForcingLp Ω B hψ hMψ hψM hgradM hΔM
            (coulombPotentialOp hn Ω k (dirichletHeatLift Ω u (t₁ + s)))
            (dirichletHeatLift Ω u (t₁ + s)) x *
          backwardCaloricAt n T' lam x₀ x s) /
        weightedEnergy (Ω ⊓ B) T' lam x₀ z_shift s ≤
      (1 / 2 : ℝ) * weightedFrequency (Ω ⊓ B) T' lam x₀ z_shift s +
        (n : ℝ) / (8 * (T' - s + lam)) + improvedHardyConst (2 * |k|) 1 / 2 +
        C_b * Real.exp (4 * k ^ 2) * (7 * G_bd + L_bd) := by
  let Ω_B := Ω ⊓ B
  let t := t₁ + s
  let uV := dirichletHeatLift Ω u
  let f := cutoffForcingLp Ω B hψ hMψ hψM hgradM hΔM
    (coulombPotentialOp hn Ω k (uV t)) (uV t)
  have hsub : (Ω_B : Set (EuclideanSpace ℝ (Fin n))) ⊆
      (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
    SetLike.coe_subset_coe.mpr (inf_le_left : Ω ⊓ B ≤ Ω)
  have hmono := ae_mono (Measure.restrict_mono (μ := volume) hsub le_rfl)
  obtain ⟨hu_4k, hgrad_4k⟩ :=
    u_norm_and_grad_le_4k hn hT hT1 ht_lb ht_ub hu_norm hu_grad
  have hu0_pos : 0 < ‖u 0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu0)
  have hH_pos : 0 < weightedEnergy Ω_B T' lam x₀ z_shift s := by
    have hH := weightedEnergy_shift_lower x₀ hR hδ hC_b hs_pos hψ_one hz_ae hB_sub hback
    have hwt : 0 < C_b⁻¹ * Real.exp (-1 / h₀) * ‖u 0‖ ^ 2 *
        ((T' - s + lam) ^ (-(n : ℝ) / 2) *
          Real.exp (-((1 + δ) * R) ^ 2 / (4 * (T' - s + lam)))) :=
      mul_pos (mul_pos (mul_pos (inv_pos.mpr hC_b) (Real.exp_pos _)) hu0_pos)
        (mul_pos (Real.rpow_pos_of_pos hs_pos _) (Real.exp_pos _))
    exact hwt.trans_le hH
  have hG_bd_Ω : ∀ x, |backwardCaloricAt n T' lam x₀ x s| ≤ (T' - s + lam) ^ (-(n : ℝ) / 2) :=
    fun x ↦ (abs_of_pos (backwardCaloricAt_pos hs_pos x₀ x)).symm ▸
      backwardCaloricAt_le hs_pos x₀ x
  have hG_m : AEStronglyMeasurable (fun x ↦ backwardCaloricAt n T' lam x₀ x s)
      (volume.restrict (Ω_B : Set (EuclideanSpace ℝ (Fin n)))) :=
    (contDiff_backwardCaloricAt n T' lam x₀ s).continuous.aestronglyMeasurable
  have hi_zf : Integrable (fun x ↦ z_shift s x * f x * backwardCaloricAt n T' lam x₀ x s)
      (volume.restrict (Ω_B : Set (EuclideanSpace ℝ (Fin n)))) :=
    integrable_mul_mul_bounded (Lp.memLp (z_shift s)) (Lp.memLp f) hG_m
      (Real.rpow_nonneg hs_pos.le _) (fun x _ ↦ hG_bd_Ω x)
  have hcoul := coulomb_backwardCaloricAt_le hn hΩ_B k hs_pos x₀ (zV_shift s)
  have hV_eq : TauCeti.W1p.value (zV_shift s : TauCeti.W1p volume Ω_B 2) = z_shift s := by
    simpa only [TauCeti.W1p0.valueL_apply] using hzV_eq
  rw [hV_eq] at hcoul
  have hi_coul : Integrable (fun x ↦ |k| * ((z_shift s x) ^ 2 / ‖x‖) *
      backwardCaloricAt n T' lam x₀ x s)
      (volume.restrict (Ω_B : Set (EuclideanSpace ℝ (Fin n)))) := by
    have h1 := integrable_sq_div_rpow_norm_sub_w1p0 (finrank_ge3 hn)
      ⟨zero_lt_one, one_lt_two⟩ Ω_B 0 (zV_shift s)
    have h2 : Integrable (fun x ↦ (z_shift s x) ^ 2 / ‖x‖)
        (volume.restrict (Ω_B : Set (EuclideanSpace ℝ (Fin n)))) := by
      refine h1.congr (.of_forall fun x ↦ ?_)
      simp [hV_eq, sub_zero, Real.rpow_one]
    refine ((h2.const_mul |k|).const_mul ((T' - s + lam) ^ (-(n : ℝ) / 2))).mono'
      ((h2.aestronglyMeasurable.const_mul |k|).mul hG_m) (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (abs_nonneg k) (div_nonneg (sq_nonneg _)
      (norm_nonneg _))) (backwardCaloricAt_pos hs_pos x₀ x).le)]
    calc |k| * (z_shift s x ^ 2 / ‖x‖) * backwardCaloricAt n T' lam x₀ x s
        ≤ |k| * (z_shift s x ^ 2 / ‖x‖) * (T' - s + lam) ^ (-(n : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left (backwardCaloricAt_le hs_pos x₀ x) (by positivity)
      _ = (T' - s + lam) ^ (-(n : ℝ) / 2) * (|k| * (z_shift s x ^ 2 / ‖x‖)) := by ring
  let H := weightedEnergy Ω_B T' lam x₀ z_shift s
  let B_cut := C_b * Real.exp (-(7 / 2) / h₀) / ‖u 0‖ ^ 2 * H
  have hB_cut_nn : 0 ≤ B_cut := by positivity
  let ut := u t
  let gut := TauCeti.W1p.gradient (uV t : TauCeti.W1p volume Ω 2)
  have hi_u2 : Integrable (fun x ↦ (ut x) ^ 2)
      (volume.restrict (Ω_B : Set (EuclideanSpace ℝ (Fin n)))) :=
    (integrable_sq_on Ω ut).mono_measure (Measure.restrict_mono hsub le_rfl)
  have hi_g2 : Integrable (fun x ↦ ‖gut x‖ ^ 2)
      (volume.restrict (Ω_B : Set (EuclideanSpace ℝ (Fin n)))) :=
    ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable gut)).mp
      (Lp.memLp gut)).mono_measure (Measure.restrict_mono hsub le_rfl)
  let rem := fun x ↦ B_cut * ((G_bd + L_bd) * (ut x) ^ 2 + G_bd * ‖gut x‖ ^ 2)
  have hi_rem : Integrable rem (volume.restrict (Ω_B : Set (EuclideanSpace ℝ (Fin n)))) :=
    ((hi_u2.const_mul _).add (hi_g2.const_mul _)).const_mul _
  have huV_val : TauCeti.W1p.value (uV t : TauCeti.W1p volume Ω 2) = ut := by
    simpa only [TauCeti.W1p0.valueL_apply] using hu_val
  have hG_div : ∀ x, x ∉ ball x₀ ((1 + 3 * δ / 2) * R) →
      backwardCaloricAt n T' lam x₀ x s ≤ B_cut := by
    intro x hx
    have hG_x := annulus_backwardCaloricAt_div_le x₀ hR hδ hδ1 hC_b hh₀ hs_pos hs_ub
      hψ_one hz_ae hB_sub hback hx
    rw [show B_cut = C_b * Real.exp (-(7 / 2) / h₀) * H / ‖u 0‖ ^ 2 by dsimp [B_cut]; ring,
      le_div_iff₀ hu0_pos]
    exact hG_x
  have hae_le : (fun x ↦ z_shift s x * f x * backwardCaloricAt n T' lam x₀ x s) ≤ᵐ[
      volume.restrict (Ω_B : Set (EuclideanSpace ℝ (Fin n)))]
      fun x ↦ |k| * ((z_shift s x) ^ 2 / ‖x‖) * backwardCaloricAt n T' lam x₀ x s +
        rem x := by
    filter_upwards [coeFn_cutoffForcingLp_ae Ω B hψ hMψ hψM hgradM hΔM
        (coulombPotentialOp hn Ω k (uV t)) (uV t),
      (coeFn_coulombPotentialOp_ae hn Ω k (uV t)).filter_mono hmono, hz_ae]
      with x hfx hcx hzx
    have hfx' : f x = ψ x * (k / ‖x‖ * ut x) - 2 * ⟪∇ ψ x, gut x⟫_ℝ - Δ ψ x * ut x := by
      rw [hfx, hcx, huV_val]
    have hcase : (∇ ψ x = 0 ∧ Δ ψ x = 0) ∨ backwardCaloricAt n T' lam x₀ x s ≤ B_cut := by
      by_cases hx : x ∈ ball x₀ ((1 + 3 * δ / 2) * R)
      · exact Or.inl (hψ_zero x hx)
      · exact Or.inr (hG_div x hx)
    exact forcing_bilinear_pt_le hG_bd hL_bd hB_cut_nn
      (backwardCaloricAt_pos hs_pos x₀ x).le (hψ_1 x) (hψ_grad x) (hψ_lap x) hfx' hzx hcase
  have hi_sum : Integrable (fun x ↦
      |k| * ((z_shift s x) ^ 2 / ‖x‖) * backwardCaloricAt n T' lam x₀ x s + rem x)
      (volume.restrict (Ω_B : Set (EuclideanSpace ℝ (Fin n)))) := hi_coul.add hi_rem
  have hint_le := integral_mono_ae hi_zf hi_sum hae_le
  rw [integral_add hi_coul hi_rem] at hint_le
  have hrem_int := forcing_bilinear_rem_int hsub hC_b hh₀ hh₀T hG_bd hL_bd hH_pos.le hu0 gut
    hu_4k hgrad_4k
  have hcoul_int : ∫ x in (Ω_B : Set (EuclideanSpace ℝ (Fin n))),
        |k| * ((z_shift s x) ^ 2 / ‖x‖) * backwardCaloricAt n T' lam x₀ x s ≤
      (1 / 2 : ℝ) * weightedDirichlet Ω_B T' lam x₀ z_shift s +
        ((n : ℝ) / (8 * (T' - s + lam)) + improvedHardyConst (2 * |k|) 1 / 2) * H := by
    have heq1 : ∫ x in (Ω_B : Set (EuclideanSpace ℝ (Fin n))),
          |k| * ((z_shift s x) ^ 2 / ‖x‖) * backwardCaloricAt n T' lam x₀ x s =
        (1 / 2 : ℝ) * (2 * |k| * ∫ x in (Ω_B : Set (EuclideanSpace ℝ (Fin n))),
          ((z_shift s x) ^ 2 / ‖x‖) * backwardCaloricAt n T' lam x₀ x s) := by
      rw [← integral_const_mul, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only; ring
    have heq2 : ∫ x in (Ω_B : Set (EuclideanSpace ℝ (Fin n))),
          ‖TauCeti.W1p.gradient (zV_shift s : TauCeti.W1p volume Ω_B 2) x‖ ^ 2 *
            backwardCaloricAt n T' lam x₀ x s =
        weightedDirichlet Ω_B T' lam x₀ z_shift s :=
      (weightedDirichlet_eq_integral_of_valueL_eq (Ω := Ω_B) x₀ hzV_eq).symm
    have heq3 : ∫ x in (Ω_B : Set (EuclideanSpace ℝ (Fin n))),
          (z_shift s x) ^ 2 * backwardCaloricAt n T' lam x₀ x s = H :=
      (weightedEnergy_def Ω_B T' lam x₀ z_shift s).symm
    rw [heq2, heq3] at hcoul
    calc _ = (1 / 2 : ℝ) * (2 * |k| * ∫ x in (Ω_B : Set (EuclideanSpace ℝ (Fin n))),
          ((z_shift s x) ^ 2 / ‖x‖) * backwardCaloricAt n T' lam x₀ x s) := heq1
      _ ≤ (1 / 2 : ℝ) * (weightedDirichlet Ω_B T' lam x₀ z_shift s +
            ((n : ℝ) / (4 * (T' - s + lam)) + improvedHardyConst (2 * |k|) 1) * H) :=
          mul_le_mul_of_nonneg_left hcoul (by norm_num)
      _ = (1 / 2 : ℝ) * weightedDirichlet Ω_B T' lam x₀ z_shift s +
            ((n : ℝ) / (8 * (T' - s + lam)) + improvedHardyConst (2 * |k|) 1 / 2) * H := by
          field_simp [hs_pos.ne']; ring
  have hsum := hint_le.trans (add_le_add hcoul_int hrem_int)
  rw [div_le_iff₀ hH_pos, weightedFrequency_def]
  change _ ≤ ((1 / 2 : ℝ) * (weightedDirichlet Ω_B T' lam x₀ z_shift s / H) +
    (n : ℝ) / (8 * (T' - s + lam)) + improvedHardyConst (2 * |k|) 1 / 2 +
    C_b * Real.exp (4 * k ^ 2) * (7 * G_bd + L_bd)) * H
  calc _ ≤ (1 / 2 : ℝ) * weightedDirichlet Ω_B T' lam x₀ z_shift s +
        ((n : ℝ) / (8 * (T' - s + lam)) + improvedHardyConst (2 * |k|) 1 / 2) * H +
        C_b * Real.exp (4 * k ^ 2) * (7 * G_bd + L_bd) * H := hsum
    _ = ((1 / 2 : ℝ) * (weightedDirichlet Ω_B T' lam x₀ z_shift s / H) +
        (n : ℝ) / (8 * (T' - s + lam)) + improvedHardyConst (2 * |k|) 1 / 2 +
        C_b * Real.exp (4 * k ^ 2) * (7 * G_bd + L_bd)) * H := by
      have hcan : (1 / 2 : ℝ) * (weightedDirichlet Ω_B T' lam x₀ z_shift s / H) * H =
          (1 / 2 : ℝ) * weightedDirichlet Ω_B T' lam x₀ z_shift s := by
        rw [mul_assoc, div_mul_cancel₀ _ hH_pos.ne']
      rw [← hcan]; ring

private lemma forcing_sq_pt_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x : E} {k G_bd L_bd B_cut ψx Δψx zx fx utx Gx : ℝ} {gradψx gutx : E}
    (hB_cut : 0 ≤ B_cut) (hGx_nn : 0 ≤ Gx)
    (hψ_grad : ‖gradψx‖ ≤ G_bd) (hψ_lap : |Δψx| ≤ L_bd)
    (hf : fx = ψx * (k / ‖x‖ * utx) - 2 * ⟪gradψx, gutx⟫_ℝ - Δψx * utx)
    (hz : zx = ψx * utx)
    (hcut_zero_or_le : (gradψx = 0 ∧ Δψx = 0) ∨ Gx ≤ B_cut) :
    fx ^ 2 * Gx ≤
      (3 * k ^ 2) * (zx ^ 2 / ‖x‖ ^ 2) * Gx +
        B_cut * (12 * G_bd ^ 2 * ‖gutx‖ ^ 2 + 3 * L_bd ^ 2 * utx ^ 2) := by
  have hfz : ψx * (k / ‖x‖ * utx) = k / ‖x‖ * zx := by rw [hz]; ring
  have hfx_eq : fx = k / ‖x‖ * zx - 2 * ⟪gradψx, gutx⟫_ℝ - Δψx * utx := by rw [hf, hfz]
  have hsq3 := sq_sub_three_le (k / ‖x‖ * zx) (2 * ⟪gradψx, gutx⟫_ℝ) (Δψx * utx)
  have h1 : 3 * (k / ‖x‖ * zx) ^ 2 * Gx = (3 * k ^ 2) * (zx ^ 2 / ‖x‖ ^ 2) * Gx := by ring
  have h2 : (3 * (2 * ⟪gradψx, gutx⟫_ℝ) ^ 2 + 3 * (Δψx * utx) ^ 2) * Gx ≤
      B_cut * (12 * G_bd ^ 2 * ‖gutx‖ ^ 2 + 3 * L_bd ^ 2 * utx ^ 2) := by
    rcases hcut_zero_or_le with ⟨hg0, hΔ0⟩ | hG_div
    · simp only [hg0, hΔ0, inner_zero_left, mul_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, add_zero]
      exact mul_nonneg hB_cut (add_nonneg
        (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _))
        (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _)))
    · have hg_bd : 3 * (2 * ⟪gradψx, gutx⟫_ℝ) ^ 2 ≤ 12 * G_bd ^ 2 * ‖gutx‖ ^ 2 := by
        have hcs : |⟪gradψx, gutx⟫_ℝ| ≤ G_bd * ‖gutx‖ :=
          (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hψ_grad (norm_nonneg _))
        have hsq2 : ⟪gradψx, gutx⟫_ℝ ^ 2 ≤ G_bd ^ 2 * ‖gutx‖ ^ 2 := by
          simpa [mul_pow, abs_mul, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hcs 2
        linarith
      have hlap_bd : 3 * (Δψx * utx) ^ 2 ≤ 3 * L_bd ^ 2 * utx ^ 2 := by
        have hsq2 : Δψx ^ 2 ≤ L_bd ^ 2 := by
          simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hψ_lap 2
        nlinarith [sq_nonneg utx]
      calc (3 * (2 * ⟪gradψx, gutx⟫_ℝ) ^ 2 + 3 * (Δψx * utx) ^ 2) * Gx
          ≤ (12 * G_bd ^ 2 * ‖gutx‖ ^ 2 + 3 * L_bd ^ 2 * utx ^ 2) * Gx :=
            mul_le_mul_of_nonneg_right (add_le_add hg_bd hlap_bd) hGx_nn
        _ ≤ (12 * G_bd ^ 2 * ‖gutx‖ ^ 2 + 3 * L_bd ^ 2 * utx ^ 2) * B_cut :=
            mul_le_mul_of_nonneg_left hG_div (by positivity)
        _ = _ := by ring
  rw [hfx_eq]
  calc (k / ‖x‖ * zx - 2 * ⟪gradψx, gutx⟫_ℝ - Δψx * utx) ^ 2 * Gx
      ≤ (3 * (k / ‖x‖ * zx) ^ 2 + 3 * (2 * ⟪gradψx, gutx⟫_ℝ) ^ 2 + 3 * (Δψx * utx) ^ 2) * Gx :=
        mul_le_mul_of_nonneg_right hsq3 hGx_nn
    _ = 3 * (k / ‖x‖ * zx) ^ 2 * Gx +
          (3 * (2 * ⟪gradψx, gutx⟫_ℝ) ^ 2 + 3 * (Δψx * utx) ^ 2) * Gx := by ring
    _ ≤ _ := add_le_add h1.le h2

private lemma forcing_sq_rem_int {n : ℕ}
    {Ω Ω_B : Opens (EuclideanSpace ℝ (Fin n))}
    (hsub : (Ω_B : Set (EuclideanSpace ℝ (Fin n))) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {k T C_b h₀ G_bd L_bd H : ℝ} (hC_b : 0 < C_b) (hh₀ : 0 < h₀) (hh₀T : h₀ < T)
    (hH_nn : 0 ≤ H)
    {u0 ut : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))} (hu0 : u0 ≠ 0)
    (gut : Lp (EuclideanSpace ℝ (Fin n)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (hu_4k : ‖ut‖ ^ 2 ≤ Real.exp (4 * k ^ 2) * ‖u0‖ ^ 2)
    (hg_4k : ‖gut‖ ^ 2 ≤ (6 / T) * Real.exp (4 * k ^ 2) * ‖u0‖ ^ 2) :
    ∫ x in (Ω_B : Set (EuclideanSpace ℝ (Fin n))),
        (C_b * Real.exp (-(7 / 2) / h₀) / ‖u0‖ ^ 2 * H) *
          (12 * G_bd ^ 2 * ‖gut x‖ ^ 2 + 3 * L_bd ^ 2 * (ut x) ^ 2) ≤
      C_b * Real.exp (4 * k ^ 2) * (72 * G_bd ^ 2 + 3 * L_bd ^ 2) * H := by
  let B_cut := C_b * Real.exp (-(7 / 2) / h₀) / ‖u0‖ ^ 2 * H
  have hB_cut_nn : 0 ≤ B_cut := by positivity
  have hle : volume.restrict (Ω_B : Set (EuclideanSpace ℝ (Fin n))) ≤
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
    Measure.restrict_mono (μ := volume) hsub le_rfl
  have hi_u2 : Integrable (fun x ↦ (ut x) ^ 2)
      (volume.restrict (Ω_B : Set (EuclideanSpace ℝ (Fin n)))) :=
    (integrable_sq_on Ω ut).mono_measure hle
  have hi_g2 : Integrable (fun x ↦ ‖gut x‖ ^ 2)
      (volume.restrict (Ω_B : Set (EuclideanSpace ℝ (Fin n)))) :=
    ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable gut)).mp
      (Lp.memLp gut)).mono_measure hle
  have h1 : ∫ x in (Ω_B : Set (EuclideanSpace ℝ (Fin n))),
        B_cut * (12 * G_bd ^ 2 * ‖gut x‖ ^ 2 + 3 * L_bd ^ 2 * (ut x) ^ 2) =
      B_cut * (12 * G_bd ^ 2 * (∫ x in (Ω_B : Set (EuclideanSpace ℝ (Fin n))), ‖gut x‖ ^ 2) +
        3 * L_bd ^ 2 * (∫ x in (Ω_B : Set (EuclideanSpace ℝ (Fin n))), (ut x) ^ 2)) := by
    rw [integral_const_mul, integral_add (hi_g2.const_mul _) (hi_u2.const_mul _),
      integral_const_mul, integral_const_mul]
  have hu_int := subset_setIntegral_sq_le_norm_sq hsub ut
  have hg_int := subset_setIntegral_norm_sq_le_norm_sq hsub gut
  have hu0_pos : 0 < ‖u0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu0)
  have h6T : (6 / T) ≤ 6 / h₀ := div_le_div_of_nonneg_left (by norm_num) hh₀ hh₀T.le
  have hexp_abs : (1 / h₀) * Real.exp (-(7 / 2) / h₀) ≤ 1 :=
    one_div_mul_exp_neg_seven_halves_le_one hh₀
  have hexp_le1 : Real.exp (-(7 / 2) / h₀) ≤ 1 := exp_neg_seven_halves_le_one hh₀
  calc ∫ x in (Ω_B : Set (EuclideanSpace ℝ (Fin n))),
        B_cut * (12 * G_bd ^ 2 * ‖gut x‖ ^ 2 + 3 * L_bd ^ 2 * (ut x) ^ 2)
      = B_cut * (12 * G_bd ^ 2 * (∫ x in (Ω_B : Set (EuclideanSpace ℝ (Fin n))), ‖gut x‖ ^ 2) +
          3 * L_bd ^ 2 * (∫ x in (Ω_B : Set (EuclideanSpace ℝ (Fin n))), (ut x) ^ 2)) := h1
    _ ≤ B_cut * (12 * G_bd ^ 2 * ((6 / T) * Real.exp (4 * k ^ 2) * ‖u0‖ ^ 2) +
          3 * L_bd ^ 2 * (Real.exp (4 * k ^ 2) * ‖u0‖ ^ 2)) := by
        gcongr
        · exact hg_int.trans hg_4k
        · exact hu_int.trans hu_4k
    _ ≤ B_cut * (12 * G_bd ^ 2 * ((6 / h₀) * Real.exp (4 * k ^ 2) * ‖u0‖ ^ 2) +
          3 * L_bd ^ 2 * (Real.exp (4 * k ^ 2) * ‖u0‖ ^ 2)) := by gcongr
    _ = C_b * Real.exp (4 * k ^ 2) *
          (72 * G_bd ^ 2 * ((1 / h₀) * Real.exp (-(7 / 2) / h₀)) +
            3 * L_bd ^ 2 * Real.exp (-(7 / 2) / h₀)) * H := by
        dsimp [B_cut]; field_simp [hu0_pos.ne']; ring
    _ ≤ C_b * Real.exp (4 * k ^ 2) * (72 * G_bd ^ 2 * 1 + 3 * L_bd ^ 2 * 1) * H := by gcongr
    _ = C_b * Real.exp (4 * k ^ 2) * (72 * G_bd ^ 2 + 3 * L_bd ^ 2) * H := by ring

/-- Quadratic forcing estimate `Eq. (3.16)` for the localized cutoff solution `z = ψ u`. -/
theorem forcing_sq_bound {n : ℕ} (hn : 3 ≤ n)
    {Ω B : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_B : IsBounded
      ((Ω ⊓ B : Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))))
    (x₀ : EuclideanSpace ℝ (Fin n)) {k T R δ T' lam t₁ C_b h₀ G_bd L_bd Mψ s : ℝ}
    (hT : 0 < T) (hT1 : T ≤ 1) (hR : 0 < R) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hC_b : 0 < C_b) (hh₀ : 0 < h₀) (hh₀T : h₀ < T)
    (hMψ : 0 ≤ Mψ) (hs_pos : 0 < T' - s + lam) (hs_ub : T' - s + lam ≤ δ ^ 2 * R ^ 2 / 8 * h₀)
    (ht_lb : T / 2 ≤ t₁ + s) (ht_ub : t₁ + s ≤ T)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψM : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), |ψ x| ≤ Mψ)
    (hgradM : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖∇ ψ x‖ ≤ Mψ)
    (hΔM : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), |Δ ψ x| ≤ Mψ)
    (hψ_one : EqOn ψ 1 (closedBall x₀ ((1 + 3 * δ / 2) * R)))
    (hψ_grad : ∀ x, ‖∇ ψ x‖ ≤ G_bd) (hψ_lap : ∀ x, |Δ ψ x| ≤ L_bd)
    (hψ_zero : ∀ x ∈ ball x₀ ((1 + 3 * δ / 2) * R), ∇ ψ x = 0 ∧ Δ ψ x = 0)
    {u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    {z_shift : ℝ → Lp ℝ 2
      (volume.restrict ((Ω ⊓ B : Opens (EuclideanSpace ℝ (Fin n))) :
        Set (EuclideanSpace ℝ (Fin n))))}
    (zV_shift : ℝ → TauCeti.W1p0 volume (Ω ⊓ B) 2)
    (hzV_eq : TauCeti.W1p0.valueL (zV_shift s) = z_shift s)
    (hz_ae : z_shift s =ᵐ[volume.restrict
        ((Ω ⊓ B : Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)))]
      fun x ↦ ψ x * u (t₁ + s) x)
    (hB_sub : ball x₀ ((1 + δ) * R) ⊆ (B : Set (EuclideanSpace ℝ (Fin n))))
    (hu0 : u 0 ≠ 0)
    (hback : ‖u 0‖ ^ 2 ≤ C_b * Real.exp (1 / h₀) *
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))) ∩ ball x₀ ((1 + δ) * R),
        (u (t₁ + s) x) ^ 2)
    (hu_norm : ‖u (t₁ + s)‖ ^ 2 ≤ Real.exp (k ^ 2 / hardyMuStar n * (t₁ + s)) * ‖u 0‖ ^ 2)
    (hu_grad : ‖TauCeti.W1p.gradient
      (dirichletHeatLift Ω u (t₁ + s) : TauCeti.W1p volume Ω 2)‖ ^ 2 ≤
      2 * (1 + (t₁ + s)⁻¹) * Real.exp (k ^ 2 / hardyMuStar n * (t₁ + s)) * ‖u 0‖ ^ 2)
    (hu_val : TauCeti.W1p0.valueL (dirichletHeatLift Ω u (t₁ + s)) = u (t₁ + s)) :
    (∫ x in ((Ω ⊓ B : Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))),
        cutoffForcingLp Ω B hψ hMψ hψM hgradM hΔM
          (coulombPotentialOp hn Ω k (dirichletHeatLift Ω u (t₁ + s)))
          (dirichletHeatLift Ω u (t₁ + s)) x ^ 2 *
        backwardCaloricAt n T' lam x₀ x s) /
        weightedEnergy (Ω ⊓ B) T' lam x₀ z_shift s ≤
      (3 * k ^ 2 / hardyMuStar n) * weightedFrequency (Ω ⊓ B) T' lam x₀ z_shift s +
        (3 * (n : ℝ) * k ^ 2) / (4 * hardyMuStar n * (T' - s + lam)) +
        C_b * Real.exp (4 * k ^ 2) * (72 * G_bd ^ 2 + 3 * L_bd ^ 2) := by
  let Ω_B := Ω ⊓ B
  let t := t₁ + s
  let uV := dirichletHeatLift Ω u
  let f := cutoffForcingLp Ω B hψ hMψ hψM hgradM hΔM
    (coulombPotentialOp hn Ω k (uV t)) (uV t)
  have hsub : (Ω_B : Set (EuclideanSpace ℝ (Fin n))) ⊆
      (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
    SetLike.coe_subset_coe.mpr (inf_le_left : Ω ⊓ B ≤ Ω)
  have hmono := ae_mono (Measure.restrict_mono (μ := volume) hsub le_rfl)
  obtain ⟨hu_4k, hgrad_4k⟩ :=
    u_norm_and_grad_le_4k hn hT hT1 ht_lb ht_ub hu_norm hu_grad
  have hmu : 0 < hardyMuStar n := hardyMuStar_pos hn
  have hu0_pos : 0 < ‖u 0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu0)
  have hH_pos : 0 < weightedEnergy Ω_B T' lam x₀ z_shift s := by
    have hH := weightedEnergy_shift_lower x₀ hR hδ hC_b hs_pos hψ_one hz_ae hB_sub hback
    have hwt : 0 < C_b⁻¹ * Real.exp (-1 / h₀) * ‖u 0‖ ^ 2 *
        ((T' - s + lam) ^ (-(n : ℝ) / 2) *
          Real.exp (-((1 + δ) * R) ^ 2 / (4 * (T' - s + lam)))) :=
      mul_pos (mul_pos (mul_pos (inv_pos.mpr hC_b) (Real.exp_pos _)) hu0_pos)
        (mul_pos (Real.rpow_pos_of_pos hs_pos _) (Real.exp_pos _))
    exact hwt.trans_le hH
  have hG_bd_Ω : ∀ x, |backwardCaloricAt n T' lam x₀ x s| ≤ (T' - s + lam) ^ (-(n : ℝ) / 2) :=
    fun x ↦ (abs_of_pos (backwardCaloricAt_pos hs_pos x₀ x)).symm ▸
      backwardCaloricAt_le hs_pos x₀ x
  have hG_m : AEStronglyMeasurable (fun x ↦ backwardCaloricAt n T' lam x₀ x s)
      (volume.restrict (Ω_B : Set (EuclideanSpace ℝ (Fin n)))) :=
    (contDiff_backwardCaloricAt n T' lam x₀ s).continuous.aestronglyMeasurable
  have hi_f2 : Integrable (fun x ↦ (f x) ^ 2 * backwardCaloricAt n T' lam x₀ x s)
      (volume.restrict (Ω_B : Set (EuclideanSpace ℝ (Fin n)))) :=
    integrable_mul_mul_bounded (Lp.memLp f) (Lp.memLp f) hG_m
      (Real.rpow_nonneg hs_pos.le _) (fun x _ ↦ hG_bd_Ω x) |>.congr
      (.of_forall fun x ↦ by dsimp only; rw [sq])
  have hhardy := hardy_backwardCaloricAt_le hn hΩ_B hs_pos x₀ (zV_shift s)
  have hV_eq : TauCeti.W1p.value (zV_shift s : TauCeti.W1p volume Ω_B 2) = z_shift s := by
    simpa only [TauCeti.W1p0.valueL_apply] using hzV_eq
  rw [hV_eq] at hhardy
  have hi_hardy : Integrable (fun x ↦ (3 * k ^ 2) * ((z_shift s x) ^ 2 / ‖x‖ ^ 2) *
      backwardCaloricAt n T' lam x₀ x s)
      (volume.restrict (Ω_B : Set (EuclideanSpace ℝ (Fin n)))) := by
    have h1 := integrable_sq_div_norm_sub_sq_w1p0 (finrank_ge3 hn) Ω_B 0 (zV_shift s)
    have h2 : Integrable (fun x ↦ (z_shift s x) ^ 2 / ‖x‖ ^ 2)
        (volume.restrict (Ω_B : Set (EuclideanSpace ℝ (Fin n)))) := by
      refine h1.congr (.of_forall fun x ↦ ?_)
      simp [hV_eq, sub_zero]
    refine ((h2.const_mul (3 * k ^ 2)).const_mul ((T' - s + lam) ^ (-(n : ℝ) / 2))).mono'
      ((h2.aestronglyMeasurable.const_mul (3 * k ^ 2)).mul hG_m) (.of_forall fun x ↦ ?_)
    have hk3 : 0 ≤ 3 * k ^ 2 := mul_nonneg (by norm_num) (sq_nonneg k)
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hk3 (div_nonneg (sq_nonneg _)
      (sq_nonneg _))) (backwardCaloricAt_pos hs_pos x₀ x).le)]
    calc (3 * k ^ 2) * (z_shift s x ^ 2 / ‖x‖ ^ 2) * backwardCaloricAt n T' lam x₀ x s
        ≤ (3 * k ^ 2) * (z_shift s x ^ 2 / ‖x‖ ^ 2) * (T' - s + lam) ^ (-(n : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left (backwardCaloricAt_le hs_pos x₀ x) (by positivity)
      _ = (T' - s + lam) ^ (-(n : ℝ) / 2) * ((3 * k ^ 2) * (z_shift s x ^ 2 / ‖x‖ ^ 2)) := by
          ring
  let H := weightedEnergy Ω_B T' lam x₀ z_shift s
  let B_cut := C_b * Real.exp (-(7 / 2) / h₀) / ‖u 0‖ ^ 2 * H
  have hB_cut_nn : 0 ≤ B_cut := by positivity
  let ut := u t
  let gut := TauCeti.W1p.gradient (uV t : TauCeti.W1p volume Ω 2)
  have hi_u2 : Integrable (fun x ↦ (ut x) ^ 2)
      (volume.restrict (Ω_B : Set (EuclideanSpace ℝ (Fin n)))) :=
    (integrable_sq_on Ω ut).mono_measure (Measure.restrict_mono hsub le_rfl)
  have hi_g2 : Integrable (fun x ↦ ‖gut x‖ ^ 2)
      (volume.restrict (Ω_B : Set (EuclideanSpace ℝ (Fin n)))) :=
    ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable gut)).mp
      (Lp.memLp gut)).mono_measure (Measure.restrict_mono hsub le_rfl)
  let rem := fun x ↦ B_cut * (12 * G_bd ^ 2 * ‖gut x‖ ^ 2 + 3 * L_bd ^ 2 * (ut x) ^ 2)
  have hi_rem : Integrable rem (volume.restrict (Ω_B : Set (EuclideanSpace ℝ (Fin n)))) :=
    ((hi_g2.const_mul _).add (hi_u2.const_mul _)).const_mul _
  have huV_val : TauCeti.W1p.value (uV t : TauCeti.W1p volume Ω 2) = ut := by
    simpa only [TauCeti.W1p0.valueL_apply] using hu_val
  have hG_div : ∀ x, x ∉ ball x₀ ((1 + 3 * δ / 2) * R) →
      backwardCaloricAt n T' lam x₀ x s ≤ B_cut := by
    intro x hx
    have hG_x := annulus_backwardCaloricAt_div_le x₀ hR hδ hδ1 hC_b hh₀ hs_pos hs_ub
      hψ_one hz_ae hB_sub hback hx
    rw [show B_cut = C_b * Real.exp (-(7 / 2) / h₀) * H / ‖u 0‖ ^ 2 by dsimp [B_cut]; ring,
      le_div_iff₀ hu0_pos]
    exact hG_x
  have hae_le : (fun x ↦ (f x) ^ 2 * backwardCaloricAt n T' lam x₀ x s) ≤ᵐ[
      volume.restrict (Ω_B : Set (EuclideanSpace ℝ (Fin n)))]
      fun x ↦ (3 * k ^ 2) * ((z_shift s x) ^ 2 / ‖x‖ ^ 2) * backwardCaloricAt n T' lam x₀ x s +
        rem x := by
    filter_upwards [coeFn_cutoffForcingLp_ae Ω B hψ hMψ hψM hgradM hΔM
        (coulombPotentialOp hn Ω k (uV t)) (uV t),
      (coeFn_coulombPotentialOp_ae hn Ω k (uV t)).filter_mono hmono, hz_ae]
      with x hfx hcx hzx
    have hfx' : f x = ψ x * (k / ‖x‖ * ut x) - 2 * ⟪∇ ψ x, gut x⟫_ℝ - Δ ψ x * ut x := by
      rw [hfx, hcx, huV_val]
    have hcase : (∇ ψ x = 0 ∧ Δ ψ x = 0) ∨ backwardCaloricAt n T' lam x₀ x s ≤ B_cut := by
      by_cases hx : x ∈ ball x₀ ((1 + 3 * δ / 2) * R)
      · exact Or.inl (hψ_zero x hx)
      · exact Or.inr (hG_div x hx)
    exact forcing_sq_pt_le hB_cut_nn (backwardCaloricAt_pos hs_pos x₀ x).le
      (hψ_grad x) (hψ_lap x) hfx' hzx hcase
  have hi_sum : Integrable (fun x ↦
      (3 * k ^ 2) * ((z_shift s x) ^ 2 / ‖x‖ ^ 2) * backwardCaloricAt n T' lam x₀ x s + rem x)
      (volume.restrict (Ω_B : Set (EuclideanSpace ℝ (Fin n)))) := hi_hardy.add hi_rem
  have hint_le := integral_mono_ae hi_f2 hi_sum hae_le
  rw [integral_add hi_hardy hi_rem] at hint_le
  have hrem_int := forcing_sq_rem_int hsub (G_bd := G_bd) (L_bd := L_bd)
    hC_b hh₀ hh₀T hH_pos.le hu0 gut hu_4k hgrad_4k
  have hhardy_int : ∫ x in (Ω_B : Set (EuclideanSpace ℝ (Fin n))),
        (3 * k ^ 2) * ((z_shift s x) ^ 2 / ‖x‖ ^ 2) * backwardCaloricAt n T' lam x₀ x s ≤
      (3 * k ^ 2 / hardyMuStar n) * weightedDirichlet Ω_B T' lam x₀ z_shift s +
        (3 * (n : ℝ) * k ^ 2) / (4 * hardyMuStar n * (T' - s + lam)) * H := by
    have heq1 : ∫ x in (Ω_B : Set (EuclideanSpace ℝ (Fin n))),
          (3 * k ^ 2) * ((z_shift s x) ^ 2 / ‖x‖ ^ 2) * backwardCaloricAt n T' lam x₀ x s =
        (3 * k ^ 2 / hardyMuStar n) * (hardyMuStar n * ∫ x in
            (Ω_B : Set (EuclideanSpace ℝ (Fin n))),
          ((z_shift s x) ^ 2 / ‖x‖ ^ 2) * backwardCaloricAt n T' lam x₀ x s) := by
      rw [← integral_const_mul, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only
      field_simp [hmu.ne']
    have heq2 : ∫ x in (Ω_B : Set (EuclideanSpace ℝ (Fin n))),
          ‖TauCeti.W1p.gradient (zV_shift s : TauCeti.W1p volume Ω_B 2) x‖ ^ 2 *
            backwardCaloricAt n T' lam x₀ x s =
        weightedDirichlet Ω_B T' lam x₀ z_shift s :=
      (weightedDirichlet_eq_integral_of_valueL_eq (Ω := Ω_B) x₀ hzV_eq).symm
    have heq3 : ∫ x in (Ω_B : Set (EuclideanSpace ℝ (Fin n))),
          (z_shift s x) ^ 2 * backwardCaloricAt n T' lam x₀ x s = H :=
      (weightedEnergy_def Ω_B T' lam x₀ z_shift s).symm
    rw [heq2, heq3] at hhardy
    have hmul := mul_le_mul_of_nonneg_left hhardy (by positivity : 0 ≤ 3 * k ^ 2 / hardyMuStar n)
    rw [heq1]
    calc _ ≤ (3 * k ^ 2 / hardyMuStar n) *
          (weightedDirichlet Ω_B T' lam x₀ z_shift s +
            ((n : ℝ) / (4 * (T' - s + lam))) * H) := hmul
      _ = (3 * k ^ 2 / hardyMuStar n) * weightedDirichlet Ω_B T' lam x₀ z_shift s +
          (3 * (n : ℝ) * k ^ 2) / (4 * hardyMuStar n * (T' - s + lam)) * H := by
          field_simp [hmu.ne', hs_pos.ne']
  have hsum := hint_le.trans (add_le_add hhardy_int hrem_int)
  rw [div_le_iff₀ hH_pos, weightedFrequency_def]
  change _ ≤ ((3 * k ^ 2 / hardyMuStar n) * (weightedDirichlet Ω_B T' lam x₀ z_shift s / H) +
    (3 * (n : ℝ) * k ^ 2) / (4 * hardyMuStar n * (T' - s + lam)) +
    C_b * Real.exp (4 * k ^ 2) * (72 * G_bd ^ 2 + 3 * L_bd ^ 2)) * H
  calc _ ≤ (3 * k ^ 2 / hardyMuStar n) * weightedDirichlet Ω_B T' lam x₀ z_shift s +
        (3 * (n : ℝ) * k ^ 2) / (4 * hardyMuStar n * (T' - s + lam)) * H +
        C_b * Real.exp (4 * k ^ 2) * (72 * G_bd ^ 2 + 3 * L_bd ^ 2) * H := hsum
    _ = ((3 * k ^ 2 / hardyMuStar n) * (weightedDirichlet Ω_B T' lam x₀ z_shift s / H) +
        (3 * (n : ℝ) * k ^ 2) / (4 * hardyMuStar n * (T' - s + lam)) +
        C_b * Real.exp (4 * k ^ 2) * (72 * G_bd ^ 2 + 3 * L_bd ^ 2)) * H := by
      rw [add_mul, add_mul, mul_assoc (3 * k ^ 2 / hardyMuStar n), div_mul_cancel₀ _ hH_pos.ne']

end ForcingAndEnergyBounds

end Papers.arxiv_1707_07744

end
