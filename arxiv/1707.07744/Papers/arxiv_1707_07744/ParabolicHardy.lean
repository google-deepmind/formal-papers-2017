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
public import PaperLib.Analysis.PDE.DirichletHeatCutoff
public import PaperLib.Analysis.Sobolev.ImprovedHardy

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Parabolic Hardy Inequalities, Gaussian Integration by Parts, and Ball-Complement Estimates

Formalizes Subsection 2.2 (`Lemma 2`, `Lemma 3`, `Remark 1`), Gaussian integration by parts
`Eq. (2.11)`, and the Phung–Wang ball-complement Gaussian inequality `Eq. (2.16)` for Can Zhang's
*Quantitative unique continuation for the heat equation with Coulomb potentials*
(`arXiv:1707.07744v1`) on `EuclideanSpace ℝ (Fin n)` (`3 ≤ n`).
-/

public section

noncomputable section

namespace Papers.arxiv_1707_07744

open Bornology Filter InnerProductSpace Laplacian MeasureTheory Metric Set TauCeti
  TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal Topology

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

private lemma finrank_ge3 {n : ℕ} (hn : 3 ≤ n) :
    3 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
  simpa [finrank_euclideanSpace_fin] using hn

/-! ### Gaussian Weight, Integrability Helpers, and `W^{1,2}_0(\Omega)` Multiplier -/

section GaussianWeight

/-- The Gaussian spatial weight `x ↦ exp (-‖x - x₀‖ ^ 2 / (4 * lam))`. -/
def gaussianSqWeight {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n)) (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ := Real.exp (-‖x - x₀‖ ^ 2 / (4 * lam))

/-- Definitional unfolding of `gaussianSqWeight`. -/
theorem gaussianSqWeight_def {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n)) (lam : ℝ) :
    gaussianSqWeight x₀ lam = fun x ↦ Real.exp (-‖x - x₀‖ ^ 2 / (4 * lam)) := by
  funext x; rw [gaussianSqWeight]

/-- Pointwise evaluation of `gaussianSqWeight`. -/
@[simp] theorem gaussianSqWeight_apply {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n)) (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    gaussianSqWeight x₀ lam x = Real.exp (-‖x - x₀‖ ^ 2 / (4 * lam)) := by rw [gaussianSqWeight]

/-- Strict positivity of `gaussianSqWeight`. -/
theorem gaussianSqWeight_pos {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n)) (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : 0 < gaussianSqWeight x₀ lam x := Real.exp_pos _

/-- Nonnegativity of `gaussianSqWeight`. -/
theorem gaussianSqWeight_nonneg {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n)) (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ gaussianSqWeight x₀ lam x :=
  (gaussianSqWeight_pos x₀ lam x).le

private lemma gaussianExp_le_one {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n)) {c : ℝ} (hc : 0 ≤ c)
    (x : EuclideanSpace ℝ (Fin n)) : Real.exp (-‖x - x₀‖ ^ 2 / c) ≤ 1 :=
  Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) hc)

/-- Upper bound `gaussianSqWeight x₀ lam x ≤ 1` for `0 ≤ lam`. -/
theorem gaussianSqWeight_le_one {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n)) {lam : ℝ}
    (hlam : 0 ≤ lam) (x : EuclideanSpace ℝ (Fin n)) : gaussianSqWeight x₀ lam x ≤ 1 :=
  gaussianSqWeight_apply x₀ lam x ▸ gaussianExp_le_one x₀ (by positivity) x

private lemma contDiff_gaussianExp {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    ContDiff ℝ ∞ (fun x ↦ Real.exp (-‖x - x₀‖ ^ 2 / c)) :=
  Real.contDiff_exp.comp
    ((((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).neg).div_const c)

/-- Smoothness of `gaussianSqWeight`. -/
theorem contDiff_gaussianSqWeight {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n)) (lam : ℝ) :
    ContDiff ℝ ∞ (gaussianSqWeight x₀ lam) :=
  gaussianSqWeight_def x₀ lam ▸ contDiff_gaussianExp x₀ (4 * lam)

/-- Continuity of `gaussianSqWeight`. -/
theorem continuous_gaussianSqWeight {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n)) (lam : ℝ) :
    Continuous (gaussianSqWeight x₀ lam) := (contDiff_gaussianSqWeight x₀ lam).continuous

private lemma integrable_mul_gaussian_of {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (x₀ : EuclideanSpace ℝ (Fin n)) {lam : ℝ} (hlam : 0 ≤ lam)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : Integrable g (volume.restrict (Ω : Set _)))
    (hg0 : ∀ x, 0 ≤ g x) :
    Integrable (fun x ↦ g x * Real.exp (-‖x - x₀‖ ^ 2 / (4 * lam)))
      (volume.restrict (Ω : Set _)) := by
  refine hg.mono' (hg.aestronglyMeasurable.mul
    (contDiff_gaussianExp x₀ (4 * lam)).continuous.aestronglyMeasurable) (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (hg0 x) (Real.exp_pos _).le)]
  exact mul_le_of_le_one_right (hg0 x) (gaussianExp_le_one x₀ (by positivity) x)

/-- Integrability of `(f x) ^ 2 * exp (-‖x - x₀‖ ^ 2 / (4 * lam))` on `Ω` for `f ∈ L²(Ω)`. -/
theorem integrable_sq_mul_gaussian {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (x₀ : EuclideanSpace ℝ (Fin n)) {lam : ℝ} (hlam : 0 ≤ lam)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    Integrable (fun x ↦ (f x) ^ 2 * Real.exp (-‖x - x₀‖ ^ 2 / (4 * lam)))
      (volume.restrict (Ω : Set _)) :=
  integrable_mul_gaussian_of x₀ hlam (by simpa [Real.norm_eq_abs, sq_abs] using
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f))
    (fun _ ↦ sq_nonneg _)

/-- Integrability of `‖∇φ x‖ ^ 2 * exp (-‖x - x₀‖ ^ 2 / (4 * lam))` on `Ω` for `φ ∈ W^{1,2}_0`. -/
theorem integrable_norm_gradient_sq_mul_gaussian {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (x₀ : EuclideanSpace ℝ (Fin n))
    {lam : ℝ} (hlam : 0 ≤ lam) (φ : W1p0 volume Ω 2) :
    Integrable (fun x ↦ ‖W1p.gradient (φ : W1p volume Ω 2) x‖ ^ 2 *
        Real.exp (-‖x - x₀‖ ^ 2 / (4 * lam))) (volume.restrict (Ω : Set _)) :=
  integrable_mul_gaussian_of x₀ hlam ((memLp_two_iff_integrable_sq_norm
    (Lp.aestronglyMeasurable (W1p.gradient (φ : W1p volume Ω 2)))).mp (Lp.memLp _))
    (fun _ ↦ sq_nonneg _)

private def domainRadiusBound {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (x₀ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  max (Classical.choose (hΩ.subset_closedBall x₀)) 0

private lemma norm_sub_le_domainRadiusBound {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (x₀ : EuclideanSpace ℝ (Fin n))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ (Ω : Set _)) : ‖x - x₀‖ ≤ domainRadiusBound hΩ x₀ :=
  (dist_eq_norm x x₀ ▸ mem_closedBall.mp
    ((Classical.choose_spec (hΩ.subset_closedBall x₀)) hx)).trans (le_max_left _ 0)

/-- Integrability of `‖x - x₀‖ ^ 2 * φ(x) ^ 2 * exp (-‖x - x₀‖ ^ 2 / (4 * lam))` on bounded `Ω`. -/
theorem integrable_norm_sub_sq_mul_sq_mul_gaussian {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (x₀ : EuclideanSpace ℝ (Fin n)) {lam : ℝ} (hlam : 0 ≤ lam) (φ : W1p0 volume Ω 2) :
    Integrable (fun x ↦ ‖x - x₀‖ ^ 2 * W1p.value (φ : W1p volume Ω 2) x ^ 2 *
        Real.exp (-‖x - x₀‖ ^ 2 / (4 * lam))) (volume.restrict (Ω : Set _)) := by
  refine ((integrable_sq_mul_gaussian x₀ hlam (W1p.value (φ : W1p volume Ω 2))).const_mul
    (domainRadiusBound hΩ x₀ ^ 2)).mono' ((((continuous_id.sub
      continuous_const).norm.pow 2).aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable _).pow 2)).mul
      (contDiff_gaussianExp x₀ (4 * lam)).continuous.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
  rw [Real.norm_of_nonneg (by positivity), mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_domainRadiusBound hΩ x₀ hx) 2) (by positivity)

private lemma integrable_value_inner_gradient_mul_gaussian {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (x₀ : EuclideanSpace ℝ (Fin n)) {lam : ℝ} (hlam : 0 ≤ lam) (φ : W1p0 volume Ω 2) :
    Integrable (fun x ↦ W1p.value (φ : W1p volume Ω 2) x *
        ⟪W1p.gradient (φ : W1p volume Ω 2) x, x - x₀⟫_ℝ * Real.exp (-‖x - x₀‖ ^ 2 / (4 * lam)))
      (volume.restrict (Ω : Set _)) := by
  have hvg := (Lp.memLp (W1p.value (φ : W1p volume Ω 2))).norm.integrable_mul
    (Lp.memLp (W1p.gradient (φ : W1p volume Ω 2))).norm
  refine (hvg.const_mul (domainRadiusBound hΩ x₀)).mono' (((Lp.aestronglyMeasurable _).mul
    ((Lp.aestronglyMeasurable _).inner (continuous_id.sub
      continuous_const).aestronglyMeasurable)).mul
      (contDiff_gaussianExp x₀ (4 * lam)).continuous.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), Pi.mul_apply,
    ← Real.norm_eq_abs (W1p.value (φ : W1p volume Ω 2) x)]
  refine (mul_le_of_le_one_right (by positivity)
    (gaussianExp_le_one x₀ (by positivity) x)).trans ?_
  exact (mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
    (norm_sub_le_domainRadiusBound hΩ x₀ hx) (norm_nonneg _))) (norm_nonneg _)).trans_eq (by ring)

private lemma integrable_sq_div_norm_sq_mul_gaussian {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (x₀ : EuclideanSpace ℝ (Fin n))
    {lam : ℝ} (hlam : 0 ≤ lam) (φ : W1p0 volume Ω 2) :
    Integrable (fun x ↦ W1p.value (φ : W1p volume Ω 2) x ^ 2 / ‖x‖ ^ 2 *
        Real.exp (-‖x - x₀‖ ^ 2 / (4 * lam))) (volume.restrict (Ω : Set _)) := by
  have h := integrable_sq_div_norm_sub_sq_w1p0 (finrank_ge3 hn) Ω 0 φ
  rw [show (fun x ↦ W1p.value (φ : W1p volume Ω 2) x ^ 2 / ‖x - 0‖ ^ 2) =
      (fun x ↦ W1p.value (φ : W1p volume Ω 2) x ^ 2 / ‖x‖ ^ 2) from
      funext fun x ↦ by rw [sub_zero]] at h
  exact integrable_mul_gaussian_of x₀ hlam h (fun _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _))

private lemma integrable_sq_div_rpow_norm_mul_gaussian {n : ℕ} (hn : 3 ≤ n)
    {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 2) {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (x₀ : EuclideanSpace ℝ (Fin n)) {lam : ℝ} (hlam : 0 ≤ lam) (φ : W1p0 volume Ω 2) :
    Integrable (fun x ↦ W1p.value (φ : W1p volume Ω 2) x ^ 2 / ‖x‖ ^ γ *
        Real.exp (-‖x - x₀‖ ^ 2 / (4 * lam))) (volume.restrict (Ω : Set _)) := by
  have h := integrable_sq_div_rpow_norm_sub_w1p0 (finrank_ge3 hn) hγ Ω 0 φ
  rw [show (fun x ↦ W1p.value (φ : W1p volume Ω 2) x ^ 2 / ‖x - 0‖ ^ γ) =
      (fun x ↦ W1p.value (φ : W1p volume Ω 2) x ^ 2 / ‖x‖ ^ γ) from
      funext fun x ↦ by rw [sub_zero]] at h
  exact integrable_mul_gaussian_of x₀ hlam h
    (fun _ ↦ div_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))

private lemma hasGradientAt_gaussianExp {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n))
    {c : ℝ} (hc : c ≠ 0) (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fun y ↦ Real.exp (-‖y - x₀‖ ^ 2 / c))
      ((-(2 / c) * Real.exp (-‖x - x₀‖ ^ 2 / c)) • (x - x₀)) x := by
  have ha : HasDerivAt (fun r ↦ -r / c) (-(1 / c)) (‖x - x₀‖ ^ 2) := by
    have hm := (hasDerivAt_id (‖x - x₀‖ ^ 2)).neg.div_const c
    exact (hm.congr_of_eventuallyEq (.of_forall fun r ↦ by
      simp only [Pi.neg_apply, id_eq, neg_div])).congr_deriv (by ring)
  have hcomp : HasGradientAt (fun y ↦ Real.exp (-‖y - x₀‖ ^ 2 / c))
      ((Real.exp (-‖x - x₀‖ ^ 2 / c) * -(1 / c)) • ((2 : ℝ) • (x - x₀))) x :=
    ha.exp.comp_hasGradientAt (g := fun y ↦ ‖y - x₀‖ ^ 2) (hasGradientAt_norm_sq_sub x₀ x)
  rwa [smul_smul, show Real.exp (-‖x - x₀‖ ^ 2 / c) * -(1 / c) * 2 =
    -(2 / c) * Real.exp (-‖x - x₀‖ ^ 2 / c) by field_simp [hc]] at hcomp

private def gaussianHalfBound {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (x₀ : EuclideanSpace ℝ (Fin n))
    (lam : ℝ) : ℝ := max 1 (domainRadiusBound hΩ x₀ / (4 * lam))

private lemma gaussianHalf_abs_le {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (x₀ : EuclideanSpace ℝ (Fin n))
    {lam : ℝ} (hlam : 0 < lam) (x : EuclideanSpace ℝ (Fin n)) (_ : x ∈ Ω) :
    |Real.exp (-‖x - x₀‖ ^ 2 / (8 * lam))| ≤ gaussianHalfBound hΩ x₀ lam :=
  (abs_of_pos (Real.exp_pos _)).symm ▸
    (gaussianExp_le_one x₀ (by positivity) x).trans (le_max_left _ _)

private lemma gaussianHalf_grad_le {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (x₀ : EuclideanSpace ℝ (Fin n))
    {lam : ℝ} (hlam : 0 < lam) (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ Ω) :
    ‖∇ (fun y ↦ Real.exp (-‖y - x₀‖ ^ 2 / (8 * lam))) x‖ ≤ gaussianHalfBound hΩ x₀ lam := by
  rw [(hasGradientAt_gaussianExp x₀ (by positivity) x).gradient, norm_smul, Real.norm_eq_abs,
    abs_mul, abs_neg, abs_of_pos (by positivity), abs_of_pos (Real.exp_pos _)]
  refine (le_trans ?_ (le_max_right _ _))
  rw [← show 2 / (8 * lam) * 1 * domainRadiusBound hΩ x₀ = domainRadiusBound hΩ x₀ / (4 * lam)
    by field_simp [hlam.ne']; ring]
  gcongr; exacts [gaussianExp_le_one x₀ (by positivity) x, norm_sub_le_domainRadiusBound hΩ x₀ hx]

/-- Continuous linear Gaussian weight multiplier `φ ↦ exp (-‖x - x₀‖ ^ 2 / (8 * lam)) * φ`
preserving `TauCeti.W1p0 volume Ω 2` on bounded open sets `Ω`. -/
def w1p0GaussianMulL {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (x₀ : EuclideanSpace ℝ (Fin n))
    {lam : ℝ} (hlam : 0 < lam) : W1p0 volume Ω 2 →L[ℝ] W1p0 volume Ω 2 :=
  w1p0ContDiffSMulL Ω 2 (fun x ↦ Real.exp (-‖x - x₀‖ ^ 2 / (8 * lam)))
    (contDiff_gaussianExp x₀ (8 * lam)) (le_max_of_le_left zero_le_one)
    (gaussianHalf_abs_le hΩ x₀ hlam) (gaussianHalf_grad_le hΩ x₀ hlam)

/-- Almost-everywhere value of `w1p0GaussianMulL`. -/
theorem value_w1p0GaussianMulL_ae {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (x₀ : EuclideanSpace ℝ (Fin n))
    {lam : ℝ} (hlam : 0 < lam) (φ : W1p0 volume Ω 2) :
    ∀ᵐ x ∂volume.restrict (Ω : Set _),
      W1p.value (w1p0GaussianMulL Ω hΩ x₀ hlam φ : W1p volume Ω 2) x =
        Real.exp (-‖x - x₀‖ ^ 2 / (8 * lam)) * W1p.value (φ : W1p volume Ω 2) x :=
  value_w1p0ContDiffSMulL_ae Ω 2 _ (contDiff_gaussianExp x₀ (8 * lam))
    (le_max_of_le_left zero_le_one) (gaussianHalf_abs_le hΩ x₀ hlam)
    (gaussianHalf_grad_le hΩ x₀ hlam) φ

/-- Almost-everywhere weak gradient of `w1p0GaussianMulL`. -/
theorem gradient_w1p0GaussianMulL_ae {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (x₀ : EuclideanSpace ℝ (Fin n))
    {lam : ℝ} (hlam : 0 < lam) (φ : W1p0 volume Ω 2) :
    ∀ᵐ x ∂volume.restrict (Ω : Set _),
      W1p.gradient (w1p0GaussianMulL Ω hΩ x₀ hlam φ : W1p volume Ω 2) x =
        Real.exp (-‖x - x₀‖ ^ 2 / (8 * lam)) • W1p.gradient (φ : W1p volume Ω 2) x -
          (1 / (4 * lam) * Real.exp (-‖x - x₀‖ ^ 2 / (8 * lam)) *
            W1p.value (φ : W1p volume Ω 2) x) • (x - x₀) := by
  filter_upwards [gradient_w1p0ContDiffSMulL_ae Ω 2 _ (contDiff_gaussianExp x₀ (8 * lam))
    (le_max_of_le_left zero_le_one) (gaussianHalf_abs_le hΩ x₀ hlam)
    (gaussianHalf_grad_le hΩ x₀ hlam) φ] with x hx
  change W1p.gradient (w1p0GaussianMulL Ω hΩ x₀ hlam φ : W1p volume Ω 2) x = _ at hx
  rw [hx, (hasGradientAt_gaussianExp x₀ (by positivity) x).gradient, smul_smul,
    show W1p.value (φ : W1p volume Ω 2) x *
        (-(2 / (8 * lam)) * Real.exp (-‖x - x₀‖ ^ 2 / (8 * lam))) =
      -(1 / (4 * lam) * Real.exp (-‖x - x₀‖ ^ 2 / (8 * lam)) *
        W1p.value (φ : W1p volume Ω 2) x) by ring,
    neg_smul, ← sub_eq_add_neg]

private lemma gaussian_half_sq (r lam : ℝ) :
    Real.exp (-r / (8 * lam)) ^ 2 = Real.exp (-r / (4 * lam)) := by
  rw [sq, ← Real.exp_add]; congr 1
  by_cases h : lam = 0 <;> [simp [h]; (field_simp [h]; ring)]

/-- Almost-everywhere squared norm of the weak gradient of `w1p0GaussianMulL`. -/
theorem norm_gradient_w1p0GaussianMulL_sq_ae {n : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (x₀ : EuclideanSpace ℝ (Fin n)) {lam : ℝ} (hlam : 0 < lam) (φ : W1p0 volume Ω 2) :
    ∀ᵐ x ∂volume.restrict (Ω : Set _),
      ‖W1p.gradient (w1p0GaussianMulL Ω hΩ x₀ hlam φ : W1p volume Ω 2) x‖ ^ 2 =
        ‖W1p.gradient (φ : W1p volume Ω 2) x‖ ^ 2 * Real.exp (-‖x - x₀‖ ^ 2 / (4 * lam)) +
          (1 / (16 * lam ^ 2)) * ‖x - x₀‖ ^ 2 * W1p.value (φ : W1p volume Ω 2) x ^ 2 *
            Real.exp (-‖x - x₀‖ ^ 2 / (4 * lam)) -
          (1 / (2 * lam)) * (W1p.value (φ : W1p volume Ω 2) x *
            ⟪W1p.gradient (φ : W1p volume Ω 2) x, x - x₀⟫_ℝ *
            Real.exp (-‖x - x₀‖ ^ 2 / (4 * lam))) := by
  filter_upwards [gradient_w1p0GaussianMulL_ae Ω hΩ x₀ hlam φ] with x hx
  have hsq := gaussian_half_sq (‖x - x₀‖ ^ 2) lam; rw [hx]
  generalize W1p.value (φ : W1p volume Ω 2) x = v
  generalize W1p.gradient (φ : W1p volume Ω 2) x = g
  generalize Real.exp (-‖x - x₀‖ ^ 2 / (8 * lam)) = e at hsq ⊢
  rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    real_inner_smul_left, real_inner_smul_right, ← hsq]
  simp only [mul_pow, sq_abs]; ring

private lemma integral_value_w1p0GaussianMulL_sq {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (x₀ : EuclideanSpace ℝ (Fin n)) {lam : ℝ} (hlam : 0 < lam) (φ : W1p0 volume Ω 2) :
    ∫ x in (Ω : Set _), W1p.value (w1p0GaussianMulL Ω hΩ x₀ hlam φ : W1p volume Ω 2) x ^ 2 =
      ∫ x in (Ω : Set _),
        W1p.value (φ : W1p volume Ω 2) x ^ 2 * Real.exp (-‖x - x₀‖ ^ 2 / (4 * lam)) :=
  integral_congr_ae <| (value_w1p0GaussianMulL_ae Ω hΩ x₀ hlam φ).mono fun _ hx ↦ by
    dsimp only; rw [hx, mul_pow, gaussian_half_sq]; ring

private lemma integral_value_w1p0GaussianMulL_sq_div_sq {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (x₀ : EuclideanSpace ℝ (Fin n)) {lam : ℝ} (hlam : 0 < lam) (φ : W1p0 volume Ω 2) :
    ∫ x in (Ω : Set _),
        W1p.value (w1p0GaussianMulL Ω hΩ x₀ hlam φ : W1p volume Ω 2) x ^ 2 / ‖x - 0‖ ^ 2 =
      ∫ x in (Ω : Set _), (W1p.value (φ : W1p volume Ω 2) x ^ 2 / ‖x‖ ^ 2) *
        Real.exp (-‖x - x₀‖ ^ 2 / (4 * lam)) :=
  integral_congr_ae <| (value_w1p0GaussianMulL_ae Ω hΩ x₀ hlam φ).mono fun _ hx ↦ by
    dsimp only; rw [hx, sub_zero, mul_pow, gaussian_half_sq]; ring

private lemma integral_value_w1p0GaussianMulL_sq_div_rpow {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (x₀ : EuclideanSpace ℝ (Fin n)) {lam : ℝ} (hlam : 0 < lam) (φ : W1p0 volume Ω 2) (γ : ℝ) :
    ∫ x in (Ω : Set _),
        W1p.value (w1p0GaussianMulL Ω hΩ x₀ hlam φ : W1p volume Ω 2) x ^ 2 / ‖x - 0‖ ^ γ =
      ∫ x in (Ω : Set _), (W1p.value (φ : W1p volume Ω 2) x ^ 2 / ‖x‖ ^ γ) *
        Real.exp (-‖x - x₀‖ ^ 2 / (4 * lam)) :=
  integral_congr_ae <| (value_w1p0GaussianMulL_ae Ω hΩ x₀ hlam φ).mono fun _ hx ↦ by
    dsimp only; rw [hx, sub_zero, mul_pow, gaussian_half_sq]; ring

end GaussianWeight

/-! ### Gaussian Integration by Parts (`Eq. (2.11)`) -/

section GaussianIBP

/-- **Gaussian integration by parts (`Eq. (2.11)`)** on `W^{1,2}_0(\Omega)`:
`∫_Ω φ ⟪∇φ, x - x₀⟫ exp(-‖x - x₀‖²/(4λ)) = -(1/2) ∫_Ω (n - ‖x - x₀‖²/(2λ)) φ² exp(...)`. -/
theorem integral_gaussian_ibp_w1p0 {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (x₀ : EuclideanSpace ℝ (Fin n)) {lam : ℝ} (hlam : 0 < lam) (φ : W1p0 volume Ω 2) :
    ∫ x in (Ω : Set _), W1p.value (φ : W1p volume Ω 2) x *
        ⟪W1p.gradient (φ : W1p volume Ω 2) x, x - x₀⟫_ℝ * Real.exp (-‖x - x₀‖ ^ 2 / (4 * lam)) =
      -(1 / 2 : ℝ) * ∫ x in (Ω : Set _), ((n : ℝ) - ‖x - x₀‖ ^ 2 / (2 * lam)) *
        W1p.value (φ : W1p volume Ω 2) x ^ 2 * Real.exp (-‖x - x₀‖ ^ 2 / (4 * lam)) := by
  let ρ : ℝ → ℝ := fun r ↦ (-2 * lam) * Real.exp (-r / (4 * lam))
  let η : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ρ (‖x - x₀‖ ^ 2)
  have hη_cd : ContDiff ℝ 2 η :=
    (contDiff_const.mul (contDiff_gaussianExp x₀ (4 * lam))).of_le (by simp)
  have hρ_cd : ContDiff ℝ 2 ρ := contDiff_const.mul (contDiff_id.neg.div_const (4 * lam)).exp
  have ha : ∀ r, HasDerivAt (fun u ↦ -u / (4 * lam)) (-(1 / (4 * lam))) r := fun r ↦
    ((hasDerivAt_id r).neg.div_const (4 * lam)).congr_deriv (by rw [neg_div, one_div])
  have hρ1d : ∀ r, HasDerivAt ρ ((1 / 2 : ℝ) * Real.exp (-r / (4 * lam))) r := fun r ↦
    ((ha r).exp.const_mul (-2 * lam)).congr_deriv (by field_simp [hlam.ne']; ring)
  have hρ1 : deriv ρ = fun u ↦ (1 / 2 : ℝ) * Real.exp (-u / (4 * lam)) :=
    funext fun r ↦ (hρ1d r).deriv
  have hρ2 : ∀ r, deriv (deriv ρ) r = -(1 / (8 * lam)) * Real.exp (-r / (4 * lam)) := fun r ↦ by
    rw [hρ1]; exact ((ha r).exp.const_mul (1 / 2 : ℝ)).deriv.trans (by field_simp [hlam.ne']; ring)
  have hη_grad : ∀ x, ∇ η x = Real.exp (-‖x - x₀‖ ^ 2 / (4 * lam)) • (x - x₀) := fun x ↦ by
    have hg : HasGradientAt η (((1 / 2 : ℝ) * Real.exp (-‖x - x₀‖ ^ 2 / (4 * lam))) •
        ((2 : ℝ) • (x - x₀))) x :=
      (hρ1d (‖x - x₀‖ ^ 2)).comp_hasGradientAt (g := fun y ↦ ‖y - x₀‖ ^ 2)
        (hasGradientAt_norm_sq_sub x₀ x)
    rw [hg.gradient, smul_smul, show (1 / 2 : ℝ) * Real.exp (-‖x - x₀‖ ^ 2 / (4 * lam)) * 2 =
      Real.exp (-‖x - x₀‖ ^ 2 / (4 * lam)) by ring]
  have hη_lap : ∀ x, Δ η x =
      ((n : ℝ) - ‖x - x₀‖ ^ 2 / (2 * lam)) * Real.exp (-‖x - x₀‖ ^ 2 / (4 * lam)) := fun x ↦ by
    rw [show η = fun y ↦ (fun z : EuclideanSpace ℝ (Fin n) ↦ ρ (‖z‖ ^ 2)) (y + (-x₀)) from
        funext fun y ↦ by simp [η, sub_eq_add_neg],
      laplacian_comp_add_right (fun z : EuclideanSpace ℝ (Fin n) ↦ ρ (‖z‖ ^ 2)) (-x₀)]
    dsimp only
    rw [hρ_cd.laplacian_comp_norm_sq (x + (-x₀)), hρ2, hρ1, finrank_euclideanSpace_fin,
      ← sub_eq_add_neg]
    field_simp [hlam.ne']; ring
  let R := domainRadiusBound hΩ x₀
  have hgradM : ∀ x ∈ (Ω : Set _), ‖∇ η x‖ ≤ max R ((n : ℝ) + R ^ 2 / (2 * lam)) := fun x hx ↦ by
    rw [hη_grad x, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (gaussianExp_le_one x₀ (by positivity) x)).trans
      ((norm_sub_le_domainRadiusBound hΩ x₀ hx).trans (le_max_left _ _))
  have hΔM : ∀ x ∈ (Ω : Set _), |Δ η x| ≤ max R ((n : ℝ) + R ^ 2 / (2 * lam)) := fun x hx ↦ by
    rw [hη_lap x, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hab : |(n : ℝ) - ‖x - x₀‖ ^ 2 / (2 * lam)| ≤ (n : ℝ) + R ^ 2 / (2 * lam) :=
      (abs_sub _ _).trans (by
        rw [abs_of_nonneg (Nat.cast_nonneg n), abs_of_nonneg (by positivity)]
        gcongr; exact norm_sub_le_domainRadiusBound hΩ x₀ hx)
    exact (mul_le_of_le_one_right (abs_nonneg _)
      (gaussianExp_le_one x₀ (by positivity) x)).trans (hab.trans (le_max_right _ _))
  have hibp := integral_ibp_w1p0_sq φ hη_cd (le_max_of_le_left (le_max_right _ 0)) hgradM hΔM
  rwa [show (∫ x in (Ω : Set _), W1p.value (φ : W1p volume Ω 2) x *
        ⟪W1p.gradient (φ : W1p volume Ω 2) x, ∇ η x⟫_ℝ) = ∫ x in (Ω : Set _),
        W1p.value (φ : W1p volume Ω 2) x * ⟪W1p.gradient (φ : W1p volume Ω 2) x, x - x₀⟫_ℝ *
          Real.exp (-‖x - x₀‖ ^ 2 / (4 * lam)) from
      integral_congr_ae (.of_forall fun x ↦ by
        dsimp only; rw [hη_grad x, real_inner_smul_right]; ring),
    show (∫ x in (Ω : Set _), W1p.value (φ : W1p volume Ω 2) x ^ 2 * Δ η x) =
        ∫ x in (Ω : Set _), ((n : ℝ) - ‖x - x₀‖ ^ 2 / (2 * lam)) *
          W1p.value (φ : W1p volume Ω 2) x ^ 2 * Real.exp (-‖x - x₀‖ ^ 2 / (4 * lam)) from
      integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [hη_lap x]; ring)] at hibp

private lemma ibp_combine {n lam I₀ I₁ I₂ I₃ I_ibp J : ℝ}
    (h1 : I₀ = (I₁ + (1 / (16 * lam ^ 2)) * I₂) - (1 / (2 * lam)) * I_ibp)
    (h2 : I_ibp = -(1 / 2 : ℝ) * J) (h3 : J = n * I₃ - (1 / (2 * lam)) * I₂) :
    I₀ = I₁ - (1 / (16 * lam ^ 2)) * I₂ + (n / (4 * lam)) * I₃ := by subst h1 h2 h3; ring
private lemma integral_norm_gradient_w1p0GaussianMulL_sq {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (x₀ : EuclideanSpace ℝ (Fin n)) {lam : ℝ} (hlam : 0 < lam) (φ : W1p0 volume Ω 2) :
    ∫ x in (Ω : Set _), ‖W1p.gradient (w1p0GaussianMulL Ω hΩ x₀ hlam φ : W1p volume Ω 2) x‖ ^ 2 =
      (∫ x in (Ω : Set _), ‖W1p.gradient (φ : W1p volume Ω 2) x‖ ^ 2 *
          Real.exp (-‖x - x₀‖ ^ 2 / (4 * lam))) -
        (1 / (16 * lam ^ 2)) * (∫ x in (Ω : Set _), ‖x - x₀‖ ^ 2 *
          W1p.value (φ : W1p volume Ω 2) x ^ 2 * Real.exp (-‖x - x₀‖ ^ 2 / (4 * lam))) +
        ((n : ℝ) / (4 * lam)) * ∫ x in (Ω : Set _),
          W1p.value (φ : W1p volume Ω 2) x ^ 2 * Real.exp (-‖x - x₀‖ ^ 2 / (4 * lam)) := by
  have hi1 := integrable_norm_gradient_sq_mul_gaussian x₀ hlam.le φ
  have hir := integrable_norm_sub_sq_mul_sq_mul_gaussian hΩ x₀ hlam.le φ
  have hi2 : Integrable (fun x ↦ (1 / (16 * lam ^ 2)) * ‖x - x₀‖ ^ 2 *
      W1p.value (φ : W1p volume Ω 2) x ^ 2 * Real.exp (-‖x - x₀‖ ^ 2 / (4 * lam)))
      (volume.restrict (Ω : Set _)) := by
    simpa only [mul_assoc] using hir.const_mul (1 / (16 * lam ^ 2))
  have hi3 :=
    (integrable_value_inner_gradient_mul_gaussian hΩ x₀ hlam.le φ).const_mul (1 / (2 * lam))
  have hiv := integrable_sq_mul_gaussian x₀ hlam.le (W1p.value (φ : W1p volume Ω 2))
  have hi2_eq : (∫ x in (Ω : Set _), (1 / (16 * lam ^ 2)) * ‖x - x₀‖ ^ 2 *
        W1p.value (φ : W1p volume Ω 2) x ^ 2 * Real.exp (-‖x - x₀‖ ^ 2 / (4 * lam))) =
      (1 / (16 * lam ^ 2)) * ∫ x in (Ω : Set _), ‖x - x₀‖ ^ 2 *
        W1p.value (φ : W1p volume Ω 2) x ^ 2 * Real.exp (-‖x - x₀‖ ^ 2 / (4 * lam)) :=
    (integral_congr_ae (.of_forall fun _ ↦ by ring)).trans (integral_const_mul _ _)
  have h1 := (integral_congr_ae (norm_gradient_w1p0GaussianMulL_sq_ae Ω hΩ x₀ hlam φ)).trans
    ((integral_sub (hi1.add hi2) hi3).trans
      (congrArg₂ (· - ·) ((integral_add hi1 hi2).trans (congrArg (_ + ·) hi2_eq))
        (integral_const_mul _ _)))
  have hibp_rhs := (integral_congr_ae (.of_forall fun x ↦ show
      ((n : ℝ) - ‖x - x₀‖ ^ 2 / (2 * lam)) * W1p.value (φ : W1p volume Ω 2) x ^ 2 *
        Real.exp (-‖x - x₀‖ ^ 2 / (4 * lam)) = (n : ℝ) * (W1p.value (φ : W1p volume Ω 2) x ^ 2 *
          Real.exp (-‖x - x₀‖ ^ 2 / (4 * lam))) - (1 / (2 * lam)) * (‖x - x₀‖ ^ 2 *
          W1p.value (φ : W1p volume Ω 2) x ^ 2 * Real.exp (-‖x - x₀‖ ^ 2 / (4 * lam)))
      by ring)).trans ((integral_sub (hiv.const_mul (n : ℝ))
      (hir.const_mul (1 / (2 * lam)))).trans
      (congrArg₂ (· - ·) (integral_const_mul _ _) (integral_const_mul _ _)))
  exact ibp_combine h1 (integral_gaussian_ibp_w1p0 hΩ x₀ hlam φ) hibp_rhs

end GaussianIBP

/-! ### Lemma 2 (`Eq. (2.9)`), Lemma 3 (`Eq. (2.12)`), Remark 1 -/

section ParabolicHardy

private lemma hardyConstant_eq_muStar (n : ℕ) :
    hardyConstant (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) = hardyMuStar n := by
  rw [hardyMuStar_apply, hardyConstant_apply, finrank_euclideanSpace_fin]
private lemma integral_sub_div_mul_weight {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    {f g d w : EuclideanSpace ℝ (Fin n) → ℝ} (c : ℝ)
    (hf : Integrable (fun x ↦ f x * w x) (volume.restrict (Ω : Set _)))
    (hg : Integrable (fun x ↦ g x / d x * w x) (volume.restrict (Ω : Set _))) :
    (∫ x in (Ω : Set _), (f x - c / d x * g x) * w x) =
      (∫ x in (Ω : Set _), f x * w x) - c * ∫ x in (Ω : Set _), (g x / d x) * w x := by
  rw [show (fun x ↦ (f x - c / d x * g x) * w x) =
      fun x ↦ f x * w x - c * ((g x / d x) * w x) from funext fun _ ↦ by ring,
    integral_sub hf (hg.const_mul c), integral_const_mul]
private lemma backwardCaloricAt_ineq_of_exp {n : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) {T lam t : ℝ} (hs : 0 < T - t + lam)
    (x₀ : EuclideanSpace ℝ (Fin n)) {a c : ℝ} (A B D : EuclideanSpace ℝ (Fin n) → ℝ)
    (h : a * (∫ x in (Ω : Set _), A x * Real.exp (-‖x - x₀‖ ^ 2 / (4 * (T - t + lam)))) ≤
      (∫ x in (Ω : Set _), B x * Real.exp (-‖x - x₀‖ ^ 2 / (4 * (T - t + lam)))) +
        c * ∫ x in (Ω : Set _), D x * Real.exp (-‖x - x₀‖ ^ 2 / (4 * (T - t + lam)))) :
    a * (∫ x in (Ω : Set _), A x * backwardCaloricAt n T lam x₀ x t) ≤
      (∫ x in (Ω : Set _), B x * backwardCaloricAt n T lam x₀ x t) +
        c * ∫ x in (Ω : Set _), D x * backwardCaloricAt n T lam x₀ x t := by
  have h1 : ∀ f : EuclideanSpace ℝ (Fin n) → ℝ, (T - t + lam) ^ (-(n : ℝ) / 2) *
      (∫ x in (Ω : Set _), f x * Real.exp (-‖x - x₀‖ ^ 2 / (4 * (T - t + lam)))) =
      ∫ x in (Ω : Set _), f x * backwardCaloricAt n T lam x₀ x t := fun f ↦
    (integral_const_mul _ _).symm.trans (integral_congr_ae (.of_forall fun _ ↦ by
      dsimp only; rw [backwardCaloricAt_apply]; ring))
  have hm := mul_le_mul_of_nonneg_left h (Real.rpow_pos_of_pos hs (-(n : ℝ) / 2)).le
  rw [← h1 A, ← h1 B, ← h1 D]; linarith
private lemma integrable_mul_backwardCaloricAt {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {T lam t : ℝ} (x₀ : EuclideanSpace ℝ (Fin n))
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : Integrable (fun x ↦ f x * Real.exp (-‖x - x₀‖ ^ 2 / (4 * (T - t + lam))))
      (volume.restrict (Ω : Set _))) :
    Integrable (fun x ↦ f x * backwardCaloricAt n T lam x₀ x t) (volume.restrict (Ω : Set _)) :=
  (hf.const_mul ((T - t + lam) ^ (-(n : ℝ) / 2))).congr (.of_forall fun _ ↦ by
    dsimp only; rw [backwardCaloricAt_apply]; ring)
private lemma integral_mul_backwardCaloricAt_nonneg {n : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) {T lam t : ℝ} (hs : 0 < T - t + lam)
    (x₀ : EuclideanSpace ℝ (Fin n)) (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : ∀ x, 0 ≤ f x) :
    0 ≤ ∫ x in (Ω : Set _), f x * backwardCaloricAt n T lam x₀ x t :=
  integral_nonneg fun x ↦ mul_nonneg (hf x) (backwardCaloricAt_pos hs x₀ x).le
private lemma hardy_combine {c₁ c₂ A A' B B₁ B' C D : ℝ}
    (hc : c₁ = c₂) (hA : A = A') (hB : B = B₁ - C + D) (hSub : B₁ - c₂ * A' = B')
    (h : c₁ * A ≤ B) : C ≤ B' + D := by subst hc hA hB hSub; linarith

/-- **Lemma 2 (`Eq. (2.9)`)**: parabolic-type Hardy inequality `Eq. (2.9)`
on any bounded open set `Ω ⊂ ℝⁿ` (`3 ≤ n`). -/
theorem parabolic_hardy_ineq {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (x₀ : EuclideanSpace ℝ (Fin n)) {lam : ℝ} (hlam : 0 < lam) (φ : W1p0 volume Ω 2) :
    (1 / (16 * lam ^ 2)) * (∫ x in (Ω : Set _), ‖x - x₀‖ ^ 2 *
        W1p.value (φ : W1p volume Ω 2) x ^ 2 * Real.exp (-‖x - x₀‖ ^ 2 / (4 * lam))) ≤
      (∫ x in (Ω : Set _), (‖W1p.gradient (φ : W1p volume Ω 2) x‖ ^ 2 -
          hardyMuStar n / ‖x‖ ^ 2 * W1p.value (φ : W1p volume Ω 2) x ^ 2) *
          Real.exp (-‖x - x₀‖ ^ 2 / (4 * lam))) +
        ((n : ℝ) / (4 * lam)) * ∫ x in (Ω : Set _),
          W1p.value (φ : W1p volume Ω 2) x ^ 2 * Real.exp (-‖x - x₀‖ ^ 2 / (4 * lam)) :=
  hardy_combine (hardyConstant_eq_muStar n)
    (integral_value_w1p0GaussianMulL_sq_div_sq hΩ x₀ hlam φ)
    (integral_norm_gradient_w1p0GaussianMulL_sq hΩ x₀ hlam φ)
    (integral_sub_div_mul_weight Ω (hardyMuStar n)
      (integrable_norm_gradient_sq_mul_gaussian x₀ hlam.le φ)
      (integrable_sq_div_norm_sq_mul_gaussian hn x₀ hlam.le φ)).symm
    (hardy_ineq_w1p0 (finrank_ge3 hn) Ω 0 (w1p0GaussianMulL Ω hΩ x₀ hlam φ))

/-- Lemma 2 (`Eq. (2.9)`) scaled by `backwardCaloricAt` whenever `0 < T - t + lam`. -/
theorem parabolic_hardy_ineq_backwardCaloricAt {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {T lam t : ℝ} (hs : 0 < T - t + lam) (x₀ : EuclideanSpace ℝ (Fin n)) (φ : W1p0 volume Ω 2) :
    (1 / (16 * (T - t + lam) ^ 2)) * (∫ x in (Ω : Set _), ‖x - x₀‖ ^ 2 *
        W1p.value (φ : W1p volume Ω 2) x ^ 2 * backwardCaloricAt n T lam x₀ x t) ≤
      (∫ x in (Ω : Set _), (‖W1p.gradient (φ : W1p volume Ω 2) x‖ ^ 2 -
          hardyMuStar n / ‖x‖ ^ 2 * W1p.value (φ : W1p volume Ω 2) x ^ 2) *
          backwardCaloricAt n T lam x₀ x t) +
        ((n : ℝ) / (4 * (T - t + lam))) * ∫ x in (Ω : Set _),
          W1p.value (φ : W1p volume Ω 2) x ^ 2 * backwardCaloricAt n T lam x₀ x t :=
  backwardCaloricAt_ineq_of_exp Ω hs x₀ _ _ _ (parabolic_hardy_ineq hn hΩ x₀ hs φ)

/-- Separated-integral Hardy estimate with backward caloric weight `backwardCaloricAt`:
`μ* ∫_Ω (φ² / ‖x‖²) G ≤ ∫_Ω ‖∇φ‖² G + (n / (4 (T - t + λ))) ∫_Ω φ² G`. -/
theorem hardy_backwardCaloricAt_le {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {T lam t : ℝ} (hs : 0 < T - t + lam) (x₀ : EuclideanSpace ℝ (Fin n)) (φ : W1p0 volume Ω 2) :
    hardyMuStar n * (∫ x in (Ω : Set _),
        (W1p.value (φ : W1p volume Ω 2) x ^ 2 / ‖x‖ ^ 2) * backwardCaloricAt n T lam x₀ x t) ≤
      (∫ x in (Ω : Set _), ‖W1p.gradient (φ : W1p volume Ω 2) x‖ ^ 2 *
          backwardCaloricAt n T lam x₀ x t) +
        ((n : ℝ) / (4 * (T - t + lam))) * ∫ x in (Ω : Set _),
          W1p.value (φ : W1p volume Ω 2) x ^ 2 * backwardCaloricAt n T lam x₀ x t := by
  have h := parabolic_hardy_ineq_backwardCaloricAt hn hΩ hs x₀ φ
  have hlhs_nn := mul_nonneg (show (0 : ℝ) ≤ 1 / (16 * (T - t + lam) ^ 2) by positivity)
    (integral_mul_backwardCaloricAt_nonneg Ω hs x₀
      (fun x ↦ ‖x - x₀‖ ^ 2 * W1p.value (φ : W1p volume Ω 2) x ^ 2) fun _ ↦ by positivity)
  rw [integral_sub_div_mul_weight Ω (hardyMuStar n)
    (integrable_mul_backwardCaloricAt x₀ (integrable_norm_gradient_sq_mul_gaussian x₀ hs.le φ))
    (integrable_mul_backwardCaloricAt x₀ (integrable_sq_div_norm_sq_mul_gaussian hn x₀ hs.le φ))]
    at h; linarith

private lemma improved_hardy_combine {m c₁ c₂ A A' B B₁ B₂ C D E E' G G' H p : ℝ}
    (hc : c₁ = c₂) (hG : G = G') (hA : A = A') (hE : E = E')
    (hB : B = B₁ - D + p * E') (hSub1 : B₁ - c₂ * A' = B₂) (hSub2 : B₂ - m * G' = H)
    (h : m * G ≤ (B - c₁ * A) + C * E) : D ≤ H + (p + C) * E' := by
  subst hc hG hA hE hB hSub1 hSub2; linarith

/-- **Lemma 3 (`Eq. (2.12)`)**: subcritical improved parabolic Hardy
inequality `Eq. (2.12)` with explicit constant `MeasureTheory.improvedHardyConst m γ`. -/
theorem parabolic_improved_hardy_ineq {n : ℕ} (hn : 3 ≤ n)
    {m γ : ℝ} (hm : 0 ≤ m) (hγ : γ ∈ Set.Ioo 0 2)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (x₀ : EuclideanSpace ℝ (Fin n)) {lam : ℝ} (hlam : 0 < lam) (φ : W1p0 volume Ω 2) :
    (1 / (16 * lam ^ 2)) * (∫ x in (Ω : Set _), ‖x - x₀‖ ^ 2 *
        W1p.value (φ : W1p volume Ω 2) x ^ 2 * Real.exp (-‖x - x₀‖ ^ 2 / (4 * lam))) ≤
      (∫ x in (Ω : Set _), (‖W1p.gradient (φ : W1p volume Ω 2) x‖ ^ 2 -
          hardyMuStar n / ‖x‖ ^ 2 * W1p.value (φ : W1p volume Ω 2) x ^ 2 -
          m / ‖x‖ ^ γ * W1p.value (φ : W1p volume Ω 2) x ^ 2) *
          Real.exp (-‖x - x₀‖ ^ 2 / (4 * lam))) +
        ((n : ℝ) / (4 * lam) + improvedHardyConst m γ) * ∫ x in (Ω : Set _),
          W1p.value (φ : W1p volume Ω 2) x ^ 2 * Real.exp (-‖x - x₀‖ ^ 2 / (4 * lam)) := by
  have hi_g := integrable_norm_gradient_sq_mul_gaussian x₀ hlam.le φ
  have hi_h := integrable_sq_div_norm_sq_mul_gaussian hn x₀ hlam.le φ
  have hi_gh : Integrable (fun x ↦ (‖W1p.gradient (φ : W1p volume Ω 2) x‖ ^ 2 -
      hardyMuStar n / ‖x‖ ^ 2 * W1p.value (φ : W1p volume Ω 2) x ^ 2) *
      Real.exp (-‖x - x₀‖ ^ 2 / (4 * lam))) (volume.restrict (Ω : Set _)) :=
    (hi_g.sub (hi_h.const_mul (hardyMuStar n))).congr
      (.of_forall fun _ ↦ by rw [Pi.sub_apply]; ring)
  exact improved_hardy_combine (hardyConstant_eq_muStar n)
    (integral_value_w1p0GaussianMulL_sq_div_rpow hΩ x₀ hlam φ γ)
    (integral_value_w1p0GaussianMulL_sq_div_sq hΩ x₀ hlam φ)
    (integral_value_w1p0GaussianMulL_sq hΩ x₀ hlam φ)
    (integral_norm_gradient_w1p0GaussianMulL_sq hΩ x₀ hlam φ)
    (integral_sub_div_mul_weight Ω (hardyMuStar n) hi_g hi_h).symm
    (integral_sub_div_mul_weight Ω m hi_gh
      (integrable_sq_div_rpow_norm_mul_gaussian hn hγ x₀ hlam.le φ)).symm
    (improved_hardy_ineq_w1p0 (finrank_ge3 hn) hm hγ Ω 0 (w1p0GaussianMulL Ω hΩ x₀ hlam φ))

/-- Existential form of Lemma 3 (`Eq. (2.12)`) matching the paper's
constant quantification `∃ C = C(m, γ) > 0`. -/
theorem exists_parabolic_improved_hardy_ineq {n : ℕ} (hn : 3 ≤ n)
    {m γ : ℝ} (hm : 0 ≤ m) (hγ : γ ∈ Set.Ioo 0 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω : Opens (EuclideanSpace ℝ (Fin n))),
      IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))) →
      ∀ (x₀ : EuclideanSpace ℝ (Fin n)), x₀ ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) →
      ∀ {lam : ℝ}, 0 < lam → ∀ (φ : W1p0 volume Ω 2),
        (1 / (16 * lam ^ 2)) * (∫ x in (Ω : Set _), ‖x - x₀‖ ^ 2 *
            W1p.value (φ : W1p volume Ω 2) x ^ 2 * Real.exp (-‖x - x₀‖ ^ 2 / (4 * lam))) ≤
          (∫ x in (Ω : Set _), (‖W1p.gradient (φ : W1p volume Ω 2) x‖ ^ 2 -
              hardyMuStar n / ‖x‖ ^ 2 * W1p.value (φ : W1p volume Ω 2) x ^ 2 -
              m / ‖x‖ ^ γ * W1p.value (φ : W1p volume Ω 2) x ^ 2) *
              Real.exp (-‖x - x₀‖ ^ 2 / (4 * lam))) +
            ((n : ℝ) / (4 * lam) + C) * ∫ x in (Ω : Set _),
              W1p.value (φ : W1p volume Ω 2) x ^ 2 * Real.exp (-‖x - x₀‖ ^ 2 / (4 * lam)) :=
  ⟨improvedHardyConst m γ, improvedHardyConst_pos hm hγ,
    fun _ hΩ x₀ _ _ hlam φ ↦ parabolic_improved_hardy_ineq hn hm hγ hΩ x₀ hlam φ⟩

/-- Lemma 3 (`Eq. (2.12)`) scaled by `backwardCaloricAt` whenever `0 < T - t + lam`. -/
theorem parabolic_improved_hardy_ineq_backwardCaloricAt {n : ℕ} (hn : 3 ≤ n)
    {m γ : ℝ} (hm : 0 ≤ m) (hγ : γ ∈ Set.Ioo 0 2)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {T lam t : ℝ} (hs : 0 < T - t + lam) (x₀ : EuclideanSpace ℝ (Fin n)) (φ : W1p0 volume Ω 2) :
    (1 / (16 * (T - t + lam) ^ 2)) * (∫ x in (Ω : Set _), ‖x - x₀‖ ^ 2 *
        W1p.value (φ : W1p volume Ω 2) x ^ 2 * backwardCaloricAt n T lam x₀ x t) ≤
      (∫ x in (Ω : Set _), (‖W1p.gradient (φ : W1p volume Ω 2) x‖ ^ 2 -
          hardyMuStar n / ‖x‖ ^ 2 * W1p.value (φ : W1p volume Ω 2) x ^ 2 -
          m / ‖x‖ ^ γ * W1p.value (φ : W1p volume Ω 2) x ^ 2) *
          backwardCaloricAt n T lam x₀ x t) +
        ((n : ℝ) / (4 * (T - t + lam)) + improvedHardyConst m γ) * ∫ x in (Ω : Set _),
          W1p.value (φ : W1p volume Ω 2) x ^ 2 * backwardCaloricAt n T lam x₀ x t :=
  backwardCaloricAt_ineq_of_exp Ω hs x₀ _ _ _ (parabolic_improved_hardy_ineq hn hm hγ hΩ x₀ hs φ)

/-- Coulomb (`γ = 1`, `m = 2 |k|`) corollary of Lemma 3 with backward caloric weight
`backwardCaloricAt`. -/
theorem coulomb_backwardCaloricAt_le {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (k : ℝ) {T lam t : ℝ} (hs : 0 < T - t + lam) (x₀ : EuclideanSpace ℝ (Fin n))
    (φ : W1p0 volume Ω 2) :
    2 * |k| * (∫ x in (Ω : Set _),
        (W1p.value (φ : W1p volume Ω 2) x ^ 2 / ‖x‖) * backwardCaloricAt n T lam x₀ x t) ≤
      (∫ x in (Ω : Set _), ‖W1p.gradient (φ : W1p volume Ω 2) x‖ ^ 2 *
          backwardCaloricAt n T lam x₀ x t) +
        ((n : ℝ) / (4 * (T - t + lam)) + improvedHardyConst (2 * |k|) 1) * ∫ x in (Ω : Set _),
          W1p.value (φ : W1p volume Ω 2) x ^ 2 * backwardCaloricAt n T lam x₀ x t := by
  have hγ : (1 : ℝ) ∈ Set.Ioo 0 2 := ⟨zero_lt_one, one_lt_two⟩
  have h := parabolic_improved_hardy_ineq_backwardCaloricAt hn (by positivity : 0 ≤ 2 * |k|) hγ
    hΩ hs x₀ φ
  have hlhs_nn := mul_nonneg (show (0 : ℝ) ≤ 1 / (16 * (T - t + lam) ^ 2) by positivity)
    (integral_mul_backwardCaloricAt_nonneg Ω hs x₀
      (fun x ↦ ‖x - x₀‖ ^ 2 * W1p.value (φ : W1p volume Ω 2) x ^ 2) fun _ ↦ by positivity)
  have hi_g :=
    integrable_mul_backwardCaloricAt x₀ (integrable_norm_gradient_sq_mul_gaussian x₀ hs.le φ)
  have hi_h :=
    integrable_mul_backwardCaloricAt x₀ (integrable_sq_div_norm_sq_mul_gaussian hn x₀ hs.le φ)
  have hi_c :=
    integrable_mul_backwardCaloricAt x₀ (integrable_sq_div_rpow_norm_mul_gaussian hn hγ x₀ hs.le φ)
  have hi_gh : Integrable (fun x ↦ (‖W1p.gradient (φ : W1p volume Ω 2) x‖ ^ 2 -
      hardyMuStar n / ‖x‖ ^ 2 * W1p.value (φ : W1p volume Ω 2) x ^ 2) *
      backwardCaloricAt n T lam x₀ x t) (volume.restrict (Ω : Set _)) :=
    (hi_g.sub (hi_h.const_mul (hardyMuStar n))).congr
      (.of_forall fun _ ↦ by rw [Pi.sub_apply]; ring)
  rw [integral_sub_div_mul_weight Ω (2 * |k|) hi_gh hi_c,
    integral_sub_div_mul_weight Ω (hardyMuStar n) hi_g hi_h] at h
  have hh_nn := mul_nonneg (hardyMuStar_pos hn).le (integral_mul_backwardCaloricAt_nonneg Ω hs x₀
    (fun x ↦ W1p.value (φ : W1p volume Ω 2) x ^ 2 / ‖x‖ ^ 2) fun _ ↦ by positivity)
  simp only [Real.rpow_one] at h; linarith

/-- Coulomb (`γ = 1`, `m = |k|`) lower-bound corollary of Lemma 3 for any real `k`:
`-(n / (4λ) + C(|k|, 1)) ∫_Ω φ² e ≤ ∫_Ω (‖∇φ‖² - (k / ‖x‖) φ²) e`. -/
theorem neg_mul_gaussian_le_dirichlet_sub_coulomb {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (k : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) {lam : ℝ} (hlam : 0 < lam) (φ : W1p0 volume Ω 2) :
    -((n : ℝ) / (4 * lam) + improvedHardyConst |k| 1) * (∫ x in (Ω : Set _),
        W1p.value (φ : W1p volume Ω 2) x ^ 2 * Real.exp (-‖x - x₀‖ ^ 2 / (4 * lam))) ≤
      ∫ x in (Ω : Set _), (‖W1p.gradient (φ : W1p volume Ω 2) x‖ ^ 2 -
          k / ‖x‖ * W1p.value (φ : W1p volume Ω 2) x ^ 2) *
          Real.exp (-‖x - x₀‖ ^ 2 / (4 * lam)) := by
  have hγ : (1 : ℝ) ∈ Set.Ioo 0 2 := ⟨zero_lt_one, one_lt_two⟩
  have h := parabolic_improved_hardy_ineq hn (abs_nonneg k) hγ hΩ x₀ hlam φ
  have hlhs_nn : 0 ≤ (1 / (16 * lam ^ 2)) * (∫ x in (Ω : Set _), ‖x - x₀‖ ^ 2 *
      W1p.value (φ : W1p volume Ω 2) x ^ 2 * Real.exp (-‖x - x₀‖ ^ 2 / (4 * lam))) :=
    mul_nonneg (by positivity)
      (integral_nonneg fun _ ↦ mul_nonneg (by positivity) (Real.exp_pos _).le)
  have hi_g := integrable_norm_gradient_sq_mul_gaussian x₀ hlam.le φ
  have hi_h := (integrable_sq_div_norm_sq_mul_gaussian hn x₀ hlam.le φ).const_mul (hardyMuStar n)
  have hi_c := integrable_sq_div_rpow_norm_mul_gaussian hn hγ x₀ hlam.le φ
  have hmono : (∫ x in (Ω : Set _), (‖W1p.gradient (φ : W1p volume Ω 2) x‖ ^ 2 -
        hardyMuStar n / ‖x‖ ^ 2 * W1p.value (φ : W1p volume Ω 2) x ^ 2 -
        |k| / ‖x‖ ^ (1 : ℝ) * W1p.value (φ : W1p volume Ω 2) x ^ 2) *
        Real.exp (-‖x - x₀‖ ^ 2 / (4 * lam))) ≤
      ∫ x in (Ω : Set _), (‖W1p.gradient (φ : W1p volume Ω 2) x‖ ^ 2 -
        k / ‖x‖ * W1p.value (φ : W1p volume Ω 2) x ^ 2) *
        Real.exp (-‖x - x₀‖ ^ 2 / (4 * lam)) := by
    refine integral_mono (((hi_g.sub hi_h).sub (hi_c.const_mul |k|)).congr (.of_forall fun _ ↦ by
        simp only [Pi.sub_apply]; ring)) ((hi_g.sub (hi_c.const_mul k)).congr (.of_forall fun _ ↦ by
        rw [Pi.sub_apply, Real.rpow_one]; ring)) fun x ↦ ?_
    rw [Real.rpow_one]
    have h1 : 0 ≤ hardyMuStar n / ‖x‖ ^ 2 * W1p.value (φ : W1p volume Ω 2) x ^ 2 :=
      mul_nonneg (div_nonneg (hardyMuStar_pos hn).le (sq_nonneg _)) (sq_nonneg _)
    have h2 : k / ‖x‖ * W1p.value (φ : W1p volume Ω 2) x ^ 2 ≤
        |k| / ‖x‖ * W1p.value (φ : W1p volume Ω 2) x ^ 2 := by gcongr; exact le_abs_self k
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  linarith

/-- **Remark 1**: Lemmas 2 and 3 hold on every bounded Lipschitz domain `Ω ⊂ ℝⁿ` (`3 ≤ n`)
without convexity. -/
theorem remark1_lipschitz_domain_validity {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (x₀ : EuclideanSpace ℝ (Fin n)) {lam : ℝ} (hlam : 0 < lam) (φ : W1p0 volume Ω 2) :
    ((1 / (16 * lam ^ 2)) * (∫ x in (Ω : Set _), ‖x - x₀‖ ^ 2 *
        W1p.value (φ : W1p volume Ω 2) x ^ 2 * Real.exp (-‖x - x₀‖ ^ 2 / (4 * lam))) ≤
      (∫ x in (Ω : Set _), (‖W1p.gradient (φ : W1p volume Ω 2) x‖ ^ 2 -
          hardyMuStar n / ‖x‖ ^ 2 * W1p.value (φ : W1p volume Ω 2) x ^ 2) *
          Real.exp (-‖x - x₀‖ ^ 2 / (4 * lam))) +
        ((n : ℝ) / (4 * lam)) * ∫ x in (Ω : Set _),
          W1p.value (φ : W1p volume Ω 2) x ^ 2 * Real.exp (-‖x - x₀‖ ^ 2 / (4 * lam))) ∧
    (∀ {m γ : ℝ}, 0 ≤ m → γ ∈ Set.Ioo 0 2 →
      (1 / (16 * lam ^ 2)) * (∫ x in (Ω : Set _), ‖x - x₀‖ ^ 2 *
          W1p.value (φ : W1p volume Ω 2) x ^ 2 * Real.exp (-‖x - x₀‖ ^ 2 / (4 * lam))) ≤
        (∫ x in (Ω : Set _), (‖W1p.gradient (φ : W1p volume Ω 2) x‖ ^ 2 -
            hardyMuStar n / ‖x‖ ^ 2 * W1p.value (φ : W1p volume Ω 2) x ^ 2 -
            m / ‖x‖ ^ γ * W1p.value (φ : W1p volume Ω 2) x ^ 2) *
            Real.exp (-‖x - x₀‖ ^ 2 / (4 * lam))) +
          ((n : ℝ) / (4 * lam) + improvedHardyConst m γ) * ∫ x in (Ω : Set _),
            W1p.value (φ : W1p volume Ω 2) x ^ 2 * Real.exp (-‖x - x₀‖ ^ 2 / (4 * lam))) :=
  let hbdd := (isBoundedLipschitzDomain_iff.mp hΩ).1
  ⟨parabolic_hardy_ineq hn hbdd x₀ hlam φ,
    fun hm hγ ↦ parabolic_improved_hardy_ineq hn hm hγ hbdd x₀ hlam φ⟩

end ParabolicHardy

/-! ### Phung–Wang Ball-Complement Gaussian Inequality (`Eq. (2.16)`) -/

section BallComplement

private lemma ball_complement_combine {r lam A B C D E : ℝ} (hr : r ≠ 0) (hlam : lam ≠ 0)
    (h1 : A ≤ B + (1 / r ^ 2) * C) (h2 : (1 / (16 * lam ^ 2)) * C ≤ D + (E / (4 * lam)) * A) :
    A ≤ B + (16 * lam / r ^ 2) * (lam * D + (E / 4) * A) := by
  have hmul := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 16 * lam ^ 2 / r ^ 2)
  have hlhs : (16 * lam ^ 2 / r ^ 2) * ((1 / (16 * lam ^ 2)) * C) = (1 / r ^ 2) * C := by
    field_simp [hr, hlam]
  have hrhs : (16 * lam ^ 2 / r ^ 2) * (D + (E / (4 * lam)) * A) =
      (16 * lam / r ^ 2) * (lam * D + (E / 4) * A) := by field_simp [hr, hlam]
  linarith

/-- **Phung–Wang ball-complement Gaussian inequality `Eq. (2.16)`** for any
`φ ∈ W^{1,2}_0(Ω)` on bounded `Ω` (`3 ≤ n`), without dividing by `∫ φ² e`. -/
theorem gaussian_ball_complement_le {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (x₀ : EuclideanSpace ℝ (Fin n)) {r lam : ℝ} (hr : 0 < r) (hlam : 0 < lam)
    (φ : W1p0 volume Ω 2) :
    ∫ x in (Ω : Set _), W1p.value (φ : W1p volume Ω 2) x ^ 2 *
        Real.exp (-‖x - x₀‖ ^ 2 / (4 * lam)) ≤
      (∫ x in (Ω : Set _) ∩ ball x₀ r,
        W1p.value (φ : W1p volume Ω 2) x ^ 2 * Real.exp (-‖x - x₀‖ ^ 2 / (4 * lam))) +
      (16 * lam / r ^ 2) *
        (lam * (∫ x in (Ω : Set _),
            ‖W1p.gradient (φ : W1p volume Ω 2) x‖ ^ 2 * Real.exp (-‖x - x₀‖ ^ 2 / (4 * lam))) +
          ((n : ℝ) / 4) * ∫ x in (Ω : Set _),
            W1p.value (φ : W1p volume Ω 2) x ^ 2 * Real.exp (-‖x - x₀‖ ^ 2 / (4 * lam))) := by
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    W1p.value (φ : W1p volume Ω 2) x ^ 2 * Real.exp (-‖x - x₀‖ ^ 2 / (4 * lam))
  have hf_int : Integrable f (volume.restrict (Ω : Set _)) :=
    integrable_sq_mul_gaussian x₀ hlam.le (W1p.value (φ : W1p volume Ω 2))
  have hsplit := integral_add_compl (measurableSet_ball (x := x₀) (ε := r)) hf_int
  rw [Measure.restrict_restrict measurableSet_ball, inter_comm,
    Measure.restrict_restrict measurableSet_ball.compl, inter_comm (ball x₀ r)ᶜ,
    ← sdiff_eq] at hsplit
  have hir_int : Integrable (fun x ↦ ‖x - x₀‖ ^ 2 * f x) (volume.restrict (Ω : Set _)) := by
    simpa only [f, mul_assoc] using integrable_norm_sub_sq_mul_sq_mul_gaussian hΩ x₀ hlam.le φ
  have h1 : ∫ x in (Ω : Set _) \ ball x₀ r, f x ≤
      (1 / r ^ 2) * ∫ x in (Ω : Set _) \ ball x₀ r, ‖x - x₀‖ ^ 2 * f x := by
    rw [← integral_const_mul]
    refine integral_mono_ae (hf_int.mono_measure (Measure.restrict_mono sdiff_subset le_rfl))
      ((hir_int.mono_measure (Measure.restrict_mono sdiff_subset le_rfl)).const_mul _) ?_
    filter_upwards [ae_restrict_mem (Ω.isOpen.measurableSet.diff measurableSet_ball)] with x hx
    have hr2 : r ^ 2 ≤ ‖x - x₀‖ ^ 2 := pow_le_pow_left₀ hr.le
      (by simpa [dist_eq_norm] using le_of_not_gt (mt mem_ball.mpr hx.2)) 2
    have hf_nn : 0 ≤ f x := mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
    exact (by field_simp [hr.ne'] : f x = (1 / r ^ 2) * (r ^ 2 * f x)).trans_le (by gcongr)
  have hcompl_le := h1.trans (mul_le_mul_of_nonneg_left (setIntegral_mono_set hir_int
    (.of_forall fun _ ↦ mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le))
    sdiff_subset.eventuallySubset) (by positivity))
  have hC_eq : (∫ x in (Ω : Set _), ‖x - x₀‖ ^ 2 * f x) = ∫ x in (Ω : Set _), ‖x - x₀‖ ^ 2 *
      W1p.value (φ : W1p volume Ω 2) x ^ 2 * Real.exp (-‖x - x₀‖ ^ 2 / (4 * lam)) :=
    integral_congr_ae (.of_forall fun _ ↦ by dsimp [f]; ring)
  have hi_g := integrable_norm_gradient_sq_mul_gaussian x₀ hlam.le φ
  have hh_le : (∫ x in (Ω : Set _), (‖W1p.gradient (φ : W1p volume Ω 2) x‖ ^ 2 -
        hardyMuStar n / ‖x‖ ^ 2 * W1p.value (φ : W1p volume Ω 2) x ^ 2) *
        Real.exp (-‖x - x₀‖ ^ 2 / (4 * lam))) ≤
      ∫ x in (Ω : Set _), ‖W1p.gradient (φ : W1p volume Ω 2) x‖ ^ 2 *
        Real.exp (-‖x - x₀‖ ^ 2 / (4 * lam)) :=
    integral_mono ((hi_g.sub ((integrable_sq_div_norm_sq_mul_gaussian hn x₀ hlam.le φ).const_mul
        (hardyMuStar n))).congr (.of_forall fun _ ↦ by rw [Pi.sub_apply]; ring)) hi_g
      fun _ ↦ mul_le_mul_of_nonneg_right (sub_le_self _ (mul_nonneg
        (div_nonneg (hardyMuStar_pos hn).le (sq_nonneg _)) (sq_nonneg _))) (Real.exp_pos _).le
  have h2 := hC_eq ▸ (parabolic_hardy_ineq hn hΩ x₀ hlam φ).trans (add_le_add_left hh_le _)
  change ∫ x in (Ω : Set _), f x ≤ (∫ x in (Ω : Set _) ∩ ball x₀ r, f x) + (16 * lam / r ^ 2) *
    (lam * (∫ x in (Ω : Set _), ‖W1p.gradient (φ : W1p volume Ω 2) x‖ ^ 2 *
      Real.exp (-‖x - x₀‖ ^ 2 / (4 * lam))) + ((n : ℝ) / 4) * ∫ x in (Ω : Set _), f x)
  change (1 / (16 * lam ^ 2)) * (∫ x in (Ω : Set _), ‖x - x₀‖ ^ 2 * f x) ≤ (∫ x in (Ω : Set _),
    ‖W1p.gradient (φ : W1p volume Ω 2) x‖ ^ 2 * Real.exp (-‖x - x₀‖ ^ 2 / (4 * lam))) +
    ((n : ℝ) / (4 * lam)) * ∫ x in (Ω : Set _), f x at h2
  exact ball_complement_combine hr.ne' hlam.ne'
    (hsplit.symm.trans_le (add_le_add le_rfl hcompl_le)) h2

private lemma integral_mul_backwardCaloricAt_self {n : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (T lam : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → ℝ) :
    ∫ x in (Ω : Set _), g x * backwardCaloricAt n T lam x₀ x T =
      lam ^ (-(n : ℝ) / 2) * ∫ x in (Ω : Set _), g x * Real.exp (-‖x - x₀‖ ^ 2 / (4 * lam)) := by
  rw [← integral_const_mul]
  exact integral_congr_ae (.of_forall fun _ ↦ by
    dsimp only; rw [backwardCaloricAt_apply, sub_self, zero_add]; ring)

/-- Frequency-function form of the Phung–Wang ball-complement inequality `Eq. (2.16)`
for any `u` whose lift `dirichletHeatLift Ω u T` satisfies `valueL = u T` and
`u T ≠ 0`. -/
theorem gaussian_ball_complement_le_weightedFrequency_of_lift {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {T lam r : ℝ} (hlam : 0 < lam) (hr : 0 < r) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hball : ball x₀ r ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (hval : W1p0.valueL (dirichletHeatLift Ω u T) = u T) (huT : u T ≠ 0) :
    ∫ x in (Ω : Set _), (u T x) ^ 2 * Real.exp (-‖x - x₀‖ ^ 2 / (4 * lam)) ≤
      (∫ x in ball x₀ r, (u T x) ^ 2 * Real.exp (-‖x - x₀‖ ^ 2 / (4 * lam))) +
      (16 * lam / r ^ 2) * (lam * weightedFrequency Ω T lam x₀ u T + (n : ℝ) / 4) *
        ∫ x in (Ω : Set _), (u T x) ^ 2 * Real.exp (-‖x - x₀‖ ^ 2 / (4 * lam)) := by
  let φ := dirichletHeatLift Ω u T
  have hL : W1p.value (φ : W1p volume Ω 2) = u T := by
    simpa only [φ, W1p0.valueL_apply] using hval
  have hbase := gaussian_ball_complement_le hn hΩ x₀ hr hlam φ
  rw [hL, inter_eq_right.mpr hball] at hbase
  have hs : 0 < T - T + lam := by simpa only [sub_self, zero_add] using hlam
  have hH_eq : weightedEnergy Ω T lam x₀ u T = lam ^ (-(n : ℝ) / 2) *
      ∫ x in (Ω : Set _), (u T x) ^ 2 * Real.exp (-‖x - x₀‖ ^ 2 / (4 * lam)) :=
    (weightedEnergy_def Ω T lam x₀ u T).trans (integral_mul_backwardCaloricAt_self Ω T lam x₀ _)
  have hI_eq : weightedDirichlet Ω T lam x₀ u T = lam ^ (-(n : ℝ) / 2) * ∫ x in (Ω : Set _),
      ‖W1p.gradient (φ : W1p volume Ω 2) x‖ ^ 2 * Real.exp (-‖x - x₀‖ ^ 2 / (4 * lam)) :=
    (weightedDirichlet_def Ω T lam x₀ u T).trans (integral_mul_backwardCaloricAt_self Ω T lam x₀ _)
  have hc_pos : 0 < lam ^ (-(n : ℝ) / 2) := Real.rpow_pos_of_pos hlam _
  have hJ_pos : 0 < ∫ x in (Ω : Set _), (u T x) ^ 2 * Real.exp (-‖x - x₀‖ ^ 2 / (4 * lam)) :=
    pos_of_mul_pos_right (hH_eq ▸ weightedEnergy_pos_of_ne_zero Ω hs x₀ huT) hc_pos.le
  have hN_eq : weightedFrequency Ω T lam x₀ u T *
      (∫ x in (Ω : Set _), (u T x) ^ 2 * Real.exp (-‖x - x₀‖ ^ 2 / (4 * lam))) =
      ∫ x in (Ω : Set _), ‖W1p.gradient (φ : W1p volume Ω 2) x‖ ^ 2 *
        Real.exp (-‖x - x₀‖ ^ 2 / (4 * lam)) := by
    rw [weightedFrequency_def, hI_eq, hH_eq, mul_div_mul_left _ _ hc_pos.ne',
      div_mul_cancel₀ _ hJ_pos.ne']
  rw [← hN_eq] at hbase; exact hbase.trans_eq (by ring)

/-- **Phung–Wang ball-complement Gaussian inequality `Eq. (2.16)`** in frequency form
for any Coulomb heat solution `u` with `u T ≠ 0` and `B_r(x₀) ⊆ Ω`. -/
theorem gaussian_ball_complement_le_weightedFrequency {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {k T lam r : ℝ} (hlam : 0 < lam) (hr : 0 < r) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hball : ball x₀ r ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (hu : IsCoulombHeatSolutionOn hn Ω k T u) (huT : u T ≠ 0) :
    ∫ x in (Ω : Set _), (u T x) ^ 2 * Real.exp (-‖x - x₀‖ ^ 2 / (4 * lam)) ≤
      (∫ x in ball x₀ r, (u T x) ^ 2 * Real.exp (-‖x - x₀‖ ^ 2 / (4 * lam))) +
      (16 * lam / r ^ 2) * (lam * weightedFrequency Ω T lam x₀ u T + (n : ℝ) / 4) *
        ∫ x in (Ω : Set _), (u T x) ^ 2 * Real.exp (-‖x - x₀‖ ^ 2 / (4 * lam)) := by
  have hT : 0 < T := ((isWeakDirichletHeatEvolution_iff Ω T _ u).1
    ((isPerturbedDirichletHeatOn_iff Ω _ T u).1 ((isCoulombHeatSolutionOn_iff hn Ω k T u).1 hu))).1
  obtain ⟨_, hval, _⟩ := isCoulombHeatSolutionOn_smoothing_and_bounds hΩ hu
  exact gaussian_ball_complement_le_weightedFrequency_of_lift hn hΩ hlam hr hball
    (hval T ⟨hT, le_rfl⟩) huT

end BallComplement

end Papers.arxiv_1707_07744

end
