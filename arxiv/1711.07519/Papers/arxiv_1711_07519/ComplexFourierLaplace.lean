module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youssef El Haoui, Said Fahlaoui, "Miyachi's
   Theorem for the Quaternion Fourier Transform", arXiv:1711.07519 (v2),
   https://arxiv.org/abs/1711.07519, DOI: https://doi.org/10.1007/s00034-019-01243-6. Original
   paper copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1711_07519.EntireLogLemma
public import Papers.arxiv_1711_07519.QuaternionQFT
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Complexified 2D Fourier–Laplace Transform and Complex Miyachi Theorem

This module develops the complexified two-dimensional Fourier–Laplace transform
`fourierLaplace2 φ z = ∫ x, exp (-2πi (x₀ z₀ + x₁ z₁)) φ(x) dx` on `EuclideanSpace ℂ (Fin 2)`
for complex-valued signals `φ : ℝ² → ℂ` satisfying the `L¹ + L^∞` Gaussian decay condition
`exp (π ‖x‖²) • φ ∈ L¹(ℝ², ℂ) + L^∞(ℝ², ℂ)`, and proves the complex two-dimensional Miyachi
uncertainty theorem at the critical threshold `α = β = π` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1711_07519.fourierLaplace2`: complexified 2D Fourier–Laplace transform
  (`fourierLaplace2_def`, `fourierLaplace2_zero`, `fourierLaplace2_smul`,
  `fourierLaplace2_congr_ae`, `fourierLaplace2_add`, `fourierLaplace2_ofRealVec`).
* `Papers.arxiv_1711_07519.norm_fourierLaplace2_kernel`: exact exponential-inner-product norm
  identity for the complexified Fourier–Laplace kernel.
* `Papers.arxiv_1711_07519.integrable_fourierLaplace2_integrand`: integrability of the
  complexified Fourier–Laplace integrand for every `z ∈ ℂ²` under `L¹ + L^∞` Gaussian decay.
* `Papers.arxiv_1711_07519.exists_norm_fourierLaplace2_le`: global imaginary-part Gaussian growth
  bound `‖fourierLaplace2 φ z‖ ≤ K * exp (π ‖imVec z‖²)`.
* `Papers.arxiv_1711_07519.differentiable_fourierLaplace2`: entire complex differentiability of
  `fourierLaplace2 φ` on `ℂ²` via dominated differentiation under the integral sign.
* `Papers.arxiv_1711_07519.complex_miyachi_pi`: complex 2D Miyachi theorem at `α = β = π`,
  concluding `𝓕 φ y = c * exp (-π ‖y‖²)`.
* `Papers.arxiv_1711_07519.fourierLaplace2_gaussian_pi`,
  `Papers.arxiv_1711_07519.complex_miyachi_pi_benchmark_gaussian`: closed-form Gaussian
  evaluation and joint hypothesis satisfiability witness.

## Source correspondence

* `main.tex` (`arXiv:1711.07519v2`):
  * Section 4, lines 329–399 (complex-analytic core of Theorem 4.2 at `α = β = π`):
    `Papers.arxiv_1711_07519.fourierLaplace2`,
    `Papers.arxiv_1711_07519.integrable_fourierLaplace2_integrand`,
    `Papers.arxiv_1711_07519.exists_norm_fourierLaplace2_le`,
    `Papers.arxiv_1711_07519.differentiable_fourierLaplace2`,
    `Papers.arxiv_1711_07519.complex_miyachi_pi`.
-/

public section

open MeasureTheory Filter
open scoped FourierTransform RealInnerProductSpace Topology

namespace Papers.arxiv_1711_07519

/-! ### 1. Complexified 2D Fourier–Laplace transform and real-subspace bridge -/

/-- Complexified two-dimensional Fourier–Laplace transform of `φ : ℝ² → ℂ` evaluated at
`z ∈ ℂ²`, defined by `∫ x, exp (-2πi (x₀ z₀ + x₁ z₁)) * φ x`. -/
noncomputable def fourierLaplace2 (φ : EuclideanSpace ℝ (Fin 2) → ℂ)
    (z : EuclideanSpace ℂ (Fin 2)) : ℂ :=
  ∫ x : EuclideanSpace ℝ (Fin 2),
    Complex.exp (-(2 * Real.pi * Complex.I * ((x 0 : ℂ) * z 0 + (x 1 : ℂ) * z 1))) * φ x

/-- Unfolding formula for `fourierLaplace2`. -/
theorem fourierLaplace2_def (φ : EuclideanSpace ℝ (Fin 2) → ℂ)
    (z : EuclideanSpace ℂ (Fin 2)) :
    fourierLaplace2 φ z =
      ∫ x : EuclideanSpace ℝ (Fin 2),
        Complex.exp (-(2 * Real.pi * Complex.I * ((x 0 : ℂ) * z 0 + (x 1 : ℂ) * z 1))) * φ x :=
  (rfl)

@[simp, grind =]
theorem fourierLaplace2_zero (z : EuclideanSpace ℂ (Fin 2)) :
    fourierLaplace2 0 z = 0 := by
  simp [fourierLaplace2_def]

/-- Complex scalar homogeneity of `fourierLaplace2`. -/
theorem fourierLaplace2_smul (a : ℂ) (φ : EuclideanSpace ℝ (Fin 2) → ℂ)
    (z : EuclideanSpace ℂ (Fin 2)) :
    fourierLaplace2 (fun x ↦ a * φ x) z = a * fourierLaplace2 φ z := by
  rw [fourierLaplace2_def, fourierLaplace2_def, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  ring

/-- Almost-everywhere equal functions have identical complexified Fourier–Laplace transforms. -/
theorem fourierLaplace2_congr_ae {φ₁ φ₂ : EuclideanSpace ℝ (Fin 2) → ℂ}
    (h : φ₁ =ᵐ[volume] φ₂) (z : EuclideanSpace ℂ (Fin 2)) :
    fourierLaplace2 φ₁ z = fourierLaplace2 φ₂ z := by
  rw [fourierLaplace2_def, fourierLaplace2_def]
  exact integral_congr_ae (h.mono fun x hx ↦ by dsimp only; rw [hx])

/-- On the real subspace `ofRealVec '' ℝ² ⊆ ℂ²`, `fourierLaplace2 φ` restricts to the classical
2D Euclidean Fourier transform `𝓕 φ`. -/
theorem fourierLaplace2_ofRealVec (φ : EuclideanSpace ℝ (Fin 2) → ℂ)
    (y : EuclideanSpace ℝ (Fin 2)) :
    fourierLaplace2 φ (ofRealVec y) = 𝓕 φ y := by
  rw [fourierLaplace2_def, Real.fourier_eq']
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [smul_eq_mul]
  congr 2
  rw [ofRealVec_apply, ofRealVec_apply, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial]
  push_cast
  ring

/-! ### 2. Kernel norm, Gaussian integrability, and imaginary-part growth bound -/

/-- Exact norm of the complexified Fourier–Laplace kernel in terms of `imVec z`:
`‖exp (-2πi (x₀ z₀ + x₁ z₁))‖ = exp (2π ⟪x, imVec z⟫)`. -/
theorem norm_fourierLaplace2_kernel (x : EuclideanSpace ℝ (Fin 2))
    (z : EuclideanSpace ℂ (Fin 2)) :
    ‖Complex.exp (-(2 * Real.pi * Complex.I * ((x 0 : ℂ) * z 0 + (x 1 : ℂ) * z 1)))‖ =
      Real.exp (2 * Real.pi * ⟪x, imVec z⟫) := by
  rw [Complex.norm_exp, PiLp.inner_apply, Fin.sum_univ_two, imVec_apply, imVec_apply]
  simp only [RCLike.inner_apply, conj_trivial, Complex.neg_re, Complex.mul_re,
    Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
  ring_nf

private lemma complete_square_imVec (x b : EuclideanSpace ℝ (Fin 2)) :
    -Real.pi * ‖x‖ ^ 2 + 2 * Real.pi * ⟪x, b⟫ =
      Real.pi * ‖b‖ ^ 2 - Real.pi * ‖x - b‖ ^ 2 := by
  rw [norm_sub_sq_real]
  ring

private lemma integrable_exp_neg_mul_sq_norm {α : ℝ} (hα : 0 < α) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-α * ‖x‖ ^ 2)) volume := by
  refine (Complex.reCLM.integrable_comp (by
    simpa using GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (b := (α : ℂ)) (by simpa using hα) 0 (0 : EuclideanSpace ℝ (Fin 2)))).congr
    (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [Complex.reCLM_apply, show -((α : ℂ) * ↑‖x‖ ^ 2) = ((-α * ‖x‖ ^ 2 : ℝ) : ℂ) by
    push_cast; ring, ← Complex.ofReal_exp, Complex.ofReal_re]

private lemma integrable_exp_neg_pi_sub_sq (b : EuclideanSpace ℝ (Fin 2)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-Real.pi * ‖x - b‖ ^ 2)) volume :=
  (integrable_exp_neg_mul_sq_norm Real.pi_pos).comp_sub_right b

private lemma integral_exp_neg_pi_sub_sq (b : EuclideanSpace ℝ (Fin 2)) :
    (∫ x : EuclideanSpace ℝ (Fin 2), Real.exp (-Real.pi * ‖x - b‖ ^ 2)) = 1 := by
  rw [integral_sub_right_eq_self (fun x : EuclideanSpace ℝ (Fin 2) ↦
      Real.exp (-Real.pi * ‖x‖ ^ 2)) b,
    GaussianFourier.integral_rexp_neg_mul_sq_norm Real.pi_pos, finrank_euclideanSpace_fin]
  simp

private lemma fourierLaplace2_split_bound
    {φ u v : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hdecomp : (fun x ↦ Real.exp (Real.pi * ‖x‖ ^ 2) • φ x) = u + v)
    (hu : Integrable u volume) (hv : MemLp v ⊤ volume)
    (z : EuclideanSpace ℂ (Fin 2)) :
    Integrable
        (fun x : EuclideanSpace ℝ (Fin 2) ↦
          Complex.exp (-(2 * Real.pi * Complex.I * ((x 0 : ℂ) * z 0 + (x 1 : ℂ) * z 1))) * φ x)
        volume ∧
      ‖fourierLaplace2 φ z‖ ≤
        ((∫ x : EuclideanSpace ℝ (Fin 2), ‖u x‖) + (eLpNorm v ⊤ volume).toReal) *
          Real.exp (Real.pi * ‖imVec z‖ ^ 2) := by
  let ker : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦
    Complex.exp (-(2 * Real.pi * Complex.I * ((x 0 : ℂ) * z 0 + (x 1 : ℂ) * z 1)))
  let g₁ : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦
    ker x * (Real.exp (-Real.pi * ‖x‖ ^ 2) • u x)
  let g₂ : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦
    ker x * (Real.exp (-Real.pi * ‖x‖ ^ 2) • v x)
  have hker_cont : Continuous ker := by fun_prop
  have hexp_cont : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-Real.pi * ‖x‖ ^ 2) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2))
  have hφx : ∀ x : EuclideanSpace ℝ (Fin 2),
      φ x = Real.exp (-Real.pi * ‖x‖ ^ 2) • u x + Real.exp (-Real.pi * ‖x‖ ^ 2) • v x := by
    intro x
    have hx := congrFun hdecomp x
    dsimp only [Pi.add_apply] at hx
    rw [← smul_add, ← hx, smul_smul, ← Real.exp_add,
      show -Real.pi * ‖x‖ ^ 2 + Real.pi * ‖x‖ ^ 2 = 0 by ring, Real.exp_zero, one_smul]
  have hsplit : (fun x : EuclideanSpace ℝ (Fin 2) ↦ ker x * φ x) = g₁ + g₂ := by
    funext x
    dsimp only [Pi.add_apply, g₁, g₂]
    rw [hφx x, mul_add]
  have hnorm_ker_exp : ∀ (w : EuclideanSpace ℝ (Fin 2) → ℂ) (x : EuclideanSpace ℝ (Fin 2)),
      ‖ker x * (Real.exp (-Real.pi * ‖x‖ ^ 2) • w x)‖ =
        Real.exp (Real.pi * ‖imVec z‖ ^ 2) *
          Real.exp (-Real.pi * ‖x - imVec z‖ ^ 2) * ‖w x‖ := by
    intro w x
    rw [norm_mul, norm_fourierLaplace2_kernel, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
      ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
    congr 2
    rw [add_comm (2 * Real.pi * ⟪x, imVec z⟫), complete_square_imVec x (imVec z)]
    ring
  have hg₁_le : ∀ x : EuclideanSpace ℝ (Fin 2),
      ‖g₁ x‖ ≤ Real.exp (Real.pi * ‖imVec z‖ ^ 2) * ‖u x‖ := by
    intro x
    dsimp only [g₁]
    rw [hnorm_ker_exp u x, mul_assoc (Real.exp (Real.pi * ‖imVec z‖ ^ 2))]
    have hexp_le : Real.exp (-Real.pi * ‖x - imVec z‖ ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, sq_nonneg ‖x - imVec z‖])
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    exact (mul_le_mul_of_nonneg_right hexp_le (norm_nonneg _)).trans_eq (one_mul _)
  have hg₁_int : Integrable g₁ volume := by
    refine (hu.norm.const_mul (Real.exp (Real.pi * ‖imVec z‖ ^ 2))).mono'
      (hker_cont.aestronglyMeasurable.mul
        (hexp_cont.aestronglyMeasurable.smul hu.aestronglyMeasurable))
      (Eventually.of_forall hg₁_le)
  let C : ℝ := (eLpNorm v ⊤ volume).toReal
  have hv_ae : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))), ‖v x‖ ≤ C := by
    filter_upwards [eNorm_ae_le_eLpNormEssSup v volume] with x hx
    rw [← eLpNorm_exponent_top hv.aestronglyMeasurable] at hx
    simpa [C, eNorm_eq_nnNorm] using ENNReal.toReal_mono hv.eLpNorm_lt_top.ne hx
  have hg₂_le : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))),
      ‖g₂ x‖ ≤ (Real.exp (Real.pi * ‖imVec z‖ ^ 2) * C) *
        Real.exp (-Real.pi * ‖x - imVec z‖ ^ 2) := by
    filter_upwards [hv_ae] with x hx
    dsimp only [g₂]
    rw [hnorm_ker_exp v x]
    calc Real.exp (Real.pi * ‖imVec z‖ ^ 2) * Real.exp (-Real.pi * ‖x - imVec z‖ ^ 2) * ‖v x‖
        ≤ Real.exp (Real.pi * ‖imVec z‖ ^ 2) * Real.exp (-Real.pi * ‖x - imVec z‖ ^ 2) * C :=
          mul_le_mul_of_nonneg_left hx (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
      _ = (Real.exp (Real.pi * ‖imVec z‖ ^ 2) * C) * Real.exp (-Real.pi * ‖x - imVec z‖ ^ 2) := by
          ring
  have hg₂_int : Integrable g₂ volume := by
    refine ((integrable_exp_neg_pi_sub_sq (imVec z)).const_mul
      (Real.exp (Real.pi * ‖imVec z‖ ^ 2) * C)).mono'
      (hker_cont.aestronglyMeasurable.mul
        (hexp_cont.aestronglyMeasurable.smul hv.aestronglyMeasurable))
      hg₂_le
  refine ⟨hsplit ▸ hg₁_int.add hg₂_int, ?_⟩
  rw [fourierLaplace2_def]
  change ‖∫ x : EuclideanSpace ℝ (Fin 2), ker x * φ x‖ ≤ _
  rw [hsplit]
  change ‖∫ x : EuclideanSpace ℝ (Fin 2), g₁ x + g₂ x‖ ≤ _
  rw [integral_add hg₁_int hg₂_int]
  have hI₁ : ‖∫ x : EuclideanSpace ℝ (Fin 2), g₁ x‖ ≤
      Real.exp (Real.pi * ‖imVec z‖ ^ 2) * ∫ x : EuclideanSpace ℝ (Fin 2), ‖u x‖ := by
    refine (norm_integral_le_integral_norm g₁).trans ?_
    calc ∫ x, ‖g₁ x‖
        ≤ ∫ x, Real.exp (Real.pi * ‖imVec z‖ ^ 2) * ‖u x‖ :=
          integral_mono hg₁_int.norm (hu.norm.const_mul _) hg₁_le
      _ = Real.exp (Real.pi * ‖imVec z‖ ^ 2) * ∫ x, ‖u x‖ :=
          integral_const_mul _ _
  have hI₂ : ‖∫ x : EuclideanSpace ℝ (Fin 2), g₂ x‖ ≤
      Real.exp (Real.pi * ‖imVec z‖ ^ 2) * C := by
    refine (norm_integral_le_integral_norm g₂).trans ?_
    calc ∫ x, ‖g₂ x‖
        ≤ ∫ x, (Real.exp (Real.pi * ‖imVec z‖ ^ 2) * C) *
            Real.exp (-Real.pi * ‖x - imVec z‖ ^ 2) :=
          integral_mono_ae hg₂_int.norm
            ((integrable_exp_neg_pi_sub_sq (imVec z)).const_mul _) hg₂_le
      _ = (Real.exp (Real.pi * ‖imVec z‖ ^ 2) * C) *
            ∫ x, Real.exp (-Real.pi * ‖x - imVec z‖ ^ 2) :=
          integral_const_mul _ _
      _ = Real.exp (Real.pi * ‖imVec z‖ ^ 2) * C := by
          rw [integral_exp_neg_pi_sub_sq, mul_one]
  calc ‖(∫ x, g₁ x) + ∫ x, g₂ x‖
      ≤ ‖∫ x, g₁ x‖ + ‖∫ x, g₂ x‖ := norm_add_le _ _
    _ ≤ Real.exp (Real.pi * ‖imVec z‖ ^ 2) * (∫ x, ‖u x‖) +
          Real.exp (Real.pi * ‖imVec z‖ ^ 2) * C := add_le_add hI₁ hI₂
    _ = ((∫ x, ‖u x‖) + C) * Real.exp (Real.pi * ‖imVec z‖ ^ 2) := by ring

/-- Under the `L¹ + L^∞` Gaussian decay condition `exp (π ‖x‖²) • φ ∈ L¹ + L^∞`, the
complexified Fourier–Laplace integrand is Lebesgue integrable for every `z ∈ ℂ²`. -/
theorem integrable_fourierLaplace2_integrand {φ : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hφ : MemL1AddLInfty (fun x ↦ Real.exp (Real.pi * ‖x‖ ^ 2) • φ x))
    (z : EuclideanSpace ℂ (Fin 2)) :
    Integrable
      (fun x : EuclideanSpace ℝ (Fin 2) ↦
        Complex.exp (-(2 * Real.pi * Complex.I * ((x 0 : ℂ) * z 0 + (x 1 : ℂ) * z 1))) * φ x)
      volume := by
  rw [memL1AddLInfty_iff] at hφ
  rcases hφ with ⟨u, v, hdecomp, hu, hv⟩
  exact (fourierLaplace2_split_bound hdecomp hu hv z).1

/-- Additivity of `fourierLaplace2` for signals satisfying the `L¹ + L^∞` Gaussian decay
condition. -/
theorem fourierLaplace2_add {φ₁ φ₂ : EuclideanSpace ℝ (Fin 2) → ℂ}
    (h₁ : MemL1AddLInfty (fun x ↦ Real.exp (Real.pi * ‖x‖ ^ 2) • φ₁ x))
    (h₂ : MemL1AddLInfty (fun x ↦ Real.exp (Real.pi * ‖x‖ ^ 2) • φ₂ x))
    (z : EuclideanSpace ℂ (Fin 2)) :
    fourierLaplace2 (φ₁ + φ₂) z = fourierLaplace2 φ₁ z + fourierLaplace2 φ₂ z := by
  rw [fourierLaplace2_def, fourierLaplace2_def, fourierLaplace2_def,
    ← integral_add (integrable_fourierLaplace2_integrand h₁ z)
      (integrable_fourierLaplace2_integrand h₂ z)]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only [Pi.add_apply]
  ring

/-- Global imaginary-part Gaussian growth bound for `fourierLaplace2 φ`: there exists `K > 0`
such that `‖fourierLaplace2 φ z‖ ≤ K * exp (π ‖imVec z‖²)` for all `z ∈ ℂ²`. -/
theorem exists_norm_fourierLaplace2_le {φ : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hφ : MemL1AddLInfty (fun x ↦ Real.exp (Real.pi * ‖x‖ ^ 2) • φ x)) :
    ∃ K : ℝ, 0 < K ∧ ∀ z : EuclideanSpace ℂ (Fin 2),
      ‖fourierLaplace2 φ z‖ ≤ K * Real.exp (Real.pi * ‖imVec z‖ ^ 2) := by
  rw [memL1AddLInfty_iff] at hφ
  rcases hφ with ⟨u, v, hdecomp, hu, hv⟩
  let K : ℝ := (∫ x : EuclideanSpace ℝ (Fin 2), ‖u x‖) + (eLpNorm v ⊤ volume).toReal + 1
  have hK : 0 < K := by
    have hu_nn : 0 ≤ ∫ x : EuclideanSpace ℝ (Fin 2), ‖u x‖ :=
      integral_nonneg fun _ ↦ norm_nonneg _
    have hv_nn : 0 ≤ (eLpNorm v ⊤ volume).toReal := ENNReal.toReal_nonneg
    dsimp only [K]
    linarith
  refine ⟨K, hK, fun z ↦ ?_⟩
  have hz := (fourierLaplace2_split_bound hdecomp hu hv z).2
  refine hz.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
  dsimp only [K]
  linarith

/-! ### 3. Entire complex differentiability of `fourierLaplace2` -/

private noncomputable def coordProj (i : Fin 2) : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj (R := ℂ) i).comp
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 2 ↦ ℂ)).toContinuousLinearMap

private lemma coordProj_apply (i : Fin 2) (z : EuclideanSpace ℂ (Fin 2)) :
    coordProj i z = z i :=
  rfl

private noncomputable def phaseLin (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ :=
  -(2 * Real.pi * Complex.I) • ((x 0 : ℂ) • coordProj 0 + (x 1 : ℂ) • coordProj 1)

private lemma phaseLin_apply (x : EuclideanSpace ℝ (Fin 2))
    (z : EuclideanSpace ℂ (Fin 2)) :
    phaseLin x z = -(2 * Real.pi * Complex.I * ((x 0 : ℂ) * z 0 + (x 1 : ℂ) * z 1)) := by
  simp only [phaseLin, smul_apply, add_apply, coordProj_apply, smul_eq_mul]
  ring

private lemma continuous_phaseLin : Continuous phaseLin := by
  refine Continuous.const_smul (Continuous.add ?_ ?_) (-(2 * Real.pi * Complex.I))
  · exact (Complex.continuous_ofReal.comp
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)).smul continuous_const
  · exact (Complex.continuous_ofReal.comp
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)).smul continuous_const

private lemma norm_phaseLin_le (x : EuclideanSpace ℝ (Fin 2)) :
    ‖phaseLin x‖ ≤ 4 * Real.pi * ‖x‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
  rw [phaseLin_apply, norm_neg, norm_mul, norm_mul, norm_mul,
    show ‖(2 : ℂ)‖ = 2 by simp,
    show ‖(Real.pi : ℂ)‖ = Real.pi by simp [abs_of_pos Real.pi_pos],
    Complex.norm_I, mul_one]
  have h0 : ‖(x 0 : ℂ) * w 0‖ ≤ ‖x‖ * ‖w‖ := by
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul (PiLp.norm_apply_le x 0) (PiLp.norm_apply_le w 0)
      (norm_nonneg _) (norm_nonneg _)
  have h1 : ‖(x 1 : ℂ) * w 1‖ ≤ ‖x‖ * ‖w‖ := by
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul (PiLp.norm_apply_le x 1) (PiLp.norm_apply_le w 1)
      (norm_nonneg _) (norm_nonneg _)
  have hadd : ‖(x 0 : ℂ) * w 0 + (x 1 : ℂ) * w 1‖ ≤ 2 * ‖x‖ * ‖w‖ :=
    (norm_add_le _ _).trans (by linarith)
  calc 2 * Real.pi * ‖(x 0 : ℂ) * w 0 + (x 1 : ℂ) * w 1‖
      ≤ 2 * Real.pi * (2 * ‖x‖ * ‖w‖) := mul_le_mul_of_nonneg_left hadd (by positivity)
    _ = 4 * Real.pi * ‖x‖ * ‖w‖ := by ring

private lemma norm_imVec_le (z : EuclideanSpace ℂ (Fin 2)) : ‖imVec z‖ ≤ ‖z‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    norm_sq_eq_norm_reVec_sq_add_norm_imVec_sq z]
  linarith [sq_nonneg ‖reVec z‖]

private lemma quadratic_linear_le (a t : ℝ) :
    -Real.pi * t ^ 2 + a * t ≤ a ^ 2 / (2 * Real.pi) - (Real.pi / 2) * t ^ 2 := by
  have hsq : 0 ≤ (Real.pi / 2) * (t - a / Real.pi) ^ 2 :=
    mul_nonneg (half_pos Real.pi_pos).le (sq_nonneg _)
  have hexpand : (Real.pi / 2) * (t - a / Real.pi) ^ 2 =
      (a ^ 2 / (2 * Real.pi) - (Real.pi / 2) * t ^ 2) - (-Real.pi * t ^ 2 + a * t) := by
    field_simp [Real.pi_ne_zero]
    ring
  linarith

/-- Under `exp (π ‖x‖²) • φ ∈ L¹(ℝ², ℂ) + L^∞(ℝ², ℂ)`, the complexified Fourier–Laplace
transform `fourierLaplace2 φ` is entire (`Differentiable ℂ`) on `EuclideanSpace ℂ (Fin 2)`. -/
theorem differentiable_fourierLaplace2 {φ : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hφ : MemL1AddLInfty (fun x ↦ Real.exp (Real.pi * ‖x‖ ^ 2) • φ x)) :
    Differentiable ℂ (fourierLaplace2 φ) := by
  have hφ_copy := hφ
  rw [memL1AddLInfty_iff] at hφ
  rcases hφ with ⟨u, v, hdecomp, hu, hv⟩
  have hφx : ∀ x : EuclideanSpace ℝ (Fin 2),
      φ x = Real.exp (-Real.pi * ‖x‖ ^ 2) • (u x + v x) := by
    intro x
    have hx := congrFun hdecomp x
    dsimp only [Pi.add_apply] at hx
    rw [← hx, smul_smul, ← Real.exp_add,
      show -Real.pi * ‖x‖ ^ 2 + Real.pi * ‖x‖ ^ 2 = 0 by ring, Real.exp_zero, one_smul]
  let C : ℝ := (eLpNorm v ⊤ volume).toReal
  have hv_ae : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))), ‖v x‖ ≤ C := by
    filter_upwards [eNorm_ae_le_eLpNormEssSup v volume] with x hx
    rw [← eLpNorm_exponent_top hv.aestronglyMeasurable] at hx
    simpa [C, eNorm_eq_nnNorm] using ENNReal.toReal_mono hv.eLpNorm_lt_top.ne hx
  let F : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℂ := fun z x ↦
    Complex.exp (phaseLin x z) * φ x
  let F' : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ :=
    fun z x ↦ (Complex.exp (phaseLin x z) * φ x) • phaseLin x
  intro z₀
  let R : ℝ := ‖z₀‖ + 1
  let A : ℝ := (2 * Real.pi * R + 1) ^ 2 / (2 * Real.pi)
  let C_R : ℝ := 4 * Real.pi * Real.exp A
  let bound : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
    C_R * ‖u x‖ + C_R * C * Real.exp (-(Real.pi / 2) * ‖x‖ ^ 2)
  have hF_eq : fourierLaplace2 φ = fun z ↦ ∫ x, F z x := by
    funext z
    rw [fourierLaplace2_def]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only [F]
    rw [phaseLin_apply]
  have hF_meas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (F z) volume := by
    refine Eventually.of_forall fun z ↦ ?_
    exact (integrable_fourierLaplace2_integrand hφ_copy z).1.congr
      (Eventually.of_forall fun x ↦ by dsimp only [F]; rw [phaseLin_apply])
  have hF_int : Integrable (F z₀) volume := by
    exact (integrable_fourierLaplace2_integrand hφ_copy z₀).congr
      (Eventually.of_forall fun x ↦ by dsimp only [F]; rw [phaseLin_apply])
  have hF'_meas : AEStronglyMeasurable (F' z₀) volume :=
    hF_int.aestronglyMeasurable.smul continuous_phaseLin.aestronglyMeasurable
  have hbound_int : Integrable bound volume :=
    (hu.norm.const_mul C_R).add
      ((integrable_exp_neg_mul_sq_norm (half_pos Real.pi_pos)).const_mul (C_R * C))
  have h_bound : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))),
      ∀ z ∈ Metric.ball z₀ 1, ‖F' z x‖ ≤ bound x := by
    filter_upwards [hv_ae] with x hx z hz
    have hz_norm : ‖z‖ ≤ R := by
      have hball : ‖z - z₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      calc ‖z‖ = ‖(z - z₀) + z₀‖ := by simp
        _ ≤ ‖z - z₀‖ + ‖z₀‖ := norm_add_le _ _
        _ ≤ R := by dsimp only [R]; linarith
    have him_le : ‖imVec z‖ ≤ R := (norm_imVec_le z).trans hz_norm
    have hinner_le : ⟪x, imVec z⟫ ≤ R * ‖x‖ := by
      calc ⟪x, imVec z⟫ ≤ ‖x‖ * ‖imVec z‖ := real_inner_le_norm x (imVec z)
        _ ≤ ‖x‖ * R := mul_le_mul_of_nonneg_left him_le (norm_nonneg _)
        _ = R * ‖x‖ := mul_comm _ _
    have hexp_x : ‖x‖ ≤ Real.exp ‖x‖ := by linarith [Real.add_one_le_exp ‖x‖]
    have hker_norm : ‖Complex.exp (phaseLin x z)‖ = Real.exp (2 * Real.pi * ⟪x, imVec z⟫) := by
      rw [phaseLin_apply]
      exact norm_fourierLaplace2_kernel x z
    have hφ_norm : ‖φ x‖ ≤ Real.exp (-Real.pi * ‖x‖ ^ 2) * (‖u x‖ + ‖v x‖) := by
      rw [hφx x, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.exp_pos _).le
    have hpl_norm : ‖phaseLin x‖ ≤ 4 * Real.pi * Real.exp ‖x‖ :=
      (norm_phaseLin_le x).trans (mul_le_mul_of_nonneg_left hexp_x (by positivity))
    have hquad : -Real.pi * ‖x‖ ^ 2 + (2 * Real.pi * R + 1) * ‖x‖ ≤
        A - (Real.pi / 2) * ‖x‖ ^ 2 :=
      quadratic_linear_le (2 * Real.pi * R + 1) ‖x‖
    have hexp_main : Real.exp (-Real.pi * ‖x‖ ^ 2 + 2 * Real.pi * ⟪x, imVec z⟫) *
        Real.exp ‖x‖ ≤ Real.exp A * Real.exp (-(Real.pi / 2) * ‖x‖ ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hlin : -Real.pi * ‖x‖ ^ 2 + 2 * Real.pi * ⟪x, imVec z⟫ + ‖x‖ ≤
          -Real.pi * ‖x‖ ^ 2 + (2 * Real.pi * R + 1) * ‖x‖ := by
        nlinarith [Real.pi_pos]
      linarith
    have hhalf_le : Real.exp (-(Real.pi / 2) * ‖x‖ ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, sq_nonneg ‖x‖])
    calc ‖F' z x‖ = ‖Complex.exp (phaseLin x z)‖ * ‖φ x‖ * ‖phaseLin x‖ := by
          dsimp only [F']
          rw [norm_smul, norm_mul]
      _ ≤ Real.exp (2 * Real.pi * ⟪x, imVec z⟫) *
            (Real.exp (-Real.pi * ‖x‖ ^ 2) * (‖u x‖ + ‖v x‖)) *
            (4 * Real.pi * Real.exp ‖x‖) := by
          rw [hker_norm]
          refine mul_le_mul (mul_le_mul_of_nonneg_left hφ_norm (Real.exp_pos _).le) hpl_norm
            (norm_nonneg _) (mul_nonneg (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le
              (add_nonneg (norm_nonneg _) (norm_nonneg _))))
      _ = 4 * Real.pi * (Real.exp (-Real.pi * ‖x‖ ^ 2 + 2 * Real.pi * ⟪x, imVec z⟫) *
            Real.exp ‖x‖) * (‖u x‖ + ‖v x‖) := by
          have hrearr :
              Real.exp (2 * Real.pi * ⟪x, imVec z⟫) *
                  (Real.exp (-Real.pi * ‖x‖ ^ 2) * (‖u x‖ + ‖v x‖)) *
                  (4 * Real.pi * Real.exp ‖x‖) =
                4 * Real.pi *
                  (Real.exp (-Real.pi * ‖x‖ ^ 2) * Real.exp (2 * Real.pi * ⟪x, imVec z⟫) *
                    Real.exp ‖x‖) * (‖u x‖ + ‖v x‖) := by
            ring
          rw [hrearr, ← Real.exp_add]
      _ ≤ 4 * Real.pi * (Real.exp A * Real.exp (-(Real.pi / 2) * ‖x‖ ^ 2)) *
            (‖u x‖ + C) := by
          refine mul_le_mul
            (mul_le_mul_of_nonneg_left hexp_main (by positivity))
            (add_le_add le_rfl hx)
            (add_nonneg (norm_nonneg _) (norm_nonneg _))
            (by positivity)
      _ = C_R * Real.exp (-(Real.pi / 2) * ‖x‖ ^ 2) * ‖u x‖ +
            C_R * C * Real.exp (-(Real.pi / 2) * ‖x‖ ^ 2) := by
          dsimp only [C_R]; ring
      _ ≤ C_R * 1 * ‖u x‖ + C_R * C * Real.exp (-(Real.pi / 2) * ‖x‖ ^ 2) := by
          gcongr
      _ = bound x := by dsimp only [bound]; ring
  have h_diff : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))),
      ∀ z ∈ Metric.ball z₀ 1, HasFDerivAt (F · x) (F' z x) z := by
    refine Eventually.of_forall fun x z _ ↦ ?_
    have hexp : HasFDerivAt (fun w ↦ Complex.exp (phaseLin x w))
        (Complex.exp (phaseLin x z) • phaseLin x) z :=
      (phaseLin x).hasFDerivAt.cexp
    have hmul : HasFDerivAt (fun w ↦ φ x • Complex.exp (phaseLin x w))
        (φ x • (Complex.exp (phaseLin x z) • phaseLin x)) z :=
      hexp.const_smul (φ x)
    have hF_fun : (fun w ↦ Complex.exp (phaseLin x w) * φ x) =
        fun w ↦ φ x • Complex.exp (phaseLin x w) := by
      funext w
      rw [smul_eq_mul, mul_comm]
    have hF'_eq : (Complex.exp (phaseLin x z) * φ x) • phaseLin x =
        φ x • (Complex.exp (phaseLin x z) • phaseLin x) := by
      rw [smul_smul, mul_comm]
    change HasFDerivAt (fun w ↦ Complex.exp (phaseLin x w) * φ x)
      ((Complex.exp (phaseLin x z) * φ x) • phaseLin x) z
    rw [hF_fun, hF'_eq]
    exact hmul
  rw [hF_eq]
  exact (hasFDerivAt_integral_of_dominated_of_fderiv_le
    (Metric.ball_mem_nhds z₀ one_pos) hF_meas hF_int hF'_meas
    h_bound hbound_int h_diff).differentiableAt

/-! ### 4. Complex 2D Miyachi theorem at `α = β = π` -/

/-- **Complex 2D Miyachi theorem at `α = β = π`**: if `φ : ℝ² → ℂ` satisfies
`exp (π ‖x‖²) • φ ∈ L¹(ℝ², ℂ) + L^∞(ℝ², ℂ)` and `log⁺ (‖𝓕 φ y‖ * exp (π ‖y‖²) / ρ) ∈ L¹(ℝ²)`
for some `ρ > 0`, then `𝓕 φ y = c * exp (-π ‖y‖²)` for some constant `c : ℂ` and all `y ∈ ℝ²`. -/
theorem complex_miyachi_pi {ρ : ℝ} (hρ : 0 < ρ) {φ : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hφ₁ : MemL1AddLInfty (fun x ↦ Real.exp (Real.pi * ‖x‖ ^ 2) • φ x))
    (hφ₂ : MeasureTheory.Integrable
      (fun y : EuclideanSpace ℝ (Fin 2) ↦
        Real.posLog (‖𝓕 φ y‖ * Real.exp (Real.pi * ‖y‖ ^ 2) / ρ))
      MeasureTheory.volume) :
    ∃ c : ℂ, ∀ y : EuclideanSpace ℝ (Fin 2),
      𝓕 φ y = c * (Real.exp (-Real.pi * ‖y‖ ^ 2) : ℂ) := by
  obtain ⟨K, hK, hbound⟩ := exists_norm_fourierLaplace2_le hφ₁
  have hFL_diff := differentiable_fourierLaplace2 hφ₁
  let h : EuclideanSpace ℂ (Fin 2) → ℂ := fun z ↦
    (ρ : ℂ)⁻¹ * Complex.exp ((Real.pi : ℂ) * (coordProj 0 z ^ 2 + coordProj 1 z ^ 2)) *
      fourierLaplace2 φ z
  have hh_diff : Differentiable ℂ h := by
    have hexp : Differentiable ℂ (fun z : EuclideanSpace ℂ (Fin 2) ↦
        Complex.exp ((Real.pi : ℂ) * (coordProj 0 z ^ 2 + coordProj 1 z ^ 2))) :=
      (((coordProj 0).differentiable.pow 2).add
        ((coordProj 1).differentiable.pow 2)).const_mul (Real.pi : ℂ) |>.cexp
    exact (hexp.const_mul (ρ : ℂ)⁻¹).mul hFL_diff
  have hre_quad : ∀ z : EuclideanSpace ℂ (Fin 2),
      ((Real.pi : ℂ) * (coordProj 0 z ^ 2 + coordProj 1 z ^ 2)).re =
        Real.pi * ‖reVec z‖ ^ 2 - Real.pi * ‖imVec z‖ ^ 2 := by
    intro z
    rw [coordProj_apply, coordProj_apply, norm_reVec_sq, norm_imVec_sq]
    simp only [sq, Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    ring
  have hh_growth : ∀ z : EuclideanSpace ℂ (Fin 2),
      ‖h z‖ ≤ (K / ρ) * Real.exp (Real.pi * ‖reVec z‖ ^ 2) := by
    intro z
    dsimp only [h]
    rw [norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hρ.le,
      Complex.norm_exp, hre_quad z, sub_eq_add_neg, Real.exp_add]
    calc ρ⁻¹ * (Real.exp (Real.pi * ‖reVec z‖ ^ 2) * Real.exp (-(Real.pi * ‖imVec z‖ ^ 2))) *
          ‖fourierLaplace2 φ z‖
        ≤ ρ⁻¹ * (Real.exp (Real.pi * ‖reVec z‖ ^ 2) * Real.exp (-(Real.pi * ‖imVec z‖ ^ 2))) *
            (K * Real.exp (Real.pi * ‖imVec z‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (hbound z)
            (mul_nonneg (inv_nonneg.mpr hρ.le)
              (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le))
      _ = (K / ρ) * Real.exp (Real.pi * ‖reVec z‖ ^ 2) *
            (Real.exp (-(Real.pi * ‖imVec z‖ ^ 2)) * Real.exp (Real.pi * ‖imVec z‖ ^ 2)) := by
          ring
      _ = (K / ρ) * Real.exp (Real.pi * ‖reVec z‖ ^ 2) := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have h_ofRealVec_quad : ∀ y : EuclideanSpace ℝ (Fin 2),
      (Real.pi : ℂ) * (coordProj 0 (ofRealVec y) ^ 2 + coordProj 1 (ofRealVec y) ^ 2) =
        ((Real.pi * ‖y‖ ^ 2 : ℝ) : ℂ) := by
    intro y
    rw [coordProj_apply, coordProj_apply, ofRealVec_apply, ofRealVec_apply,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    push_cast
    ring
  have h_ofRealVec_norm : ∀ y : EuclideanSpace ℝ (Fin 2),
      ‖h (ofRealVec y)‖ = ‖𝓕 φ y‖ * Real.exp (Real.pi * ‖y‖ ^ 2) / ρ := by
    intro y
    dsimp only [h]
    rw [norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hρ.le,
      h_ofRealVec_quad y, ← Complex.ofReal_exp, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, fourierLaplace2_ofRealVec]
    ring
  have hh_log : Integrable
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.posLog ‖h (ofRealVec y)‖) volume := by
    refine hφ₂.congr (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [h_ofRealVec_norm y]
  obtain ⟨c₀, hc₀⟩ := entire_const_of_re_sq_growth_and_posLog_integrable
    hh_diff (div_pos hK hρ) Real.pi_pos hh_growth hh_log
  refine ⟨(ρ : ℂ) * c₀, fun y ↦ ?_⟩
  have hy := hc₀ (ofRealVec y)
  dsimp only [h] at hy
  rw [h_ofRealVec_quad y, ← Complex.ofReal_exp, fourierLaplace2_ofRealVec] at hy
  have hρ_ne : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
  have hexp_prod :
      (Real.exp (-Real.pi * ‖y‖ ^ 2) : ℂ) * (Real.exp (Real.pi * ‖y‖ ^ 2) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero,
      Complex.ofReal_one]
  calc 𝓕 φ y
      = ((ρ : ℂ) * (Real.exp (-Real.pi * ‖y‖ ^ 2) : ℂ)) *
          ((ρ : ℂ)⁻¹ * (Real.exp (Real.pi * ‖y‖ ^ 2) : ℂ) * 𝓕 φ y) := by
        calc 𝓕 φ y
            = ((ρ : ℂ) * (ρ : ℂ)⁻¹) *
                ((Real.exp (-Real.pi * ‖y‖ ^ 2) : ℂ) * (Real.exp (Real.pi * ‖y‖ ^ 2) : ℂ)) *
                𝓕 φ y := by rw [mul_inv_cancel₀ hρ_ne, hexp_prod, one_mul, one_mul]
          _ = ((ρ : ℂ) * (Real.exp (-Real.pi * ‖y‖ ^ 2) : ℂ)) *
                ((ρ : ℂ)⁻¹ * (Real.exp (Real.pi * ‖y‖ ^ 2) : ℂ) * 𝓕 φ y) := by ring
    _ = ((ρ : ℂ) * (Real.exp (-Real.pi * ‖y‖ ^ 2) : ℂ)) * c₀ := by rw [hy]
    _ = ((ρ : ℂ) * c₀) * (Real.exp (-Real.pi * ‖y‖ ^ 2) : ℂ) := by ring

/-! ### 5. Benchmark calibration check on the isotropic Gaussian -/

/-- Exact complexified Fourier–Laplace transform of the critical Gaussian
`φ(x) = exp (-π ‖x‖²)`: `fourierLaplace2 φ z = exp (-π (z₀² + z₁²))` for all `z ∈ ℂ²`. -/
theorem fourierLaplace2_gaussian_pi (z : EuclideanSpace ℂ (Fin 2)) :
    fourierLaplace2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ (Real.exp (-Real.pi * ‖x‖ ^ 2) : ℂ)) z =
      Complex.exp (-(Real.pi : ℂ) * (z 0 ^ 2 + z 1 ^ 2)) := by
  rw [fourierLaplace2_def]
  rw [← (PiLp.volume_preserving_toLp (Fin 2)).integral_comp
    (MeasurableEquiv.toLp 2 _).measurableEmbedding]
  rw [← (volume_preserving_finTwoArrow ℝ).symm.integral_comp
    MeasurableEquiv.finTwoArrow.symm.measurableEmbedding]
  let g : ℂ → ℝ → ℂ := fun w t ↦
    Complex.exp (-(Real.pi : ℂ) * (t : ℂ) ^ 2 + (-(2 * Real.pi * Complex.I * w)) * (t : ℂ) + 0)
  have hg_val : ∀ w : ℂ, ∫ t : ℝ, g w t = Complex.exp (-(Real.pi : ℂ) * w ^ 2) := by
    intro w
    dsimp only [g]
    rw [integral_cexp_quadratic (b := -((Real.pi : ℂ)))
      (by simpa [Complex.neg_re] using Real.pi_pos)]
    have hdiv : (Real.pi : ℂ) / -(-(Real.pi : ℂ)) = 1 := by
      rw [neg_neg, div_self (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)]
    have harg : (0 : ℂ) - (-(2 * Real.pi * Complex.I * w)) ^ 2 / (4 * -((Real.pi : ℂ))) =
        -(Real.pi : ℂ) * w ^ 2 := by
      have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      field_simp [hpi_ne]
      simp only [Complex.I_sq]
      ring
    rw [hdiv, Complex.one_cpow, one_mul, harg]
  have hprod_eq :
      (fun p : ℝ × ℝ ↦
        Complex.exp (-(2 * Real.pi * Complex.I *
          (((WithLp.toLp 2 (MeasurableEquiv.finTwoArrow.symm p) 0 : ℝ) : ℂ) * z 0 +
            ((WithLp.toLp 2 (MeasurableEquiv.finTwoArrow.symm p) 1 : ℝ) : ℂ) * z 1))) *
          ((Real.exp (-Real.pi *
            ‖WithLp.toLp 2 (MeasurableEquiv.finTwoArrow.symm p)‖ ^ 2) : ℝ) : ℂ)) =
      fun p : ℝ × ℝ ↦ g (z 0) p.1 * g (z 1) p.2 := by
    funext p
    have hnorm : ‖WithLp.toLp 2 (MeasurableEquiv.finTwoArrow.symm p)‖ ^ 2 =
        p.1 ^ 2 + p.2 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      rfl
    have h0 : WithLp.toLp 2 (MeasurableEquiv.finTwoArrow.symm p) 0 = p.1 := rfl
    have h1 : WithLp.toLp 2 (MeasurableEquiv.finTwoArrow.symm p) 1 = p.2 := rfl
    rw [h0, h1, hnorm, Complex.ofReal_exp]
    dsimp only [g]
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  change (∫ p : ℝ × ℝ, _ ∂(volume.prod volume)) = _
  rw [hprod_eq, integral_prod_mul (g (z 0)) (g (z 1)), hg_val (z 0), hg_val (z 1),
    ← Complex.exp_add]
  congr 1
  ring

/-- Non-vacuity benchmark: the nonzero Gaussian `φ(x) = exp (-π ‖x‖²)` jointly satisfies both
hypotheses of `complex_miyachi_pi` at `ρ = 1`, with `𝓕 φ y = exp (-π ‖y‖²)`. -/
theorem complex_miyachi_pi_benchmark_gaussian :
    let φ : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦ (Real.exp (-Real.pi * ‖x‖ ^ 2) : ℂ)
    MemL1AddLInfty (fun x ↦ Real.exp (Real.pi * ‖x‖ ^ 2) • φ x) ∧
      MeasureTheory.Integrable
        (fun y : EuclideanSpace ℝ (Fin 2) ↦
          Real.posLog (‖𝓕 φ y‖ * Real.exp (Real.pi * ‖y‖ ^ 2) / 1))
        MeasureTheory.volume ∧
      ∀ y : EuclideanSpace ℝ (Fin 2), 𝓕 φ y = (Real.exp (-Real.pi * ‖y‖ ^ 2) : ℂ) := by
  intro φ
  have hconst : (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (Real.pi * ‖x‖ ^ 2) • φ x) =
      fun _ ↦ (1 : ℂ) := by
    funext x
    dsimp only [φ]
    rw [Complex.real_smul, ← Complex.ofReal_mul, ← Real.exp_add,
      show Real.pi * ‖x‖ ^ 2 + -Real.pi * ‖x‖ ^ 2 = 0 by ring, Real.exp_zero, Complex.ofReal_one]
  have hmem : MemL1AddLInfty (fun x ↦ Real.exp (Real.pi * ‖x‖ ^ 2) • φ x) := by
    rw [hconst]
    exact MemL1AddLInfty.of_memLp_top
      (memLp_top_of_bound aestronglyMeasurable_const 1 (Eventually.of_forall fun _ ↦ by simp))
  have hFT : ∀ y : EuclideanSpace ℝ (Fin 2),
      𝓕 φ y = (Real.exp (-Real.pi * ‖y‖ ^ 2) : ℂ) := by
    intro y
    rw [← fourierLaplace2_ofRealVec, fourierLaplace2_gaussian_pi]
    have harg : -(Real.pi : ℂ) * (ofRealVec y 0 ^ 2 + ofRealVec y 1 ^ 2) =
        ((-Real.pi * ‖y‖ ^ 2 : ℝ) : ℂ) := by
      rw [ofRealVec_apply, ofRealVec_apply, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      push_cast
      ring
    rw [harg, ← Complex.ofReal_exp]
  have hlog : (fun y : EuclideanSpace ℝ (Fin 2) ↦
      Real.posLog (‖𝓕 φ y‖ * Real.exp (Real.pi * ‖y‖ ^ 2) / 1)) = fun _ ↦ 0 := by
    funext y
    rw [hFT y, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add,
      show -Real.pi * ‖y‖ ^ 2 + Real.pi * ‖y‖ ^ 2 = 0 by ring, Real.exp_zero, div_one]
    exact Real.posLog_one
  exact ⟨hmem, hlog ▸ integrable_zero _ _ _, hFT⟩

end Papers.arxiv_1711_07519
