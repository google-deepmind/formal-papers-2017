module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mehmet Niyazi Cankaya, Olcay Arslan, "On
   the Robustness and Asymptotic Properties for Maximum Likelihood Estimators of Parameters in
   Exponential Power and its Scale Mixture Form Distributions", arXiv:1707.05857 (v1),
   https://arxiv.org/abs/1707.05857. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1707_05857.AsymptoticGeneral
public import Papers.arxiv_1707_05857.DistributionsESEP

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# ESEP Fisher Information Matrix, Determinant Positivity, and Inverse Covariance

This module formalizes in Lean with standard axioms the Fisher information matrix algebra, global
determinant positivity for all `α > 1`, positive definiteness, closed-form inverse Fisher
covariance matrix (Equations (4.1)–(4.6)), Table 1 ESN values, and note counterexamples
for the epsilon-skew exponential power distribution `ESEP(θ, σ, ε, α)` from Section 4.1 of
`arXiv:1707.05857v1` (`MCOA3.tex`, lines 420–495). It is publicly
re-exported by `Papers.arxiv_1707_05857.AsymptoticESEP`.
-/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory Metric ProbabilityTheory Set WithLp
open scoped ENNReal NNReal RealInnerProductSpace Topology BigOperators

namespace Papers.arxiv_1707_05857

/-! ### 1. ESEP Parameter Space, Density, Fisher Matrix, and Exact Algebra -/

/-- Valid parameter space `Ω_param = {τ = (θ, σ, ε) | 0 < σ ∧ ε ∈ (-1, 1)}` for fixed-shape
`ESEP(θ, σ, ε, α)` in `EuclideanSpace ℝ (Fin 3)`. -/
def esepParamSpace : Set (EuclideanSpace ℝ (Fin 3)) :=
  {τ | 0 < τ 1 ∧ τ 2 ∈ Ioo (-1) 1}

/-- Unfolding lemma for `esepParamSpace`. -/
theorem esepParamSpace_def :
    esepParamSpace = {τ : EuclideanSpace ℝ (Fin 3) | 0 < τ 1 ∧ τ 2 ∈ Ioo (-1) 1} :=
  rfl

/-- Membership characterization for `esepParamSpace`. -/
@[simp, grind =]
theorem mem_esepParamSpace_iff {τ : EuclideanSpace ℝ (Fin 3)} :
    τ ∈ esepParamSpace ↔ 0 < τ 1 ∧ τ 2 ∈ Ioo (-1) 1 :=
  Iff.rfl

/-- Parametric ESEP density indexed by `τ = (θ, σ, ε) : EuclideanSpace ℝ (Fin 3)` for fixed `α`. -/
def esepParamDensity (α : ℝ) (τ : EuclideanSpace ℝ (Fin 3)) (x : ℝ) : ℝ :=
  esepPDFReal (τ 0) (τ 1) (τ 2) α x

/-- Unfolding lemma for `esepParamDensity`. -/
theorem esepParamDensity_def (α : ℝ) (τ : EuclideanSpace ℝ (Fin 3)) (x : ℝ) :
    esepParamDensity α τ x = esepPDFReal (τ 0) (τ 1) (τ 2) α x :=
  rfl

/-- Coordinate evaluation of `esepParamDensity` at `WithLp.toLp 2 ![θ, σ, ε]`. -/
@[simp, grind =]
theorem esepParamDensity_toLp (α θ σ ε x : ℝ) :
    esepParamDensity α (toLp 2 ![θ, σ, ε]) x = esepPDFReal θ σ ε α x :=
  rfl

/-- `paramMeasure (esepParamDensity α) volume τ` coincides with
`esepMeasure (τ 0) (τ 1) (τ 2) α`. -/
theorem paramMeasure_esepParamDensity (α : ℝ) (τ : EuclideanSpace ℝ (Fin 3)) :
    paramMeasure (esepParamDensity α) volume τ = esepMeasure (τ 0) (τ 1) (τ 2) α :=
  rfl

/-- Common Fisher determinant factor
`D(α) = Γ(1 + 1/α) Γ(1 - 1/α) α² - Γ(1 - 1/α) Γ(1 + 1/α) - α²` appearing in Equations
(4.1)–(4.6). -/
def esepFisherDenom (α : ℝ) : ℝ :=
  Real.Gamma (1 + α⁻¹) * Real.Gamma (1 - α⁻¹) * α ^ 2 -
    Real.Gamma (1 - α⁻¹) * Real.Gamma (1 + α⁻¹) - α ^ 2

/-- Unfolding lemma for `esepFisherDenom`. -/
theorem esepFisherDenom_def (α : ℝ) :
    esepFisherDenom α =
      Real.Gamma (1 + α⁻¹) * Real.Gamma (1 - α⁻¹) * α ^ 2 -
        Real.Gamma (1 - α⁻¹) * Real.Gamma (1 + α⁻¹) - α ^ 2 :=
  rfl

/-- Exact single-observation Fisher information matrix `I₁(θ, σ, ε)` of `ESEP(θ, σ, ε, α)` for
`1 < α`. Note the negative off-diagonal `(0, 2)` and `(2, 0)` entry
`- α² / (√2 σ Γ(1/α) (1 - ε²))`. -/
def esepSingleFisherMatrix (σ ε α : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![
    ![α * (α - 1) * Real.Gamma (1 - α⁻¹) / (2 * σ ^ 2 * Real.Gamma α⁻¹ * (1 - ε ^ 2)),
      0,
      -(α ^ 2 / (√2 * σ * Real.Gamma α⁻¹ * (1 - ε ^ 2)))],
    ![0,
      -1 / σ ^ 2 + α * (α + 1) * Real.Gamma (1 + α⁻¹) / (Real.Gamma α⁻¹ * σ ^ 2),
      0],
    ![-(α ^ 2 / (√2 * σ * Real.Gamma α⁻¹ * (1 - ε ^ 2))),
      0,
      α * (α + 1) * Real.Gamma (1 + α⁻¹) / (Real.Gamma α⁻¹ * (1 - ε ^ 2))]
  ]

/-- Unfolding lemma for `esepSingleFisherMatrix`. -/
theorem esepSingleFisherMatrix_def (σ ε α : ℝ) :
    esepSingleFisherMatrix σ ε α =
      ![
        ![α * (α - 1) * Real.Gamma (1 - α⁻¹) / (2 * σ ^ 2 * Real.Gamma α⁻¹ * (1 - ε ^ 2)),
          0,
          -(α ^ 2 / (√2 * σ * Real.Gamma α⁻¹ * (1 - ε ^ 2)))],
        ![0,
          -1 / σ ^ 2 + α * (α + 1) * Real.Gamma (1 + α⁻¹) / (Real.Gamma α⁻¹ * σ ^ 2),
          0],
        ![-(α ^ 2 / (√2 * σ * Real.Gamma α⁻¹ * (1 - ε ^ 2))),
          0,
          α * (α + 1) * Real.Gamma (1 + α⁻¹) / (Real.Gamma α⁻¹ * (1 - ε ^ 2))]
      ] :=
  rfl

/-- Sample Fisher information matrix `n • esepSingleFisherMatrix σ ε α` for sample size `n`. -/
def esepSampleFisherMatrix (n : ℕ) (σ ε α : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (n : ℝ) • esepSingleFisherMatrix σ ε α

/-- Unfolding lemma for `esepSampleFisherMatrix`. -/
theorem esepSampleFisherMatrix_def (n : ℕ) (σ ε α : ℝ) :
    esepSampleFisherMatrix n σ ε α = (n : ℝ) • esepSingleFisherMatrix σ ε α :=
  rfl

/-- Entry `(1, 1)` of `esepSingleFisherMatrix σ ε α` simplifies to `α / σ²` for `α > 0` and
`σ ≠ 0`. -/
@[simp]
theorem esepSingleFisherMatrix_one_one {σ ε α : ℝ} (hσ : σ ≠ 0) (hα : 0 < α) :
    esepSingleFisherMatrix σ ε α 1 1 = α / σ ^ 2 := by
  have hG : Real.Gamma α⁻¹ ≠ 0 := (Real.Gamma_pos_of_pos (inv_pos.mpr hα)).ne'
  have hG1 : Real.Gamma (1 + α⁻¹) = α⁻¹ * Real.Gamma α⁻¹ := by
    rw [add_comm, Real.Gamma_add_one (inv_ne_zero hα.ne')]
  simp only [esepSingleFisherMatrix, Matrix.cons_val_one, Matrix.cons_val_zero]
  rw [hG1]
  field_simp [hσ, hα.ne', hG]
  ring

/-- Entry `(2, 2)` of `esepSingleFisherMatrix σ ε α` simplifies to `(α + 1) / (1 - ε²)` for
`α > 0`. -/
@[simp]
theorem esepSingleFisherMatrix_two_two {σ ε α : ℝ} (hα : 0 < α) :
    esepSingleFisherMatrix σ ε α 2 2 = (α + 1) / (1 - ε ^ 2) := by
  have hG : Real.Gamma α⁻¹ ≠ 0 := (Real.Gamma_pos_of_pos (inv_pos.mpr hα)).ne'
  have hG1 : Real.Gamma (1 + α⁻¹) = α⁻¹ * Real.Gamma α⁻¹ := by
    rw [add_comm, Real.Gamma_add_one (inv_ne_zero hα.ne')]
  simp only [esepSingleFisherMatrix, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  rw [hG1]
  by_cases hε : 1 - ε ^ 2 = 0
  · simp [hε]
  · field_simp [hα.ne', hG, hε]

/-- Entry `(0, 0)` of `esepSingleFisherMatrix σ ε α`. -/
@[simp]
theorem esepSingleFisherMatrix_zero_zero (σ ε α : ℝ) :
    esepSingleFisherMatrix σ ε α 0 0 =
      α * (α - 1) * Real.Gamma (1 - α⁻¹) / (2 * σ ^ 2 * Real.Gamma α⁻¹ * (1 - ε ^ 2)) :=
  rfl

/-- Entry `(0, 2)` of `esepSingleFisherMatrix σ ε α`. -/
@[simp]
theorem esepSingleFisherMatrix_zero_two (σ ε α : ℝ) :
    esepSingleFisherMatrix σ ε α 0 2 = -(α ^ 2 / (√2 * σ * Real.Gamma α⁻¹ * (1 - ε ^ 2))) :=
  rfl

/-- Entry `(2, 0)` of `esepSingleFisherMatrix σ ε α`. -/
@[simp]
theorem esepSingleFisherMatrix_two_zero (σ ε α : ℝ) :
    esepSingleFisherMatrix σ ε α 2 0 = -(α ^ 2 / (√2 * σ * Real.Gamma α⁻¹ * (1 - ε ^ 2))) :=
  rfl

/-- `esepSingleFisherMatrix σ ε α` is symmetric (Hermitian over `ℝ`). -/
theorem isHermitian_esepSingleFisherMatrix (σ ε α : ℝ) :
    (esepSingleFisherMatrix σ ε α).IsHermitian := by
  ext i j
  rw [Matrix.conjTranspose_apply, star_trivial]
  fin_cases i <;> fin_cases j <;> simp [esepSingleFisherMatrix]

/-- `esepSampleFisherMatrix n σ ε α` is symmetric (Hermitian over `ℝ`). -/
theorem isHermitian_esepSampleFisherMatrix (n : ℕ) (σ ε α : ℝ) :
    (esepSampleFisherMatrix n σ ε α).IsHermitian :=
  (isHermitian_esepSingleFisherMatrix σ ε α).smul (IsSelfAdjoint.all (n : ℝ))

private lemma gamma_inv_two_eq_sqrt_pi : Real.Gamma (2 : ℝ)⁻¹ = √Real.pi := by
  rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, Real.Gamma_one_half_eq]

private lemma gamma_one_add_inv_two_eq : Real.Gamma (1 + (2 : ℝ)⁻¹) = √Real.pi / 2 := by
  rw [add_comm, Real.Gamma_add_one (by norm_num), gamma_inv_two_eq_sqrt_pi]; ring

/-- ESN (`α = 2`) specialization of `esepSingleFisherMatrix σ ε 2`. -/
theorem esepSingleFisherMatrix_two {σ ε : ℝ} (hσ : σ ≠ 0) :
    esepSingleFisherMatrix σ ε 2 =
      ![
        ![1 / (σ ^ 2 * (1 - ε ^ 2)), 0, -(2 * √2 / (σ * √Real.pi * (1 - ε ^ 2)))],
        ![0, 2 / σ ^ 2, 0],
        ![-(2 * √2 / (σ * √Real.pi * (1 - ε ^ 2))), 0, 3 / (1 - ε ^ 2)]
      ] := by
  have h12 : (1 - (2 : ℝ)⁻¹ : ℝ) = (2 : ℝ)⁻¹ := by norm_num
  have hGhalf := gamma_inv_two_eq_sqrt_pi
  have hsqrtpi : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hsqrt2 : √2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hsq2 : √2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
  have h11 : esepSingleFisherMatrix σ ε 2 1 1 = 2 / σ ^ 2 :=
    esepSingleFisherMatrix_one_one hσ two_pos
  have h22 : esepSingleFisherMatrix σ ε 2 2 2 = 3 / (1 - ε ^ 2) := by
    rw [esepSingleFisherMatrix_two_two two_pos]; norm_num
  ext i j
  fin_cases i <;> fin_cases j
  · change esepSingleFisherMatrix σ ε 2 0 0 = 1 / (σ ^ 2 * (1 - ε ^ 2))
    rw [esepSingleFisherMatrix_zero_zero, h12, hGhalf]
    by_cases hε : 1 - ε ^ 2 = 0
    · simp [hε]
    · field_simp [hσ, hsqrtpi, hε]; ring
  · rfl
  · change esepSingleFisherMatrix σ ε 2 0 2 = -(2 * √2 / (σ * √Real.pi * (1 - ε ^ 2)))
    rw [esepSingleFisherMatrix_zero_two, hGhalf]
    by_cases hε : 1 - ε ^ 2 = 0
    · simp [hε]
    · field_simp [hσ, hsqrtpi, hsqrt2, hε]; simp [hsq2]
  · rfl
  · exact h11
  · rfl
  · change esepSingleFisherMatrix σ ε 2 2 0 = -(2 * √2 / (σ * √Real.pi * (1 - ε ^ 2)))
    rw [esepSingleFisherMatrix_two_zero, hGhalf]
    by_cases hε : 1 - ε ^ 2 = 0
    · simp [hε]
    · field_simp [hσ, hsqrtpi, hsqrt2, hε]; simp [hsq2]
  · rfl
  · exact h22

/-! ### 2. Positivity of `esepFisherDenom α` for All `α > 1` -/

/-- Auxiliary polynomial Taylor bound `Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120` for `0 ≤ x`. -/
private theorem sin_le_poly5 {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  let g4 : ℝ → ℝ := fun t ↦ Real.cos t - (1 - t ^ 2 / 2)
  let g3 : ℝ → ℝ := fun t ↦ Real.sin t - (t - t ^ 3 / 6)
  let g2 : ℝ → ℝ := fun t ↦ (1 - Real.cos t) - (t ^ 2 / 2 - t ^ 4 / 24)
  let g1 : ℝ → ℝ := fun t ↦ (t - Real.sin t) - (t ^ 3 / 6 - t ^ 5 / 120)
  have hd4 : ∀ t : ℝ, HasDerivAt g4 (-Real.sin t + t) t := fun t ↦
    ((Real.hasDerivAt_cos t).fun_sub
      ((hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_pow 2 t).div_const 2))).congr_deriv
      (by ring)
  have hg4_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ g4 t := fun t _ ↦
    sub_nonneg.mpr Real.one_sub_sq_div_two_le_cos
  have hd3 : ∀ t : ℝ, HasDerivAt g3 (g4 t) t := fun t ↦
    ((Real.hasDerivAt_sin t).fun_sub
      ((hasDerivAt_id t).fun_sub ((hasDerivAt_pow 3 t).div_const 6))).congr_deriv
      (by dsimp [g4]; ring)
  have hg3_mono : MonotoneOn g3 (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun t ht ↦ by
      rw [(hd3 t).deriv]; exact hg4_nn t (mem_Ici.mp (interior_subset ht))
  have hg3_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ g3 t := fun t ht ↦ by
    have h0 : g3 0 = 0 := by dsimp [g3]; simp
    exact h0 ▸ hg3_mono (le_rfl : (0 : ℝ) ∈ Ici 0) ht ht
  have hd2 : ∀ t : ℝ, HasDerivAt g2 (g3 t) t := fun t ↦
    (((hasDerivAt_const t (1 : ℝ)).fun_sub (Real.hasDerivAt_cos t)).fun_sub
      (((hasDerivAt_pow 2 t).div_const 2).fun_sub ((hasDerivAt_pow 4 t).div_const 24))).congr_deriv
      (by dsimp [g3]; ring)
  have hg2_mono : MonotoneOn g2 (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun t ht ↦ by
      rw [(hd2 t).deriv]; exact hg3_nn t (mem_Ici.mp (interior_subset ht))
  have hg2_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ g2 t := fun t ht ↦ by
    have h0 : g2 0 = 0 := by dsimp [g2]; simp
    exact h0 ▸ hg2_mono (le_rfl : (0 : ℝ) ∈ Ici 0) ht ht
  have hd1 : ∀ t : ℝ, HasDerivAt g1 (g2 t) t := fun t ↦
    (((hasDerivAt_id t).fun_sub (Real.hasDerivAt_sin t)).fun_sub
      (((hasDerivAt_pow 3 t).div_const 6).fun_sub ((hasDerivAt_pow 5 t).div_const 120))).congr_deriv
      (by dsimp [g2]; ring)
  have hg1_mono : MonotoneOn g1 (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun t ht ↦ by
      rw [(hd1 t).deriv]; exact hg2_nn t (mem_Ici.mp (interior_subset ht))
  have hg1_nn : 0 ≤ g1 x := by
    have h0 : g1 0 = 0 := by dsimp [g1]; simp
    exact h0 ▸ hg1_mono (le_rfl : (0 : ℝ) ∈ Ici 0) hx hx
  dsimp [g1] at hg1_nn
  linarith

/-- Trigonometric core inequality `Real.sin (π * t) < π * t * (1 - t ^ 2)` for all `t ∈ (0, 1)`. -/
private theorem sin_pi_mul_lt_pi_mul_one_sub_sq {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    Real.sin (Real.pi * t) < Real.pi * t * (1 - t ^ 2) := by
  by_cases hsplit : t ≤ 5 / 8
  · let x : ℝ := Real.pi * t
    have hx_pos : 0 < x := mul_pos Real.pi_pos ht0
    have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hpi_lt : Real.pi < (4 : ℝ) := Real.pi_lt_four
    have hx_le : x ≤ 5 / 2 := by dsimp [x]; nlinarith
    have hsin : Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := sin_le_poly5 hx_pos.le
    have hx_sq_le : x ^ 2 ≤ 25 / 4 := by nlinarith
    have hpi_sq_gt : (9 : ℝ) < Real.pi ^ 2 := by nlinarith
    have hnum_lt : x ^ 2 / 120 + 1 / Real.pi ^ 2 < 1 / 6 := by
      have h1 : x ^ 2 / 120 ≤ (25 / 4) / 120 := by linarith
      have h2 : 1 / Real.pi ^ 2 < 1 / 9 := one_div_lt_one_div_of_lt (by norm_num) hpi_sq_gt
      linarith
    have hx3 : x ^ 3 * (x ^ 2 / 120 + 1 / Real.pi ^ 2) < x ^ 3 * (1 / 6) :=
      mul_lt_mul_of_pos_left hnum_lt (pow_pos hx_pos 3)
    have hpoly : x - x ^ 3 / 6 + x ^ 5 / 120 < x * (1 - t ^ 2) := by
      have ht_eq : t = x / Real.pi := by dsimp [x]; field_simp [Real.pi_pos.ne']
      rw [ht_eq]
      have hsub : x * (1 - (x / Real.pi) ^ 2) - (x - x ^ 3 / 6 + x ^ 5 / 120) =
          x ^ 3 * (1 / 6) - x ^ 3 * (x ^ 2 / 120 + 1 / Real.pi ^ 2) := by ring
      linarith
    exact hsin.trans_lt hpoly
  · have hgt : 5 / 8 < t := lt_of_not_ge hsplit
    have h1mt : 0 ≤ Real.pi * (1 - t) := mul_nonneg Real.pi_pos.le (sub_nonneg.mpr ht1.le)
    have hsin_eq : Real.sin (Real.pi * t) = Real.sin (Real.pi * (1 - t)) := by
      rw [mul_sub, mul_one, Real.sin_pi_sub]
    have hsin_le : Real.sin (Real.pi * (1 - t)) ≤ Real.pi * (1 - t) := Real.sin_le h1mt
    have hprod_gt : 1 < t * (1 + t) := by nlinarith
    have hpi1mt_pos : 0 < Real.pi * (1 - t) := mul_pos Real.pi_pos (sub_pos.mpr ht1)
    have hlt : Real.pi * (1 - t) < Real.pi * t * (1 - t ^ 2) := by
      calc
        Real.pi * (1 - t) = (Real.pi * (1 - t)) * 1 := (mul_one _).symm
        _ < (Real.pi * (1 - t)) * (t * (1 + t)) := mul_lt_mul_of_pos_left hprod_gt hpi1mt_pos
        _ = Real.pi * t * (1 - t ^ 2) := by ring
    exact (hsin_eq.symm ▸ hsin_le).trans_lt hlt

/-- **Global Fisher determinant positivity for all `α > 1`**: `0 < esepFisherDenom α`. -/
theorem esepFisherDenom_pos {α : ℝ} (hα : 1 < α) : 0 < esepFisherDenom α := by
  let t : ℝ := α⁻¹
  have ht0 : 0 < t := inv_pos.mpr (by linarith)
  have ht1 : t < 1 := inv_lt_one_of_one_lt₀ hα
  have hG1 : Real.Gamma (1 + t) = t * Real.Gamma t := by
    rw [add_comm, Real.Gamma_add_one ht0.ne']
  have hrefl : Real.Gamma t * Real.Gamma (1 - t) = Real.pi / Real.sin (Real.pi * t) :=
    Real.Gamma_mul_Gamma_one_sub t
  have hsin_pos : 0 < Real.sin (Real.pi * t) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ht0) (by nlinarith [Real.pi_pos, ht1])
  have hsin_lt : Real.sin (Real.pi * t) < Real.pi * t * (1 - t ^ 2) :=
    sin_pi_mul_lt_pi_mul_one_sub_sq ht0 ht1
  have hpi_gt : 1 < Real.pi * t * (1 - t ^ 2) / Real.sin (Real.pi * t) :=
    (one_lt_div hsin_pos).mpr hsin_lt
  have hden_eq : t ^ 2 * esepFisherDenom α =
      Real.pi * t * (1 - t ^ 2) / Real.sin (Real.pi * t) - 1 := by
    have hα_eq : α = t⁻¹ := (inv_inv α).symm
    dsimp [esepFisherDenom]
    change t ^ 2 * (Real.Gamma (1 + t) * Real.Gamma (1 - t) * α ^ 2 -
      Real.Gamma (1 - t) * Real.Gamma (1 + t) - α ^ 2) = _
    rw [hG1]
    have hmul : t * Real.Gamma t * Real.Gamma (1 - t) = t * (Real.pi / Real.sin (Real.pi * t)) := by
      rw [mul_assoc, hrefl]
    have hmul' : Real.Gamma (1 - t) * (t * Real.Gamma t) =
        t * (Real.pi / Real.sin (Real.pi * t)) := by
      rw [mul_comm (Real.Gamma (1 - t)), hmul]
    rw [hmul, hmul', hα_eq]
    field_simp [ht0.ne', hsin_pos.ne']
  have hprod_pos : 0 < t ^ 2 * esepFisherDenom α := by linarith
  exact pos_of_mul_pos_right hprod_pos (sq_nonneg t)

/-! ### 3. Determinant, Positive Definiteness, and Inverse Fisher Matrix (Eqs. (4.1)–(4.6)) -/

/-- Exact determinant of `esepSingleFisherMatrix σ ε α`. -/
theorem det_esepSingleFisherMatrix {σ ε α : ℝ} (hσ : σ ≠ 0) (hε : ε ∈ Ioo (-1) 1)
    (hα : 0 < α) :
    (esepSingleFisherMatrix σ ε α).det =
      α ^ 3 * esepFisherDenom α / (2 * σ ^ 4 * Real.Gamma α⁻¹ ^ 2 * (1 - ε ^ 2) ^ 2) := by
  have h1mε2 : 1 - ε ^ 2 ≠ 0 := by nlinarith [hε.1, hε.2]
  have hG : Real.Gamma α⁻¹ ≠ 0 := (Real.Gamma_pos_of_pos (inv_pos.mpr hα)).ne'
  have hG1 : Real.Gamma (1 + α⁻¹) = α⁻¹ * Real.Gamma α⁻¹ := by
    rw [add_comm, Real.Gamma_add_one (inv_ne_zero hα.ne')]
  have h11 : esepSingleFisherMatrix σ ε α 1 1 = α / σ ^ 2 :=
    esepSingleFisherMatrix_one_one hσ hα
  have h22 : esepSingleFisherMatrix σ ε α 2 2 = (α + 1) / (1 - ε ^ 2) :=
    esepSingleFisherMatrix_two_two hα
  have h01 : esepSingleFisherMatrix σ ε α 0 1 = 0 := rfl
  have h10 : esepSingleFisherMatrix σ ε α 1 0 = 0 := rfl
  have h12 : esepSingleFisherMatrix σ ε α 1 2 = 0 := rfl
  have h21 : esepSingleFisherMatrix σ ε α 2 1 = 0 := rfl
  rw [Matrix.det_fin_three, h11, h22, h01, h10, h12, h21]
  simp only [esepSingleFisherMatrix_zero_zero, esepSingleFisherMatrix_zero_two,
    esepSingleFisherMatrix_two_zero, zero_mul, sub_zero, mul_neg]
  have hsq2 : √2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
  have hden_eq : α * esepFisherDenom α =
      (α ^ 2 - 1) * Real.Gamma α⁻¹ * Real.Gamma (1 - α⁻¹) - α ^ 3 := by
    rw [esepFisherDenom, hG1]; field_simp [hα.ne']
  have hnum : α ^ 3 * esepFisherDenom α =
      α ^ 2 * ((α ^ 2 - 1) * Real.Gamma α⁻¹ * Real.Gamma (1 - α⁻¹) - α ^ 3) := by
    calc
      α ^ 3 * esepFisherDenom α = α ^ 2 * (α * esepFisherDenom α) := by ring
      _ = α ^ 2 * ((α ^ 2 - 1) * Real.Gamma α⁻¹ * Real.Gamma (1 - α⁻¹) - α ^ 3) := by rw [hden_eq]
  rw [hnum]
  field_simp [hσ, h1mε2, hG, hα.ne']
  norm_num; ring_nf; rw [hsq2]; ring

/-- Exact determinant of `esepSampleFisherMatrix n σ ε α`. -/
theorem det_esepSampleFisherMatrix (n : ℕ) {σ ε α : ℝ} (hσ : σ ≠ 0) (hε : ε ∈ Ioo (-1) 1)
    (hα : 0 < α) :
    (esepSampleFisherMatrix n σ ε α).det =
      (n : ℝ) ^ 3 * α ^ 3 * esepFisherDenom α /
        (2 * σ ^ 4 * Real.Gamma α⁻¹ ^ 2 * (1 - ε ^ 2) ^ 2) := by
  rw [esepSampleFisherMatrix_def, Matrix.det_smul, Fintype.card_fin,
    det_esepSingleFisherMatrix hσ hε hα]
  ring

/-- Equivalence of `det_esepSampleFisherMatrix` with the repaired version of line 489 of
`MCOA3.tex` (once the duplicated `- Γ(1 - 1/α) Γ(1 + 1/α) α²` term in the numerator is
removed). -/
theorem det_esepSampleFisherMatrix_eq_repaired_line489 {n : ℕ} (hn : 0 < n) {σ ε α : ℝ}
    (hσ : σ ≠ 0) (hε : ε ∈ Ioo (-1) 1) (hα : 0 < α) :
    (esepSampleFisherMatrix n σ ε α).det =
      esepFisherDenom α /
        ((n : ℝ) ^ (-3 : ℝ) * α ^ (-2 : ℝ) * (-2) * σ ^ 4 * Real.Gamma α⁻¹ ^ 3 *
          (1 - ε ^ 2) ^ 2 *
          (-(α ^ 2) * Real.Gamma (1 + α⁻¹) - α * Real.Gamma (1 + α⁻¹) + Real.Gamma α⁻¹)⁻¹) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have h1mε2 : 1 - ε ^ 2 ≠ 0 := by nlinarith [hε.1, hε.2]
  have hG : Real.Gamma α⁻¹ ≠ 0 := (Real.Gamma_pos_of_pos (inv_pos.mpr hα)).ne'
  have hG1 : Real.Gamma (1 + α⁻¹) = α⁻¹ * Real.Gamma α⁻¹ := by
    rw [add_comm, Real.Gamma_add_one (inv_ne_zero hα.ne')]
  have hfac : -(α ^ 2) * Real.Gamma (1 + α⁻¹) - α * Real.Gamma (1 + α⁻¹) + Real.Gamma α⁻¹ =
      -(α * Real.Gamma α⁻¹) := by
    rw [hG1]; field_simp [hα.ne']; ring
  have hnp : (n : ℝ) ^ (-3 : ℝ) = ((n : ℝ) ^ 3)⁻¹ := by
    rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg (Nat.cast_nonneg n),
      Real.rpow_natCast]
  have hαp : α ^ (-2 : ℝ) = (α ^ 2)⁻¹ := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hα.le, Real.rpow_natCast]
  rw [det_esepSampleFisherMatrix n hσ hε hα, hnp, hαp, hfac, inv_neg]
  field_simp [hn_ne, hσ, h1mε2, hG, hα.ne']

/-- ESN (`α = 2`) specialization of `det_esepSampleFisherMatrix` (line 490 of `MCOA3.tex`). -/
theorem det_esepSampleFisherMatrix_two (n : ℕ) {σ ε : ℝ} (hσ : σ ≠ 0) (hε : ε ∈ Ioo (-1) 1) :
    (esepSampleFisherMatrix n σ ε 2).det =
      2 * (n : ℝ) ^ 3 * (3 * Real.pi - 8) / (σ ^ 4 * Real.pi * (1 - ε ^ 2) ^ 2) := by
  have h1mε2 : 1 - ε ^ 2 ≠ 0 := by nlinarith [hε.1, hε.2]
  have hGhalf := gamma_inv_two_eq_sqrt_pi
  have hG32 := gamma_one_add_inv_two_eq
  have h12 : (1 - (2 : ℝ)⁻¹ : ℝ) = (2 : ℝ)⁻¹ := by norm_num
  have hsqpi : √Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  rw [det_esepSampleFisherMatrix n hσ hε two_pos, esepFisherDenom, h12, hG32, hGhalf]
  field_simp [hσ, h1mε2, Real.pi_pos.ne']
  simp only [hsqpi]
  ring

/-- Positive definiteness of `esepSingleFisherMatrix σ ε α` for `0 < σ`, `ε ∈ (-1, 1)`, and
`1 < α`. -/
theorem posDef_esepSingleFisherMatrix {σ ε α : ℝ} (hσ : 0 < σ) (hε : ε ∈ Ioo (-1) 1)
    (hα : 1 < α) :
    (esepSingleFisherMatrix σ ε α).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_esepSingleFisherMatrix σ ε α)
    fun v hv ↦ ?_
  have hα_pos : 0 < α := by linarith
  have h1mε2_pos : 0 < 1 - ε ^ 2 := by nlinarith [hε.1, hε.2]
  have hG_pos : 0 < Real.Gamma α⁻¹ := Real.Gamma_pos_of_pos (inv_pos.mpr hα_pos)
  have hG1 : Real.Gamma (1 + α⁻¹) = α⁻¹ * Real.Gamma α⁻¹ := by
    rw [add_comm, Real.Gamma_add_one (inv_ne_zero hα_pos.ne')]
  have hD_pos : 0 < esepFisherDenom α := esepFisherDenom_pos hα
  let M := esepSingleFisherMatrix σ ε α
  have h01 : M 0 1 = 0 := rfl
  have h10 : M 1 0 = 0 := rfl
  have h12 : M 1 2 = 0 := rfl
  have h21 : M 2 1 = 0 := rfl
  have h02 : M 0 2 = M 2 0 := rfl
  have h11 : M 1 1 = α / σ ^ 2 := esepSingleFisherMatrix_one_one hσ.ne' hα_pos
  have h22 : M 2 2 = (α + 1) / (1 - ε ^ 2) := esepSingleFisherMatrix_two_two hα_pos
  have h11_pos : 0 < M 1 1 := by rw [h11]; positivity
  have h22_pos : 0 < M 2 2 := by rw [h22]; positivity
  have hschur_eq : M 0 0 * M 2 2 - M 0 2 ^ 2 =
      α ^ 2 * esepFisherDenom α / (2 * σ ^ 2 * Real.Gamma α⁻¹ ^ 2 * (1 - ε ^ 2) ^ 2) := by
    change esepSingleFisherMatrix σ ε α 0 0 * M 2 2 -
      esepSingleFisherMatrix σ ε α 0 2 ^ 2 = _
    rw [h22, esepSingleFisherMatrix_zero_zero, esepSingleFisherMatrix_zero_two]
    have hsq2 : √2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
    have hden_eq : α * esepFisherDenom α =
        (α ^ 2 - 1) * Real.Gamma α⁻¹ * Real.Gamma (1 - α⁻¹) - α ^ 3 := by
      rw [esepFisherDenom, hG1]; field_simp [hα_pos.ne']
    have hnum : α ^ 2 * esepFisherDenom α =
        α * ((α ^ 2 - 1) * Real.Gamma α⁻¹ * Real.Gamma (1 - α⁻¹) - α ^ 3) := by
      calc
        α ^ 2 * esepFisherDenom α = α * (α * esepFisherDenom α) := by ring
        _ = α * ((α ^ 2 - 1) * Real.Gamma α⁻¹ * Real.Gamma (1 - α⁻¹) - α ^ 3) := by rw [hden_eq]
    rw [hnum]
    field_simp [hσ.ne', h1mε2_pos.ne', hG_pos.ne', hα_pos.ne']
    rw [hsq2]; ring
  have hschur_pos : 0 < M 0 0 * M 2 2 - M 0 2 ^ 2 := by rw [hschur_eq]; positivity
  have hquad : star v ⬝ᵥ (M *ᵥ v) =
      M 1 1 * v 1 ^ 2 + M 2 2 * (v 2 + M 0 2 / M 2 2 * v 0) ^ 2 +
        ((M 0 0 * M 2 2 - M 0 2 ^ 2) / M 2 2) * v 0 ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, star_trivial, h01, h10, h12, h21,
      h02, zero_mul, add_zero, zero_add]
    field_simp [h22_pos.ne']; ring
  rw [hquad]
  have ht1 : 0 ≤ M 1 1 * v 1 ^ 2 := mul_nonneg h11_pos.le (sq_nonneg _)
  have ht2 : 0 ≤ M 2 2 * (v 2 + M 0 2 / M 2 2 * v 0) ^ 2 := mul_nonneg h22_pos.le (sq_nonneg _)
  have ht3 : 0 ≤ ((M 0 0 * M 2 2 - M 0 2 ^ 2) / M 2 2) * v 0 ^ 2 :=
    mul_nonneg (div_nonneg hschur_pos.le h22_pos.le) (sq_nonneg _)
  by_contra hle
  push Not at hle
  have hz1 : M 1 1 * v 1 ^ 2 = 0 := by linarith
  have hz2 : M 2 2 * (v 2 + M 0 2 / M 2 2 * v 0) ^ 2 = 0 := by linarith
  have hz3 : ((M 0 0 * M 2 2 - M 0 2 ^ 2) / M 2 2) * v 0 ^ 2 = 0 := by linarith
  have hv1 : v 1 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hz1).resolve_left h11_pos.ne')
  have hv0 : v 0 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hz3).resolve_left
    (div_pos hschur_pos h22_pos).ne')
  have hv2_lin : v 2 + M 0 2 / M 2 2 * v 0 = 0 :=
    sq_eq_zero_iff.mp ((mul_eq_zero.mp hz2).resolve_left h22_pos.ne')
  have hv2 : v 2 = 0 := by rw [hv0, mul_zero, add_zero] at hv2_lin; exact hv2_lin
  apply hv
  ext i
  fin_cases i <;> simp [hv0, hv1, hv2]

/-- Positive definiteness of `esepSampleFisherMatrix n σ ε α` for `0 < n`, `0 < σ`, `ε ∈ (-1, 1)`,
and `1 < α`. -/
theorem posDef_esepSampleFisherMatrix {n : ℕ} (hn : 0 < n) {σ ε α : ℝ} (hσ : 0 < σ)
    (hε : ε ∈ Ioo (-1) 1) (hα : 1 < α) :
    (esepSampleFisherMatrix n σ ε α).PosDef :=
  (posDef_esepSingleFisherMatrix hσ hε hα).smul (Nat.cast_pos.mpr hn)

/-- Positivity of `det (esepSampleFisherMatrix n σ ε α)` for `0 < n`, `0 < σ`, `ε ∈ (-1, 1)`,
and `1 < α`. -/
theorem det_esepSampleFisherMatrix_pos {n : ℕ} (hn : 0 < n) {σ ε α : ℝ} (hσ : 0 < σ)
    (hε : ε ∈ Ioo (-1) 1) (hα : 1 < α) :
    0 < (esepSampleFisherMatrix n σ ε α).det :=
  (posDef_esepSampleFisherMatrix hn hσ hε hα).det_pos

/-- Exact inverse sample Fisher information matrix `(esepSampleFisherMatrix n σ ε α)⁻¹` matching
Equations (4.1)–(4.6) of `MCOA3.tex` (with corrected `(1 - ε²)` numerator in `Cov(θ̂, ε̂)`). -/
theorem inv_esepSampleFisherMatrix {n : ℕ} (hn : 0 < n) {σ ε α : ℝ} (hσ : 0 < σ)
    (hε : ε ∈ Ioo (-1) 1) (hα : 1 < α) :
    let D := esepFisherDenom α
    (esepSampleFisherMatrix n σ ε α)⁻¹ =
      ![
        ![2 * (α + 1) * Real.Gamma (1 + α⁻¹) * Real.Gamma α⁻¹ * σ ^ 2 * (1 - ε ^ 2) /
            (α * (n : ℝ) * D),
          0,
          √2 * σ * Real.Gamma α⁻¹ * (1 - ε ^ 2) / ((n : ℝ) * D)],
        ![0,
          -(Real.Gamma α⁻¹ * σ ^ 2 /
            ((n : ℝ) * (-(α ^ 2) * Real.Gamma (1 + α⁻¹) - α * Real.Gamma (1 + α⁻¹) +
              Real.Gamma α⁻¹))),
          0],
        ![√2 * σ * Real.Gamma α⁻¹ * (1 - ε ^ 2) / ((n : ℝ) * D),
          0,
          (α - 1) * Real.Gamma (1 - α⁻¹) * Real.Gamma α⁻¹ * (1 - ε ^ 2) /
            (α * (n : ℝ) * D)]
      ] := by
  intro D
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hα_pos : 0 < α := by linarith
  have h1mε2 : 1 - ε ^ 2 ≠ 0 := by nlinarith [hε.1, hε.2]
  have hG : Real.Gamma α⁻¹ ≠ 0 := (Real.Gamma_pos_of_pos (inv_pos.mpr hα_pos)).ne'
  have hG1 : Real.Gamma (1 + α⁻¹) = α⁻¹ * Real.Gamma α⁻¹ := by
    rw [add_comm, Real.Gamma_add_one (inv_ne_zero hα_pos.ne')]
  have hD_ne : D ≠ 0 := (esepFisherDenom_pos hα).ne'
  have hfac : -(α ^ 2) * Real.Gamma (1 + α⁻¹) - α * Real.Gamma (1 + α⁻¹) + Real.Gamma α⁻¹ =
      -(α * Real.Gamma α⁻¹) := by
    rw [hG1]; field_simp [hα_pos.ne']; ring
  have hden_eq : α * D = (α ^ 2 - 1) * Real.Gamma α⁻¹ * Real.Gamma (1 - α⁻¹) - α ^ 3 := by
    dsimp [D]; rw [esepFisherDenom, hG1]; field_simp [hα_pos.ne']
  have hsqrt2 : √2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hsq2 : √2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
  have h11 : esepSingleFisherMatrix σ ε α 1 1 = α / σ ^ 2 :=
    esepSingleFisherMatrix_one_one hσ.ne' hα_pos
  have h22 : esepSingleFisherMatrix σ ε α 2 2 = (α + 1) / (1 - ε ^ 2) :=
    esepSingleFisherMatrix_two_two hα_pos
  refine Matrix.inv_eq_right_inv ?_
  change (esepSampleFisherMatrix n σ ε α *
      Matrix.of ![![2 * (α + 1) * Real.Gamma (1 + α⁻¹) * Real.Gamma α⁻¹ * σ ^ 2 * (1 - ε ^ 2) /
          (α * (n : ℝ) * D), 0,
        √2 * σ * Real.Gamma α⁻¹ * (1 - ε ^ 2) / ((n : ℝ) * D)],
      ![0,
        -(Real.Gamma α⁻¹ * σ ^ 2 /
          ((n : ℝ) * (-(α ^ 2) * Real.Gamma (1 + α⁻¹) - α * Real.Gamma (1 + α⁻¹) +
            Real.Gamma α⁻¹))),
        0],
      ![√2 * σ * Real.Gamma α⁻¹ * (1 - ε ^ 2) / ((n : ℝ) * D), 0,
        (α - 1) * Real.Gamma (1 - α⁻¹) * Real.Gamma α⁻¹ * (1 - ε ^ 2) /
          (α * (n : ℝ) * D)]]) = (1 : Matrix (Fin 3) (Fin 3) ℝ)
  rw [esepSampleFisherMatrix_def, smul_mul_assoc]
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]
  have hdiv_α : (α - 1) / α = 1 - α⁻¹ := by field_simp [hα_pos.ne']
  fin_cases i <;> fin_cases j <;>
    simp [esepSingleFisherMatrix, hG1]
  · field_simp [hn_ne, hσ.ne', h1mε2, hG, hα_pos.ne', hD_ne, hsqrt2]
    rw [hdiv_α, one_div, hden_eq]; ring
  · field_simp [hn_ne, hσ.ne', h1mε2, hG, hα_pos.ne', hD_ne, hsqrt2]
    simp [Real.sq_sqrt two_pos.le]
  · field_simp [hn_ne, hσ.ne', hG, hα_pos.ne']; ring
  · field_simp [hn_ne, hσ.ne', h1mε2, hG, hα_pos.ne', hD_ne, hsqrt2]
    simp [Real.sq_sqrt two_pos.le]
  · field_simp [hn_ne, hσ.ne', h1mε2, hG, hα_pos.ne', hD_ne, hsqrt2]
    rw [hdiv_α, one_div, hden_eq]; ring

/-- Simplified scale variance entry `(esepSampleFisherMatrix n σ ε α)⁻¹ 1 1 = σ² / (n α)` from
Equation (4.4). -/
theorem inv_esepSampleFisherMatrix_one_one {n : ℕ} (hn : 0 < n) {σ ε α : ℝ} (hσ : 0 < σ)
    (hε : ε ∈ Ioo (-1) 1) (hα : 1 < α) :
    (esepSampleFisherMatrix n σ ε α)⁻¹ 1 1 = σ ^ 2 / ((n : ℝ) * α) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hα_pos : 0 < α := by linarith
  have hG : Real.Gamma α⁻¹ ≠ 0 := (Real.Gamma_pos_of_pos (inv_pos.mpr hα_pos)).ne'
  have hG1 : Real.Gamma (1 + α⁻¹) = α⁻¹ * Real.Gamma α⁻¹ := by
    rw [add_comm, Real.Gamma_add_one (inv_ne_zero hα_pos.ne')]
  rw [inv_esepSampleFisherMatrix hn hσ hε hα]
  change -(Real.Gamma α⁻¹ * σ ^ 2 /
    ((n : ℝ) * (-(α ^ 2) * Real.Gamma (1 + α⁻¹) - α * Real.Gamma (1 + α⁻¹) +
      Real.Gamma α⁻¹))) = _
  rw [hG1]; field_simp [hn_ne, hG, hα_pos.ne']; ring

/-- Exact inverse single-observation Fisher matrix `(esepSingleFisherMatrix σ ε α)⁻¹`. -/
theorem inv_esepSingleFisherMatrix {σ ε α : ℝ} (hσ : 0 < σ) (hε : ε ∈ Ioo (-1) 1)
    (hα : 1 < α) :
    let D := esepFisherDenom α
    (esepSingleFisherMatrix σ ε α)⁻¹ =
      ![
        ![2 * (α + 1) * Real.Gamma (1 + α⁻¹) * Real.Gamma α⁻¹ * σ ^ 2 * (1 - ε ^ 2) / (α * D),
          0,
          √2 * σ * Real.Gamma α⁻¹ * (1 - ε ^ 2) / D],
        ![0, σ ^ 2 / α, 0],
        ![√2 * σ * Real.Gamma α⁻¹ * (1 - ε ^ 2) / D,
          0,
          (α - 1) * Real.Gamma (1 - α⁻¹) * Real.Gamma α⁻¹ * (1 - ε ^ 2) / (α * D)]
      ] := by
  have h1 := inv_esepSampleFisherMatrix (n := 1) one_pos hσ hε hα
  have h11 := inv_esepSampleFisherMatrix_one_one (n := 1) one_pos hσ hε hα
  simp only [esepSampleFisherMatrix_def, Nat.cast_one, one_smul, one_mul] at h1 h11
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h1, h11]

/-- Exact ESN (`α = 2`) diagonal inverse Fisher variances for Table 1. -/
theorem inv_esepSampleFisherMatrix_two_diag {n : ℕ} (hn : 0 < n) {σ ε : ℝ} (hσ : 0 < σ)
    (hε : ε ∈ Ioo (-1) 1) :
    (esepSampleFisherMatrix n σ ε 2)⁻¹ 0 0 =
      3 * Real.pi * σ ^ 2 * (1 - ε ^ 2) / ((n : ℝ) * (3 * Real.pi - 8)) ∧
    (esepSampleFisherMatrix n σ ε 2)⁻¹ 1 1 = σ ^ 2 / (2 * (n : ℝ)) ∧
    (esepSampleFisherMatrix n σ ε 2)⁻¹ 2 2 =
      Real.pi * (1 - ε ^ 2) / ((n : ℝ) * (3 * Real.pi - 8)) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hGhalf := gamma_inv_two_eq_sqrt_pi
  have hG32 := gamma_one_add_inv_two_eq
  have h12 : (1 - (2 : ℝ)⁻¹ : ℝ) = (2 : ℝ)⁻¹ := by norm_num
  have hsqpi : √Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  have h3pi8 : 3 * Real.pi - 8 ≠ 0 := by linarith [Real.pi_gt_three]
  have hD2 : esepFisherDenom 2 = (3 * Real.pi - 8) / 2 := by
    rw [esepFisherDenom, h12, hG32, hGhalf]
    calc
      √Real.pi / 2 * √Real.pi * 2 ^ 2 - √Real.pi * (√Real.pi / 2) - 2 ^ 2
          = (3 * √Real.pi ^ 2 - 8) / 2 := by ring
      _ = (3 * Real.pi - 8) / 2 := by rw [hsqpi]
  have hinv := inv_esepSampleFisherMatrix hn hσ hε (by norm_num : (1 : ℝ) < 2)
  have h11 := inv_esepSampleFisherMatrix_one_one hn hσ hε (by norm_num : (1 : ℝ) < 2)
  refine ⟨?_, ?_, ?_⟩
  · rw [hinv]
    change 2 * ((2 : ℝ) + 1) * Real.Gamma (1 + (2 : ℝ)⁻¹) * Real.Gamma (2 : ℝ)⁻¹ * σ ^ 2 *
      (1 - ε ^ 2) / ((2 : ℝ) * (n : ℝ) * esepFisherDenom 2) = _
    rw [hG32, hGhalf, hD2]; field_simp [hn_ne, h3pi8]; simp only [hsqpi]; ring
  · rw [h11]; ring
  · rw [hinv]
    change ((2 : ℝ) - 1) * Real.Gamma (1 - (2 : ℝ)⁻¹) * Real.Gamma (2 : ℝ)⁻¹ * (1 - ε ^ 2) /
      ((2 : ℝ) * (n : ℝ) * esepFisherDenom 2) = _
    rw [h12, hGhalf, hD2]; field_simp [hn_ne, h3pi8]; simp only [hsqpi]; ring

/-- Exact Table 1 (`\label{ESNvarcovvalues}`, lines 456–474 of `MCOA3.tex`) formulas for ESN
(`α = 2`, `σ = 1`) across `ε ∈ {-0.2, -0.5, -0.8}` and sample sizes `n > 0`
(including `n ∈ {30, 50, 100, 150}`). -/
theorem esn_table1_values :
    (∀ n : ℕ, 0 < n →
      (esepSampleFisherMatrix n 1 (-0.2) 2)⁻¹ 0 0 =
        72 * Real.pi / (25 * (n : ℝ) * (3 * Real.pi - 8)) ∧
      (esepSampleFisherMatrix n 1 (-0.2) 2)⁻¹ 1 1 = 1 / (2 * (n : ℝ)) ∧
      (esepSampleFisherMatrix n 1 (-0.2) 2)⁻¹ 2 2 =
        24 * Real.pi / (25 * (n : ℝ) * (3 * Real.pi - 8))) ∧
    (∀ n : ℕ, 0 < n →
      (esepSampleFisherMatrix n 1 (-0.5) 2)⁻¹ 0 0 =
        9 * Real.pi / (4 * (n : ℝ) * (3 * Real.pi - 8)) ∧
      (esepSampleFisherMatrix n 1 (-0.5) 2)⁻¹ 1 1 = 1 / (2 * (n : ℝ)) ∧
      (esepSampleFisherMatrix n 1 (-0.5) 2)⁻¹ 2 2 =
        3 * Real.pi / (4 * (n : ℝ) * (3 * Real.pi - 8))) ∧
    (∀ n : ℕ, 0 < n →
      (esepSampleFisherMatrix n 1 (-0.8) 2)⁻¹ 0 0 =
        27 * Real.pi / (25 * (n : ℝ) * (3 * Real.pi - 8)) ∧
      (esepSampleFisherMatrix n 1 (-0.8) 2)⁻¹ 1 1 = 1 / (2 * (n : ℝ)) ∧
      (esepSampleFisherMatrix n 1 (-0.8) 2)⁻¹ 2 2 =
        9 * Real.pi / (25 * (n : ℝ) * (3 * Real.pi - 8))) := by
  have h3pi8 : 3 * Real.pi - 8 ≠ 0 := by linarith [Real.pi_gt_three]
  refine ⟨fun n hn ↦ ?_, fun n hn ↦ ?_, fun n hn ↦ ?_⟩
  · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    obtain ⟨h0, h1, h2⟩ := inv_esepSampleFisherMatrix_two_diag (ε := -0.2) hn one_pos (by norm_num)
    exact ⟨by rw [h0]; field_simp [hn_ne, h3pi8]; ring, by simpa using h1,
      by rw [h2]; field_simp [hn_ne, h3pi8]; ring⟩
  · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    obtain ⟨h0, h1, h2⟩ := inv_esepSampleFisherMatrix_two_diag (ε := -0.5) hn one_pos (by norm_num)
    exact ⟨by rw [h0]; field_simp [hn_ne, h3pi8]; ring, by simpa using h1,
      by rw [h2]; field_simp [hn_ne, h3pi8]; ring⟩
  · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    obtain ⟨h0, h1, h2⟩ := inv_esepSampleFisherMatrix_two_diag (ε := -0.8) hn one_pos (by norm_num)
    exact ⟨by rw [h0]; field_simp [hn_ne, h3pi8]; ring, by simpa using h1,
      by rw [h2]; field_simp [hn_ne, h3pi8]; ring⟩

/-- **Note #8 counterexample**: in the Fisher matrix display on lines 424–431 of `MCOA3.tex`,
the `(0, 2)` entry `I_{θ,ε}` is printed without its leading minus sign; at `(σ, ε, α) = (1, 0, 2)`
the true entry is strictly negative while the unsigned printed expression is strictly positive. -/
theorem counterexample_esep_fisher_offdiag_sign :
    let printed := (2 : ℝ) ^ 2 / (√2 * 1 * Real.Gamma (2 : ℝ)⁻¹ * (1 - (0 : ℝ) ^ 2))
    esepSingleFisherMatrix 1 0 2 0 2 < 0 ∧
      0 < printed ∧
      esepSingleFisherMatrix 1 0 2 0 2 ≠ printed := by
  dsimp only
  have hGhalf := gamma_inv_two_eq_sqrt_pi
  have hpos : 0 < (2 : ℝ) ^ 2 / (√2 * 1 * Real.Gamma (2 : ℝ)⁻¹ * (1 - (0 : ℝ) ^ 2)) := by
    rw [hGhalf]; positivity
  rw [esepSingleFisherMatrix_zero_two]
  refine ⟨by linarith, hpos, by linarith⟩

/-- **Note #9 counterexample**: in Equation (4.3) of `MCOA3.tex` (line 440), `Cov(θ̂, ε̂)` is
printed with `(ε² - 1) < 0` in the numerator; at `(n, σ, ε, α) = (1, 1, 0, 2)` the true inverse
Fisher covariance entry is strictly positive while the printed expression is strictly negative. -/
theorem counterexample_esep_asymp_cov_theta_eps_sign :
    let printed :=
      √2 * 1 * Real.Gamma (2 : ℝ)⁻¹ * ((0 : ℝ) ^ 2 - 1) / ((1 : ℝ) * esepFisherDenom 2)
    0 < (esepSampleFisherMatrix 1 1 0 2)⁻¹ 0 2 ∧
      printed < 0 ∧
      (esepSampleFisherMatrix 1 1 0 2)⁻¹ 0 2 ≠ printed := by
  dsimp only
  have hGhalf := gamma_inv_two_eq_sqrt_pi
  have hD_pos : 0 < esepFisherDenom 2 := esepFisherDenom_pos (by norm_num)
  have hinv := inv_esepSampleFisherMatrix (n := 1) one_pos one_pos
    (by norm_num : (0 : ℝ) ∈ Ioo (-1) 1) (by norm_num : (1 : ℝ) < 2)
  have htrue : 0 < (esepSampleFisherMatrix 1 1 0 2)⁻¹ 0 2 := by
    rw [hinv]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      hGhalf]
    positivity
  have hprint :
      √2 * 1 * Real.Gamma (2 : ℝ)⁻¹ * ((0 : ℝ) ^ 2 - 1) / ((1 : ℝ) * esepFisherDenom 2) < 0 := by
    rw [hGhalf]
    have hnum : √2 * 1 * √Real.pi * ((0 : ℝ) ^ 2 - 1) < 0 := by
      have : 0 < √2 * √Real.pi := by positivity
      linarith
    exact div_neg_of_neg_of_pos hnum (by linarith)
  exact ⟨htrue, hprint, by linarith⟩

/-- **Note #10 counterexample**: the literal determinant expression on line 489 of `MCOA3.tex`
duplicates `- Γ(1 - 1/α) Γ(1 + 1/α) α²`, making the printed expression strictly negative at
`(n, σ, ε, α) = (1, 1, 0, 2)` while `0 < (esepSampleFisherMatrix 1 1 0 2).det`. -/
theorem counterexample_esep_det_line489_negative :
    let printed :=
      (Real.Gamma (1 - (2 : ℝ)⁻¹) * Real.Gamma (1 + (2 : ℝ)⁻¹) * (2 : ℝ) ^ 2 -
        Real.Gamma (1 - (2 : ℝ)⁻¹) * Real.Gamma (1 + (2 : ℝ)⁻¹) * (2 : ℝ) ^ 2 -
        Real.Gamma (1 - (2 : ℝ)⁻¹) * Real.Gamma (1 + (2 : ℝ)⁻¹) - (2 : ℝ) ^ 2) /
      ((1 : ℝ) ^ (-3 : ℝ) * (2 : ℝ) ^ (-2 : ℝ) * (-2) * (1 : ℝ) ^ 4 *
        Real.Gamma (2 : ℝ)⁻¹ ^ 3 * (1 - (0 : ℝ) ^ 2) ^ 2 *
        (-((2 : ℝ) ^ 2) * Real.Gamma (1 + (2 : ℝ)⁻¹) -
          (2 : ℝ) * Real.Gamma (1 + (2 : ℝ)⁻¹) + Real.Gamma (2 : ℝ)⁻¹)⁻¹)
    printed < 0 ∧
      0 < (esepSampleFisherMatrix 1 1 0 2).det ∧
      (esepSampleFisherMatrix 1 1 0 2).det ≠ printed := by
  intro printed
  have hGhalf := gamma_inv_two_eq_sqrt_pi
  have hG32 := gamma_one_add_inv_two_eq
  have h12 : (1 - (2 : ℝ)⁻¹ : ℝ) = (2 : ℝ)⁻¹ := by norm_num
  have hsqpi : √Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  have htrue : 0 < (esepSampleFisherMatrix 1 1 0 2).det := by
    rw [det_esepSampleFisherMatrix_two 1 one_ne_zero (by norm_num)]
    have : 0 < 3 * Real.pi - 8 := by linarith [Real.pi_gt_three]
    positivity
  have hprint_eq : printed = -(2 * (Real.pi + 8) / Real.pi) := by
    dsimp [printed]
    rw [h12, hG32, hGhalf, show (2 : ℝ) ^ (-2 : ℝ) = 1 / 4 by norm_num]
    field_simp [Real.pi_pos.ne']
    simp only [hsqpi]
    ring
  have hprint : printed < 0 := by
    rw [hprint_eq]
    have hpos : 0 < 2 * (Real.pi + 8) / Real.pi := by positivity
    linarith
  exact ⟨hprint, htrue, by linarith⟩

end Papers.arxiv_1707_05857
