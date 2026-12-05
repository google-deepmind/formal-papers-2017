module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Ferrari, Anna Scaglione, "An Active
   Sequential Xampling Detector for Spectrum Sensing", arXiv:1707.00566 (v2),
   https://arxiv.org/abs/1707.00566. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1707_00566.SignalModel
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance

import TauCeti.Probability.Distributions.Gaussian.Moments
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Alternative Estimators, Linearized LASSO, and Sample-Variance Analysis

This module formalizes the alternative estimation derivations and analytic approximations from
Ferrari and Scaglione (*An Active Sequential Xampling Detector for Spectrum Sensing*,
`arXiv:1707.00566v2`, Sections 5–6):

1. **Exponential log-likelihood Taylor approximation and weighted LASSO**:
   Defining the exponential log-likelihood `expLogLik` ($-(\log \theta + y / \theta)$) and its
   second-order expansion `expLogLikQuadApprox` around $\theta = y$, we prove exact agreement of
   zeroth, first, and second derivatives at $\theta = y$, establish a non-asymptotic cubic
   remainder bound `abs_expLogLik_sub_quadApprox_le` on $[y/2, 3y/2]$ via the mean value
   inequality, extend it to finite observation vectors (`abs_expLogLikSum_sub_quadApproxSum_le`),
   and connect the weighted LASSO quadratic penalty `lassoQuadratic` with inverse diagonal
   variance weighting $C_{kk} = y[k]^2$ to `expLogLikQuadApproxSum`.
2. **Geometric-trial linear utility approximation**:
   Defining the finite-horizon geometric hit probability `geomHitProb`, we prove the closed form
   $1 - (1 - p)^m$, the linear upper bound $m p$, and the exact quadratic error bound
   $0 \le m p - (1 - (1 - p)^m) \le \binom{m}{2} p^2$ for $p \in [0, 1]$, justifying the linear
   horizon dependence of the radar utility.
3. **Sample-variance ML estimator for centered Gaussian observations**:
   Defining the empirical second moment `sampleSecondMoment`, we prove that it is an unbiased
   maximum-likelihood variance estimator with variance $2 v^2 / P = 2 \sigma^4 / P$ for $P > 0$
   i.i.d. $\mathcal{N}(0, v)$ observations, and witness joint hypothesis satisfiability on the
   canonical product Gaussian measure.

## Main declarations

* `expLogLik`, `expLogLikQuadApprox`, `expLogLikSum`, `expLogLikQuadApproxSum`,
  `expLogLik_at_self`, `hasDerivAt_expLogLik`, `deriv_expLogLik_at_self_eq_zero`,
  `hasDerivAt_deriv_expLogLik_at_self`, `abs_expLogLik_sub_quadApprox_le`,
  `abs_expLogLikSum_sub_quadApproxSum_le`
* `weightedSqNorm`, `weightedL1Norm`, `lassoQuadratic`, `lassoObjective`,
  `weightedSqNorm_eq_dotProduct_diagonal`, `lassoQuadratic_diagSq_eq_taylor`,
  `erratum_eq917_diag_y_mismatch`
* `geomHitProb`, `geomHitProb_eq_one_sub`, `geomHitProb_le_linear`,
  `linear_sub_geomHitProb_le`, `radarExpectedReward_approx_bound`
* `sampleSecondMoment`, `integral_sq_sub_mean_gaussianReal_eq_two_mul_sq`,
  `integral_sampleSecondMoment_eq`, `variance_sampleSecondMoment_eq`,
  `variance_sampleSecondMoment_sigma_eq`, `gaussianLogLik_le_sampleSecondMoment`,
  `variance_sampleSecondMoment_pi_eq`

## Source correspondence

Formalizes `Active_Sequential_Sampling_DOUBLE.tex` (`arXiv:1707.00566v2`) under standard
Lean axioms:

* Section 5 (Eqs. (47)–(48), lines 905–918):
  `expLogLik`, `expLogLikQuadApprox`, `expLogLikSum`, `expLogLikQuadApproxSum`,
  `abs_expLogLik_sub_quadApprox_le`, `weightedSqNorm`, `weightedL1Norm`, `lassoQuadratic`,
  `lassoObjective`, `lassoQuadratic_diagSq_eq_taylor`.
* Section 6 (RADAR geometric-trial motivation, lines 960–962):
  `geomHitProb`, `geomHitProb_eq_one_sub`, `geomHitProb_le_linear`,
  `linear_sub_geomHitProb_le`, `radarExpectedReward_approx_bound`.
* Section 6 (covariance ML variance, line 1052): `sampleSecondMoment`,
  `integral_sq_sub_mean_gaussianReal_eq_two_mul_sq`, `integral_sampleSecondMoment_eq`,
  `variance_sampleSecondMoment_eq`, `variance_sampleSecondMoment_sigma_eq`,
  `variance_sampleSecondMoment_pi_eq`.

## Formalization notes

* Section 5 (line 917, following Eq. (48)) states that
  $\mathbf{C} = \mathrm{diag}(\mathbf{y})$ denotes the observation covariance matching the Taylor
  quadratic term in Eq. (47) (line 909). However, for exponentially distributed energy
  samples $y[k] \sim \mathrm{Exp}(\theta[k])$, $\mathrm{Var}(y[k]) = \theta[k]^2$ (rather than
  $\theta[k]$), and the quadratic Taylor term in Eq. (47) uses weights $y[k]^{-2}$,
  corresponding to $\mathbf{C} = \mathrm{diag}(y[1]^2, \dots, y[\kappa]^2)$. Theorem
  `erratum_eq917_diag_y_mismatch` exhibits a valid parameter configuration where literal
  $\mathbf{C} = \mathrm{diag}(\mathbf{y})$ gives quadratic term $1/4$ while the Taylor term in
  Eq. (47) is $1/8$, and where the true exponential sample variance is $4 \neq 2$.
-/

@[expose] public section

namespace Papers.arxiv_1707_00566

open MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal Matrix NNReal

noncomputable section

/-! ### 1. Exponential Log-Likelihood Taylor Approximation and LASSO Covariance -/

/-- Log-likelihood of a single exponential observation `y` under mean parameter `θ`, given by
`-(log θ + y / θ)`. -/
def expLogLik (y θ : ℝ) : ℝ :=
  -(Real.log θ + y / θ)

/-- Definitional formula for `expLogLik`. -/
theorem expLogLik_def (y : ℝ) :
    expLogLik y = fun θ ↦ -(Real.log θ + y / θ) :=
  rfl

/-- Evaluation lemma for `expLogLik`. -/
@[simp, grind =]
theorem expLogLik_apply (y θ : ℝ) :
    expLogLik y θ = -(Real.log θ + y / θ) :=
  rfl

/-- Second-order Taylor approximation of `expLogLik y θ` around `θ = y`, given by
`-(1 + log y + (1 / 2) * ((y - θ) / y) ^ 2)`. -/
def expLogLikQuadApprox (y θ : ℝ) : ℝ :=
  -(1 + Real.log y + (1 / 2) * ((y - θ) / y) ^ 2)

/-- Definitional formula for `expLogLikQuadApprox`. -/
theorem expLogLikQuadApprox_def (y : ℝ) :
    expLogLikQuadApprox y = fun θ ↦ -(1 + Real.log y + (1 / 2) * ((y - θ) / y) ^ 2) :=
  rfl

/-- Evaluation lemma for `expLogLikQuadApprox`. -/
@[simp, grind =]
theorem expLogLikQuadApprox_apply (y θ : ℝ) :
    expLogLikQuadApprox y θ = -(1 + Real.log y + (1 / 2) * ((y - θ) / y) ^ 2) :=
  rfl

/-- Joint exponential log-likelihood across a finite vector of observations `y` and mean
parameters `θ`. -/
def expLogLikSum {κ : Type*} [Fintype κ] (y θ : κ → ℝ) : ℝ :=
  ∑ k, expLogLik (y k) (θ k)

/-- Definitional formula for `expLogLikSum`. -/
theorem expLogLikSum_def {κ : Type*} [Fintype κ] (y : κ → ℝ) :
    expLogLikSum y = fun θ ↦ ∑ k, expLogLik (y k) (θ k) :=
  rfl

/-- Evaluation lemma for `expLogLikSum`. -/
@[simp, grind =]
theorem expLogLikSum_apply {κ : Type*} [Fintype κ] (y θ : κ → ℝ) :
    expLogLikSum y θ = ∑ k, expLogLik (y k) (θ k) :=
  rfl

/-- Second-order Taylor approximation to the joint exponential log-likelihood around `θ = y`. -/
def expLogLikQuadApproxSum {κ : Type*} [Fintype κ] (y θ : κ → ℝ) : ℝ :=
  ∑ k, expLogLikQuadApprox (y k) (θ k)

/-- Definitional formula for `expLogLikQuadApproxSum`. -/
theorem expLogLikQuadApproxSum_def {κ : Type*} [Fintype κ] (y : κ → ℝ) :
    expLogLikQuadApproxSum y = fun θ ↦ ∑ k, expLogLikQuadApprox (y k) (θ k) :=
  rfl

/-- Evaluation lemma for `expLogLikQuadApproxSum`. -/
@[simp, grind =]
theorem expLogLikQuadApproxSum_apply {κ : Type*} [Fintype κ] (y θ : κ → ℝ) :
    expLogLikQuadApproxSum y θ = ∑ k, expLogLikQuadApprox (y k) (θ k) :=
  rfl

/-- Exact value of `expLogLik` at `θ = y` for `y ≠ 0`. -/
theorem expLogLik_at_self {y : ℝ} (hy : y ≠ 0) :
    expLogLik y y = -(1 + Real.log y) := by
  rw [expLogLik_apply, div_self hy, add_comm]

/-- Exact value of `expLogLikQuadApprox` at `θ = y`. -/
theorem expLogLikQuadApprox_at_self (y : ℝ) :
    expLogLikQuadApprox y y = -(1 + Real.log y) := by
  simp [expLogLikQuadApprox_apply]

/-- Exact agreement between `expLogLik` and `expLogLikQuadApprox` at `θ = y` for `y ≠ 0`. -/
theorem expLogLik_eq_quadApprox_at_self {y : ℝ} (hy : y ≠ 0) :
    expLogLik y y = expLogLikQuadApprox y y := by
  rw [expLogLik_at_self hy, expLogLikQuadApprox_at_self]

/-- First derivative of `expLogLik y` at any nonzero `θ`. -/
theorem hasDerivAt_expLogLik (y : ℝ) {θ : ℝ} (hθ : θ ≠ 0) :
    HasDerivAt (expLogLik y) ((y - θ) / θ ^ 2) θ := by
  have hlog : HasDerivAt Real.log θ⁻¹ θ := Real.hasDerivAt_log hθ
  have hinv : HasDerivAt (fun t : ℝ ↦ y / t) (-(y / θ ^ 2)) θ := by
    simpa only [div_eq_mul_inv, mul_neg, neg_mul] using (hasDerivAt_inv hθ).const_mul y
  have hsum : HasDerivAt (fun t : ℝ ↦ Real.log t + y / t) (θ⁻¹ + -(y / θ ^ 2)) θ :=
    hlog.fun_add hinv
  rw [expLogLik_def]
  convert hsum.fun_neg using 1
  field_simp [hθ]
  ring

/-- Value of `deriv (expLogLik y)` at any nonzero `θ`. -/
theorem deriv_expLogLik_eq (y : ℝ) {θ : ℝ} (hθ : θ ≠ 0) :
    deriv (expLogLik y) θ = (y - θ) / θ ^ 2 :=
  (hasDerivAt_expLogLik y hθ).deriv

/-- The first derivative of `expLogLik y` vanishes at `θ = y` for `y ≠ 0`. -/
theorem deriv_expLogLik_at_self_eq_zero {y : ℝ} (hy : y ≠ 0) :
    deriv (expLogLik y) y = 0 := by
  rw [deriv_expLogLik_eq y hy, sub_self, zero_div]

/-- Second derivative of `expLogLik y` at any nonzero `θ`. -/
theorem hasDerivAt_deriv_expLogLik (y : ℝ) {θ : ℝ} (hθ : θ ≠ 0) :
    HasDerivAt (deriv (expLogLik y)) ((θ - 2 * y) / θ ^ 3) θ := by
  have hnum : HasDerivAt (fun t : ℝ ↦ y - t) (-1) θ := by
    simpa using (hasDerivAt_const θ y).fun_sub (hasDerivAt_id θ)
  have hden : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * θ) θ := by
    simpa using (hasDerivAt_pow 2 θ)
  have hdiv : HasDerivAt (fun t : ℝ ↦ (y - t) / t ^ 2)
      ((-1 * θ ^ 2 - (y - θ) * (2 * θ)) / (θ ^ 2) ^ 2) θ :=
    hnum.fun_div hden (pow_ne_zero 2 hθ)
  have hderiv_div : HasDerivAt (fun t : ℝ ↦ (y - t) / t ^ 2) ((θ - 2 * y) / θ ^ 3) θ := by
    convert hdiv using 1
    field_simp [hθ]
    ring
  have heq : deriv (expLogLik y) =ᶠ[nhds θ] fun t : ℝ ↦ (y - t) / t ^ 2 := by
    filter_upwards [eventually_ne_nhds hθ] with t ht
    exact deriv_expLogLik_eq y ht
  exact hderiv_div.congr_of_eventuallyEq heq

/-- Second derivative of `expLogLik y` at `θ = y` equals `-(y ^ 2)⁻¹` for `y ≠ 0`. -/
theorem hasDerivAt_deriv_expLogLik_at_self {y : ℝ} (hy : y ≠ 0) :
    HasDerivAt (deriv (expLogLik y)) (-(y ^ 2)⁻¹) y := by
  convert hasDerivAt_deriv_expLogLik y hy using 1
  field_simp [hy]
  ring

/-- Value of the second derivative `deriv (deriv (expLogLik y)) y` at `y ≠ 0`. -/
theorem secondDeriv_expLogLik_at_self {y : ℝ} (hy : y ≠ 0) :
    deriv (deriv (expLogLik y)) y = -(y ^ 2)⁻¹ :=
  (hasDerivAt_deriv_expLogLik_at_self hy).deriv

/-- First derivative of `expLogLikQuadApprox y` at any `θ`. -/
theorem hasDerivAt_expLogLikQuadApprox {y : ℝ} (hy : y ≠ 0) (θ : ℝ) :
    HasDerivAt (expLogLikQuadApprox y) ((y - θ) / y ^ 2) θ := by
  have hlin : HasDerivAt (fun t : ℝ ↦ (y - t) / y) (-y⁻¹) θ := by
    simpa only [id_eq, div_eq_mul_inv, zero_sub, neg_mul, one_mul] using
      (((hasDerivAt_const θ y).fun_sub (hasDerivAt_id θ)).div_const y)
  have hsq : HasDerivAt (fun t : ℝ ↦ ((y - t) / y) ^ 2)
      (2 * ((y - θ) / y) * (-y⁻¹)) θ := by
    simpa using hlin.fun_pow 2
  have hfull : HasDerivAt (fun t : ℝ ↦ -(1 + Real.log y + (1 / 2) * ((y - t) / y) ^ 2))
      (-((1 / 2) * (2 * ((y - θ) / y) * (-y⁻¹)))) θ := by
    simpa only [zero_add] using
      ((hasDerivAt_const θ (1 + Real.log y)).fun_add (hsq.const_mul (1 / 2))).fun_neg
  rw [expLogLikQuadApprox_def]
  convert hfull using 1
  field_simp [hy]

/-- First derivative of `expLogLikQuadApprox y` vanishes at `θ = y`. -/
theorem deriv_expLogLikQuadApprox_at_self_eq_zero {y : ℝ} (hy : y ≠ 0) :
    deriv (expLogLikQuadApprox y) y = 0 := by
  rw [(hasDerivAt_expLogLikQuadApprox hy y).deriv, sub_self, zero_div]

/-- Second derivative of `expLogLikQuadApprox y` at `θ = y` equals `-(y ^ 2)⁻¹`. -/
theorem hasDerivAt_deriv_expLogLikQuadApprox_at_self {y : ℝ} (hy : y ≠ 0) :
    HasDerivAt (deriv (expLogLikQuadApprox y)) (-(y ^ 2)⁻¹) y := by
  have heq : deriv (expLogLikQuadApprox y) = fun t : ℝ ↦ (y - t) / y ^ 2 := by
    ext t
    exact (hasDerivAt_expLogLikQuadApprox hy t).deriv
  rw [heq]
  have hderiv : HasDerivAt (fun t : ℝ ↦ (y - t) / y ^ 2) ((-1) / y ^ 2) y := by
    simpa using ((hasDerivAt_const y y).fun_sub (hasDerivAt_id y)).div_const (y ^ 2)
  convert hderiv using 1
  ring

private noncomputable def taylorRemAux (u : ℝ) : ℝ :=
  Real.log (1 + u) + (1 + u)⁻¹ - 1 - u ^ 2 / 2

private lemma hasDerivAt_taylorRemAux {t : ℝ} (ht : 1 + t ≠ 0) :
    HasDerivAt taylorRemAux (-t ^ 2 * (2 + t) / (1 + t) ^ 2) t := by
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 t := by
    simpa using (hasDerivAt_const t 1).fun_add (hasDerivAt_id t)
  have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) (1 / (1 + t)) t :=
    h1.log ht
  have hinv : HasDerivAt (fun x : ℝ ↦ (1 + x)⁻¹) (-(1 / (1 + t) ^ 2)) t := by
    convert h1.fun_inv ht using 1
    ring
  have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) ((2 * t) / 2) t := by
    simpa using (hasDerivAt_pow 2 t).div_const 2
  have hsum : HasDerivAt taylorRemAux
      (1 / (1 + t) + -(1 / (1 + t) ^ 2) - 0 - 2 * t / 2) t :=
    ((hlog.fun_add hinv).fun_sub (hasDerivAt_const t 1)).fun_sub hsq
  convert hsum using 1
  field_simp [ht]
  ring

private lemma abs_deriv_taylorRemAux_le {t u : ℝ} (ht : |t| ≤ |u|) (hu : |u| ≤ 1 / 2) :
    |-t ^ 2 * (2 + t) / (1 + t) ^ 2| ≤ 10 * u ^ 2 := by
  have ht_half : |t| ≤ 1 / 2 := ht.trans hu
  have ht_bounds : -(1 / 2 : ℝ) ≤ t ∧ t ≤ 1 / 2 := abs_le.mp ht_half
  have h1t : (1 / 2 : ℝ) ≤ 1 + t := by linarith
  have h1t_pos : 0 < 1 + t := by linarith
  have h1t_sq : (1 / 4 : ℝ) ≤ (1 + t) ^ 2 := by nlinarith
  have h2t_nonneg : 0 ≤ 2 + t := by linarith
  have h2t_le : 2 + t ≤ 5 / 2 := by linarith
  have ht_sq : t ^ 2 ≤ u ^ 2 := sq_le_sq.mpr ht
  rw [abs_div, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg t), abs_of_nonneg h2t_nonneg,
    abs_of_pos (sq_pos_of_pos h1t_pos)]
  rw [div_le_iff₀ (sq_pos_of_pos h1t_pos)]
  have hnum : t ^ 2 * (2 + t) ≤ u ^ 2 * (5 / 2) :=
    mul_le_mul ht_sq h2t_le h2t_nonneg (sq_nonneg u)
  have hden : u ^ 2 * (5 / 2) ≤ (10 * u ^ 2) * (1 + t) ^ 2 := by nlinarith [sq_nonneg u]
  exact hnum.trans hden

private lemma abs_taylorRemAux_le {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |taylorRemAux u| ≤ 10 * |u| ^ 3 := by
  have h0 : taylorRemAux 0 = 0 := by simp [taylorRemAux]
  rcases le_total 0 u with hu0 | hu0
  · have hdiff : ∀ t ∈ Icc (0 : ℝ) u,
        HasDerivWithinAt taylorRemAux (-t ^ 2 * (2 + t) / (1 + t) ^ 2) (Icc 0 u) t := by
      intro t ht
      have ht_half : |t| ≤ 1 / 2 := by
        rw [abs_le]
        have hu_le : u ≤ 1 / 2 := (abs_le.mp hu).2
        exact ⟨by linarith [ht.1], by linarith [ht.2, hu_le]⟩
      have h1t : 1 + t ≠ 0 := by
        have := (abs_le.mp ht_half).1
        linarith
      exact (hasDerivAt_taylorRemAux h1t).hasDerivWithinAt
    have hbound : ∀ t ∈ Ico (0 : ℝ) u,
        ‖-t ^ 2 * (2 + t) / (1 + t) ^ 2‖ ≤ 10 * u ^ 2 := by
      intro t ht
      have htu : |t| ≤ |u| := by
        rw [abs_of_nonneg ht.1, abs_of_nonneg hu0]
        exact ht.2.le
      simpa only [Real.norm_eq_abs] using abs_deriv_taylorRemAux_le htu hu
    have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' hdiff hbound u (right_mem_Icc.mpr hu0)
    rw [h0, sub_zero, Real.norm_eq_abs, sub_zero] at hmvt
    calc
      |taylorRemAux u| ≤ 10 * u ^ 2 * u := hmvt
      _ = 10 * |u| ^ 3 := by rw [abs_of_nonneg hu0]; ring
  · have hdiff : ∀ t ∈ Icc u (0 : ℝ),
        HasDerivWithinAt taylorRemAux (-t ^ 2 * (2 + t) / (1 + t) ^ 2) (Icc u 0) t := by
      intro t ht
      have ht_half : |t| ≤ 1 / 2 := by
        rw [abs_le]
        have hu_ge : -(1 / 2 : ℝ) ≤ u := (abs_le.mp hu).1
        exact ⟨by linarith [ht.1, hu_ge], by linarith [ht.2]⟩
      have h1t : 1 + t ≠ 0 := by
        have := (abs_le.mp ht_half).1
        linarith
      exact (hasDerivAt_taylorRemAux h1t).hasDerivWithinAt
    have hbound : ∀ t ∈ Ico u (0 : ℝ),
        ‖-t ^ 2 * (2 + t) / (1 + t) ^ 2‖ ≤ 10 * u ^ 2 := by
      intro t ht
      have htu : |t| ≤ |u| := by
        rw [abs_of_nonpos ht.2.le, abs_of_nonpos hu0]
        exact neg_le_neg ht.1
      simpa only [Real.norm_eq_abs] using abs_deriv_taylorRemAux_le htu hu
    have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' hdiff hbound 0 (right_mem_Icc.mpr hu0)
    rw [h0, zero_sub, norm_neg, Real.norm_eq_abs, zero_sub] at hmvt
    calc
      |taylorRemAux u| ≤ 10 * u ^ 2 * (-u) := hmvt
      _ = 10 * |u| ^ 3 := by rw [abs_of_nonpos hu0]; ring

/-- **Non-asymptotic cubic remainder bound for the 2nd-order log-likelihood approximation**:
for `0 < y` and `y / 2 ≤ θ ≤ 3 * y / 2`, the approximation error satisfies
`|expLogLik y θ - expLogLikQuadApprox y θ| ≤ 10 * |θ - y| ^ 3 / y ^ 3`. -/
theorem abs_expLogLik_sub_quadApprox_le {y θ : ℝ} (hy : 0 < y)
    (hlo : y / 2 ≤ θ) (hhi : θ ≤ 3 * y / 2) :
    |expLogLik y θ - expLogLikQuadApprox y θ| ≤ 10 * |θ - y| ^ 3 / y ^ 3 := by
  let u : ℝ := (θ - y) / y
  have hu_bounds : |u| ≤ 1 / 2 := by
    rw [abs_le]
    constructor
    · rw [le_div_iff₀ hy]
      linarith
    · rw [div_le_iff₀ hy]
      linarith
  have h1u_pos : 0 < 1 + u := by
    have := (abs_le.mp hu_bounds).1
    linarith
  have hθ_eq : θ = y * (1 + u) := by
    dsimp [u]
    field_simp [hy.ne']
    ring
  have hy_div_θ : y / θ = (1 + u)⁻¹ := by
    rw [hθ_eq, div_mul_eq_div_div, div_self hy.ne', one_div]
  have hlog_θ : Real.log θ = Real.log y + Real.log (1 + u) := by
    rw [hθ_eq, Real.log_mul hy.ne' h1u_pos.ne']
  have hquad_u : ((y - θ) / y) ^ 2 = u ^ 2 := by
    dsimp [u]
    have : (y - θ) / y = -((θ - y) / y) := by ring
    rw [this, neg_sq]
  have hdiff : expLogLik y θ - expLogLikQuadApprox y θ = -taylorRemAux u := by
    rw [expLogLik_apply, expLogLikQuadApprox_apply, hlog_θ, hy_div_θ, hquad_u]
    dsimp [taylorRemAux]
    ring
  rw [hdiff, abs_neg]
  have hrem := abs_taylorRemAux_le hu_bounds
  have hu_abs : |u| ^ 3 = |θ - y| ^ 3 / y ^ 3 := by
    dsimp [u]
    rw [abs_div, abs_of_pos hy, div_pow]
  rwa [hu_abs, mul_div_assoc'] at hrem

/-- **Vector cubic remainder bound**: summing the pointwise bounds by the triangle inequality
bounds `|expLogLikSum y θ - expLogLikQuadApproxSum y θ|` on `∏ k, [y k / 2, 3 * y k / 2]`. -/
theorem abs_expLogLikSum_sub_quadApproxSum_le {κ : Type*} [Fintype κ] {y θ : κ → ℝ}
    (hy : ∀ k, 0 < y k) (hlo : ∀ k, y k / 2 ≤ θ k) (hhi : ∀ k, θ k ≤ 3 * y k / 2) :
    |expLogLikSum y θ - expLogLikQuadApproxSum y θ| ≤
      10 * ∑ k, |θ k - y k| ^ 3 / y k ^ 3 := by
  rw [expLogLikSum_apply, expLogLikQuadApproxSum_apply, ← Finset.sum_sub_distrib]
  calc
    |∑ k, (expLogLik (y k) (θ k) - expLogLikQuadApprox (y k) (θ k))|
        ≤ ∑ k, |expLogLik (y k) (θ k) - expLogLikQuadApprox (y k) (θ k)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k, 10 * |θ k - y k| ^ 3 / y k ^ 3 :=
      Finset.sum_le_sum fun k _ ↦ abs_expLogLik_sub_quadApprox_le (hy k) (hlo k) (hhi k)
    _ = 10 * ∑ k, |θ k - y k| ^ 3 / y k ^ 3 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_div_assoc]

/-- Diagonal weighted squared norm `∑ k, w k * v k ^ 2`. -/
def weightedSqNorm {κ : Type*} [Fintype κ] (w v : κ → ℝ) : ℝ :=
  ∑ k, w k * v k ^ 2

/-- Definitional formula for `weightedSqNorm`. -/
theorem weightedSqNorm_def {κ : Type*} [Fintype κ] (w : κ → ℝ) :
    weightedSqNorm w = fun v ↦ ∑ k, w k * v k ^ 2 :=
  rfl

/-- Evaluation lemma for `weightedSqNorm`. -/
@[simp, grind =]
theorem weightedSqNorm_apply {κ : Type*} [Fintype κ] (w v : κ → ℝ) :
    weightedSqNorm w v = ∑ k, w k * v k ^ 2 :=
  rfl

/-- Quadratic form representation `weightedSqNorm w v = v ⬝ᵥ (diagonal w *ᵥ v)`. -/
theorem weightedSqNorm_eq_dotProduct_diagonal {κ : Type*} [Fintype κ] [DecidableEq κ]
    (w v : κ → ℝ) :
    weightedSqNorm w v = dotProduct v ((Matrix.diagonal w) *ᵥ v) := by
  rw [weightedSqNorm_apply, dotProduct]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.mulVec_diagonal]
  ring

/-- Inverse-diagonal quadratic form `weightedSqNorm (fun k ↦ (cDiag k)⁻¹) v =
v ⬝ᵥ ((diagonal cDiag)⁻¹ *ᵥ v)` when all diagonal entries `cDiag k` are nonzero. -/
theorem weightedSqNorm_inv_eq_dotProduct_inv_diagonal {κ : Type*} [Fintype κ] [DecidableEq κ]
    {cDiag : κ → ℝ} (hc : ∀ k, cDiag k ≠ 0) (v : κ → ℝ) :
    weightedSqNorm (fun k ↦ (cDiag k)⁻¹) v = dotProduct v ((Matrix.diagonal cDiag)⁻¹ *ᵥ v) := by
  have hinv : (Matrix.diagonal cDiag)⁻¹ = Matrix.diagonal (fun k ↦ (cDiag k)⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.diagonal_mul_diagonal]
    have hones : (fun k ↦ cDiag k * (cDiag k)⁻¹) = fun _ ↦ (1 : ℝ) := by
      ext k
      exact mul_inv_cancel₀ (hc k)
    rw [hones, Matrix.diagonal_one]
  rw [hinv, weightedSqNorm_eq_dotProduct_diagonal]

/-- Weighted $\ell_1$ sparsity penalty `∑ i, |lam i * φ i|`. -/
def weightedL1Norm {ι : Type*} [Fintype ι] (lam φ : ι → ℝ) : ℝ :=
  ∑ i, |lam i * φ i|

/-- Definitional formula for `weightedL1Norm`. -/
theorem weightedL1Norm_def {ι : Type*} [Fintype ι] (lam : ι → ℝ) :
    weightedL1Norm lam = fun φ ↦ ∑ i, |lam i * φ i| :=
  rfl

/-- Evaluation lemma for `weightedL1Norm`. -/
@[simp, grind =]
theorem weightedL1Norm_apply {ι : Type*} [Fintype ι] (lam φ : ι → ℝ) :
    weightedL1Norm lam φ = ∑ i, |lam i * φ i| :=
  rfl

/-- Under nonnegative weights `lam` and nonnegative signal powers `φ`, `weightedL1Norm lam φ`
reduces to `∑ i, lam i * φ i`. -/
theorem weightedL1Norm_of_nonneg {ι : Type*} [Fintype ι] {lam φ : ι → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hφ : ∀ i, 0 ≤ φ i) :
    weightedL1Norm lam φ = ∑ i, lam i * φ i := by
  rw [weightedL1Norm_apply]
  refine Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg (mul_nonneg (hlam i) (hφ i))

/-- Under uniform weight `lam₀`, `weightedL1Norm (fun _ ↦ lam₀) φ = |lam₀| * ∑ i, |φ i|`. -/
theorem weightedL1Norm_const {ι : Type*} [Fintype ι] (lam₀ : ℝ) (φ : ι → ℝ) :
    weightedL1Norm (fun _ ↦ lam₀) φ = |lam₀| * ∑ i, |φ i| := by
  rw [weightedL1Norm_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ abs_mul lam₀ (φ i)

/-- Weighted quadratic data-fidelity term `(1 / 2) * ‖y - B *ᵥ (φ + n)‖_{diag(cDiag)⁻¹}²`. -/
def lassoQuadratic {κ ι : Type*} [Fintype κ] [Fintype ι]
    (cDiag y : κ → ℝ) (B : Matrix κ ι ℝ) (φ n : ι → ℝ) : ℝ :=
  (1 / 2 : ℝ) * weightedSqNorm (fun k ↦ (cDiag k)⁻¹) (y - B *ᵥ (φ + n))

/-- Definitional formula for `lassoQuadratic`. -/
theorem lassoQuadratic_def {κ ι : Type*} [Fintype κ] [Fintype ι]
    (cDiag y : κ → ℝ) (B : Matrix κ ι ℝ) :
    lassoQuadratic cDiag y B =
      fun φ n ↦ (1 / 2 : ℝ) * weightedSqNorm (fun k ↦ (cDiag k)⁻¹) (y - B *ᵥ (φ + n)) :=
  rfl

/-- Evaluation lemma for `lassoQuadratic`. -/
@[simp, grind =]
theorem lassoQuadratic_apply {κ ι : Type*} [Fintype κ] [Fintype ι]
    (cDiag y : κ → ℝ) (B : Matrix κ ι ℝ) (φ n : ι → ℝ) :
    lassoQuadratic cDiag y B φ n =
      (1 / 2 : ℝ) * weightedSqNorm (fun k ↦ (cDiag k)⁻¹) (y - B *ᵥ (φ + n)) :=
  rfl

/-- Weighted LASSO objective `weightedL1Norm lam φ + lassoQuadratic cDiag y B φ n`. -/
def lassoObjective {κ ι : Type*} [Fintype κ] [Fintype ι]
    (lam : ι → ℝ) (cDiag y : κ → ℝ) (B : Matrix κ ι ℝ) (φ n : ι → ℝ) : ℝ :=
  weightedL1Norm lam φ + lassoQuadratic cDiag y B φ n

/-- Definitional formula for `lassoObjective`. -/
theorem lassoObjective_def {κ ι : Type*} [Fintype κ] [Fintype ι]
    (lam : ι → ℝ) (cDiag y : κ → ℝ) (B : Matrix κ ι ℝ) :
    lassoObjective lam cDiag y B =
      fun φ n ↦ weightedL1Norm lam φ + lassoQuadratic cDiag y B φ n :=
  rfl

/-- Evaluation lemma for `lassoObjective`. -/
@[simp, grind =]
theorem lassoObjective_apply {κ ι : Type*} [Fintype κ] [Fintype ι]
    (lam : ι → ℝ) (cDiag y : κ → ℝ) (B : Matrix κ ι ℝ) (φ n : ι → ℝ) :
    lassoObjective lam cDiag y B φ n =
      weightedL1Norm lam φ + lassoQuadratic cDiag y B φ n :=
  rfl

/-- Matrix-vector product `(B *ᵥ (φ + n)) k` equals `thetaParam (B k) (fun _ ↦ true) φ n`. -/
theorem mulVec_add_eq_thetaParam {κ ι : Type*} [Fintype ι]
    (B : Matrix κ ι ℝ) (φ n : ι → ℝ) (k : κ) :
    (B *ᵥ (φ + n)) k = thetaParam (B k) (fun _ ↦ true) φ n := by
  rw [thetaParam_apply]
  simp only [Matrix.mulVec, dotProduct, Pi.add_apply, ↓reduceIte]

/-- Setting `cDiag k = y k ^ 2` in `lassoQuadratic` recovers the quadratic Taylor term
`(1 / 2) * ∑ k, ((y k - (B *ᵥ (φ + n)) k) / y k) ^ 2`. -/
theorem lassoQuadratic_diagSq_eq_taylor {κ ι : Type*} [Fintype κ] [Fintype ι]
    (y : κ → ℝ) (B : Matrix κ ι ℝ) (φ n : ι → ℝ) :
    lassoQuadratic (fun k ↦ y k ^ 2) y B φ n =
      (1 / 2 : ℝ) * ∑ k, ((y k - (B *ᵥ (φ + n)) k) / y k) ^ 2 := by
  rw [lassoQuadratic_apply, weightedSqNorm_apply]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Pi.sub_apply, div_eq_mul_inv, mul_pow, inv_pow, mul_comm]

/-- `expLogLikQuadApproxSum y (B *ᵥ (φ + n))` decomposes into an observation-only constant minus
`lassoQuadratic (fun k ↦ y k ^ 2) y B φ n`. -/
theorem expLogLikQuadApproxSum_eq_sub_lassoQuadratic {κ ι : Type*} [Fintype κ] [Fintype ι]
    (y : κ → ℝ) (B : Matrix κ ι ℝ) (φ n : ι → ℝ) :
    expLogLikQuadApproxSum y (B *ᵥ (φ + n)) =
      -(∑ k, (1 + Real.log (y k))) - lassoQuadratic (fun k ↦ y k ^ 2) y B φ n := by
  rw [expLogLikQuadApproxSum_apply, lassoQuadratic_diagSq_eq_taylor]
  simp only [expLogLikQuadApprox_apply, Finset.sum_neg_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  ring

/-- When each observation variance is evaluated from
`SignalModel.variance_energySample_eq_thetaParam_sq` at the expansion point
`y k = thetaParam (B k) (fun _ ↦ true) φ₀ n₀`, `lassoQuadratic` weighted by `Var[energy_k]`
equals the Taylor quadratic term. -/
theorem lassoQuadratic_diagSq_with_energyVariance {κ ι Ω : Type*}
    [Fintype κ] [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
    {P : κ → Measure Ω} {Y : κ → Ω → ι → ℂ} {B : Matrix κ ι ℝ} {phase : ι → ℝ}
    {φ₀ n₀ φ n : ι → ℝ}
    (hB : ∀ k i, 0 ≤ B k i) (hφ₀ : ∀ i, 0 ≤ φ₀ i) (hn₀ : ∀ i, 0 ≤ n₀ i)
    (hy : ∀ k, 0 < thetaParam (B k) (fun _ ↦ true) φ₀ n₀)
    (hY : ∀ k, HasLaw (Y k) (properComplexGaussianMeasure 0
      (Matrix.diagonal fun i ↦ (((if (true : Bool) then φ₀ i else 0) + n₀ i : ℝ) : ℂ)))
      (P k)) :
    let y : κ → ℝ := fun k ↦ thetaParam (B k) (fun _ ↦ true) φ₀ n₀
    let cDiag : κ → ℝ :=
      fun k ↦ Var[fun ω ↦ ‖∑ i, mixingCoeff (B k) phase i * Y k ω i‖ ^ 2; P k]
    lassoQuadratic cDiag y B φ n =
      (1 / 2 : ℝ) * ∑ k, ((y k - (B *ᵥ (φ + n)) k) / y k) ^ 2 := by
  intro y cDiag
  have hc : cDiag = fun k ↦ y k ^ 2 := by
    ext k
    exact variance_energySample_eq_thetaParam_sq (hB k) hφ₀ hn₀ (hy k) (hY k)
  rw [hc, lassoQuadratic_diagSq_eq_taylor]

/-- **Counterexample to linear-in-`y` diagonal covariance weighting**:
with `κ = 1`, `ι = 1`, `y = ![2]`, `B = 1`, `φ = ![1 / 2]`, `n = ![1 / 2]` (so
`θ = B *ᵥ (φ + n) = ![1]`, all entries strictly positive, and `y 0 / 2 ≤ θ 0 ≤ 3 * y 0 / 2`),
setting `C = diag(y)` yields LASSO quadratic term `1 / 4`, whereas the Taylor quadratic term is
`1 / 8` (matched by `C = diag(y ^ 2)`). Moreover, for the exponential energy sample at mean `2`,
`Var[energy] = 4 ≠ 2`. -/
theorem erratum_eq917_diag_y_mismatch :
    let y : Fin 1 → ℝ := ![2]
    let B : Matrix (Fin 1) (Fin 1) ℝ := 1
    let φ : Fin 1 → ℝ := ![1 / 2]
    let n : Fin 1 → ℝ := ![1 / 2]
    let φ₀ : Fin 1 → ℝ := ![1]
    let n₀ : Fin 1 → ℝ := ![1]
    let phase : Fin 1 → ℝ := ![0]
    let P : Measure (Fin 1 → ℂ) := properComplexGaussianMeasure 0
      (Matrix.diagonal fun i ↦ (((if (true : Bool) then φ₀ i else 0) + n₀ i : ℝ) : ℂ))
    (0 < y 0 ∧ y 0 / 2 ≤ (B *ᵥ (φ + n)) 0 ∧ (B *ᵥ (φ + n)) 0 ≤ 3 * y 0 / 2 ∧
      0 < φ 0 ∧ 0 < n 0 ∧ 0 < B 0 0) ∧
    lassoQuadratic y y B φ n = 1 / 4 ∧
    (1 / 2 : ℝ) * ∑ k, ((y k - (B *ᵥ (φ + n)) k) / y k) ^ 2 = 1 / 8 ∧
    lassoQuadratic (fun k ↦ y k ^ 2) y B φ n = 1 / 8 ∧
    lassoQuadratic y y B φ n ≠ (1 / 2 : ℝ) * ∑ k, ((y k - (B *ᵥ (φ + n)) k) / y k) ^ 2 ∧
    thetaParam (B 0) (fun _ ↦ true) φ₀ n₀ = 2 ∧
    Var[fun ω ↦ ‖∑ i, mixingCoeff (B 0) phase i * ω i‖ ^ 2; P] = 4 ∧
    Var[fun ω ↦ ‖∑ i, mixingCoeff (B 0) phase i * ω i‖ ^ 2; P] ≠
      thetaParam (B 0) (fun _ ↦ true) φ₀ n₀ := by
  dsimp only
  have hquad_y : lassoQuadratic ![2] ![2] (1 : Matrix (Fin 1) (Fin 1) ℝ) ![1 / 2] ![1 / 2] =
      1 / 4 := by
    rw [lassoQuadratic_apply, weightedSqNorm_apply]
    simp
    norm_num
  have htaylor :
      (1 / 2 : ℝ) * ∑ k, ((![2] k -
          ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ (![1 / 2] + ![1 / 2])) k) / ![2] k) ^ 2 = 1 / 8 := by
    simp
    norm_num
  have hquad_sq :
      lassoQuadratic (fun k ↦ ![2] k ^ 2) ![2] (1 : Matrix (Fin 1) (Fin 1) ℝ) ![1 / 2] ![1 / 2] =
        1 / 8 := by
    rw [lassoQuadratic_diagSq_eq_taylor]
    exact htaylor
  have htheta2 : thetaParam ((1 : Matrix (Fin 1) (Fin 1) ℝ) 0) (fun _ ↦ true) ![1] ![1] = 2 := by
    rw [thetaParam_apply]
    simp
    norm_num
  have hvar4 : Var[fun ω : Fin 1 → ℂ ↦
      ‖∑ i, mixingCoeff ((1 : Matrix (Fin 1) (Fin 1) ℝ) 0) ![0] i * ω i‖ ^ 2;
      properComplexGaussianMeasure 0 (Matrix.diagonal fun i ↦
        (((if (true : Bool) then (![1] : Fin 1 → ℝ) i else 0) +
          (![1] : Fin 1 → ℝ) i : ℝ) : ℂ))] = 4 := by
    have hb : ∀ i : Fin 1, 0 ≤ (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 i := fun i ↦ by
      rw [Matrix.one_apply]
      split_ifs <;> norm_num
    have hφ0 : ∀ i : Fin 1, 0 ≤ (![1] : Fin 1 → ℝ) i := fun i ↦ by fin_cases i; norm_num
    have hn0 : ∀ i : Fin 1, 0 ≤ (![1] : Fin 1 → ℝ) i := fun i ↦ by fin_cases i; norm_num
    have hθ_pos : 0 < thetaParam ((1 : Matrix (Fin 1) (Fin 1) ℝ) 0) (fun _ ↦ true) ![1] ![1] := by
      linarith [htheta2]
    have hvar := variance_energySample_eq_thetaParam_sq hb hφ0 hn0 hθ_pos
      (Y := id) (phase := ![0]) HasLaw.id
    simpa only [id_eq, htheta2, show (2 : ℝ) ^ 2 = 4 by norm_num] using hvar
  refine ⟨⟨by norm_num, ?_, ?_, by norm_num, by norm_num, by norm_num⟩,
    hquad_y, htaylor, hquad_sq, ?_, htheta2, hvar4, ?_⟩
  · simpa [Matrix.mulVec, dotProduct] using (by norm_num : (2 : ℝ) / 2 ≤ 1 * (1 / 2 + 1 / 2))
  · simpa [Matrix.mulVec, dotProduct] using (by norm_num : (1 : ℝ) * (1 / 2 + 1 / 2) ≤ 3 * 2 / 2)
  · rw [hquad_y, htaylor]
    norm_num
  · rw [hvar4, htheta2]
    norm_num

/-! ### 2. Geometric-Trial Linear Approximation for RADAR Utility -/

/-- Cumulative success probability within `m` independent Bernoulli trials of success probability
`p`, given by `∑ k ∈ Finset.range m, p * (1 - p) ^ k`. -/
def geomHitProb (p : ℝ) (m : ℕ) : ℝ :=
  ∑ k ∈ Finset.range m, p * (1 - p) ^ k

/-- Definitional formula for `geomHitProb`. -/
theorem geomHitProb_def (p : ℝ) :
    geomHitProb p = fun m ↦ ∑ k ∈ Finset.range m, p * (1 - p) ^ k :=
  rfl

/-- Evaluation lemma for `geomHitProb`. -/
@[simp, grind =]
theorem geomHitProb_apply (p : ℝ) (m : ℕ) :
    geomHitProb p m = ∑ k ∈ Finset.range m, p * (1 - p) ^ k :=
  rfl

/-- Closed-form geometric-series evaluation `geomHitProb p m = 1 - (1 - p) ^ m`. -/
theorem geomHitProb_eq_one_sub (p : ℝ) (m : ℕ) :
    geomHitProb p m = 1 - (1 - p) ^ m := by
  rw [geomHitProb_apply, ← Finset.mul_sum]
  have h := geom_sum_mul (1 - p) m
  calc
    p * ∑ k ∈ Finset.range m, (1 - p) ^ k
        = -((∑ k ∈ Finset.range m, (1 - p) ^ k) * ((1 - p) - 1)) := by ring
    _ = -((1 - p) ^ m - 1) := by rw [h]
    _ = 1 - (1 - p) ^ m := by ring

/-- Nonnegativity of `geomHitProb p m` for `0 ≤ p ≤ 1`. -/
theorem geomHitProb_nonneg {p : ℝ} (m : ℕ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ geomHitProb p m := by
  rw [geomHitProb_apply]
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg hp0 (pow_nonneg (sub_nonneg.mpr hp1) k)

/-- Upper bound `geomHitProb p m ≤ 1` for `p ≤ 1`. -/
theorem geomHitProb_le_one {p : ℝ} (m : ℕ) (hp1 : p ≤ 1) :
    geomHitProb p m ≤ 1 := by
  rw [geomHitProb_eq_one_sub]
  linarith [pow_nonneg (sub_nonneg.mpr hp1) m]

/-- Linear upper bound `geomHitProb p m ≤ m * p` for `0 ≤ p ≤ 1`. -/
theorem geomHitProb_le_linear {p : ℝ} (m : ℕ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    geomHitProb p m ≤ (m : ℝ) * p := by
  rw [geomHitProb_apply]
  have h1p0 : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have h1p1 : 1 - p ≤ 1 := sub_le_self 1 hp0
  calc
    ∑ k ∈ Finset.range m, p * (1 - p) ^ k
        ≤ ∑ _ ∈ Finset.range m, p * 1 :=
      Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (pow_le_one₀ h1p0 h1p1) hp0
    _ = (m : ℝ) * p := by simp

/-- Nonnegativity of the linearization error `(m : ℝ) * p - geomHitProb p m` for `0 ≤ p ≤ 1`. -/
theorem linear_sub_geomHitProb_nonneg {p : ℝ} (m : ℕ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ (m : ℝ) * p - geomHitProb p m :=
  sub_nonneg.mpr (geomHitProb_le_linear m hp0 hp1)

/-- Quantitative quadratic error bound on the linear approximation `m * p` to `geomHitProb p m`:
for `0 ≤ p ≤ 1`, `0 ≤ m * p - geomHitProb p m ≤ ((m * (m - 1) : ℕ) / 2 : ℝ) * p ^ 2`. -/
theorem linear_sub_geomHitProb_le {p : ℝ} (m : ℕ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ (m : ℝ) * p - geomHitProb p m ∧
      (m : ℝ) * p - geomHitProb p m ≤ ((m * (m - 1) : ℕ) / 2 : ℝ) * p ^ 2 := by
  refine ⟨linear_sub_geomHitProb_nonneg m hp0 hp1, ?_⟩
  have hsum : (m : ℝ) * p - geomHitProb p m =
      ∑ k ∈ Finset.range m, p * (1 - (1 - p) ^ k) := by
    rw [geomHitProb_apply]
    have hm : (m : ℝ) * p = ∑ _ ∈ Finset.range m, p := by simp
    rw [hm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hsum]
  have hterm : ∀ k ∈ Finset.range m, p * (1 - (1 - p) ^ k) ≤ (k : ℝ) * p ^ 2 := fun k _ ↦ by
    rw [← geomHitProb_eq_one_sub]
    calc
      p * geomHitProb p k ≤ p * ((k : ℝ) * p) :=
        mul_le_mul_of_nonneg_left (geomHitProb_le_linear k hp0 hp1) hp0
      _ = (k : ℝ) * p ^ 2 := by ring
  calc
    ∑ k ∈ Finset.range m, p * (1 - (1 - p) ^ k)
        ≤ ∑ k ∈ Finset.range m, (k : ℝ) * p ^ 2 := Finset.sum_le_sum hterm
    _ = (∑ k ∈ Finset.range m, (k : ℝ)) * p ^ 2 := by rw [← Finset.sum_mul]
    _ = ((m * (m - 1) : ℕ) / 2 : ℝ) * p ^ 2 := by
      congr 1
      have hnat : (∑ k ∈ Finset.range m, k) = m * (m - 1) / 2 := Finset.sum_range_id m
      have hdvd : 2 ∣ m * (m - 1) := by
        rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
        · exact dvd_mul_of_dvd_left ⟨k, by omega⟩ _
        · exact dvd_mul_of_dvd_right ⟨k, by omega⟩ _
      have hcast : ((∑ k ∈ Finset.range m, k : ℕ) : ℝ) = ((m * (m - 1) : ℕ) / 2 : ℝ) := by
        rw [hnat, Nat.cast_div hdvd (by norm_num)]
        simp
      simpa using hcast

/-- Expected radar reward identity `r * geomHitProb p (K - κ) = r * (1 - (1 - p) ^ (K - κ))` over
remaining horizon `K - κ`. -/
theorem radarExpectedReward_eq (r p : ℝ) (K κ : ℕ) :
    r * geomHitProb p (K - κ) = r * (1 - (1 - p) ^ (K - κ)) := by
  rw [geomHitProb_eq_one_sub]

/-- Quantitative linear-approximation error bound for the expected radar reward
`r * (1 - (1 - p) ^ (K - κ))` against `(K - κ) * r * p` when `0 ≤ r` and `0 ≤ p ≤ 1`. -/
theorem radarExpectedReward_approx_bound {r p : ℝ} (K κ : ℕ) (hr : 0 ≤ r)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ ((K - κ : ℕ) : ℝ) * r * p - r * geomHitProb p (K - κ) ∧
      ((K - κ : ℕ) : ℝ) * r * p - r * geomHitProb p (K - κ) ≤
        r * (((K - κ) * (K - κ - 1) : ℕ) / 2 : ℝ) * p ^ 2 := by
  obtain ⟨h0, h1⟩ := linear_sub_geomHitProb_le (K - κ) hp0 hp1
  have hdiff : ((K - κ : ℕ) : ℝ) * r * p - r * geomHitProb p (K - κ) =
      r * (((K - κ : ℕ) : ℝ) * p - geomHitProb p (K - κ)) := by
    ring
  rw [hdiff]
  refine ⟨mul_nonneg hr h0, ?_⟩
  calc
    r * (((K - κ : ℕ) : ℝ) * p - geomHitProb p (K - κ))
        ≤ r * ((((K - κ) * (K - κ - 1) : ℕ) / 2 : ℝ) * p ^ 2) :=
      mul_le_mul_of_nonneg_left h1 hr
    _ = r * (((K - κ) * (K - κ - 1) : ℕ) / 2 : ℝ) * p ^ 2 := by ring

/-! ### 3. Sample-Variance ML Estimator Variance for Gaussian Observations -/

/-- Sample second moment `(P : ℝ)⁻¹ * ∑ j : Fin P, (X j ω) ^ 2` of `P` real observations. -/
def sampleSecondMoment {P : ℕ} {Ω : Type*} (X : Fin P → Ω → ℝ) (ω : Ω) : ℝ :=
  (P : ℝ)⁻¹ * ∑ j : Fin P, (X j ω) ^ 2

/-- Definitional formula for `sampleSecondMoment`. -/
theorem sampleSecondMoment_def {P : ℕ} {Ω : Type*} (X : Fin P → Ω → ℝ) :
    sampleSecondMoment X = fun ω ↦ (P : ℝ)⁻¹ * ∑ j : Fin P, (X j ω) ^ 2 :=
  rfl

/-- Evaluation lemma for `sampleSecondMoment`. -/
@[simp, grind =]
theorem sampleSecondMoment_apply {P : ℕ} {Ω : Type*} (X : Fin P → Ω → ℝ) (ω : Ω) :
    sampleSecondMoment X ω = (P : ℝ)⁻¹ * ∑ j : Fin P, (X j ω) ^ 2 :=
  rfl

/-- Square of a Gaussian random variable belongs to `L²`. -/
theorem memLp_sq_of_hasLaw_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {m : ℝ} {v : ℝ≥0} {X : Ω → ℝ} (hX : HasLaw X (gaussianReal m v) μ) :
    MemLp (fun ω ↦ (X ω) ^ 2) 2 μ := by
  have hX4 : MemLp X 4 μ := hX.memLp (memLp_id_gaussianReal' 4 ENNReal.ofNat_ne_top)
  have hholder : ENNReal.HolderTriple (4 : ℝ≥0∞) 4 2 := by
    refine ⟨?_⟩
    have h4 : (4 : ℝ≥0∞) = ((4 : ℝ≥0) : ℝ≥0∞) := rfl
    have h2 : (2 : ℝ≥0∞) = ((2 : ℝ≥0) : ℝ≥0∞) := rfl
    rw [h4, h2, ← ENNReal.coe_inv (by norm_num), ← ENNReal.coe_inv (by norm_num),
      ← ENNReal.coe_add, ENNReal.coe_inj]
    norm_num
  simpa only [sq] using hX4.fun_mul hX4

/-- Second moment `∫ ω, (X ω) ^ 2 ∂μ = (v : ℝ)` when `X` has law `gaussianReal 0 v`. -/
theorem integral_sq_of_hasLaw_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {v : ℝ≥0} {X : Ω → ℝ} (hX : HasLaw X (gaussianReal 0 v) μ) :
    ∫ ω, (X ω) ^ 2 ∂μ = (v : ℝ) := by
  have hcomp : ∫ ω, (X ω) ^ 2 ∂μ = ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 v := by
    simpa only [Function.comp_def] using hX.integral_comp (f := fun x : ℝ ↦ x ^ 2) (by fun_prop)
  rw [hcomp, TauCeti.Probability.integral_sq_gaussianReal 0 v]
  simp

/-- Fourth moment `∫ ω, (X ω) ^ 4 ∂μ = 3 * (v : ℝ) ^ 2` when `X` has law `gaussianReal 0 v`. -/
theorem integral_pow_four_of_hasLaw_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {v : ℝ≥0} {X : Ω → ℝ} (hX : HasLaw X (gaussianReal 0 v) μ) :
    ∫ ω, (X ω) ^ 4 ∂μ = 3 * (v : ℝ) ^ 2 := by
  have hcomp : ∫ ω, (X ω) ^ 4 ∂μ = ∫ x : ℝ, (x - 0) ^ 4 ∂gaussianReal 0 v := by
    simpa only [Function.comp_def, sub_zero] using
      hX.integral_comp (f := fun x : ℝ ↦ x ^ 4) (by fun_prop)
  rw [hcomp, TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 v]

/-- Variance of `(X ω) ^ 2` for a centered Gaussian `X` with variance `v` equals
`2 * (v : ℝ) ^ 2`. -/
theorem variance_sq_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {v : ℝ≥0} {X : Ω → ℝ} (hX : HasLaw X (gaussianReal 0 v) μ) :
    Var[fun ω ↦ (X ω) ^ 2; μ] = 2 * (v : ℝ) ^ 2 := by
  have : IsProbabilityMeasure μ := hX.isProbabilityMeasure
  have hsq_mem : MemLp (fun ω ↦ (X ω) ^ 2) 2 μ := memLp_sq_of_hasLaw_gaussianReal hX
  rw [variance_eq_sub hsq_mem]
  have h2 : ∫ ω, (X ω) ^ 2 ∂μ = (v : ℝ) := integral_sq_of_hasLaw_gaussianReal hX
  have h4 : ∫ ω, ((fun ω ↦ (X ω) ^ 2) ^ 2) ω ∂μ = 3 * (v : ℝ) ^ 2 := by
    simpa only [Pi.pow_apply, show ∀ x : ℝ, (x ^ 2) ^ 2 = x ^ 4 by intro x; ring] using
      integral_pow_four_of_hasLaw_gaussianReal hX
  change (∫ ω, ((fun ω ↦ (X ω) ^ 2) ^ 2) ω ∂μ) - (∫ ω, (X ω) ^ 2 ∂μ) ^ 2 = 2 * (v : ℝ) ^ 2
  rw [h4, h2]
  ring

/-- For an i.i.d. family `X` of centered Gaussians with variance `v`, each squared observation
has variance `Var[fun ω ↦ (X j ω) ^ 2; μ] = 2 * (v : ℝ) ^ 2`. -/
theorem integral_sq_sub_mean_gaussianReal_eq_two_mul_sq {P : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {v : ℝ≥0} {X : Fin P → Ω → ℝ}
    (hX : ∀ j, HasLaw (X j) (gaussianReal 0 v) μ) (j : Fin P) :
    Var[fun ω ↦ (X j ω) ^ 2; μ] = 2 * (v : ℝ) ^ 2 :=
  variance_sq_gaussianReal (hX j)

/-- Explicit centered-integral form of `Var[(X j)^2] = 2 * v^2`:
`∫ ω, ((X j ω) ^ 2 - (v : ℝ)) ^ 2 ∂μ = 2 * (v : ℝ) ^ 2`. -/
theorem integral_sq_sub_var_gaussianReal_eq_two_mul_sq {P : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {v : ℝ≥0} {X : Fin P → Ω → ℝ}
    (hX : ∀ j, HasLaw (X j) (gaussianReal 0 v) μ) (j : Fin P) :
    ∫ ω, ((X j ω) ^ 2 - (v : ℝ)) ^ 2 ∂μ = 2 * (v : ℝ) ^ 2 := by
  have hmeas : AEMeasurable (fun ω ↦ (X j ω) ^ 2) μ := (hX j).aemeasurable.pow_const 2
  have hv := integral_sq_sub_mean_gaussianReal_eq_two_mul_sq hX j
  rw [variance_eq_integral hmeas] at hv
  have hmean : μ[fun ω ↦ (X j ω) ^ 2] = (v : ℝ) := integral_sq_of_hasLaw_gaussianReal (hX j)
  simpa only [hmean] using hv

/-- **Unbiasedness of `sampleSecondMoment`**: for `0 < P` and centered real Gaussians `X j` with
variance `v`, `∫ ω, sampleSecondMoment X ω ∂μ = (v : ℝ)`. -/
theorem integral_sampleSecondMoment_eq {P : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {v : ℝ≥0} {X : Fin P → Ω → ℝ}
    (hP : 0 < P) (hX : ∀ j, HasLaw (X j) (gaussianReal 0 v) μ) :
    ∫ ω, sampleSecondMoment X ω ∂μ = (v : ℝ) := by
  have : IsProbabilityMeasure μ := (hX ⟨0, hP⟩).isProbabilityMeasure
  have hint : ∀ j ∈ (Finset.univ : Finset (Fin P)), Integrable (fun ω ↦ (X j ω) ^ 2) μ :=
    fun j _ ↦ (memLp_sq_of_hasLaw_gaussianReal (hX j)).integrable one_le_two
  simp_rw [sampleSecondMoment_apply, integral_const_mul]
  rw [integral_finsetSum Finset.univ hint]
  have hsum : ∑ j : Fin P, ∫ ω, (X j ω) ^ 2 ∂μ = (P : ℝ) * (v : ℝ) := by
    have hterm : ∀ j : Fin P, ∫ ω, (X j ω) ^ 2 ∂μ = (v : ℝ) :=
      fun j ↦ integral_sq_of_hasLaw_gaussianReal (hX j)
    simp [hterm]
  rw [hsum]
  have hP_ne : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hP.ne'
  field_simp [hP_ne]

/-- **Variance of the Gaussian ML variance estimator**: for `0 < P` i.i.d. centered real
Gaussians `X j` with variance `v`, `Var[sampleSecondMoment X; μ] = 2 * (v : ℝ) ^ 2 / (P : ℝ)`. -/
theorem variance_sampleSecondMoment_eq {P : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {v : ℝ≥0} {X : Fin P → Ω → ℝ}
    (hP : 0 < P) (hind : iIndepFun X μ) (hX : ∀ j, HasLaw (X j) (gaussianReal 0 v) μ) :
    Var[sampleSecondMoment X; μ] = 2 * (v : ℝ) ^ 2 / (P : ℝ) := by
  have hfun : sampleSecondMoment X =
      fun ω ↦ (P : ℝ)⁻¹ * (∑ j : Fin P, fun ω ↦ (X j ω) ^ 2) ω := by
    ext ω
    simp [sampleSecondMoment_apply]
  rw [hfun, variance_const_mul]
  have hmem : ∀ j ∈ (Finset.univ : Finset (Fin P)), MemLp (fun ω ↦ (X j ω) ^ 2) 2 μ :=
    fun j _ ↦ memLp_sq_of_hasLaw_gaussianReal (hX j)
  have hpair : Set.Pairwise (Finset.univ : Finset (Fin P))
      fun i j ↦ (fun ω ↦ (X i ω) ^ 2) ⟂ᵢ[μ] (fun ω ↦ (X j ω) ^ 2) := by
    intro i _ j _ hij
    exact (hind.indepFun hij).comp (by fun_prop : Measurable fun x : ℝ ↦ x ^ 2)
      (by fun_prop : Measurable fun x : ℝ ↦ x ^ 2)
  rw [IndepFun.variance_sum hmem hpair]
  have hterm : ∀ j : Fin P, Var[fun ω ↦ (X j ω) ^ 2; μ] = 2 * (v : ℝ) ^ 2 :=
    fun j ↦ integral_sq_sub_mean_gaussianReal_eq_two_mul_sq hX j
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hP_ne : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hP.ne'
  field_simp [hP_ne]

/-- Standard-deviation parameterization `2 * σ ^ 4 / P` of `variance_sampleSecondMoment_eq` for
i.i.d. `N(0, σ²)` observations. -/
theorem variance_sampleSecondMoment_sigma_eq {P : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {σ : ℝ} {X : Fin P → Ω → ℝ}
    (hP : 0 < P) (hind : iIndepFun X μ)
    (hX : ∀ j, HasLaw (X j) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) μ) :
    Var[sampleSecondMoment X; μ] = 2 * σ ^ 4 / (P : ℝ) := by
  rw [variance_sampleSecondMoment_eq hP hind hX]
  change 2 * (σ ^ 2) ^ 2 / (P : ℝ) = 2 * σ ^ 4 / (P : ℝ)
  ring

/-- **ML optimality of `sampleSecondMoment`**: for `0 < P`, any variance candidate `v > 0`, and
any realization with `0 < sampleSecondMoment X ω`, the Gaussian log-likelihood is maximized at
`v = sampleSecondMoment X ω`. -/
theorem gaussianLogLik_le_sampleSecondMoment {P : ℕ} {Ω : Type*}
    {X : Fin P → Ω → ℝ} (hP : 0 < P) (ω : Ω) {v : ℝ} (hv : 0 < v)
    (hs : 0 < sampleSecondMoment X ω) :
    -((P : ℝ) / 2) * Real.log (2 * Real.pi * v) -
        (∑ j : Fin P, (X j ω) ^ 2) / (2 * v) ≤
      -((P : ℝ) / 2) * Real.log (2 * Real.pi * sampleSecondMoment X ω) -
        (∑ j : Fin P, (X j ω) ^ 2) / (2 * sampleSecondMoment X ω) := by
  let S : ℝ := sampleSecondMoment X ω
  have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP
  have hsum : ∑ j : Fin P, (X j ω) ^ 2 = (P : ℝ) * S := by
    simp only [S, sampleSecondMoment_apply]
    rw [← mul_assoc, mul_inv_cancel₀ hP_pos.ne', one_mul]
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hlog_le : Real.log (S / v) ≤ S / v - 1 := Real.log_le_sub_one_of_pos (div_pos hs hv)
  have hlog_eq : Real.log (S / v) =
      Real.log (2 * Real.pi * S) - Real.log (2 * Real.pi * v) := by
    rw [Real.log_mul h2pi_pos.ne' hs.ne', Real.log_mul h2pi_pos.ne' hv.ne',
      Real.log_div hs.ne' hv.ne']
    ring
  rw [hlog_eq] at hlog_le
  have hdiff : ((P : ℝ) / 2) * ((Real.log (2 * Real.pi * S) - Real.log (2 * Real.pi * v)) -
      (S / v - 1)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hlog_le)
  have hS_div : (P : ℝ) * S / (2 * S) = (P : ℝ) / 2 := by
    calc
      (P : ℝ) * S / (2 * S) = ((P : ℝ) / 2) * (S / S) := by ring
      _ = (P : ℝ) / 2 := by rw [div_self hs.ne', mul_one]
  have hrewrite :
      (-((P : ℝ) / 2) * Real.log (2 * Real.pi * S) - (P : ℝ) * S / (2 * S)) -
        (-((P : ℝ) / 2) * Real.log (2 * Real.pi * v) - (P : ℝ) * S / (2 * v)) =
      -((P : ℝ) / 2) * ((Real.log (2 * Real.pi * S) - Real.log (2 * Real.pi * v)) -
        (S / v - 1)) := by
    rw [hS_div]
    field_simp [hv.ne']
    ring
  change -((P : ℝ) / 2) * Real.log (2 * Real.pi * v) - (∑ j : Fin P, (X j ω) ^ 2) / (2 * v) ≤
    -((P : ℝ) / 2) * Real.log (2 * Real.pi * S) - (∑ j : Fin P, (X j ω) ^ 2) / (2 * S)
  rw [hsum]
  linarith

/-- Canonical non-vacuity witness for `integral_sampleSecondMoment_eq` on the product Gaussian
measure. -/
theorem integral_sampleSecondMoment_pi_eq {P : ℕ} (hP : 0 < P) (v : ℝ≥0) :
    ∫ ω : Fin P → ℝ, sampleSecondMoment (fun j ω ↦ ω j) ω
        ∂(Measure.pi fun _ : Fin P ↦ gaussianReal 0 v) = (v : ℝ) :=
  integral_sampleSecondMoment_eq hP fun j ↦
    (measurePreserving_eval (fun _ : Fin P ↦ gaussianReal 0 v) j).hasLaw

/-- Canonical non-vacuity witness for `variance_sampleSecondMoment_eq` on the product Gaussian
measure. -/
theorem variance_sampleSecondMoment_pi_eq {P : ℕ} (hP : 0 < P) (v : ℝ≥0) :
    Var[sampleSecondMoment (fun j (ω : Fin P → ℝ) ↦ ω j);
      Measure.pi fun _ : Fin P ↦ gaussianReal 0 v] = 2 * (v : ℝ) ^ 2 / (P : ℝ) :=
  variance_sampleSecondMoment_eq hP (iIndepFun_pi fun _ ↦ aemeasurable_id) fun j ↦
    (measurePreserving_eval (fun _ : Fin P ↦ gaussianReal 0 v) j).hasLaw

end

end Papers.arxiv_1707_00566

end
