module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaohong Lan, Yimin Xiao, "Strong Local
   Nondeterminism of Spherical Fractional Brownian Motion", arXiv:1707.05021v2,
   https://arxiv.org/abs/1707.05021v2. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1707_05021.Defs

import PaperLib.Analysis.Approximation.LegendreProjection
import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.AdditionTheorem
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Angular Power Spectrum Representations, Low-Degree Values, and Strict Sign

Establishes the $[-1, 1]$ Legendre integral representation
$d_\ell = \int_{-1}^1 (\arccos x)^{2H} P_\ell(x)\,dx$, evaluates $d_0$, $d_1$, and even modes
$d_{2k}$ at the Brownian endpoint $H = 1/2$, proves strict positivity $d_0 > 0$ for all $H > 0$,
and proves strict negativity $d_\ell < 0$ for all $\ell \ge 1$ and $0 < H < 1/2$ via the Laplace
transform of Legendre polynomials.

## Main declarations

* `Papers.arxiv_1707_05021.angularPowerSpectrum_eq_integral_Icc`:
  $d_\ell = \int_{-1}^1 (\arccos x)^{2H} P_\ell(x)\,dx$ for $H > 0$ and $\ell \in \mathbb{N}$.
* `Papers.arxiv_1707_05021.angularPowerSpectrum_zero_pos`: $0 < d_0$ for all $H > 0$.
* `Papers.arxiv_1707_05021.angularPowerSpectrum_zero_half`,
  `Papers.arxiv_1707_05021.angularPowerSpectrum_one_half`,
  `Papers.arxiv_1707_05021.angularPowerSpectrum_half_even_eq_zero`:
  exact values $d_0 = \pi$, $d_1 = -\pi / 4$, and $d_{2k} = 0$ ($k \ge 1$) at $H = 1/2$.
* `Papers.arxiv_1707_05021.legendreCosLaplace`, `Papers.arxiv_1707_05021.legendreSinLaplace`,
  `Papers.arxiv_1707_05021.legendreCosLaplace_zero`,
  `Papers.arxiv_1707_05021.legendreCosLaplace_one`,
  `Papers.arxiv_1707_05021.legendreCosLaplace_recurrence`,
  `Papers.arxiv_1707_05021.legendreSinLaplace_succ_eq_div_mul`,
  `Papers.arxiv_1707_05021.neg_angularPowerSpectrum_eq_laplace`:
  Laplace-transform representation and recurrences for $-d_\ell$.
* `Papers.arxiv_1707_05021.angularPowerSpectrum_neg_of_lt_half`:
  strict negativity $0 < -d_\ell$ for all $0 < H < 1/2$ and $\ell \ge 1$.

## Source correspondence

* Source: Xiaohong Lan and Yimin Xiao, *Strong Local Nondeterminism of Spherical Fractional
  Brownian Motion*, `arXiv:1707.05021v2` (revised 2017-11-16; v1 2017-07-17; CC0 1.0 Public
  Domain Dedication), `main.tex` (Eq. (7), Eq. (10), and Theorem 2.2 / Eq. (9)).

## Formalization notes

* In `main.tex` (Theorem 2.2, Eq. (9)), $d_\ell$ is asserted to be strictly positive for all
  $\ell \ge 1$ and $H \in (0, 1/2]$. Here we prove $d_\ell < 0$ for all $\ell \ge 1$ when
  $0 < H < 1/2$, while at $H = 1/2$ we show $d_1 = -\pi/4 < 0$ and $d_{2k} = 0$ for all even
  $\ell = 2k \ge 2$.
-/

public section

noncomputable section

open MeasureTheory Set Filter SphericalHarmonic
open scoped Real Topology ENNReal RealInnerProductSpace

namespace Papers.arxiv_1707_05021

-- ## Change of variable to $[-1, 1]$ and low-degree / $H = 1/2$ evaluations

private lemma continuous_poly_eval (p : Polynomial ℝ) : Continuous fun x : ℝ ↦ p.eval x :=
  continuous_iff_continuousAt.mpr fun x ↦ (p.hasDerivAt x).continuousAt

private lemma intervalIntegrable_exp_mul_legendre_cos (u : ℝ) (ℓ : ℕ) :
    IntervalIntegrable
      (fun θ : ℝ ↦ Real.exp (-u * θ) * (Polynomial.legendre ℓ).eval (Real.cos θ)) volume 0 π := by
  have hc : Continuous fun θ : ℝ ↦
      Real.exp (-u * θ) * (Polynomial.legendre ℓ).eval (Real.cos θ) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      ((continuous_poly_eval _).comp Real.continuous_cos)
  exact hc.intervalIntegrable 0 π

/-- Change-of-variable representation of the angular power spectrum on $[-1, 1]$:
$d_\ell = \int_{-1}^1 (\arccos x)^{2H} P_\ell(x)\,dx$ for $H > 0$ and $\ell \in \mathbb{N}$. -/
theorem angularPowerSpectrum_eq_integral_Icc {H : ℝ} (hH : 0 < H) (ℓ : ℕ) :
    angularPowerSpectrum H ℓ =
      ∫ x in (-1 : ℝ)..1, (Real.arccos x) ^ (2 * H) * (Polynomial.legendre ℓ).eval x := by
  rw [angularPowerSpectrum_eq_integral hH ℓ]
  let f : ℝ → ℝ := fun x ↦ (Real.arccos x) ^ (2 * H) * (Polynomial.legendre ℓ).eval x
  have hf_cont : Continuous f :=
    (Real.continuous_arccos.rpow_const (fun _ ↦ Or.inr (by positivity))).mul
      (continuous_poly_eval _)
  have hsub := intervalIntegral.integral_comp_mul_deriv' (a := (0 : ℝ)) (b := π)
    (fun θ _ ↦ Real.hasDerivAt_cos θ)
    (Real.continuous_sin.neg.continuousOn)
    hf_cont.continuousOn
  dsimp only [Function.comp_def] at hsub
  rw [Real.cos_zero, Real.cos_pi, intervalIntegral.integral_symm (-1) 1] at hsub
  have hrew : ∫ θ in (0 : ℝ)..π, f (Real.cos θ) * (-Real.sin θ) =
      -∫ θ in (0 : ℝ)..π, θ ^ (2 * H) * (Polynomial.legendre ℓ).eval (Real.cos θ) * Real.sin θ := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
    dsimp [f]
    rw [Real.arccos_cos hθ.1 hθ.2]
    ring
  rw [hrew] at hsub
  linarith

/-- Strict positivity of the zeroth angular power spectrum coefficient $d_0 > 0$ for all $H > 0$. -/
theorem angularPowerSpectrum_zero_pos {H : ℝ} (hH : 0 < H) :
    0 < angularPowerSpectrum H 0 := by
  rw [angularPowerSpectrum_eq_integral hH 0]
  simp only [Polynomial.legendre_zero, Polynomial.eval_one, mul_one]
  refine intervalIntegral.integral_pos Real.pi_pos
    ((continuous_id.rpow_const (fun _ ↦ Or.inr (by positivity))).mul
      Real.continuous_sin).continuousOn
    (fun θ hθ ↦ mul_nonneg (Real.rpow_nonneg hθ.1.le _)
      (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le hθ.2))
    ⟨π / 2, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
      mul_pos (Real.rpow_pos_of_pos (by linarith [Real.pi_pos]) _)
        (by rw [Real.sin_pi_div_two]; exact zero_lt_one)⟩

/-- Exact evaluation $d_0 = \pi$ at the Brownian endpoint $H = 1/2$. -/
theorem angularPowerSpectrum_zero_half :
    angularPowerSpectrum (1 / 2) 0 = π := by
  rw [angularPowerSpectrum_eq_integral (by norm_num : (0 : ℝ) < 1 / 2) 0]
  simp only [Polynomial.legendre_zero, Polynomial.eval_one, mul_one,
    show 2 * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one]
  let F : ℝ → ℝ := fun θ ↦ Real.sin θ - θ * Real.cos θ
  have hF : ∀ θ ∈ Set.uIcc (0 : ℝ) π, HasDerivAt F (θ * Real.sin θ) θ := fun θ _ ↦ by
    have hd := (Real.hasDerivAt_sin θ).sub ((hasDerivAt_id θ).mul (Real.hasDerivAt_cos θ))
    refine hd.congr_deriv ?_
    simp only [id_eq, one_mul]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    ((continuous_id.mul Real.continuous_sin).intervalIntegrable 0 π)]
  simp [F]

/-- Exact evaluation $d_1 = -\pi / 4 < 0$ at the Brownian endpoint $H = 1/2$. -/
theorem angularPowerSpectrum_one_half :
    angularPowerSpectrum (1 / 2) 1 = -(π / 4) := by
  rw [angularPowerSpectrum_eq_integral (by norm_num : (0 : ℝ) < 1 / 2) 1]
  simp only [Polynomial.legendre_one, Polynomial.eval_X,
    show 2 * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one]
  let F : ℝ → ℝ := fun θ ↦ Real.sin (2 * θ) / 8 - θ * Real.cos (2 * θ) / 4
  have hF : ∀ θ ∈ Set.uIcc (0 : ℝ) π,
      HasDerivAt F (θ * Real.cos θ * Real.sin θ) θ := fun θ _ ↦ by
    have h2 : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 θ := by
      simpa using (hasDerivAt_id θ).const_mul 2
    have hd1 : HasDerivAt (fun t : ℝ ↦ Real.sin (2 * t) / 8) (Real.cos (2 * θ) / 4) θ := by
      refine (((Real.hasDerivAt_sin (2 * θ)).comp θ h2).div_const 8).congr_deriv ?_
      ring
    have hd2 : HasDerivAt (fun t : ℝ ↦ t * Real.cos (2 * t) / 4)
        (Real.cos (2 * θ) / 4 - θ * Real.sin (2 * θ) / 2) θ := by
      refine (((hasDerivAt_id θ).mul
        ((Real.hasDerivAt_cos (2 * θ)).comp θ h2)).div_const 4).congr_deriv ?_
      dsimp only [Function.comp_def, id_eq]
      ring
    refine (hd1.sub hd2).congr_deriv ?_
    have hsin2 : Real.sin (2 * θ) = 2 * Real.sin θ * Real.cos θ := Real.sin_two_mul θ
    rw [hsin2]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    (((continuous_id.mul Real.continuous_cos).mul Real.continuous_sin).intervalIntegrable 0 π)]
  simp only [F, mul_zero, Real.sin_zero, zero_div, zero_mul, sub_zero]
  have hsin2pi : Real.sin (2 * π) = 0 := by simp [two_mul]
  have hcos2pi : Real.cos (2 * π) = 1 := by simp [two_mul]
  rw [hsin2pi, hcos2pi]
  ring

private lemma legendre_eval_neg (ℓ : ℕ) (x : ℝ) :
    (Polynomial.legendre ℓ).eval (-x) = (-1 : ℝ) ^ ℓ * (Polynomial.legendre ℓ).eval x := by
  induction ℓ using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    match n with
    | 0 => simp
    | 1 => simp
    | m + 2 =>
      have hrec1 := congr_arg (Polynomial.eval (-x)) (Polynomial.legendre_three_term_recurrence m)
      have hrec2 := congr_arg (Polynomial.eval x) (Polynomial.legendre_three_term_recurrence m)
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_add,
        Polynomial.eval_sub, Polynomial.eval_zero] at hrec1 hrec2
      rw [ih (m + 1) (by omega) x, ih m (by omega) x] at hrec1
      have hpos : ((m : ℝ) + 1 + 1) ≠ 0 := by positivity
      have hpow : (-1 : ℝ) ^ (m + 2) = (-1 : ℝ) ^ m := by
        rw [pow_succ, pow_succ]; ring
      have hpow1 : (-1 : ℝ) ^ (m + 1) = -((-1 : ℝ) ^ m) := by
        rw [pow_succ]; ring
      rw [hpow]
      rw [hpow1] at hrec1
      apply mul_left_cancel₀ hpos
      linear_combination hrec1 - (-1 : ℝ) ^ m * hrec2

/-- Vanishing of all even-degree angular power spectrum coefficients $d_{2k} = 0$ ($k \ge 1$) at
the Brownian endpoint $H = 1/2$. -/
theorem angularPowerSpectrum_half_even_eq_zero {k : ℕ} (hk : 1 ≤ k) :
    angularPowerSpectrum (1 / 2) (2 * k) = 0 := by
  rw [angularPowerSpectrum_eq_integral_Icc (by norm_num : (0 : ℝ) < 1 / 2) (2 * k)]
  simp only [show 2 * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one]
  have harccos (x : ℝ) : Real.arccos x = π / 2 - Real.arcsin x :=
    Real.arccos_eq_pi_div_two_sub_arcsin x
  have h1 : IntervalIntegrable (fun x : ℝ ↦ (π / 2) * (Polynomial.legendre (2 * k)).eval x)
      volume (-1) 1 :=
    (continuous_const.mul (continuous_poly_eval _)).intervalIntegrable (-1) 1
  have h2 : IntervalIntegrable (fun x : ℝ ↦ Real.arcsin x * (Polynomial.legendre (2 * k)).eval x)
      volume (-1) 1 :=
    (Real.continuous_arcsin.mul (continuous_poly_eval _)).intervalIntegrable (-1) 1
  rw [show (fun x : ℝ ↦ Real.arccos x * (Polynomial.legendre (2 * k)).eval x) =
        fun x ↦ (π / 2) * (Polynomial.legendre (2 * k)).eval x -
          Real.arcsin x * (Polynomial.legendre (2 * k)).eval x by
      ext x; rw [harccos]; ring,
    intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul]
  have horth : ∫ x in (-1 : ℝ)..1, (Polynomial.legendre (2 * k)).eval x = 0 := by
    have h0 := Polynomial.integral_legendre_mul_legendre 0 (2 * k)
    simp only [Polynomial.legendre_zero, Polynomial.eval_one, one_mul,
      show 0 ≠ 2 * k by omega, ↓reduceIte] at h0
    exact h0
  have hodd : ∫ x in (-1 : ℝ)..1, Real.arcsin x * (Polynomial.legendre (2 * k)).eval x = 0 := by
    have hneg := intervalIntegral.integral_comp_neg
      (fun x : ℝ ↦ Real.arcsin x * (Polynomial.legendre (2 * k)).eval x) (a := (-1 : ℝ)) (b := 1)
    simp only [neg_neg, Real.arcsin_neg, legendre_eval_neg, pow_mul, neg_one_sq, one_pow,
      one_mul, neg_mul] at hneg
    rw [intervalIntegral.integral_neg] at hneg
    linarith
  rw [horth, hodd, mul_zero, sub_zero]

-- ## Strict negativity $d_\ell < 0$ for $\ell \ge 1$ and $0 < H < 1/2$ via Laplace transform

/-- Cosine Laplace transform of degree-$\ell$ Legendre polynomials on $[0, \pi]$:
$\int_0^\pi e^{-u\theta} P_\ell(\cos\theta)\,d\theta$. -/
def legendreCosLaplace (ℓ : ℕ) (u : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..π, Real.exp (-u * θ) * (Polynomial.legendre ℓ).eval (Real.cos θ)

/-- Definitional unfolding of `legendreCosLaplace`. -/
lemma legendreCosLaplace_def (ℓ : ℕ) (u : ℝ) :
    legendreCosLaplace ℓ u =
      ∫ θ in (0 : ℝ)..π, Real.exp (-u * θ) * (Polynomial.legendre ℓ).eval (Real.cos θ) := by
  rw [legendreCosLaplace]

/-- Sine-weighted Laplace transform of degree-$\ell$ Legendre polynomials on $[0, \pi]$:
$\int_0^\pi e^{-u\theta} P_\ell(\cos\theta)\sin\theta\,d\theta$. -/
def legendreSinLaplace (ℓ : ℕ) (u : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..π,
    Real.exp (-u * θ) * (Polynomial.legendre ℓ).eval (Real.cos θ) * Real.sin θ

/-- Definitional unfolding of `legendreSinLaplace`. -/
lemma legendreSinLaplace_def (ℓ : ℕ) (u : ℝ) :
    legendreSinLaplace ℓ u =
      ∫ θ in (0 : ℝ)..π,
        Real.exp (-u * θ) * (Polynomial.legendre ℓ).eval (Real.cos θ) * Real.sin θ := by
  rw [legendreSinLaplace]

/-- Exact evaluation of `legendreCosLaplace 0 u` for $u > 0$. -/
theorem legendreCosLaplace_zero {u : ℝ} (hu : 0 < u) :
    legendreCosLaplace 0 u = (1 - Real.exp (-u * π)) / u := by
  dsimp [legendreCosLaplace]
  simp only [Polynomial.legendre_zero, Polynomial.eval_one, mul_one]
  let F : ℝ → ℝ := fun θ ↦ -Real.exp (-u * θ) / u
  have hF : ∀ θ ∈ Set.uIcc (0 : ℝ) π, HasDerivAt F (Real.exp (-u * θ)) θ := fun θ _ ↦ by
    have hd : HasDerivAt (fun t : ℝ ↦ -u * t) (-u) θ := by
      simpa using (hasDerivAt_id θ).const_mul (-u)
    refine (((Real.hasDerivAt_exp (-u * θ)).comp θ hd).neg.div_const u).congr_deriv ?_
    field_simp [hu.ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 π)]
  simp only [F, mul_zero, Real.exp_zero]
  ring

/-- Exact evaluation of `legendreCosLaplace 1 u` for $u > 0$. -/
theorem legendreCosLaplace_one {u : ℝ} (hu : 0 < u) :
    legendreCosLaplace 1 u = u * (1 + Real.exp (-u * π)) / (u ^ 2 + 1) := by
  dsimp [legendreCosLaplace]
  simp only [Polynomial.legendre_one, Polynomial.eval_X]
  let F : ℝ → ℝ := fun θ ↦
    Real.exp (-u * θ) * (Real.sin θ - u * Real.cos θ) / (u ^ 2 + 1)
  have hden : u ^ 2 + 1 ≠ 0 := by positivity
  have hF : ∀ θ ∈ Set.uIcc (0 : ℝ) π,
      HasDerivAt F (Real.exp (-u * θ) * Real.cos θ) θ := fun θ _ ↦ by
    have hd0 : HasDerivAt (fun t : ℝ ↦ -u * t) (-u) θ := by
      simpa using (hasDerivAt_id θ).const_mul (-u)
    have hd1 := (Real.hasDerivAt_exp (-u * θ)).comp θ hd0
    have hd2 := (Real.hasDerivAt_sin θ).sub ((Real.hasDerivAt_cos θ).const_mul u)
    refine ((hd1.mul hd2).div_const (u ^ 2 + 1)).congr_deriv ?_
    dsimp only [Function.comp_def, Pi.sub_apply]
    field_simp [hden]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      Real.continuous_cos).intervalIntegrable 0 π)]
  simp only [F, mul_zero, Real.exp_zero, Real.sin_zero, Real.cos_zero, Real.sin_pi, Real.cos_pi]
  field_simp [hden]
  ring

private lemma deriv_legendre_sub_legendre_cos (ℓ : ℕ) (θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦
        (Polynomial.legendre (ℓ + 2)).eval (Real.cos t) -
          (Polynomial.legendre ℓ).eval (Real.cos t))
      (-((2 * (ℓ : ℝ) + 3) * (Polynomial.legendre (ℓ + 1)).eval (Real.cos θ) * Real.sin θ)) θ := by
  have hd2 := ((Polynomial.legendre (ℓ + 2)).hasDerivAt (Real.cos θ)).comp θ
    (Real.hasDerivAt_cos θ)
  have hd0 := ((Polynomial.legendre ℓ).hasDerivAt (Real.cos θ)).comp θ
    (Real.hasDerivAt_cos θ)
  refine (hd2.sub hd0).congr_deriv ?_
  have hrel1 := congr_arg (Polynomial.eval (Real.cos θ))
    (Polynomial.one_sub_X_mul_derivative_legendre_add (ℓ + 1))
  have hrel0 := congr_arg (Polynomial.eval (Real.cos θ))
    (Polynomial.one_sub_X_mul_derivative_legendre_add ℓ)
  have hbon := congr_arg (Polynomial.eval (Real.cos θ))
    (Polynomial.legendre_three_term_recurrence ℓ)
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add,
    Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_zero,
    Nat.cast_add, Nat.cast_one] at hrel1 hrel0 hbon
  rw [show ℓ + (1 + 1) = ℓ + 2 from rfl] at hrel1
  have h1c : 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq θ]
  have hdiff1 : (1 - Real.cos θ) *
      ((Polynomial.derivative (Polynomial.legendre (ℓ + 2))).eval (Real.cos θ) -
        (Polynomial.derivative (Polynomial.legendre ℓ)).eval (Real.cos θ)) =
      (1 - Real.cos θ) * ((2 * (ℓ : ℝ) + 3) * (Polynomial.legendre (ℓ + 1)).eval (Real.cos θ)) := by
    linear_combination hrel1 - hrel0 - hbon
  have hdiff : Real.sin θ ^ 2 *
      ((Polynomial.derivative (Polynomial.legendre (ℓ + 2))).eval (Real.cos θ) -
        (Polynomial.derivative (Polynomial.legendre ℓ)).eval (Real.cos θ)) =
      Real.sin θ ^ 2 * ((2 * (ℓ : ℝ) + 3) * (Polynomial.legendre (ℓ + 1)).eval (Real.cos θ)) := by
    calc Real.sin θ ^ 2 *
          ((Polynomial.derivative (Polynomial.legendre (ℓ + 2))).eval (Real.cos θ) -
            (Polynomial.derivative (Polynomial.legendre ℓ)).eval (Real.cos θ))
        = (1 + Real.cos θ) * ((1 - Real.cos θ) *
            ((Polynomial.derivative (Polynomial.legendre (ℓ + 2))).eval (Real.cos θ) -
              (Polynomial.derivative (Polynomial.legendre ℓ)).eval (Real.cos θ))) := by
          linear_combination ((Polynomial.derivative (Polynomial.legendre (ℓ + 2))).eval
            (Real.cos θ) - (Polynomial.derivative (Polynomial.legendre ℓ)).eval (Real.cos θ)) *
            (-h1c)
      _ = (1 + Real.cos θ) * ((1 - Real.cos θ) *
            ((2 * (ℓ : ℝ) + 3) * (Polynomial.legendre (ℓ + 1)).eval (Real.cos θ))) := by
          rw [hdiff1]
      _ = Real.sin θ ^ 2 *
            ((2 * (ℓ : ℝ) + 3) * (Polynomial.legendre (ℓ + 1)).eval (Real.cos θ)) := by
          linear_combination ((2 * (ℓ : ℝ) + 3) *
            (Polynomial.legendre (ℓ + 1)).eval (Real.cos θ)) * h1c
  by_cases hsin : Real.sin θ = 0
  · simp [hsin]
  · have hsin2 : Real.sin θ ^ 2 ≠ 0 := pow_ne_zero 2 hsin
    have hcancel := mul_left_cancel₀ hsin2 hdiff
    calc (Polynomial.derivative (Polynomial.legendre (ℓ + 2))).eval (Real.cos θ) * (-Real.sin θ) -
            (Polynomial.derivative (Polynomial.legendre ℓ)).eval (Real.cos θ) * (-Real.sin θ)
        = -(((Polynomial.derivative (Polynomial.legendre (ℓ + 2))).eval (Real.cos θ) -
            (Polynomial.derivative (Polynomial.legendre ℓ)).eval (Real.cos θ)) * Real.sin θ) := by
          ring
      _ = -((2 * (ℓ : ℝ) + 3) * (Polynomial.legendre (ℓ + 1)).eval (Real.cos θ) * Real.sin θ) := by
          rw [hcancel]

/-- Difference relation expressing `legendreSinLaplace (ℓ + 1) u` via `legendreCosLaplace`. -/
theorem legendreSinLaplace_succ_eq (ℓ : ℕ) (u : ℝ) :
    (2 * (ℓ : ℝ) + 3) * legendreSinLaplace (ℓ + 1) u =
      u * (legendreCosLaplace ℓ u - legendreCosLaplace (ℓ + 2) u) := by
  let g : ℝ → ℝ := fun θ ↦
    (Polynomial.legendre (ℓ + 2)).eval (Real.cos θ) - (Polynomial.legendre ℓ).eval (Real.cos θ)
  have hd0 : ∀ θ ∈ Set.uIcc (0 : ℝ) π,
      HasDerivAt (fun t : ℝ ↦ Real.exp (-u * t)) (-u * Real.exp (-u * θ)) θ := fun θ _ ↦ by
    have hd : HasDerivAt (fun t : ℝ ↦ -u * t) (-u) θ := by
      simpa using (hasDerivAt_id θ).const_mul (-u)
    refine ((Real.hasDerivAt_exp (-u * θ)).comp θ hd).congr_deriv ?_
    ring
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (0 : ℝ)) (b := π)
    hd0 (fun θ _ ↦ deriv_legendre_sub_legendre_cos ℓ θ)
    ((continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).intervalIntegrable 0 π)
    (by
      have hc : Continuous fun θ : ℝ ↦
          -((2 * (ℓ : ℝ) + 3) * (Polynomial.legendre (ℓ + 1)).eval (Real.cos θ) * Real.sin θ) :=
        ((continuous_const.mul ((continuous_poly_eval _).comp Real.continuous_cos)).mul
          Real.continuous_sin).neg
      exact hc.intervalIntegrable 0 π)
  have hb : Real.exp (-u * π) * g π - Real.exp (-u * 0) * g 0 = 0 := by
    dsimp [g]
    rw [Real.cos_pi, Real.cos_zero, Polynomial.legendre_eval_neg_one,
      Polynomial.legendre_eval_neg_one, Polynomial.legendre_eval_one,
      Polynomial.legendre_eval_one, pow_add, pow_two]
    ring
  rw [hb, zero_sub] at hibp
  have h1 : ∫ θ in (0 : ℝ)..π,
      Real.exp (-u * θ) *
        (-((2 * (ℓ : ℝ) + 3) * (Polynomial.legendre (ℓ + 1)).eval (Real.cos θ) * Real.sin θ)) =
      -(2 * (ℓ : ℝ) + 3) * legendreSinLaplace (ℓ + 1) u := by
    rw [show (fun θ ↦ Real.exp (-u * θ) *
          (-((2 * (ℓ : ℝ) + 3) * (Polynomial.legendre (ℓ + 1)).eval (Real.cos θ) * Real.sin θ))) =
        fun θ ↦ -(2 * (ℓ : ℝ) + 3) *
          (Real.exp (-u * θ) * (Polynomial.legendre (ℓ + 1)).eval (Real.cos θ) * Real.sin θ) by
        ext θ; ring,
      intervalIntegral.integral_const_mul, legendreSinLaplace]
  have h2 : ∫ θ in (0 : ℝ)..π, (-u * Real.exp (-u * θ)) * g θ =
      -u * (legendreCosLaplace (ℓ + 2) u - legendreCosLaplace ℓ u) := by
    have hi2 := intervalIntegrable_exp_mul_legendre_cos u (ℓ + 2)
    have hi0 := intervalIntegrable_exp_mul_legendre_cos u ℓ
    rw [show (fun θ ↦ (-u * Real.exp (-u * θ)) * g θ) =
        fun θ ↦ -u * (Real.exp (-u * θ) * (Polynomial.legendre (ℓ + 2)).eval (Real.cos θ) -
          Real.exp (-u * θ) * (Polynomial.legendre ℓ).eval (Real.cos θ)) by
        ext θ; dsimp [g]; ring,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hi2 hi0,
      legendreCosLaplace, legendreCosLaplace]
  rw [h1, h2] at hibp
  linarith

private lemma legendreSinLaplace_relation (ℓ : ℕ) (u : ℝ) :
    (u ^ 2 + ((ℓ : ℝ) + 1) * ((ℓ : ℝ) + 2)) * legendreSinLaplace (ℓ + 1) u =
      u * ∫ θ in (0 : ℝ)..π,
        Real.exp (-u * θ) * Real.cos θ * (Polynomial.legendre (ℓ + 1)).eval (Real.cos θ) := by
  let P := Polynomial.legendre (ℓ + 1)
  let P' := Polynomial.derivative P
  let P'' := Polynomial.derivative P'
  have hP_deriv (θ : ℝ) :
      HasDerivAt (fun t : ℝ ↦ Real.sin t * (P'.eval (Real.cos t) * (-Real.sin t)))
        (-(((ℓ : ℝ) + 1) * ((ℓ : ℝ) + 2)) * P.eval (Real.cos θ) * Real.sin θ) θ := by
    have hd_sin := Real.hasDerivAt_sin θ
    have hd_P' := (P'.hasDerivAt (Real.cos θ)).comp θ (Real.hasDerivAt_cos θ)
    have hd_nsin := (Real.hasDerivAt_sin θ).neg
    refine (hd_sin.mul (hd_P'.mul hd_nsin)).congr_deriv ?_
    dsimp only [Function.comp_def, Pi.neg_apply, Pi.mul_apply]
    have hode := congr_arg (Polynomial.eval (Real.cos θ)) (Polynomial.legendre_ode (ℓ + 1))
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_zero, Function.iterate_succ_apply', Function.iterate_zero, id_eq,
      Nat.cast_add, Nat.cast_one] at hode
    have h1c : 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq θ]
    have hode2 : ((1 - Real.cos θ ^ 2) * P''.eval (Real.cos θ) -
        2 * Real.cos θ * P'.eval (Real.cos θ) +
        ((ℓ : ℝ) + 1) * ((ℓ : ℝ) + 2) * P.eval (Real.cos θ)) * Real.sin θ = 0 := by
      dsimp only [P, P', P'']
      linear_combination (Real.sin θ) * hode
    dsimp only [P''] at hode2
    linear_combination hode2 - (Real.sin θ * (Polynomial.derivative P').eval (Real.cos θ)) * h1c
  have hd_exp (θ : ℝ) :
      HasDerivAt (fun t : ℝ ↦ Real.exp (-u * t)) (-u * Real.exp (-u * θ)) θ := by
    have hd : HasDerivAt (fun t : ℝ ↦ -u * t) (-u) θ := by
      simpa using (hasDerivAt_id θ).const_mul (-u)
    refine ((Real.hasDerivAt_exp (-u * θ)).comp θ hd).congr_deriv ?_
    ring
  let u_fn : ℝ → ℝ := fun t ↦ Real.exp (-u * t) * Real.sin t
  have hd_sin_exp (θ : ℝ) :
      HasDerivAt u_fn
        (Real.exp (-u * θ) * Real.cos θ - u * Real.exp (-u * θ) * Real.sin θ) θ :=
    ((hd_exp θ).mul (Real.hasDerivAt_sin θ)).congr_deriv (by ring)
  have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (0 : ℝ)) (b := π)
    (fun θ _ ↦ hd_exp θ)
    (fun θ _ ↦ hP_deriv θ)
    ((continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).intervalIntegrable 0 π)
    (by
      have hc : Continuous fun θ : ℝ ↦
          -(((ℓ : ℝ) + 1) * ((ℓ : ℝ) + 2)) * P.eval (Real.cos θ) * Real.sin θ :=
        ((continuous_const.mul ((continuous_poly_eval P).comp Real.continuous_cos)).mul
          Real.continuous_sin)
      exact hc.intervalIntegrable 0 π)
  have hb1 : Real.exp (-u * π) * (Real.sin π * (P'.eval (Real.cos π) * (-Real.sin π))) -
      Real.exp (-u * 0) * (Real.sin 0 * (P'.eval (Real.cos 0) * (-Real.sin 0))) = 0 := by
    simp
  rw [hb1, zero_sub] at hibp1
  have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (0 : ℝ)) (b := π)
    (fun θ _ ↦ hd_sin_exp θ)
    (fun θ _ ↦ (P.hasDerivAt (Real.cos θ)).comp θ (Real.hasDerivAt_cos θ))
    (by
      have hc : Continuous fun θ : ℝ ↦
          Real.exp (-u * θ) * Real.cos θ - u * Real.exp (-u * θ) * Real.sin θ :=
        ((Real.continuous_exp.comp
            (continuous_const.mul continuous_id)).mul Real.continuous_cos).sub
          ((continuous_const.mul (Real.continuous_exp.comp
            (continuous_const.mul continuous_id))).mul Real.continuous_sin)
      exact hc.intervalIntegrable 0 π)
    (by
      have hc : Continuous fun θ : ℝ ↦ P'.eval (Real.cos θ) * (-Real.sin θ) :=
        ((continuous_poly_eval P').comp Real.continuous_cos).mul Real.continuous_sin.neg
      exact hc.intervalIntegrable 0 π)
  have hb2 : u_fn π * P.eval (Real.cos π) - u_fn 0 * P.eval (Real.cos 0) = 0 := by
    simp [u_fn]
  dsimp only [u_fn, Function.comp_def] at hibp2
  rw [hb2, zero_sub] at hibp2
  have hL1 : ∫ θ in (0 : ℝ)..π,
      Real.exp (-u * θ) *
        (-(((ℓ : ℝ) + 1) * ((ℓ : ℝ) + 2)) * P.eval (Real.cos θ) * Real.sin θ) =
      -(((ℓ : ℝ) + 1) * ((ℓ : ℝ) + 2)) * legendreSinLaplace (ℓ + 1) u := by
    rw [show (fun θ ↦ Real.exp (-u * θ) *
          (-(((ℓ : ℝ) + 1) * ((ℓ : ℝ) + 2)) * P.eval (Real.cos θ) * Real.sin θ)) =
        fun θ ↦ -(((ℓ : ℝ) + 1) * ((ℓ : ℝ) + 2)) *
          (Real.exp (-u * θ) * P.eval (Real.cos θ) * Real.sin θ) by
        ext θ; ring,
      intervalIntegral.integral_const_mul, legendreSinLaplace]
  have hL2 : ∫ θ in (0 : ℝ)..π,
      (-u * Real.exp (-u * θ)) * (Real.sin θ * (P'.eval (Real.cos θ) * (-Real.sin θ))) =
      -u * ∫ θ in (0 : ℝ)..π,
        (Real.exp (-u * θ) * Real.sin θ) * (P'.eval (Real.cos θ) * (-Real.sin θ)) := by
    rw [show (fun θ ↦ (-u * Real.exp (-u * θ)) *
          (Real.sin θ * (P'.eval (Real.cos θ) * (-Real.sin θ)))) =
        fun θ ↦ -u * ((Real.exp (-u * θ) * Real.sin θ) * (P'.eval (Real.cos θ) * (-Real.sin θ))) by
        ext θ; ring,
      intervalIntegral.integral_const_mul]
  have hR2 : ∫ θ in (0 : ℝ)..π,
      (Real.exp (-u * θ) * Real.cos θ - u * Real.exp (-u * θ) * Real.sin θ) * P.eval (Real.cos θ) =
      (∫ θ in (0 : ℝ)..π, Real.exp (-u * θ) * Real.cos θ * P.eval (Real.cos θ)) -
        u * legendreSinLaplace (ℓ + 1) u := by
    have hiA : IntervalIntegrable
        (fun θ ↦ Real.exp (-u * θ) * Real.cos θ * P.eval (Real.cos θ)) volume 0 π := by
      have hc : Continuous fun θ : ℝ ↦ Real.exp (-u * θ) * Real.cos θ * P.eval (Real.cos θ) :=
        ((Real.continuous_exp.comp
            (continuous_const.mul continuous_id)).mul Real.continuous_cos).mul
          ((continuous_poly_eval P).comp Real.continuous_cos)
      exact hc.intervalIntegrable 0 π
    have hiB : IntervalIntegrable
        (fun θ ↦ u * (Real.exp (-u * θ) * P.eval (Real.cos θ) * Real.sin θ)) volume 0 π := by
      have hc : Continuous fun θ : ℝ ↦
          u * (Real.exp (-u * θ) * P.eval (Real.cos θ) * Real.sin θ) :=
        continuous_const.mul (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
          ((continuous_poly_eval P).comp Real.continuous_cos)).mul Real.continuous_sin)
      exact hc.intervalIntegrable 0 π
    rw [show (fun θ ↦ (Real.exp (-u * θ) * Real.cos θ - u * Real.exp (-u * θ) * Real.sin θ) *
          P.eval (Real.cos θ)) =
        fun θ ↦ Real.exp (-u * θ) * Real.cos θ * P.eval (Real.cos θ) -
          u * (Real.exp (-u * θ) * P.eval (Real.cos θ) * Real.sin θ) by
        ext θ; ring,
      intervalIntegral.integral_sub hiA hiB, intervalIntegral.integral_const_mul,
      legendreSinLaplace]
  rw [hL1, hL2] at hibp1
  rw [hR2] at hibp2
  by_cases hu0 : u = 0
  · subst hu0
    simp only [zero_pow (by norm_num : 2 ≠ 0), zero_add, zero_mul] at hibp1 ⊢
    linarith
  · have hsub_eq : ∫ θ in (0 : ℝ)..π,
        (Real.exp (-u * θ) * Real.sin θ) * (P'.eval (Real.cos θ) * (-Real.sin θ)) =
        -(((∫ θ in (0 : ℝ)..π, Real.exp (-u * θ) * Real.cos θ * P.eval (Real.cos θ)) -
          u * legendreSinLaplace (ℓ + 1) u)) := by
      linarith
    rw [hsub_eq] at hibp1
    linarith

/-- Two-step recurrence for `legendreCosLaplace`:
`(u^2 + (ℓ + 2)^2) * legendreCosLaplace (ℓ + 2) u = (u^2 + (ℓ + 1)^2) * legendreCosLaplace ℓ u`.
-/
theorem legendreCosLaplace_recurrence (ℓ : ℕ) {u : ℝ} (hu : 0 < u) :
    (u ^ 2 + ((ℓ : ℝ) + 2) ^ 2) * legendreCosLaplace (ℓ + 2) u =
      (u ^ 2 + ((ℓ : ℝ) + 1) ^ 2) * legendreCosLaplace ℓ u := by
  have hrel := legendreSinLaplace_relation ℓ u
  have hsucc := legendreSinLaplace_succ_eq ℓ u
  have hbonnet := Polynomial.legendre_three_term_recurrence ℓ
  have hi2 := intervalIntegrable_exp_mul_legendre_cos u (ℓ + 2)
  have hi0 := intervalIntegrable_exp_mul_legendre_cos u ℓ
  have hbon : (2 * (ℓ : ℝ) + 3) *
      (∫ θ in (0 : ℝ)..π,
        Real.exp (-u * θ) * Real.cos θ * (Polynomial.legendre (ℓ + 1)).eval (Real.cos θ)) =
      ((ℓ : ℝ) + 2) * legendreCosLaplace (ℓ + 2) u +
        ((ℓ : ℝ) + 1) * legendreCosLaplace ℓ u := by
    rw [← intervalIntegral.integral_const_mul]
    have hfun : (fun θ : ℝ ↦ (2 * (ℓ : ℝ) + 3) *
          (Real.exp (-u * θ) * Real.cos θ * (Polynomial.legendre (ℓ + 1)).eval (Real.cos θ))) =
        fun θ ↦ ((ℓ : ℝ) + 2) *
            (Real.exp (-u * θ) * (Polynomial.legendre (ℓ + 2)).eval (Real.cos θ)) +
          ((ℓ : ℝ) + 1) *
            (Real.exp (-u * θ) * (Polynomial.legendre ℓ).eval (Real.cos θ)) := by
      ext θ
      have hb := congr_arg (Polynomial.eval (Real.cos θ)) hbonnet
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_sub,
        Polynomial.eval_add, Polynomial.eval_zero] at hb
      linear_combination -(Real.exp (-u * θ)) * hb
    rw [hfun, intervalIntegral.integral_add (hi2.const_mul _) (hi0.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      legendreCosLaplace, legendreCosLaplace]
  have hcomb : u * ((ℓ : ℝ) + 2) * legendreCosLaplace (ℓ + 2) u +
      u * ((ℓ : ℝ) + 1) * legendreCosLaplace ℓ u =
      (u ^ 2 + ((ℓ : ℝ) + 1) * ((ℓ : ℝ) + 2)) *
        (u * (legendreCosLaplace ℓ u - legendreCosLaplace (ℓ + 2) u)) := by
    calc u * ((ℓ : ℝ) + 2) * legendreCosLaplace (ℓ + 2) u +
          u * ((ℓ : ℝ) + 1) * legendreCosLaplace ℓ u
        = u * (((ℓ : ℝ) + 2) * legendreCosLaplace (ℓ + 2) u +
            ((ℓ : ℝ) + 1) * legendreCosLaplace ℓ u) := by ring
      _ = u * ((2 * (ℓ : ℝ) + 3) *
            (∫ θ in (0 : ℝ)..π, Real.exp (-u * θ) * Real.cos θ *
              (Polynomial.legendre (ℓ + 1)).eval (Real.cos θ))) := by
          rw [hbon]
      _ = (2 * (ℓ : ℝ) + 3) *
            (u * ∫ θ in (0 : ℝ)..π, Real.exp (-u * θ) * Real.cos θ *
              (Polynomial.legendre (ℓ + 1)).eval (Real.cos θ)) := by
          ring
      _ = (2 * (ℓ : ℝ) + 3) *
            ((u ^ 2 + ((ℓ : ℝ) + 1) * ((ℓ : ℝ) + 2)) * legendreSinLaplace (ℓ + 1) u) := by
          rw [hrel]
      _ = (u ^ 2 + ((ℓ : ℝ) + 1) * ((ℓ : ℝ) + 2)) *
            ((2 * (ℓ : ℝ) + 3) * legendreSinLaplace (ℓ + 1) u) := by ring
      _ = (u ^ 2 + ((ℓ : ℝ) + 1) * ((ℓ : ℝ) + 2)) *
            (u * (legendreCosLaplace ℓ u - legendreCosLaplace (ℓ + 2) u)) := by
          rw [hsucc]
  apply mul_left_cancel₀ hu.ne'
  linear_combination hcomb

private lemma legendreCosLaplace_pos {u : ℝ} (hu : 0 < u) (ℓ : ℕ) :
    0 < legendreCosLaplace ℓ u := by
  induction ℓ using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 =>
      rw [legendreCosLaplace_zero hu]
      refine div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr ?_)) hu
      nlinarith [Real.pi_pos]
    | 1 =>
      rw [legendreCosLaplace_one hu]
      exact div_pos (mul_pos hu (by linarith [Real.exp_pos (-u * π)])) (by positivity)
    | m + 2 =>
      have hrec := legendreCosLaplace_recurrence m hu
      have hih := ih m (by omega)
      have hden : 0 < u ^ 2 + ((m : ℝ) + 2) ^ 2 := by positivity
      have hnum : 0 < (u ^ 2 + ((m : ℝ) + 1) ^ 2) * legendreCosLaplace m u :=
        mul_pos (by positivity) hih
      nlinarith

/-- Closed expression for `legendreSinLaplace (m + 1) u` in terms of `legendreCosLaplace m u`. -/
theorem legendreSinLaplace_succ_eq_div_mul {u : ℝ} (hu : 0 < u) (m : ℕ) :
    legendreSinLaplace (m + 1) u =
      (u / (u ^ 2 + ((m : ℝ) + 2) ^ 2)) * legendreCosLaplace m u := by
  have hsucc := legendreSinLaplace_succ_eq m u
  have hrec := legendreCosLaplace_recurrence m hu
  have hden : (u ^ 2 + ((m : ℝ) + 2) ^ 2) ≠ 0 := by positivity
  have h2m : (2 * (m : ℝ) + 3) ≠ 0 := by positivity
  have hprod : (2 * (m : ℝ) + 3) * (u ^ 2 + ((m : ℝ) + 2) ^ 2) * legendreSinLaplace (m + 1) u =
      u * (2 * (m : ℝ) + 3) * legendreCosLaplace m u := by
    calc (2 * (m : ℝ) + 3) * (u ^ 2 + ((m : ℝ) + 2) ^ 2) * legendreSinLaplace (m + 1) u
        = (u ^ 2 + ((m : ℝ) + 2) ^ 2) *
            ((2 * (m : ℝ) + 3) * legendreSinLaplace (m + 1) u) := by ring
      _ = (u ^ 2 + ((m : ℝ) + 2) ^ 2) *
            (u * (legendreCosLaplace m u - legendreCosLaplace (m + 2) u)) := by rw [hsucc]
      _ = u * ((u ^ 2 + ((m : ℝ) + 2) ^ 2) * legendreCosLaplace m u -
            (u ^ 2 + ((m : ℝ) + 2) ^ 2) * legendreCosLaplace (m + 2) u) := by ring
      _ = u * ((u ^ 2 + ((m : ℝ) + 2) ^ 2) * legendreCosLaplace m u -
            (u ^ 2 + ((m : ℝ) + 1) ^ 2) * legendreCosLaplace m u) := by rw [hrec]
      _ = u * (2 * (m : ℝ) + 3) * legendreCosLaplace m u := by ring
  apply mul_left_cancel₀ (mul_ne_zero h2m hden)
  calc (2 * (m : ℝ) + 3) * (u ^ 2 + ((m : ℝ) + 2) ^ 2) * legendreSinLaplace (m + 1) u
      = u * (2 * (m : ℝ) + 3) * legendreCosLaplace m u := hprod
    _ = (2 * (m : ℝ) + 3) * (u ^ 2 + ((m : ℝ) + 2) ^ 2) *
          ((u / (u ^ 2 + ((m : ℝ) + 2) ^ 2)) * legendreCosLaplace m u) := by
        field_simp [hden]

/-- Strict positivity of `legendreSinLaplace ℓ u` for all $u > 0$ and $\ell \ge 1$. -/
theorem legendreSinLaplace_pos {u : ℝ} (hu : 0 < u) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    0 < legendreSinLaplace ℓ u := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ℓ ≠ 0)
  rw [legendreSinLaplace_succ_eq_div_mul hu m]
  exact mul_pos (div_pos hu (by positivity)) (legendreCosLaplace_pos hu m)

private lemma aestronglyMeasurable_rpow_laplace_Ioi {α : ℝ} (θ : ℝ) :
    AEStronglyMeasurable (fun u : ℝ ↦ (1 - Real.exp (-u * θ)) * u ^ (-α - 1))
      (volume.restrict (Set.Ioi 0)) := by
  have hc : ContinuousOn (fun u : ℝ ↦ (1 - Real.exp (-u * θ)) * u ^ (-α - 1)) (Set.Ioi 0) :=
    ((continuous_const.sub (Real.continuous_exp.comp
      (continuous_id.neg.mul continuous_const))).continuousOn).mul
      (continuousOn_id.rpow_const fun _ hu ↦ Or.inl (Set.mem_Ioi.mp hu).ne')
  exact hc.aestronglyMeasurable measurableSet_Ioi

private lemma integrableOn_rpow_laplace_scaled {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {θ : ℝ} (hθ : 0 < θ) :
    IntegrableOn (fun u : ℝ ↦ (1 - Real.exp (-u * θ)) * u ^ (-α - 1)) (Set.Ioi 0) volume := by
  rw [← Set.Ioc_union_Ioi_eq_Ioi (one_div_nonneg.mpr hθ.le)]
  refine IntegrableOn.union ?_ ?_
  · have hint : IntegrableOn (fun u : ℝ ↦ θ * u ^ (-α)) (Set.Ioc 0 (1 / θ)) volume :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith)).1.const_mul θ
    refine hint.mono' ((aestronglyMeasurable_rpow_laplace_Ioi θ).mono_measure
      (Measure.restrict_mono Set.Ioc_subset_Ioi_self le_rfl)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hu0 : 0 < u := hu.1
    have h1ev : 0 ≤ 1 - Real.exp (-u * θ) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
    have hle_ut : 1 - Real.exp (-u * θ) ≤ u * θ := by
      have := Real.add_one_le_exp (-u * θ)
      linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h1ev (Real.rpow_nonneg hu0.le _))]
    calc (1 - Real.exp (-u * θ)) * u ^ (-α - 1)
        ≤ (u * θ) * u ^ (-α - 1) := by gcongr
      _ = θ * (u ^ (1 : ℝ) * u ^ (-α - 1)) := by rw [Real.rpow_one]; ring
      _ = θ * u ^ (-α) := by rw [← Real.rpow_add hu0]; congr 2; ring
  · have hint : IntegrableOn (fun u : ℝ ↦ u ^ (-α - 1)) (Set.Ioi (1 / θ)) volume :=
      integrableOn_Ioi_rpow_of_lt (by linarith) (one_div_pos.mpr hθ)
    refine hint.mono' ((aestronglyMeasurable_rpow_laplace_Ioi θ).mono_measure
      (Measure.restrict_mono (Set.Ioi_subset_Ioi (one_div_nonneg.mpr hθ.le)) le_rfl)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := (one_div_pos.mpr hθ).trans hu
    have h1ev0 : 0 ≤ 1 - Real.exp (-u * θ) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
    have h1ev1 : 1 - Real.exp (-u * θ) ≤ 1 := by linarith [Real.exp_pos (-u * θ)]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h1ev0 (Real.rpow_nonneg hu0.le _))]
    calc (1 - Real.exp (-u * θ)) * u ^ (-α - 1)
        ≤ 1 * u ^ (-α - 1) := by gcongr
      _ = u ^ (-α - 1) := one_mul _

private lemma rpow_eq_laplace_integral {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, 0 ≤ t →
      t ^ α = c * ∫ u in Set.Ioi (0 : ℝ), (1 - Real.exp (-u * t)) * u ^ (-α - 1) := by
  let Iα : ℝ := ∫ v in Set.Ioi (0 : ℝ), (1 - Real.exp (-v)) * v ^ (-α - 1)
  have hint0 :
      IntegrableOn (fun v : ℝ ↦ (1 - Real.exp (-v)) * v ^ (-α - 1)) (Set.Ioi 0) volume := by
    simpa using integrableOn_rpow_laplace_scaled hα0 hα1 zero_lt_one
  have hIα_pos : 0 < Iα := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
        exact mul_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith [hv.out])))
          (Real.rpow_nonneg hv.out.le _)) hint0]
    have hsub : Set.Ioo (1 : ℝ) 2 ⊆ Function.support
        (fun v : ℝ ↦ (1 - Real.exp (-v)) * v ^ (-α - 1)) ∩ Set.Ioi 0 := by
      intro v hv
      refine ⟨?_, zero_lt_one.trans hv.1⟩
      rw [Function.mem_support]
      have h1 : 0 < 1 - Real.exp (-v) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith [hv.1]))
      have h2 : 0 < v ^ (-α - 1) := Real.rpow_pos_of_pos (zero_lt_one.trans hv.1) _
      exact (mul_pos h1 h2).ne'
    exact (by simp [Real.volume_Ioo] : (0 : ℝ≥0∞) < volume (Set.Ioo (1 : ℝ) 2)).trans_le
      (measure_mono hsub)
  refine ⟨Iα⁻¹, inv_pos.mpr hIα_pos, fun t ht ↦ ?_⟩
  rcases eq_or_lt_of_le ht with rfl | ht0
  · simp [Real.zero_rpow hα0.ne']
  · have hscale := integral_comp_mul_left_Ioi
      (fun v : ℝ ↦ (1 - Real.exp (-v)) * v ^ (-α - 1)) (a := 0) (b := t) ht0
    simp only [mul_zero] at hscale
    have hrew : ∫ u in Set.Ioi (0 : ℝ), (1 - Real.exp (-u * t)) * u ^ (-α - 1) =
        t ^ α * Iα := by
      have hfun : Set.EqOn (fun u : ℝ ↦ (1 - Real.exp (-u * t)) * u ^ (-α - 1))
          (fun u : ℝ ↦ t ^ (α + 1) * ((1 - Real.exp (-(t * u))) * (t * u) ^ (-α - 1)))
          (Set.Ioi 0) := fun u hu ↦ by
        have hu_pos : 0 < u := hu
        have hrp : (t * u) ^ (-α - 1) = t ^ (-α - 1) * u ^ (-α - 1) :=
          Real.mul_rpow ht0.le hu_pos.le
        have hp : t ^ (α + 1) * t ^ (-α - 1) = 1 := by
          rw [← Real.rpow_add ht0, show α + 1 + (-α - 1) = 0 by ring, Real.rpow_zero]
        dsimp only
        rw [hrp, show -u * t = -(t * u) by ring]
        calc (1 - Real.exp (-(t * u))) * u ^ (-α - 1)
            = (t ^ (α + 1) * t ^ (-α - 1)) * ((1 - Real.exp (-(t * u))) * u ^ (-α - 1)) := by
              rw [hp, one_mul]
          _ = t ^ (α + 1) * ((1 - Real.exp (-(t * u))) * (t ^ (-α - 1) * u ^ (-α - 1))) := by
              ring
      rw [setIntegral_congr_fun measurableSet_Ioi hfun, integral_const_mul, hscale,
        smul_eq_mul, ← mul_assoc, ← Real.rpow_neg_one, ← Real.rpow_add ht0,
        show α + 1 + -1 = α by ring]
    rw [hrew, mul_left_comm, inv_mul_cancel₀ hIα_pos.ne', mul_one]

/-- Laplace integral representation of the negated angular power spectrum $-d_\ell$ for
$0 < H < 1/2$ and all $\ell \ge 1$, with a single $H$-dependent constant $c > 0$ valid uniformly
across all degrees $\ell \ge 1$. -/
theorem neg_angularPowerSpectrum_eq_laplace {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ {ℓ : ℕ}, 1 ≤ ℓ →
      IntegrableOn (fun u : ℝ ↦ u ^ (-(2 * H) - 1) * legendreSinLaplace ℓ u)
        (Set.Ioi 0) volume ∧
      -angularPowerSpectrum H ℓ =
        c * ∫ u in Set.Ioi (0 : ℝ), u ^ (-(2 * H) - 1) * legendreSinLaplace ℓ u := by
  obtain ⟨c, hc_pos, hc_eq⟩ := rpow_eq_laplace_integral (α := 2 * H) (by linarith) (by linarith)
  refine ⟨c, hc_pos, fun {ℓ} hℓ ↦ ?_⟩
  rw [angularPowerSpectrum_eq_integral hH0 ℓ]
  let ν : Measure ℝ := volume.restrict (Set.Ioi 0)
  let Φ : ℝ → ℝ → ℝ := fun θ u ↦
    (1 - Real.exp (-u * θ)) * u ^ (-(2 * H) - 1) *
      ((Polynomial.legendre ℓ).eval (Real.cos θ) * Real.sin θ)
  have hΦ_meas : AEStronglyMeasurable (Function.uncurry Φ)
      ((volume.restrict (Set.uIoc 0 π)).prod ν) := by
    have hc : ContinuousOn (Function.uncurry Φ) (Set.univ ×ˢ Set.Ioi 0) :=
      (((continuous_const.sub (Real.continuous_exp.comp
        (continuous_snd.neg.mul continuous_fst))).continuousOn).mul
        (continuousOn_snd.rpow_const fun _ (hp : _ ∈ Set.univ ×ˢ Set.Ioi 0) ↦
          Or.inl (Set.mem_Ioi.mp hp.2).ne')).mul
        (((continuous_poly_eval _).comp (Real.continuous_cos.comp continuous_fst)).mul
          (Real.continuous_sin.comp continuous_fst)).continuousOn
    have hmeas := hc.aestronglyMeasurable (μ := (volume.restrict (Set.uIoc 0 π)).prod ν)
      (MeasurableSet.univ.prod measurableSet_Ioi)
    have hprod : ((volume.restrict (Set.uIoc 0 π)).prod ν).restrict (Set.univ ×ˢ Set.Ioi 0) =
        (volume.restrict (Set.uIoc 0 π)).prod ν := by
      dsimp [ν]
      rw [Measure.prod_restrict,
        Measure.restrict_restrict (MeasurableSet.univ.prod measurableSet_Ioi),
        Set.prod_inter_prod, Set.univ_inter, Set.inter_self]
    rwa [hprod] at hmeas
  have hinner_int (θ : ℝ) (hθ : 0 < θ) : Integrable (Φ θ) ν :=
    (integrableOn_rpow_laplace_scaled (by linarith) (by linarith) hθ).mul_const _
  have hΦ_int : Integrable (Function.uncurry Φ)
      ((volume.restrict (Set.uIoc 0 π)).prod ν) := by
    rw [integrable_prod_iff hΦ_meas]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_uIoc] with θ hθ
      rw [Set.uIoc_of_le Real.pi_pos.le] at hθ
      exact hinner_int θ hθ.1
    · have hdom : Integrable (fun θ : ℝ ↦ c⁻¹ * θ ^ (2 * H) * Real.sin θ)
          (volume.restrict (Set.uIoc 0 π)) := by
        have hc : Continuous fun θ : ℝ ↦ c⁻¹ * θ ^ (2 * H) * Real.sin θ :=
          (continuous_const.mul (continuous_id.rpow_const (fun _ ↦ Or.inr (by positivity)))).mul
            Real.continuous_sin
        rw [Set.uIoc_of_le Real.pi_pos.le]
        exact hc.integrableOn_Ioc
      refine hdom.mono' (AEStronglyMeasurable.integral_prod_right' hΦ_meas.norm) ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with θ hθ
      rw [Set.uIoc_of_le Real.pi_pos.le] at hθ
      have hθ0 : 0 ≤ θ := hθ.1.le
      have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ0 hθ.2
      have hP_le : |(Polynomial.legendre ℓ).eval (Real.cos θ)| ≤ 1 :=
        Polynomial.abs_legendre_eval_le_one ℓ ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      have hhint : Integrable (fun u : ℝ ↦
          ((1 - Real.exp (-u * θ)) * u ^ (-(2 * H) - 1)) * Real.sin θ) ν :=
        (integrableOn_rpow_laplace_scaled (by linarith) (by linarith) hθ.1).mul_const _
      calc ∫ u, ‖Φ θ u‖ ∂ν
          ≤ ∫ u, ((1 - Real.exp (-u * θ)) * u ^ (-(2 * H) - 1)) * Real.sin θ ∂ν := by
            refine integral_mono_ae (hinner_int θ hθ.1).norm hhint ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
            have hu0 : 0 < u := hu
            have h1e : 0 ≤ 1 - Real.exp (-u * θ) :=
              sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
            dsimp [Φ]
            rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg h1e,
              abs_of_nonneg (Real.rpow_nonneg hu0.le _), abs_of_nonneg hsin_nn]
            calc (1 - Real.exp (-u * θ)) * u ^ (-(2 * H) - 1) *
                  (|(Polynomial.legendre ℓ).eval (Real.cos θ)| * Real.sin θ)
                ≤ (1 - Real.exp (-u * θ)) * u ^ (-(2 * H) - 1) * (1 * Real.sin θ) := by gcongr
              _ = (1 - Real.exp (-u * θ)) * u ^ (-(2 * H) - 1) * Real.sin θ := by ring
        _ = (∫ u in Set.Ioi (0 : ℝ), (1 - Real.exp (-u * θ)) * u ^ (-(2 * H) - 1)) *
              Real.sin θ := integral_mul_const _ _
        _ = (c⁻¹ * θ ^ (2 * H)) * Real.sin θ := by
            rw [hc_eq θ hθ0, ← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul]
        _ = c⁻¹ * θ ^ (2 * H) * Real.sin θ := by ring
  have horth0 : ∫ θ in (0 : ℝ)..π, (Polynomial.legendre ℓ).eval (Real.cos θ) * Real.sin θ = 0 := by
    have hsub := intervalIntegral.integral_comp_mul_deriv' (a := (0 : ℝ)) (b := π)
      (fun θ _ ↦ Real.hasDerivAt_cos θ) Real.continuous_sin.neg.continuousOn
      (continuous_poly_eval (Polynomial.legendre ℓ)).continuousOn
    rw [Real.cos_zero, Real.cos_pi, intervalIntegral.integral_symm (-1) 1] at hsub
    have horth := Polynomial.integral_legendre_mul_legendre 0 ℓ
    simp only [Polynomial.legendre_zero, Polynomial.eval_one, one_mul,
      show 0 ≠ ℓ by omega, ↓reduceIte] at horth
    rw [horth, neg_zero] at hsub
    have hneg : ∫ θ in (0 : ℝ)..π, (Polynomial.legendre ℓ).eval (Real.cos θ) * (-Real.sin θ) =
        -∫ θ in (0 : ℝ)..π, (Polynomial.legendre ℓ).eval (Real.cos θ) * Real.sin θ := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun θ _ ↦ by ring
    dsimp only [Function.comp_def] at hsub
    linarith
  have houter : ∀ u ∈ Set.Ioi (0 : ℝ),
      (∫ θ in (0 : ℝ)..π, Φ θ u) = -(u ^ (-(2 * H) - 1) * legendreSinLaplace ℓ u) := fun u _ ↦ by
    have hi1 : IntervalIntegrable
        (fun θ : ℝ ↦ (Polynomial.legendre ℓ).eval (Real.cos θ) * Real.sin θ) volume 0 π :=
      (((continuous_poly_eval _).comp Real.continuous_cos).mul
        Real.continuous_sin).intervalIntegrable 0 π
    have hi2 : IntervalIntegrable
        (fun θ : ℝ ↦ Real.exp (-u * θ) * (Polynomial.legendre ℓ).eval (Real.cos θ) * Real.sin θ)
        volume 0 π :=
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        ((continuous_poly_eval _).comp Real.continuous_cos)).mul
        Real.continuous_sin).intervalIntegrable 0 π
    dsimp [Φ]
    rw [show (fun θ : ℝ ↦ (1 - Real.exp (-u * θ)) * u ^ (-(2 * H) - 1) *
          ((Polynomial.legendre ℓ).eval (Real.cos θ) * Real.sin θ)) =
        fun θ ↦ u ^ (-(2 * H) - 1) *
          ((Polynomial.legendre ℓ).eval (Real.cos θ) * Real.sin θ -
            Real.exp (-u * θ) * (Polynomial.legendre ℓ).eval (Real.cos θ) * Real.sin θ) by
        ext θ; ring,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hi1 hi2,
      horth0, zero_sub, legendreSinLaplace]
    ring
  have hstep1 : ∫ θ in (0 : ℝ)..π, θ ^ (2 * H) * (Polynomial.legendre ℓ).eval (Real.cos θ) *
      Real.sin θ = c * ∫ θ in (0 : ℝ)..π, ∫ u, Φ θ u ∂ν := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
    dsimp [Φ]
    rw [integral_mul_const, hc_eq θ hθ.1]
    ring
  have hneg_int : ∫ u, (∫ θ in (0 : ℝ)..π, Φ θ u) ∂ν =
      -∫ u in Set.Ioi (0 : ℝ), u ^ (-(2 * H) - 1) * legendreSinLaplace ℓ u := by
    rw [setIntegral_congr_fun measurableSet_Ioi houter, integral_neg]
  have hint_pos_fn : IntegrableOn (fun u : ℝ ↦ u ^ (-(2 * H) - 1) * legendreSinLaplace ℓ u)
      (Set.Ioi 0) volume := by
    have hneg := (Integrable.integral_prod_right hΦ_int).neg
    refine hneg.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have heq : (∫ θ in Set.uIoc 0 π, Φ θ u) = ∫ θ in (0 : ℝ)..π, Φ θ u := by
      rw [Set.uIoc_of_le Real.pi_pos.le]
      exact (intervalIntegral.integral_of_le Real.pi_pos.le).symm
    dsimp [ν] at *
    rw [heq, houter u hu, neg_neg]
  refine ⟨hint_pos_fn, ?_⟩
  rw [hstep1, intervalIntegral_integral_swap hΦ_int, hneg_int, mul_neg, neg_neg]

/-- Strict negativity $d_\ell < 0$ (i.e. $0 < -d_\ell$) of the angular power spectrum for all
$0 < H < 1/2$ and all degrees $\ell \ge 1$. -/
theorem angularPowerSpectrum_neg_of_lt_half {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    0 < -angularPowerSpectrum H ℓ := by
  obtain ⟨c, hc_pos, hc_lap⟩ := neg_angularPowerSpectrum_eq_laplace hH0 hH1
  obtain ⟨hint_pos_fn, hneg_eq⟩ := hc_lap hℓ
  rw [hneg_eq]
  refine mul_pos hc_pos ?_
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      exact mul_nonneg (Real.rpow_nonneg hu.out.le _)
        (legendreSinLaplace_pos hu.out hℓ).le) hint_pos_fn]
  have hsub : Set.Ioo (1 : ℝ) 2 ⊆ Function.support
      (fun u : ℝ ↦ u ^ (-(2 * H) - 1) * legendreSinLaplace ℓ u) ∩ Set.Ioi 0 := by
    intro u hu
    refine ⟨?_, zero_lt_one.trans hu.1⟩
    rw [Function.mem_support]
    exact (mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans hu.1) _)
      (legendreSinLaplace_pos (zero_lt_one.trans hu.1) hℓ)).ne'
  exact (by simp [Real.volume_Ioo] : (0 : ℝ≥0∞) < volume (Set.Ioo (1 : ℝ) 2)).trans_le
    (measure_mono hsub)

end Papers.arxiv_1707_05021
