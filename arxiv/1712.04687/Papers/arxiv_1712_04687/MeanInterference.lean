module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atchutananda Surampudi, Sankalp Shirish
   Chapalgaonkar, Paventhan Arumugam, "Can Balloons Produce Li-Fi? A Disaster Management
   Perspective", arXiv:1712.04687 (v1), https://arxiv.org/abs/1712.04687. Original paper
   copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_1712_04687.CampbellLaplace
public import Papers.arxiv_1712_04687.Defs
public import TauCeti.Probability.PointProcess.Poisson.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.Analysis.Analytic.Binomial
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric
import TauCeti.MeasureTheory.Integral.PolarCoord
import TauCeti.Probability.PointProcess.Poisson.Construction

/-!
# Closed-Form 1D and 2D Mean Co-Channel Interference in LiBNet

This module formalizes the 1D hypergeometric mean co-channel interference formula (Lemma 1 and
Eq. (2), together with its Pfaff continuation and two-sided repair) and the 2D polar-coordinate
mean co-channel interference formula (Lemma 2) from Section III-B of Surampudi, Chapalgaonkar,
and Arumugam (`arXiv:1712.04687v1`), building on `Papers.arxiv_1712_04687.CampbellLaplace`.

## Main declarations

- `Papers.arxiv_1712_04687.ordinaryHypergeometric_half_add_deriv_eq_rpow`,
  `Papers.arxiv_1712_04687.hasDerivAt_antideriv_one_dim_direct`,
  `Papers.arxiv_1712_04687.hasDerivAt_antideriv_one_dim_pfaff`,
  `Papers.arxiv_1712_04687.lemma1Formula_eq_lemma1PfaffFormula`,
  `Papers.arxiv_1712_04687.lemma1_one_sided_pfaff`,
  `Papers.arxiv_1712_04687.lemma1_one_sided`,
  `Papers.arxiv_1712_04687.lemma1_two_sided_repaired_pfaff`,
  `Papers.arxiv_1712_04687.lemma1_two_sided_repaired`,
  `Papers.arxiv_1712_04687.lemma1_two_sided_repaired_translated_pfaff`,
  `Papers.arxiv_1712_04687.lemma1_two_sided_repaired_translated`: hypergeometric antiderivatives,
  Pfaff continuation, one-sided integral evaluation, and two-sided 1D mean co-channel
  interference formulas.
- `Papers.arxiv_1712_04687.lemma2_mean_interference`,
  `Papers.arxiv_1712_04687.lemma2_mean_interference_translated`: 2D polar-coordinate mean
  co-channel interference for homogeneous Poisson balloon networks.
- `Papers.arxiv_1712_04687.exists_libnet_1d_poisson_witness`,
  `Papers.arxiv_1712_04687.exists_libnet_2d_poisson_witness`: canonical Poisson-law
  realizations in 1D and 2D with strictly positive mean co-channel interference.

## Source correspondence

- `paperballoon.tex` (`arXiv:1712.04687v1`):
  - Section III-B, Lemma 1 and Eq. (2):
    `ordinaryHypergeometric_half_add_deriv_eq_rpow`, `hasDerivAt_antideriv_one_dim_direct`,
    `hasDerivAt_antideriv_one_dim_pfaff`, `lemma1Formula_eq_lemma1PfaffFormula`,
    `lemma1_one_sided_pfaff`, `lemma1_one_sided`, `lemma1_two_sided_repaired_pfaff`,
    `lemma1_two_sided_repaired`, `lemma1_two_sided_repaired_translated_pfaff`,
    `lemma1_two_sided_repaired_translated`.
  - Section III-B, Lemma 2: `lemma2_mean_interference`, `lemma2_mean_interference_translated`.

## Formalization notes

- In Lemma 1, integrating only over the positive half-interval $[z, h \tan \theta_f]$ omits the
  symmetric negative interferer interval $[-h \tan \theta_f, -z]$, so the true two-sided 1D mean
  co-channel interference is twice the one-sided formula, and Pfaff continuation extends validity
  from $\theta_f < \pi / 4$ to all $\theta_f \in [0, \pi / 2)$.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped Real ENNReal NNReal Topology

namespace Papers.arxiv_1712_04687

/-! ### Private Hypergeometric and Trigonometric Helpers -/

private lemma ascPochhammer_half_mul_two_mul_add_one (n : ℕ) :
    (ascPochhammer ℝ n).eval (1 / 2 : ℝ) * (2 * (n : ℝ) + 1) =
      (ascPochhammer ℝ n).eval (3 / 2 : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
    push_cast
    linear_combination (3 / 2 + (n : ℝ)) * ih

private lemma ascPochhammer_three_halves_mul_two_mul_add_three (k : ℕ) :
    (ascPochhammer ℝ k).eval (3 / 2 : ℝ) * (2 * (k : ℝ) + 3) =
      3 * (ascPochhammer ℝ k).eval (5 / 2 : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
    push_cast
    linear_combination (5 / 2 + (k : ℝ)) * ih

private lemma sec_sq_eq_one_add_tan_sq {θ : ℝ} (hcos : Real.cos θ ≠ 0) :
    1 + Real.tan θ ^ 2 = (Real.cos θ)⁻¹ ^ 2 := by
  rw [Real.tan_eq_sin_div_cos, div_pow, one_add_div (pow_ne_zero 2 hcos),
    Real.cos_sq_add_sin_sq, inv_pow, one_div]

private lemma hasSum_ordinaryHypergeometric_real (a b c : ℝ) {z : ℝ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ ordinaryHypergeometricCoefficient a b c n * z ^ n)
      (ordinaryHypergeometric a b c z) := by
  have hrad := TauCeti.one_le_radius_ordinaryHypergeometricSeries ℝ a b c
  have hmem : z ∈ Metric.eball (0 : ℝ) (ordinaryHypergeometricSeries ℝ a b c).radius :=
    Metric.eball_subset_eball hrad (by
      rw [Metric.mem_eball, edist_dist, dist_zero_right]
      exact ENNReal.ofReal_lt_one.mpr hz)
  simpa only [ordinaryHypergeometric, ordinaryHypergeometricSeries_apply_eq', smul_eq_mul] using
    (ordinaryHypergeometricSeries ℝ a b c).hasSum hmem

private lemma hasDerivAt_ordinaryHypergeometric_real (a b : ℝ) {c : ℝ} (hc : c ≠ 0) {z : ℝ}
    (hz : ‖z‖ < 1) :
    HasDerivAt (ordinaryHypergeometric a b c)
      (a * b / c * ordinaryHypergeometric (a + 1) (b + 1) (c + 1) z) z := by
  have hrad := TauCeti.one_le_radius_ordinaryHypergeometricSeries ℝ a b c
  have hzn : ‖z‖ₑ < (ordinaryHypergeometricSeries ℝ a b c).radius :=
    (by rw [← ofReal_norm]; exact ENNReal.ofReal_lt_one.mpr hz : ‖z‖ₑ < 1).trans_le hrad
  have hf : HasFPowerSeriesOnBall (ordinaryHypergeometric a b c)
      (FormalMultilinearSeries.ofScalars ℝ (ordinaryHypergeometricCoefficient a b c)) 0
      (ordinaryHypergeometricSeries ℝ a b c).radius :=
    (ordinaryHypergeometricSeries ℝ a b c).hasFPowerSeriesOnBall (pos_of_gt hzn)
  have hxb : z ∈ Metric.eball (0 : ℝ) (ordinaryHypergeometricSeries ℝ a b c).radius :=
    by rw [Metric.mem_eball, edist_zero_right]; exact hzn
  have hdiff : DifferentiableAt ℝ (ordinaryHypergeometric a b c) z :=
    (hf.analyticOnNhd z hxb).differentiableAt
  have h1 : HasSum (fun n : ℕ ↦ ((n : ℝ) + 1) *
      ordinaryHypergeometricCoefficient a b c (n + 1) * z ^ n)
      (deriv (ordinaryHypergeometric a b c) z) := by
    simpa [FormalMultilinearSeries.ofScalars_apply_eq, mul_comm] using hf.deriv_ofScalars.hasSum hxb
  have h2 : HasSum (fun n : ℕ ↦ ((n : ℝ) + 1) *
      ordinaryHypergeometricCoefficient a b c (n + 1) * z ^ n)
      (a * b / c * ordinaryHypergeometric (a + 1) (b + 1) (c + 1) z) := by
    refine ((hasSum_ordinaryHypergeometric_real (a + 1) (b + 1) (c + 1) hz).mul_left
      (a * b / c)).congr_fun fun n ↦ ?_
    have h1_map : (Polynomial.X + 1 : Polynomial ℝ) =
        (Polynomial.X + 1 : Polynomial ℕ).map (algebraMap ℕ ℝ) := by simp
    have hpoch (u : ℝ) : (ascPochhammer ℝ (n + 1)).eval u =
        u * (ascPochhammer ℝ n).eval (u + 1) := by
      rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, h1_map,
        ascPochhammer_eval_comp]; simp
    have hstep : ((n : ℝ) + 1) * ordinaryHypergeometricCoefficient a b c (n + 1) =
        a * b / c * ordinaryHypergeometricCoefficient (a + 1) (b + 1) (c + 1) n := by
      simp only [ordinaryHypergeometricCoefficient, hpoch, Nat.factorial_succ,
        Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
      rw [mul_inv, mul_inv]
      field_simp [hc, hn1]
    rw [hstep, mul_assoc]
  exact h1.unique h2 ▸ hdiff.hasDerivAt

/-! ### Section III-B, Lemma 1: Hypergeometric Antiderivatives and 1D Mean Interference -/

/-- **Hypergeometric Differential Identity**: for any $b \in \mathbb{R}$ and $|v| < 1$,
${}_2F_1(\tfrac{1}{2}, b; \tfrac{3}{2}; v) + \tfrac{2 b v}{3}
{}_2F_1(\tfrac{3}{2}, b + 1; \tfrac{5}{2}; v) = (1 - v)^{-b}$. -/
theorem ordinaryHypergeometric_half_add_deriv_eq_rpow (b : ℝ) {v : ℝ} (hv : |v| < 1) :
    ordinaryHypergeometric (1 / 2) b (3 / 2) v +
      2 * v * ((b / 3) * ordinaryHypergeometric (3 / 2) (b + 1) (5 / 2) v) =
      (1 - v) ^ (-b) := by
  have hv_norm : ‖v‖ < 1 := by simpa [Real.norm_eq_abs] using hv
  have h1 : HasSum (fun n : ℕ ↦ ordinaryHypergeometricCoefficient (1 / 2) b (3 / 2) n * v ^ n)
      (ordinaryHypergeometric (1 / 2) b (3 / 2) v) :=
    hasSum_ordinaryHypergeometric_real (1 / 2) b (3 / 2) hv_norm
  have h2_raw : HasSum
      (fun k : ℕ ↦
        2 * ((b / 3) * ordinaryHypergeometricCoefficient (3 / 2) (b + 1) (5 / 2) k) * v ^ k)
      (2 * ((b / 3) * ordinaryHypergeometric (3 / 2) (b + 1) (5 / 2) v)) := by
    have hmul := (hasSum_ordinaryHypergeometric_real (3 / 2) (b + 1) (5 / 2) hv_norm).mul_left
      (2 * (b / 3))
    rw [show (2 * (b / 3)) * ordinaryHypergeometric (3 / 2) (b + 1) (5 / 2) v =
        2 * ((b / 3) * ordinaryHypergeometric (3 / 2) (b + 1) (5 / 2) v) by ring] at hmul
    exact hmul.congr_fun fun k ↦ by ring
  have h2 : HasSum
      (fun n : ℕ ↦ if n = 0 then 0 else
        2 * ((b / 3) * ordinaryHypergeometricCoefficient (3 / 2) (b + 1) (5 / 2) (n - 1)) * v ^ n)
      (2 * v * ((b / 3) * ordinaryHypergeometric (3 / 2) (b + 1) (5 / 2) v)) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.range_one, Finset.sum_singleton, ↓reduceIte, sub_zero, Nat.add_one_ne_zero,
      Nat.add_sub_cancel]
    have h2_mul := h2_raw.mul_left v
    convert h2_mul using 1
    · funext k
      rw [pow_succ]
      ring
    · ring
  have hbin : HasSum (fun n : ℕ ↦ (ascPochhammer ℝ n).eval b / (n.factorial : ℝ) * v ^ n)
      ((1 - v) ^ (-b)) := by
    have h := TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one (r := b) hv
    rw [one_div, ← Real.rpow_neg (by linarith [(abs_lt.mp hv).2])] at h
    refine h.congr_fun fun n ↦ ?_
    have hmc := Ring.factorial_nsmul_multichoose_eq_ascPochhammer b n
    rw [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval] at hmc
    have hn_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    rw [← hmc, mul_comm (n.factorial : ℝ), mul_div_cancel_right₀ _ hn_ne]
  refine (h1.add h2).unique (hbin.congr_fun fun n ↦ ?_)
  cases n with
  | zero => simp [ordinaryHypergeometricCoefficient]
  | succ k =>
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
      ordinaryHypergeometricCoefficient]
    have h32_ne : (ascPochhammer ℝ (k + 1)).eval (3 / 2 : ℝ) ≠ 0 :=
      (ascPochhammer_pos (k + 1) (3 / 2) (by norm_num)).ne'
    have h52_ne : (ascPochhammer ℝ k).eval (5 / 2 : ℝ) ≠ 0 :=
      (ascPochhammer_pos k (5 / 2) (by norm_num)).ne'
    have hk_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hfac : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hb_succ : b * (ascPochhammer ℝ k).eval (b + 1) = (ascPochhammer ℝ (k + 1)).eval b := by
      have h1_map :
          (Polynomial.X + 1 : Polynomial ℝ) =
            (Polynomial.X + 1 : Polynomial ℕ).map (algebraMap ℕ ℝ) := by simp
      rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, h1_map,
        ascPochhammer_eval_comp]
      simp
    have hp1 := ascPochhammer_half_mul_two_mul_add_one (k + 1)
    have hp2 := ascPochhammer_three_halves_mul_two_mul_add_three k
    push_cast at hp1
    have h2k3 : 2 * (k : ℝ) + 3 ≠ 0 := by positivity
    have hrat1 : (ascPochhammer ℝ (k + 1)).eval (1 / 2 : ℝ) *
        ((ascPochhammer ℝ (k + 1)).eval (3 / 2 : ℝ))⁻¹ = (2 * (k : ℝ) + 3)⁻¹ := by
      field_simp [h32_ne, h2k3]
      linear_combination hp1
    have hrat2 : (ascPochhammer ℝ k).eval (3 / 2 : ℝ) *
        ((ascPochhammer ℝ k).eval (5 / 2 : ℝ))⁻¹ = 3 * (2 * (k : ℝ) + 3)⁻¹ := by
      field_simp [h52_ne, h2k3]
      linarith
    have hrew : ((k + 1).factorial : ℝ)⁻¹ * (ascPochhammer ℝ (k + 1)).eval (1 / 2) *
          (ascPochhammer ℝ (k + 1)).eval b * ((ascPochhammer ℝ (k + 1)).eval (3 / 2))⁻¹ *
          v ^ (k + 1) +
        2 * ((b / 3) * ((k.factorial : ℝ)⁻¹ * (ascPochhammer ℝ k).eval (3 / 2) *
          (ascPochhammer ℝ k).eval (b + 1) * ((ascPochhammer ℝ k).eval (5 / 2))⁻¹)) *
          v ^ (k + 1) =
        ((ascPochhammer ℝ (k + 1)).eval (1 / 2) *
          ((ascPochhammer ℝ (k + 1)).eval (3 / 2))⁻¹) *
          ((ascPochhammer ℝ (k + 1)).eval b / ((k + 1).factorial : ℝ)) * v ^ (k + 1) +
        2 * (b * (ascPochhammer ℝ k).eval (b + 1)) * (k.factorial : ℝ)⁻¹ / 3 *
          ((ascPochhammer ℝ k).eval (3 / 2) *
            ((ascPochhammer ℝ k).eval (5 / 2))⁻¹) * v ^ (k + 1) := by ring
    rw [hrew, hrat1, hrat2, hb_succ, hfac]
    field_simp [hk_ne, h2k3, (by positivity : (k : ℝ) + 1 ≠ 0)]
    ring

/-- **Direct Hypergeometric Antiderivative (`|x| < h`)**: for $h > 0$, $\beta \in \mathbb{R}$,
and $|x| < h$, the derivative of
$t \mapsto t h^{-2\beta} {}_2F_1(\tfrac{1}{2}, \beta; \tfrac{3}{2}; -t^2 / h^2)$
at $x$ is $(x^2 + h^2)^{-\beta}$. -/
theorem hasDerivAt_antideriv_one_dim_direct {h : ℝ} (hh : 0 < h) (β : ℝ) {x : ℝ}
    (hx : |x| < h) :
    HasDerivAt
      (fun t ↦ t * h ^ (-2 * β) *
        ordinaryHypergeometric (1 / 2) β (3 / 2) (-(t ^ 2 / h ^ 2)))
      ((x ^ 2 + h ^ 2) ^ (-β)) x := by
  have hv_lt : |-(x ^ 2 / h ^ 2)| < 1 := by
    rw [abs_neg, abs_of_nonneg (div_nonneg (sq_nonneg x) (sq_nonneg h)),
      div_lt_one (sq_pos_of_pos hh)]
    nlinarith [sq_abs x, abs_nonneg x]
  have hv_norm : ‖-(x ^ 2 / h ^ 2)‖ < 1 := by
    rw [Real.norm_eq_abs]
    exact hv_lt
  have hF : HasDerivAt (ordinaryHypergeometric (1 / 2) β (3 / 2))
      ((1 / 2 : ℝ) * β / (3 / 2) *
        ordinaryHypergeometric (1 / 2 + 1) (β + 1) (3 / 2 + 1) (-(x ^ 2 / h ^ 2)))
      (-(x ^ 2 / h ^ 2)) :=
    hasDerivAt_ordinaryHypergeometric_real (1 / 2) β (c := 3 / 2) (by norm_num) hv_norm
  have hv : HasDerivAt (fun t : ℝ ↦ -(t ^ 2 / h ^ 2)) (-(2 * x / h ^ 2)) x := by
    convert (((hasDerivAt_pow 2 x).div_const (h ^ 2)).neg) using 1
    ring
  have hcomp : HasDerivAt
      (fun t ↦ ordinaryHypergeometric (1 / 2) β (3 / 2) (-(t ^ 2 / h ^ 2)))
      (((β / 3) * ordinaryHypergeometric (3 / 2) (β + 1) (5 / 2) (-(x ^ 2 / h ^ 2))) *
        (-(2 * x / h ^ 2))) x := by
    refine (hF.comp x hv).congr_deriv ?_
    rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num, show (3 / 2 : ℝ) + 1 = 5 / 2 by norm_num]
    ring
  have hlin : HasDerivAt (fun t : ℝ ↦ t * h ^ (-2 * β)) (h ^ (-2 * β)) x := by
    simpa using (hasDerivAt_id' x).mul_const (h ^ (-2 * β))
  refine (hlin.mul hcomp).congr_deriv ?_
  have hh2_ne : h ^ 2 ≠ 0 := (sq_pos_of_pos hh).ne'
  have hfact : h ^ (-2 * β) * ordinaryHypergeometric (1 / 2) β (3 / 2) (-(x ^ 2 / h ^ 2)) +
      x * h ^ (-2 * β) * (((β / 3) *
        ordinaryHypergeometric (3 / 2) (β + 1) (5 / 2) (-(x ^ 2 / h ^ 2))) *
        (-(2 * x / h ^ 2))) =
      h ^ (-2 * β) * (ordinaryHypergeometric (1 / 2) β (3 / 2) (-(x ^ 2 / h ^ 2)) +
        2 * (-(x ^ 2 / h ^ 2)) * ((β / 3) *
          ordinaryHypergeometric (3 / 2) (β + 1) (5 / 2) (-(x ^ 2 / h ^ 2)))) := by
    field_simp [hh2_ne]
  rw [hfact, ordinaryHypergeometric_half_add_deriv_eq_rpow β hv_lt]
  have h1v : 1 - (-(x ^ 2 / h ^ 2)) = (x ^ 2 + h ^ 2) / h ^ 2 := by
    field_simp [hh2_ne]
    ring
  have hh_pow : h ^ (-2 * β) = (h ^ 2) ^ (-β) := by
    rw [← Real.rpow_natCast h 2, ← Real.rpow_mul hh.le]
    ring_nf
  rw [h1v, hh_pow, ← Real.mul_rpow (sq_nonneg h) (by positivity),
    mul_div_cancel₀ _ hh2_ne]

/-- **Pfaff-Continued Antiderivative (Global on `ℝ`)**: for $h > 0$, $\beta \in \mathbb{R}$,
and any $x \in \mathbb{R}$, the derivative of
$t \mapsto h^{1 - 2\beta} \frac{t}{\sqrt{t^2 + h^2}}
{}_2F_1(\tfrac{1}{2}, \tfrac{3}{2} - \beta; \tfrac{3}{2}; \frac{t^2}{t^2 + h^2})$
at $x$ is $(x^2 + h^2)^{-\beta}$. -/
theorem hasDerivAt_antideriv_one_dim_pfaff {h : ℝ} (hh : 0 < h) (β x : ℝ) :
    HasDerivAt
      (fun t ↦ h ^ (1 - 2 * β) * (t / Real.sqrt (t ^ 2 + h ^ 2)) *
        ordinaryHypergeometric (1 / 2) (3 / 2 - β) (3 / 2) (t ^ 2 / (t ^ 2 + h ^ 2)))
      ((x ^ 2 + h ^ 2) ^ (-β)) x := by
  let r : ℝ → ℝ := fun t ↦ Real.sqrt (t ^ 2 + h ^ 2)
  have hxh_pos : 0 < x ^ 2 + h ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_pos hh)
  have hr_pos : ∀ t : ℝ, 0 < r t :=
    fun t ↦ Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg t) (sq_pos_of_pos hh))
  have hr_sq : ∀ t : ℝ, r t ^ 2 = t ^ 2 + h ^ 2 :=
    fun t ↦ Real.sq_sqrt (add_nonneg (sq_nonneg t) (sq_nonneg h))
  have hr_deriv : HasDerivAt r (x / r x) x := by
    have hinner : HasDerivAt (fun t : ℝ ↦ t ^ 2 + h ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x).add_const (h ^ 2)
    refine (hinner.sqrt hxh_pos.ne').congr_deriv ?_
    change (2 * x) / (2 * r x) = x / r x
    field_simp [(hr_pos x).ne']
  have hq_deriv : HasDerivAt (fun t : ℝ ↦ t / r t) (h ^ 2 / r x ^ 3) x := by
    refine ((hasDerivAt_id' x).div hr_deriv (hr_pos x).ne').congr_deriv ?_
    have hsub : 1 * r x - x * (x / r x) = h ^ 2 / r x := by
      field_simp [(hr_pos x).ne']
      linarith [hr_sq x]
    rw [hsub]
    field_simp [(hr_pos x).ne']
  have hu_eq : (fun t : ℝ ↦ t ^ 2 / (t ^ 2 + h ^ 2)) = fun t : ℝ ↦ (t / r t) ^ 2 := by
    ext t
    rw [div_pow, hr_sq t]
  have hu_lt : |x ^ 2 / (x ^ 2 + h ^ 2)| < 1 := by
    rw [abs_of_nonneg (div_nonneg (sq_nonneg x) hxh_pos.le), div_lt_one hxh_pos]
    linarith [sq_pos_of_pos hh]
  have hu_norm : ‖x ^ 2 / (x ^ 2 + h ^ 2)‖ < 1 := by
    rw [Real.norm_eq_abs]
    exact hu_lt
  have hF : HasDerivAt (ordinaryHypergeometric (1 / 2) (3 / 2 - β) (3 / 2))
      ((1 / 2 : ℝ) * (3 / 2 - β) / (3 / 2) *
        ordinaryHypergeometric (1 / 2 + 1) (3 / 2 - β + 1) (3 / 2 + 1) (x ^ 2 / (x ^ 2 + h ^ 2)))
      (x ^ 2 / (x ^ 2 + h ^ 2)) :=
    hasDerivAt_ordinaryHypergeometric_real (1 / 2) (3 / 2 - β) (c := 3 / 2)
      (by norm_num) hu_norm
  have hu_deriv : HasDerivAt (fun t : ℝ ↦ t ^ 2 / (t ^ 2 + h ^ 2))
      (2 * (x / r x) * (h ^ 2 / r x ^ 3)) x := by
    rw [hu_eq]
    convert hq_deriv.pow 2 using 1
    ring
  have hcomp : HasDerivAt
      (fun t ↦ ordinaryHypergeometric (1 / 2) (3 / 2 - β) (3 / 2) (t ^ 2 / (t ^ 2 + h ^ 2)))
      ((((3 / 2 - β) / 3) *
        ordinaryHypergeometric (3 / 2) ((3 / 2 - β) + 1) (5 / 2) (x ^ 2 / (x ^ 2 + h ^ 2))) *
        (2 * (x / r x) * (h ^ 2 / r x ^ 3))) x := by
    refine (hF.comp x hu_deriv).congr_deriv ?_
    rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num, show (3 / 2 : ℝ) + 1 = 5 / 2 by norm_num]
    ring
  have hprod := (hq_deriv.mul hcomp).const_mul (h ^ (1 - 2 * β))
  have hfun_eq : (fun t : ℝ ↦ h ^ (1 - 2 * β) * (t / r t *
      ordinaryHypergeometric (1 / 2) (3 / 2 - β) (3 / 2) (t ^ 2 / (t ^ 2 + h ^ 2)))) =
      fun t : ℝ ↦ h ^ (1 - 2 * β) * (t / Real.sqrt (t ^ 2 + h ^ 2)) *
        ordinaryHypergeometric (1 / 2) (3 / 2 - β) (3 / 2) (t ^ 2 / (t ^ 2 + h ^ 2)) := by
    ext t
    ring
  rw [← hfun_eq]
  refine hprod.congr_deriv ?_
  have hfactor : h ^ (1 - 2 * β) *
      (h ^ 2 / r x ^ 3 *
        ordinaryHypergeometric (1 / 2) (3 / 2 - β) (3 / 2) (x ^ 2 / (x ^ 2 + h ^ 2)) +
        x / r x * ((((3 / 2 - β) / 3) *
          ordinaryHypergeometric (3 / 2) (3 / 2 - β + 1) (5 / 2) (x ^ 2 / (x ^ 2 + h ^ 2))) *
          (2 * (x / r x) * (h ^ 2 / r x ^ 3)))) =
      h ^ (1 - 2 * β) * (h ^ 2 / r x ^ 3) *
        (ordinaryHypergeometric (1 / 2) (3 / 2 - β) (3 / 2) (x ^ 2 / (x ^ 2 + h ^ 2)) +
          2 * (x ^ 2 / (x ^ 2 + h ^ 2)) * (((3 / 2 - β) / 3) *
            ordinaryHypergeometric (3 / 2) (3 / 2 - β + 1) (5 / 2) (x ^ 2 / (x ^ 2 + h ^ 2)))) := by
    have h1 : x / r x * ((((3 / 2 - β) / 3) *
        ordinaryHypergeometric (3 / 2) (3 / 2 - β + 1) (5 / 2) (x ^ 2 / (x ^ 2 + h ^ 2))) *
        (2 * (x / r x) * (h ^ 2 / r x ^ 3))) =
      (h ^ 2 / r x ^ 3) * (2 * (x ^ 2 / r x ^ 2) * (((3 / 2 - β) / 3) *
        ordinaryHypergeometric (3 / 2) (3 / 2 - β + 1) (5 / 2) (x ^ 2 / (x ^ 2 + h ^ 2)))) := by
      ring
    rw [h1, hr_sq x]
    ring
  rw [hfactor, ordinaryHypergeometric_half_add_deriv_eq_rpow (3 / 2 - β) hu_lt]
  have hr_def : r x = (x ^ 2 + h ^ 2) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow (x ^ 2 + h ^ 2)
  have h1u : 1 - x ^ 2 / (x ^ 2 + h ^ 2) = h ^ (2 : ℝ) * (x ^ 2 + h ^ 2) ^ (-1 : ℝ) := by
    rw [Real.rpow_neg_one, Real.rpow_two, ← div_eq_mul_inv]
    field_simp [hxh_pos.ne']
    ring
  have hr3 : h ^ 2 / r x ^ 3 = h ^ (2 : ℝ) * (x ^ 2 + h ^ 2) ^ (-(3 / 2 : ℝ)) := by
    rw [Real.rpow_two h, hr_def, div_eq_mul_inv]
    congr 1
    rw [← Real.rpow_natCast ((x ^ 2 + h ^ 2) ^ (1 / 2 : ℝ)) 3,
      ← Real.rpow_mul hxh_pos.le, ← Real.rpow_neg hxh_pos.le]
    congr 1
    norm_num
  have he1 : (2 : ℝ) * -(3 / 2 - β) = 2 * β - 3 := by ring
  have he2 : (-1 : ℝ) * -(3 / 2 - β) = 3 / 2 - β := by ring
  rw [h1u, hr3, Real.mul_rpow (Real.rpow_nonneg hh.le 2) (Real.rpow_nonneg hxh_pos.le (-1)),
    ← Real.rpow_mul hh.le, ← Real.rpow_mul hxh_pos.le, he1, he2]
  have hcomb : h ^ (1 - 2 * β) * (h ^ (2 : ℝ) * (x ^ 2 + h ^ 2) ^ (-(3 / 2 : ℝ))) *
      (h ^ (2 * β - 3) * (x ^ 2 + h ^ 2) ^ (3 / 2 - β)) =
      (h ^ (1 - 2 * β) * h ^ (2 : ℝ) * h ^ (2 * β - 3)) *
        ((x ^ 2 + h ^ 2) ^ (-(3 / 2 : ℝ)) * (x ^ 2 + h ^ 2) ^ (3 / 2 - β)) := by ring
  have hz1 : 1 - 2 * β + 2 + (2 * β - 3) = 0 := by ring
  have hz2 : -(3 / 2 : ℝ) + (3 / 2 - β) = -β := by ring
  rw [hcomb, ← Real.rpow_add hh, ← Real.rpow_add hh, hz1, Real.rpow_zero, one_mul,
    ← Real.rpow_add hxh_pos, hz2]

private lemma tan_lt_one_of_lt_pi_div_four {θf : ℝ} (hθ₀ : 0 ≤ θf) (hθ : θf < π / 4) :
    Real.tan θf < 1 := by
  have hlt := Real.strictMonoOn_tan
    ⟨by linarith [Real.pi_pos], by linarith⟩
    ⟨by linarith [Real.pi_pos], by linarith⟩ hθ
  simpa [Real.tan_pi_div_four] using hlt

private lemma tan_mul_sq_add_sq {h θf : ℝ} (hcos : Real.cos θf ≠ 0) :
    (h * Real.tan θf) ^ 2 + h ^ 2 = (h / Real.cos θf) ^ 2 := by
  have h1 : (h * Real.tan θf) ^ 2 + h ^ 2 = h ^ 2 * (1 + Real.tan θf ^ 2) := by ring
  rw [h1, sec_sq_eq_one_add_tan_sq hcos, div_eq_mul_inv, mul_pow]

private lemma antideriv_one_dim_direct_eq_pfaff {h : ℝ} (hh : 0 < h) (β : ℝ)
    {t : ℝ} (ht₀ : 0 ≤ t) (hth : t < h) :
    t * h ^ (-2 * β) * ordinaryHypergeometric (1 / 2) β (3 / 2) (-(t ^ 2 / h ^ 2)) =
      h ^ (1 - 2 * β) * (t / Real.sqrt (t ^ 2 + h ^ 2)) *
        ordinaryHypergeometric (1 / 2) (3 / 2 - β) (3 / 2) (t ^ 2 / (t ^ 2 + h ^ 2)) := by
  have hcont : Continuous fun x : ℝ ↦ (x ^ 2 + h ^ 2) ^ (-β) :=
    ((continuous_pow 2).add continuous_const).rpow_const fun x ↦
      Or.inl (add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_pos hh)).ne'
  have hint : IntervalIntegrable (fun x : ℝ ↦ (x ^ 2 + h ^ 2) ^ (-β)) volume 0 t :=
    hcont.intervalIntegrable 0 t
  have hdir := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
    (fun x hx ↦ by
      rw [Set.uIcc_of_le ht₀] at hx
      exact hasDerivAt_antideriv_one_dim_direct hh β
        (by rw [abs_of_nonneg hx.1]; exact lt_of_le_of_lt hx.2 hth))
    hint
  have hpf := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
    (fun x _ ↦ hasDerivAt_antideriv_one_dim_pfaff hh β x) hint
  simpa using hdir.symm.trans hpf

/-- **Agreement of Direct and Pfaff-Continued 1D Mean Interference Formulas**: when $h > 0$,
$0 \le \theta_f < \pi / 4$, and $0 \le z < h$, `lemma1Formula` and `lemma1PfaffFormula`
coincide via Pfaff's hypergeometric transformation. -/
theorem lemma1Formula_eq_lemma1PfaffFormula {lam h θf β z : ℝ}
    (hh : 0 < h) (hθ₀ : 0 ≤ θf) (hθ : θf < π / 4) (hz₀ : 0 ≤ z) (hzh : z < h) :
    lemma1Formula lam h θf β z = lemma1PfaffFormula lam h θf β z := by
  have hcos : 0 < Real.cos θf := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have htan_nonneg : 0 ≤ Real.tan θf :=
    Real.tan_nonneg_of_nonneg_of_le_pi_div_two hθ₀ (by linarith)
  have htan_lt : Real.tan θf < 1 := tan_lt_one_of_lt_pi_div_four hθ₀ hθ
  let a : ℝ := h * Real.tan θf
  have ha₀ : 0 ≤ a := mul_nonneg hh.le htan_nonneg
  have hah : a < h := by dsimp only [a]; nlinarith
  have h1 := antideriv_one_dim_direct_eq_pfaff hh β ha₀ hah
  have h2 := antideriv_one_dim_direct_eq_pfaff hh β hz₀ hzh
  have ha_sq : a ^ 2 + h ^ 2 = (h / Real.cos θf) ^ 2 := tan_mul_sq_add_sq hcos.ne'
  have hsqrt : Real.sqrt (a ^ 2 + h ^ 2) = h / Real.cos θf := by
    rw [ha_sq, Real.sqrt_sq (div_nonneg hh.le hcos.le)]
  have hratio : a / Real.sqrt (a ^ 2 + h ^ 2) = Real.sin θf := by
    rw [hsqrt]; dsimp only [a]; rw [Real.tan_eq_sin_div_cos]; field_simp [hh.ne', hcos.ne']
  have harg_pf : a ^ 2 / (a ^ 2 + h ^ 2) = Real.sin θf ^ 2 := by
    conv_lhs => rw [← Real.sq_sqrt (add_nonneg (sq_nonneg a) (sq_nonneg h))]
    rw [← div_pow, hratio]
  have harg_dir : a ^ 2 / h ^ 2 = Real.tan θf ^ 2 := by
    dsimp only [a]; rw [mul_pow]; field_simp [(sq_pos_of_pos hh).ne']
  have hpre_dir : a * h ^ (-2 * β) = h ^ (1 - 2 * β) * Real.tan θf := by
    calc a * h ^ (-2 * β)
        = (h ^ (1 : ℝ) * h ^ (-2 * β)) * Real.tan θf := by
            dsimp only [a]; rw [Real.rpow_one]; ring
      _ = h ^ (1 - 2 * β) * Real.tan θf := by
            rw [← Real.rpow_add hh, show (1 : ℝ) + -2 * β = 1 - 2 * β by ring]
  rw [hpre_dir, harg_dir, hratio, harg_pf] at h1
  rw [lemma1Formula_def, lemma1PfaffFormula_def, h1, h2]
  ring

private lemma continuous_one_dim_integrand {h : ℝ} (hh : 0 < h) (lam β : ℝ) :
    Continuous fun x : ℝ ↦ lam * (x ^ 2 + h ^ 2) ^ (-β) := by
  refine continuous_const.mul ((continuous_pow 2 |>.add continuous_const).rpow_const fun x ↦ ?_)
  exact Or.inl (add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_pos hh)).ne'

/-- **One-Sided 1D Hypergeometric Integral (Pfaff Form, All $\theta_f \in [0, \pi / 2)$)**:
$\int_z^{h \tan \theta_f} \lambda (x^2 + h^2)^{-\beta}\,dx =
\mathrm{lemma1PfaffFormula}(\lambda, h, \theta_f, \beta, z)$. -/
theorem lemma1_one_sided_pfaff {lam h θf β z : ℝ}
    (hh : 0 < h) (hθ₀ : 0 ≤ θf) (hθ : θf < π / 2)
    (hz : z ≤ h * Real.tan θf) :
    ∫ x in Set.Icc z (h * Real.tan θf), lam * (x ^ 2 + h ^ 2) ^ (-β) =
      lemma1PfaffFormula lam h θf β z := by
  have hcos : 0 < Real.cos θf := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ₀], hθ⟩
  have hcont : Continuous fun x : ℝ ↦ (x ^ 2 + h ^ 2) ^ (-β) := by
    refine (continuous_pow 2 |>.add continuous_const).rpow_const fun x ↦ ?_
    exact Or.inl (add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_pos hh)).ne'
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hz,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ hasDerivAt_antideriv_one_dim_pfaff hh β x)
      (hcont.intervalIntegrable z (h * Real.tan θf))]
  let a : ℝ := h * Real.tan θf
  have ha_sq : a ^ 2 + h ^ 2 = (h / Real.cos θf) ^ 2 := tan_mul_sq_add_sq hcos.ne'
  have hsqrt : Real.sqrt (a ^ 2 + h ^ 2) = h / Real.cos θf := by
    rw [ha_sq, Real.sqrt_sq (div_nonneg hh.le hcos.le)]
  have hratio : a / Real.sqrt (a ^ 2 + h ^ 2) = Real.sin θf := by
    rw [hsqrt]
    dsimp only [a]
    rw [Real.tan_eq_sin_div_cos]
    field_simp [hh.ne', hcos.ne']
  have harg : a ^ 2 / (a ^ 2 + h ^ 2) = Real.sin θf ^ 2 := by
    conv_lhs => rw [← Real.sq_sqrt (add_nonneg (sq_nonneg a) (sq_nonneg h))]
    rw [← div_pow, hratio]
  change lam * (h ^ (1 - 2 * β) * (a / Real.sqrt (a ^ 2 + h ^ 2)) *
      ordinaryHypergeometric (1 / 2) (3 / 2 - β) (3 / 2) (a ^ 2 / (a ^ 2 + h ^ 2)) -
      h ^ (1 - 2 * β) * (z / Real.sqrt (z ^ 2 + h ^ 2)) *
        ordinaryHypergeometric (1 / 2) (3 / 2 - β) (3 / 2) (z ^ 2 / (z ^ 2 + h ^ 2))) = _
  rw [hratio, harg, lemma1PfaffFormula_def]
  ring

/-- **One-Sided 1D Hypergeometric Integral ($\theta_f \in [0, \pi / 4)$)**:
$\int_z^{h \tan \theta_f} \lambda (x^2 + h^2)^{-\beta}\,dx =
\mathrm{lemma1Formula}(\lambda, h, \theta_f, \beta, z)$. -/
theorem lemma1_one_sided {lam h θf β z : ℝ}
    (hh : 0 < h) (hθ₀ : 0 ≤ θf) (hθ : θf < π / 4)
    (hz₀ : 0 ≤ z) (hz : z ≤ h * Real.tan θf) :
    ∫ x in Set.Icc z (h * Real.tan θf), lam * (x ^ 2 + h ^ 2) ^ (-β) =
      lemma1Formula lam h θf β z := by
  have htan_lt : Real.tan θf < 1 := tan_lt_one_of_lt_pi_div_four hθ₀ hθ
  have hzh : z < h := lt_of_le_of_lt hz (by nlinarith)
  rw [lemma1_one_sided_pfaff hh hθ₀ (lt_trans hθ (by linarith [Real.pi_pos])) hz,
    lemma1Formula_eq_lemma1PfaffFormula hh hθ₀ hθ hz₀ hzh]

private lemma measurableSet_annularSet1D (z a : ℝ) :
    MeasurableSet {x : ℝ | z ≤ |x| ∧ |x| ≤ a} :=
  ((isClosed_le continuous_const continuous_abs).inter
    (isClosed_le continuous_abs continuous_const)).measurableSet

private lemma annularSet1D_eq_union {z : ℝ} (hz₀ : 0 ≤ z) (a : ℝ) :
    {x : ℝ | z ≤ |x| ∧ |x| ≤ a} = Set.Icc (-a) (-z) ∪ Set.Icc z a := by
  ext x
  simp only [mem_ofPred_eq, mem_union, mem_Icc]
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    constructor
    · intro h; exact Or.inr h
    · rintro (⟨h1, h2⟩ | h)
      · exact ⟨by linarith, by linarith⟩
      · exact h
  · rw [abs_of_neg hx]
    constructor
    · intro h; exact Or.inl ⟨by linarith, by linarith⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, _⟩)
      · exact ⟨by linarith, by linarith⟩
      · linarith

private lemma annularKernel1D_eq_of_mem {h θf β z x : ℝ}
    (hx : z ≤ |x| ∧ |x| ≤ h * Real.tan θf) :
    annularKernel1D h θf β z x = (x ^ 2 + h ^ 2) ^ (-β) := by
  rw [annularKernel1D_def]
  split_ifs
  rfl

private lemma annularKernel1D_eq_zero_of_not_mem {h θf β z x : ℝ}
    (hx : ¬(z ≤ |x| ∧ |x| ≤ h * Real.tan θf)) :
    annularKernel1D h θf β z x = 0 := by
  rw [annularKernel1D_def]
  split_ifs
  rfl

private lemma integrableOn_annularKernel1D {lam h θf β z : ℝ}
    (hh : 0 < h) (hz₀ : 0 ≤ z) :
    IntegrableOn (fun x : ℝ ↦ lam * annularKernel1D h θf β z x)
      {x : ℝ | z ≤ |x| ∧ |x| ≤ h * Real.tan θf} volume := by
  let a : ℝ := h * Real.tan θf
  have hcont := continuous_one_dim_integrand hh lam β
  have hint_union : IntegrableOn (fun x : ℝ ↦ lam * (x ^ 2 + h ^ 2) ^ (-β))
      (Set.Icc (-a) (-z) ∪ Set.Icc z a) volume :=
    (hcont.integrableOn_Icc).union (hcont.integrableOn_Icc)
  rw [annularSet1D_eq_union hz₀ a]
  refine hint_union.congr_fun (fun x hx ↦ ?_) (measurableSet_Icc.union measurableSet_Icc)
  have hmem : z ≤ |x| ∧ |x| ≤ a := by
    rw [← mem_ofPred_eq (p := fun y : ℝ ↦ z ≤ |y| ∧ |y| ≤ a), annularSet1D_eq_union hz₀ a]
    exact hx
  dsimp only
  rw [annularKernel1D_eq_of_mem hmem]

private lemma integral_annularKernel1D_eq {lam h θf β z : ℝ}
    (hh : 0 < h) (hθ₀ : 0 ≤ θf) (hθ : θf < π / 2)
    (hz₀ : 0 ≤ z) (hz : z ≤ h * Real.tan θf) :
    ∫ x in {x : ℝ | z ≤ |x| ∧ |x| ≤ h * Real.tan θf},
      lam * annularKernel1D h θf β z x ∂volume =
      2 * lemma1PfaffFormula lam h θf β z := by
  let a : ℝ := h * Real.tan θf
  have hcongr : ∫ x in {x : ℝ | z ≤ |x| ∧ |x| ≤ a}, lam * annularKernel1D h θf β z x ∂volume =
      ∫ x in {x : ℝ | z ≤ |x| ∧ |x| ≤ a}, lam * (x ^ 2 + h ^ 2) ^ (-β) ∂volume := by
    refine setIntegral_congr_fun (measurableSet_annularSet1D z a) fun x hx ↦ ?_
    rw [annularKernel1D_eq_of_mem hx]
  have hcont := continuous_one_dim_integrand hh lam β
  have hae_disj : AEDisjoint volume (Set.Icc (-a) (-z)) (Set.Icc z a) := by
    rw [AEDisjoint]
    refine measure_mono_null (fun x hx ↦ ?_) (measure_singleton (0 : ℝ))
    simp only [mem_inter_iff, mem_Icc] at hx
    simp only [mem_singleton_iff]
    linarith [hx.1.2, hx.2.1]
  have hneg_eq : ∫ x in Set.Icc (-a) (-z), lam * (x ^ 2 + h ^ 2) ^ (-β) =
      ∫ x in Set.Icc z a, lam * (x ^ 2 + h ^ 2) ^ (-β) := by
    have hza : -a ≤ -z := by linarith
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hza,
      ← intervalIntegral.integral_comp_neg (fun x ↦ lam * (x ^ 2 + h ^ 2) ^ (-β)),
      intervalIntegral.integral_of_le hz, ← integral_Icc_eq_integral_Ioc]
    refine setIntegral_congr_fun measurableSet_Icc fun x _ ↦ ?_
    ring_nf
  rw [hcongr, annularSet1D_eq_union hz₀ a,
    setIntegral_union₀ hae_disj measurableSet_Icc.nullMeasurableSet
      hcont.integrableOn_Icc hcont.integrableOn_Icc,
    hneg_eq, ← two_mul, lemma1_one_sided_pfaff hh hθ₀ hθ hz]

/-- **Repaired Two-Sided 1D Mean Co-Channel Interference (Pfaff Form,
$\theta_f \in [0, \pi / 2)$)**: for a homogeneous 1D Poisson point process of intensity
$\lambda \ge 0$, the victim-centered annular interference is integrable with expectation
$2 \cdot \mathrm{lemma1PfaffFormula}(\lambda, h, \theta_f, \beta, z)$. -/
theorem lemma1_two_sided_repaired_pfaff {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ψ : Ω → Measure ℝ}
    {lam h θf β z : ℝ} (hh : 0 < h) (hθ₀ : 0 ≤ θf) (hθ : θf < π / 2)
    (hz₀ : 0 ≤ z) (hz : z ≤ h * Real.tan θf) (hlam : 0 ≤ lam)
    (hψ : IsPoissonRandomMeasure P ψ (volume.withDensity (fun _ ↦ ENNReal.ofReal lam))) :
    Integrable (fun ω ↦ cochannelInterference (annularKernel1D h θf β z) (ψ ω)) P ∧
      ∫ ω, cochannelInterference (annularKernel1D h θf β z) (ψ ω) ∂P =
        2 * lemma1PfaffFormula lam h θf β z := by
  let S : Set ℝ := {x : ℝ | z ≤ |x| ∧ |x| ≤ h * Real.tan θf}
  have hsupp : ∀ x ∉ S, annularKernel1D h θf β z x = 0 :=
    fun _ hx ↦ annularKernel1D_eq_zero_of_not_mem hx
  have hthm := theorem1_real measurable_const (fun _ ↦ hlam) hψ
    (measurable_annularKernel1D h θf β z) (measurableSet_annularSet1D z (h * Real.tan θf))
    hsupp (integrableOn_annularKernel1D hh hz₀)
  exact ⟨hthm.1, hthm.2.trans (integral_annularKernel1D_eq hh hθ₀ hθ hz₀ hz)⟩

/-- **Repaired Two-Sided 1D Mean Co-Channel Interference ($\theta_f \in [0, \pi / 4)$)**:
for a homogeneous 1D Poisson point process of intensity $\lambda \ge 0$, the victim-centered
annular interference has expectation
$2 \cdot \mathrm{lemma1Formula}(\lambda, h, \theta_f, \beta, z)$. -/
theorem lemma1_two_sided_repaired {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ψ : Ω → Measure ℝ}
    {lam h θf β z : ℝ} (hh : 0 < h) (hθ₀ : 0 ≤ θf) (hθ : θf < π / 4)
    (hz₀ : 0 ≤ z) (hz : z ≤ h * Real.tan θf) (hlam : 0 ≤ lam)
    (hψ : IsPoissonRandomMeasure P ψ (volume.withDensity (fun _ ↦ ENNReal.ofReal lam))) :
    Integrable (fun ω ↦ cochannelInterference (annularKernel1D h θf β z) (ψ ω)) P ∧
      ∫ ω, cochannelInterference (annularKernel1D h θf β z) (ψ ω) ∂P =
        2 * lemma1Formula lam h θf β z := by
  have htan_lt : Real.tan θf < 1 := tan_lt_one_of_lt_pi_div_four hθ₀ hθ
  have hzh : z < h := lt_of_le_of_lt hz (by nlinarith)
  have h := lemma1_two_sided_repaired_pfaff (β := β) hh hθ₀
    (lt_trans hθ (by linarith [Real.pi_pos])) hz₀ hz hlam hψ
  exact ⟨h.1, h.2.trans (by rw [lemma1Formula_eq_lemma1PfaffFormula hh hθ₀ hθ hz₀ hzh])⟩

private lemma theorem1_translate_right {Ω G : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup G] [MeasureSpace G] [MeasurableSingletonClass G]
    [MeasurableAdd G] [Measure.IsAddRightInvariant (volume : Measure G)]
    (hnull : (volume : Measure G) {0} = 0)
    {P : Measure Ω} {ψ : Ω → Measure G}
    {lam : ℝ} (hlam : 0 ≤ lam)
    (hψ : IsPoissonRandomMeasure P ψ (volume.withDensity (fun _ ↦ ENNReal.ofReal lam)))
    {k g : G → ℝ} (hg_meas : Measurable g) (d : G) (hg_eq : g = fun x ↦ k (x + d))
    {S₀ : Set G} (hS₀ : MeasurableSet S₀) (hk_supp : ∀ y ∉ S₀, k y = 0)
    (hint₀ : IntegrableOn (fun y ↦ lam * k y) S₀ volume) :
    Integrable (fun ω ↦ cochannelInterference g (ψ ω)) P ∧
      ∫ ω, cochannelInterference g (ψ ω) ∂P = ∫ y in S₀, lam * k y ∂volume := by
  have : NullSingletonClass (volume : Measure G) := ⟨fun x ↦ by
    have hpre : (fun y : G ↦ y + x) ⁻¹' {x} = {0} := by
      ext y
      simp
    rw [← (measurePreserving_add_right volume x).measure_preimage
      (measurableSet_singleton x).nullMeasurableSet, hpre, hnull]⟩
  let S : Set G := (fun x ↦ x + d) ⁻¹' S₀
  have hS : MeasurableSet S := hS₀.preimage (measurable_id.add_const d)
  have hsupp : ∀ x ∉ S, g x = 0 := fun x hx ↦ by
    rw [hg_eq]
    exact hk_supp (x + d) hx
  have hmp : MeasurePreserving (fun x : G ↦ x + d) volume volume :=
    measurePreserving_add_right volume d
  have hemb : MeasurableEmbedding (fun x : G ↦ x + d) :=
    (MeasurableEquiv.addRight d).measurableEmbedding
  have hint : IntegrableOn (fun x ↦ lam * g x) S volume := by
    have hcomp := (hmp.integrableOn_comp_preimage hemb).mpr hint₀
    refine hcomp.congr_fun (fun x _ ↦ ?_) hS
    simp [hg_eq]
  have hthm := theorem1_general measurable_const (fun _ ↦ hlam) hψ hg_meas hS hsupp hint
  refine ⟨hthm.1, hthm.2.trans ?_⟩
  simpa [Function.comp_def, hg_eq] using
    hmp.setIntegral_preimage_emb hemb (fun y ↦ lam * k y) S₀

private lemma indicator_interfererKernel1D_eq_annularKernel1D (h θf β z x : ℝ) :
    ({x : ℝ | z ≤ |x + z|}).indicator (interfererKernel1D h θf β z) x =
      annularKernel1D h θf β z (x + z) := by
  by_cases h1 : z ≤ |x + z| <;> by_cases h2 : |x + z| ≤ h * Real.tan θf
  · rw [indicator_of_mem h1, interfererKernel1D_def, fovIndicator_of_le h2, mul_one,
      annularKernel1D_eq_of_mem ⟨h1, h2⟩]
  · rw [indicator_of_mem h1, interfererKernel1D_def, fovIndicator_of_gt (not_le.mp h2), mul_zero,
      annularKernel1D_eq_zero_of_not_mem (fun hmem ↦ h2 hmem.2)]
  · rw [indicator_of_notMem h1, annularKernel1D_eq_zero_of_not_mem (fun hmem ↦ h1 hmem.1)]
  · rw [indicator_of_notMem h1, annularKernel1D_eq_zero_of_not_mem (fun hmem ↦ h1 hmem.1)]

/-- **Translated Two-Sided 1D Mean Co-Channel Interference (Pfaff Form,
$\theta_f \in [0, \pi / 2)$)**: restricting `interfererKernel1D h θf β z` to interferers
outside the nearest-balloon exclusion zone $\{x \in \mathbb{R} : z \le |x + z|\}$ yields mean
interference $2 \cdot \mathrm{lemma1PfaffFormula}(\lambda, h, \theta_f, \beta, z)$. -/
theorem lemma1_two_sided_repaired_translated_pfaff {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ψ : Ω → Measure ℝ}
    {lam h θf β z : ℝ} (hh : 0 < h) (hθ₀ : 0 ≤ θf) (hθ : θf < π / 2)
    (hz₀ : 0 ≤ z) (hz : z ≤ h * Real.tan θf) (hlam : 0 ≤ lam)
    (hψ : IsPoissonRandomMeasure P ψ (volume.withDensity (fun _ ↦ ENNReal.ofReal lam))) :
    Integrable (fun ω ↦ cochannelInterference
      (({x : ℝ | z ≤ |x + z|}).indicator (interfererKernel1D h θf β z)) (ψ ω)) P ∧
      ∫ ω, cochannelInterference
        (({x : ℝ | z ≤ |x + z|}).indicator (interfererKernel1D h θf β z)) (ψ ω) ∂P =
        2 * lemma1PfaffFormula lam h θf β z := by
  have hge_meas : MeasurableSet {x : ℝ | z ≤ |x + z|} :=
    (isClosed_le continuous_const
      (continuous_abs.comp (continuous_id.add continuous_const))).measurableSet
  have hthm := theorem1_translate_right (measure_singleton 0) hlam hψ
    ((measurable_interfererKernel1D h θf β z).indicator hge_meas) z
    (funext (indicator_interfererKernel1D_eq_annularKernel1D h θf β z))
    (measurableSet_annularSet1D z (h * Real.tan θf))
    (fun _ hy ↦ annularKernel1D_eq_zero_of_not_mem hy)
    (integrableOn_annularKernel1D hh hz₀)
  exact ⟨hthm.1, hthm.2.trans (integral_annularKernel1D_eq hh hθ₀ hθ hz₀ hz)⟩

/-- **Translated Two-Sided 1D Mean Co-Channel Interference ($\theta_f \in [0, \pi / 4)$)**:
restricting `interfererKernel1D h θf β z` to $\{x \in \mathbb{R} : z \le |x + z|\}$ yields mean
interference $2 \cdot \mathrm{lemma1Formula}(\lambda, h, \theta_f, \beta, z)$. -/
theorem lemma1_two_sided_repaired_translated {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ψ : Ω → Measure ℝ}
    {lam h θf β z : ℝ} (hh : 0 < h) (hθ₀ : 0 ≤ θf) (hθ : θf < π / 4)
    (hz₀ : 0 ≤ z) (hz : z ≤ h * Real.tan θf) (hlam : 0 ≤ lam)
    (hψ : IsPoissonRandomMeasure P ψ (volume.withDensity (fun _ ↦ ENNReal.ofReal lam))) :
    Integrable (fun ω ↦ cochannelInterference
      (({x : ℝ | z ≤ |x + z|}).indicator (interfererKernel1D h θf β z)) (ψ ω)) P ∧
      ∫ ω, cochannelInterference
        (({x : ℝ | z ≤ |x + z|}).indicator (interfererKernel1D h θf β z)) (ψ ω) ∂P =
        2 * lemma1Formula lam h θf β z := by
  have htan_lt : Real.tan θf < 1 := tan_lt_one_of_lt_pi_div_four hθ₀ hθ
  have hzh : z < h := lt_of_le_of_lt hz (by nlinarith)
  have h := lemma1_two_sided_repaired_translated_pfaff (β := β) hh hθ₀
    (lt_trans hθ (by linarith [Real.pi_pos])) hz₀ hz hlam hψ
  exact ⟨h.1, h.2.trans (by rw [lemma1Formula_eq_lemma1PfaffFormula hh hθ₀ hθ hz₀ hzh])⟩

/-! ### Section III-B, Lemma 2: 2D Polar-Coordinate Mean Co-Channel Interference -/

private def euclid2EquivComplex : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℂ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans
    (MeasurableEquiv.finTwoArrow.trans Complex.measurableEquivRealProd.symm)

private lemma measurePreserving_euclid2EquivComplex :
    MeasurePreserving euclid2EquivComplex volume volume :=
  (Complex.volume_preserving_equiv_real_prod.symm.comp
    (volume_preserving_finTwoArrow ℝ)).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))

private lemma norm_euclid2EquivComplex (p : EuclideanSpace ℝ (Fin 2)) :
    ‖euclid2EquivComplex p‖ = ‖p‖ := by
  have hre : (euclid2EquivComplex p).re = p 0 := rfl
  have him : (euclid2EquivComplex p).im = p 1 := rfl
  have hsq : ‖euclid2EquivComplex p‖ ^ 2 = ‖p‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma hasDerivAt_radial_antideriv_2d {h : ℝ} (hh : 0 < h) {β : ℝ} (hβ : 1 < β)
    (lam r : ℝ) :
    HasDerivAt (fun t : ℝ ↦ lam * (t ^ 2 + h ^ 2) ^ (1 - β) / (2 * (1 - β)))
      (lam * (r * (r ^ 2 + h ^ 2) ^ (-β))) r := by
  have h1β : 1 - β ≠ 0 := by linarith
  have hbase : HasDerivAt (fun t : ℝ ↦ t ^ 2 + h ^ 2) (2 * r) r := by
    simpa using (hasDerivAt_pow 2 r).add_const (h ^ 2)
  have hrpow : HasDerivAt (fun t : ℝ ↦ (t ^ 2 + h ^ 2) ^ (1 - β))
      ((1 - β) * (r ^ 2 + h ^ 2) ^ ((1 - β) - 1) * (2 * r)) r := by
    convert hbase.rpow_const
      (Or.inl (add_pos_of_nonneg_of_pos (sq_nonneg r) (sq_pos_of_pos hh)).ne') using 1
    ring
  refine ((hrpow.const_mul lam).div_const (2 * (1 - β))).congr_deriv ?_
  have hexp : (1 - β) - 1 = -β := by ring
  rw [hexp]
  field_simp [h1β]

private lemma measurableSet_annularSet2D (z a : ℝ) :
    MeasurableSet {p : EuclideanSpace ℝ (Fin 2) | z ≤ ‖p‖ ∧ ‖p‖ ≤ a} :=
  ((isClosed_le continuous_const continuous_norm).inter
    (isClosed_le continuous_norm continuous_const)).measurableSet

private lemma preimage_annularSet2D (z a : ℝ) :
    euclid2EquivComplex ⁻¹' {w : ℂ | z ≤ ‖w - 0‖ ∧ ‖w - 0‖ ≤ a} =
      {p : EuclideanSpace ℝ (Fin 2) | z ≤ ‖p‖ ∧ ‖p‖ ≤ a} := by
  ext p
  simp [norm_euclid2EquivComplex]

private lemma continuous_complex_kernel_2d {h : ℝ} (hh : 0 < h) (lam β : ℝ) :
    Continuous fun w : ℂ ↦ lam * (‖w‖ ^ 2 + h ^ 2) ^ (-β) := by
  refine continuous_const.mul
    (((continuous_norm.pow 2).add continuous_const).rpow_const fun w ↦ ?_)
  exact Or.inl (add_pos_of_nonneg_of_pos (sq_nonneg ‖w‖) (sq_pos_of_pos hh)).ne'

private lemma annularKernel2D_eq_of_mem {h θf β z : ℝ} {p : EuclideanSpace ℝ (Fin 2)}
    (hp : z ≤ ‖p‖ ∧ ‖p‖ ≤ h * Real.tan θf) :
    annularKernel2D h θf β z p = (‖p‖ ^ 2 + h ^ 2) ^ (-β) := by
  rw [annularKernel2D_def]
  split_ifs
  rfl

private lemma annularKernel2D_eq_zero_of_not_mem {h θf β z : ℝ}
    {p : EuclideanSpace ℝ (Fin 2)} (hp : ¬(z ≤ ‖p‖ ∧ ‖p‖ ≤ h * Real.tan θf)) :
    annularKernel2D h θf β z p = 0 := by
  rw [annularKernel2D_def]
  split_ifs
  rfl

private lemma integrableOn_annularKernel2D {lam h θf β z : ℝ} (hh : 0 < h) :
    IntegrableOn (fun p : EuclideanSpace ℝ (Fin 2) ↦ lam * annularKernel2D h θf β z p)
      {p : EuclideanSpace ℝ (Fin 2) | z ≤ ‖p‖ ∧ ‖p‖ ≤ h * Real.tan θf} volume := by
  let a : ℝ := h * Real.tan θf
  let A_ℂ : Set ℂ := {w : ℂ | z ≤ ‖w - 0‖ ∧ ‖w - 0‖ ≤ a}
  have hA_closed : IsClosed A_ℂ :=
    (isClosed_le continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))).inter
      (isClosed_le (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const)
  have hA_compact : IsCompact A_ℂ :=
    (isCompact_closedBall (0 : ℂ) a).of_isClosed_subset hA_closed fun w hw ↦ by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hw.2
  have hint_ℂ : IntegrableOn (fun w : ℂ ↦ lam * (‖w‖ ^ 2 + h ^ 2) ^ (-β)) A_ℂ volume :=
    (continuous_complex_kernel_2d hh lam β).continuousOn.integrableOn_compact hA_compact
  rw [← preimage_annularSet2D z a]
  have hcomp := (measurePreserving_euclid2EquivComplex.integrableOn_comp_preimage
    euclid2EquivComplex.measurableEmbedding).mpr hint_ℂ
  refine hcomp.congr_fun (fun p hp ↦ ?_)
    (preimage_annularSet2D z a ▸ measurableSet_annularSet2D z a)
  have hmem : z ≤ ‖p‖ ∧ ‖p‖ ≤ a := by
    rw [← mem_ofPred_eq (p := fun q : EuclideanSpace ℝ (Fin 2) ↦ z ≤ ‖q‖ ∧ ‖q‖ ≤ a),
      ← preimage_annularSet2D z a]
    exact hp
  dsimp only [Function.comp_def]
  rw [norm_euclid2EquivComplex, annularKernel2D_eq_of_mem hmem]

private lemma integral_annularKernel2D_eq {lam h θf β z : ℝ}
    (hh : 0 < h) (hθ₀ : 0 ≤ θf) (hθ : θf < π / 2)
    (hz₀ : 0 ≤ z) (hz : z ≤ h * Real.tan θf) (hβ : 1 < β) :
    ∫ p in {p : EuclideanSpace ℝ (Fin 2) | z ≤ ‖p‖ ∧ ‖p‖ ≤ h * Real.tan θf},
      lam * annularKernel2D h θf β z p ∂volume =
      lemma2Formula lam h θf β z := by
  let a : ℝ := h * Real.tan θf
  let A_ℂ : Set ℂ := {w : ℂ | z ≤ ‖w - 0‖ ∧ ‖w - 0‖ ≤ a}
  have hcongr : ∫ p in {p : EuclideanSpace ℝ (Fin 2) | z ≤ ‖p‖ ∧ ‖p‖ ≤ a},
      lam * annularKernel2D h θf β z p ∂volume =
      ∫ p in euclid2EquivComplex ⁻¹' A_ℂ,
        lam * (‖euclid2EquivComplex p‖ ^ 2 + h ^ 2) ^ (-β) ∂volume := by
    rw [preimage_annularSet2D z a]
    refine setIntegral_congr_fun (measurableSet_annularSet2D z a) fun p hp ↦ ?_
    rw [annularKernel2D_eq_of_mem hp, norm_euclid2EquivComplex]
  rw [hcongr,
    measurePreserving_euclid2EquivComplex.setIntegral_preimage_emb
      euclid2EquivComplex.measurableEmbedding (fun w : ℂ ↦ lam * (‖w‖ ^ 2 + h ^ 2) ^ (-β)) A_ℂ,
    TauCeti.integral_annulus_eq_integral_circleMap hz₀ hz
      (continuous_complex_kernel_2d hh lam β).continuousOn]
  have hinner : ∀ r : ℝ,
      r • ∫ θ in -π..π, lam * (‖circleMap 0 r θ‖ ^ 2 + h ^ 2) ^ (-β) =
        2 * π * (lam * (r * (r ^ 2 + h ^ 2) ^ (-β))) := by
    intro r
    have hconst : (fun θ : ℝ ↦ lam * (‖circleMap 0 r θ‖ ^ 2 + h ^ 2) ^ (-β)) =
        fun _ ↦ lam * (r ^ 2 + h ^ 2) ^ (-β) := by
      ext θ
      rw [norm_circleMap_zero, sq_abs]
    rw [hconst, intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul]
    ring
  simp_rw [hinner]
  rw [intervalIntegral.integral_const_mul]
  have hcont_r : Continuous fun r : ℝ ↦ lam * (r * (r ^ 2 + h ^ 2) ^ (-β)) := by
    refine continuous_const.mul (continuous_id.mul
      (((continuous_pow 2).add continuous_const).rpow_const fun r ↦ ?_))
    exact Or.inl (add_pos_of_nonneg_of_pos (sq_nonneg r) (sq_pos_of_pos hh)).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ ↦ hasDerivAt_radial_antideriv_2d hh hβ lam r)
    (hcont_r.intervalIntegrable z a)]
  have hcos : 0 < Real.cos θf := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ⟩
  have ha_sq : a ^ 2 + h ^ 2 = (h / Real.cos θf) ^ 2 := tan_mul_sq_add_sq hcos.ne'
  have ha_pow : (a ^ 2 + h ^ 2) ^ (1 - β) = h ^ (2 - 2 * β) * Real.cos θf ^ (2 * β - 2) := by
    rw [ha_sq, ← Real.rpow_natCast (h / Real.cos θf) 2,
      ← Real.rpow_mul (div_nonneg hh.le hcos.le), Real.div_rpow hh.le hcos.le,
      div_eq_mul_inv, ← Real.rpow_neg hcos.le]
    have he1 : ((2 : ℕ) : ℝ) * (1 - β) = 2 - 2 * β := by norm_num; ring
    have he2 : -(2 - 2 * β) = 2 * β - 2 := by ring
    rw [he1, he2]
  have hβ1_ne : β - 1 ≠ 0 := by linarith
  have h1β_ne : 1 - β ≠ 0 := by linarith
  rw [ha_pow, lemma2Formula_def]
  have hz_comm : z ^ 2 + h ^ 2 = h ^ 2 + z ^ 2 := add_comm _ _
  rw [hz_comm]
  field_simp [hβ1_ne, h1β_ne]
  ring

/-- **2D Polar-Coordinate Mean Co-Channel Interference**: for a homogeneous 2D Poisson point
process of intensity $\lambda \ge 0$, height $h > 0$, FOV $\theta_f \in [0, \pi / 2)$,
victim distance $0 \le z \le h \tan \theta_f$, and path-loss exponent $\beta > 1$, the
co-channel interference is integrable with expectation
$\mathrm{lemma2Formula}(\lambda, h, \theta_f, \beta, z)$. -/
theorem lemma2_mean_interference {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ψ : Ω → Measure (EuclideanSpace ℝ (Fin 2))}
    {lam h θf β z : ℝ} (hh : 0 < h) (hθ₀ : 0 ≤ θf) (hθ : θf < π / 2)
    (hz₀ : 0 ≤ z) (hz : z ≤ h * Real.tan θf) (hlam : 0 ≤ lam) (hβ : 1 < β)
    (hψ : IsPoissonRandomMeasure P ψ (volume.withDensity (fun _ ↦ ENNReal.ofReal lam))) :
    Integrable (fun ω ↦ cochannelInterference (annularKernel2D h θf β z) (ψ ω)) P ∧
      ∫ ω, cochannelInterference (annularKernel2D h θf β z) (ψ ω) ∂P =
        lemma2Formula lam h θf β z := by
  let S : Set (EuclideanSpace ℝ (Fin 2)) :=
    {p : EuclideanSpace ℝ (Fin 2) | z ≤ ‖p‖ ∧ ‖p‖ ≤ h * Real.tan θf}
  have hsupp : ∀ p ∉ S, annularKernel2D h θf β z p = 0 :=
    fun _ hp ↦ annularKernel2D_eq_zero_of_not_mem hp
  have hthm := theorem1_euclidean2 measurable_const (fun _ ↦ hlam) hψ
    (measurable_annularKernel2D h θf β z) (measurableSet_annularSet2D z (h * Real.tan θf))
    hsupp (integrableOn_annularKernel2D hh)
  exact ⟨hthm.1, hthm.2.trans (integral_annularKernel2D_eq hh hθ₀ hθ hz₀ hz hβ)⟩

private lemma indicator_interfererKernel2D_eq_annularKernel2D
    (h θf β z : ℝ) (d p : EuclideanSpace ℝ (Fin 2)) :
    ({p : EuclideanSpace ℝ (Fin 2) | z ≤ ‖p + d‖}).indicator
      (interfererKernel2D h θf β d) p = annularKernel2D h θf β z (p + d) := by
  by_cases h1 : z ≤ ‖p + d‖ <;> by_cases h2 : ‖p + d‖ ≤ h * Real.tan θf
  · have h2' : |‖p + d‖| ≤ h * Real.tan θf := by simpa [abs_of_nonneg (norm_nonneg _)] using h2
    rw [indicator_of_mem h1, interfererKernel2D_def, fovIndicator_of_le h2', mul_one,
      annularKernel2D_eq_of_mem ⟨h1, h2⟩]
  · have h2' : h * Real.tan θf < |‖p + d‖| := by
      simpa [abs_of_nonneg (norm_nonneg _)] using not_le.mp h2
    rw [indicator_of_mem h1, interfererKernel2D_def, fovIndicator_of_gt h2', mul_zero,
      annularKernel2D_eq_zero_of_not_mem (fun hmem ↦ h2 hmem.2)]
  · rw [indicator_of_notMem h1, annularKernel2D_eq_zero_of_not_mem (fun hmem ↦ h1 hmem.1)]
  · rw [indicator_of_notMem h1, annularKernel2D_eq_zero_of_not_mem (fun hmem ↦ h1 hmem.1)]

/-- **Translated 2D LiBNet Mean Co-Channel Interference**: for a victim at displacement $d$
with $\|d\| = z$, restricting `interfererKernel2D h θf β d` to interferers outside the
nearest-balloon disk $\{p : z \le \|p + d\|\}$ yields mean interference
$\mathrm{lemma2Formula}(\lambda, h, \theta_f, \beta, z)$. -/
theorem lemma2_mean_interference_translated {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ψ : Ω → Measure (EuclideanSpace ℝ (Fin 2))}
    {lam h θf β z : ℝ} {d : EuclideanSpace ℝ (Fin 2)}
    (hh : 0 < h) (hθ₀ : 0 ≤ θf) (hθ : θf < π / 2)
    (hd : ‖d‖ = z) (hz : z ≤ h * Real.tan θf) (hlam : 0 ≤ lam) (hβ : 1 < β)
    (hψ : IsPoissonRandomMeasure P ψ (volume.withDensity (fun _ ↦ ENNReal.ofReal lam))) :
    Integrable (fun ω ↦ cochannelInterference
      (({p : EuclideanSpace ℝ (Fin 2) | z ≤ ‖p + d‖}).indicator
        (interfererKernel2D h θf β d)) (ψ ω)) P ∧
      ∫ ω, cochannelInterference
        (({p : EuclideanSpace ℝ (Fin 2) | z ≤ ‖p + d‖}).indicator
          (interfererKernel2D h θf β d)) (ψ ω) ∂P =
        lemma2Formula lam h θf β z := by
  have hz₀ : 0 ≤ z := hd ▸ norm_nonneg d
  have hge_meas : MeasurableSet {p : EuclideanSpace ℝ (Fin 2) | z ≤ ‖p + d‖} :=
    (isClosed_le continuous_const
      (continuous_norm.comp (continuous_id.add continuous_const))).measurableSet
  have hthm := theorem1_translate_right (measure_singleton 0) hlam hψ
    ((measurable_interfererKernel2D h θf β d).indicator hge_meas) d
    (funext (indicator_interfererKernel2D_eq_annularKernel2D h θf β z d))
    (measurableSet_annularSet2D z (h * Real.tan θf))
    (fun _ hy ↦ annularKernel2D_eq_zero_of_not_mem hy)
    (integrableOn_annularKernel2D hh)
  exact ⟨hthm.1, hthm.2.trans (integral_annularKernel2D_eq hh hθ₀ hθ hz₀ hz hβ)⟩

/-! ### Intended-Domain Non-Vacuity Witnesses (`Λ.poissonLaw`) -/

/-- **1D Poisson LiBNet Non-Vacuity Witness**: canonical realization on `ℝ` under
`Λ.poissonLaw` with intensity $\lambda = 1 / 100$, height $h = 10$, half-power semi-angle
$\theta_h = \pi / 3$, FOV $\theta_f = \pi / 6$, and victim distance $z = 1$, establishing
joint hypothesis satisfiability and strictly positive mean co-channel interference. -/
theorem exists_libnet_1d_poisson_witness :
    ∃ (P : Measure (Measure ℝ)) (ψ : Measure ℝ → Measure ℝ),
      IsProbabilityMeasure P ∧
        IsPoissonRandomMeasure P ψ (volume.withDensity (fun _ ↦ ENNReal.ofReal (1 / 100))) ∧
        Integrable (fun ω ↦ cochannelInterference
          (annularKernel1D 10 (π / 6) (pathLossExponent (π / 3)) 1) (ψ ω)) P ∧
        ∫ ω, cochannelInterference
          (annularKernel1D 10 (π / 6) (pathLossExponent (π / 3)) 1) (ψ ω) ∂P =
          2 * lemma1Formula (1 / 100) 10 (π / 6) (pathLossExponent (π / 3)) 1 ∧
        0 < 2 * lemma1Formula (1 / 100) 10 (π / 6) (pathLossExponent (π / 3)) 1 := by
  let Λ : Measure ℝ := volume.withDensity (fun _ ↦ ENNReal.ofReal (1 / 100))
  have hψ : IsPoissonRandomMeasure Λ.poissonLaw id Λ := Measure.isPoissonRandomMeasure_poissonLaw Λ
  have hprob : IsProbabilityMeasure Λ.poissonLaw := hψ.isProbabilityMeasure
  let β : ℝ := pathLossExponent (π / 3)
  have hβ_pos : 0 < β := lt_trans (by norm_num)
    (three_lt_pathLossExponent (by positivity) (by linarith [Real.pi_pos]))
  have hθf₀ : (0 : ℝ) ≤ π / 6 := by positivity
  have hθf : π / 6 < π / 4 := by linarith [Real.pi_pos]
  have h2_le : (2 : ℝ) ≤ 10 * Real.tan (π / 6) := by
    rw [Real.tan_pi_div_six, mul_one_div, le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    have hsqrt_le : Real.sqrt 3 ≤ 5 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)]
      exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  have htan : (1 : ℝ) ≤ 10 * Real.tan (π / 6) := by linarith
  have hmain := lemma1_two_sided_repaired (β := β) (by norm_num : (0 : ℝ) < 10) hθf₀ hθf
    (by norm_num : (0 : ℝ) ≤ 1) htan (by norm_num : (0 : ℝ) ≤ 1 / 100) hψ
  have hpos_one : 0 < lemma1Formula (1 / 100) 10 (π / 6) β 1 := by
    rw [← lemma1_one_sided (by norm_num : (0 : ℝ) < 10) hθf₀ hθf
      (by norm_num : (0 : ℝ) ≤ 1) htan]
    let c : ℝ := (1 / 100) * (104 : ℝ) ^ (-β)
    have hc_pos : 0 < c := by positivity
    have hcont := continuous_one_dim_integrand (by norm_num : (0 : ℝ) < 10) (1 / 100) β
    have hle_on : ∀ x ∈ Set.Icc (1 : ℝ) 2, c ≤ (1 / 100 : ℝ) * (x ^ 2 + 10 ^ 2) ^ (-β) := by
      intro x hx
      have hrpow := Real.rpow_le_rpow_of_nonpos
        (add_pos_of_nonneg_of_pos (sq_nonneg x) (by norm_num))
        (by nlinarith [hx.1, hx.2] : x ^ 2 + 10 ^ 2 ≤ 104) (neg_nonpos.mpr hβ_pos.le)
      dsimp only [c]
      gcongr
    have hconst_int : ∫ _ in Set.Icc (1 : ℝ) 2, c = c := by
      rw [setIntegral_const, Real.volume_real_Icc_of_le (by norm_num : (1 : ℝ) ≤ 2)]
      norm_num
    have h1 : c ≤ ∫ x in Set.Icc (1 : ℝ) 2, (1 / 100 : ℝ) * (x ^ 2 + 10 ^ 2) ^ (-β) := by
      rw [← hconst_int]
      exact setIntegral_mono_on (integrableOn_const (by simp)) hcont.integrableOn_Icc
        measurableSet_Icc hle_on
    have h2 : ∫ x in Set.Icc (1 : ℝ) 2, (1 / 100 : ℝ) * (x ^ 2 + 10 ^ 2) ^ (-β) ≤
        ∫ x in Set.Icc 1 (10 * Real.tan (π / 6)), (1 / 100 : ℝ) * (x ^ 2 + 10 ^ 2) ^ (-β) :=
      setIntegral_mono_set hcont.integrableOn_Icc (ae_of_all _ fun _ ↦ by positivity)
        (Eventually.of_forall (Set.Icc_subset_Icc_right h2_le))
    linarith
  exact ⟨Λ.poissonLaw, id, hprob, hψ, hmain.1, hmain.2, by linarith⟩

/-- **2D Poisson LiBNet Non-Vacuity Witness**: canonical realization on `EuclideanSpace ℝ (Fin 2)`
under `Λ.poissonLaw` with intensity $\lambda = 1 / 100$, height $h = 10$, half-power semi-angle
$\theta_h = \pi / 3$, FOV $\theta_f = \pi / 4$, and victim distance $z = 2$, establishing
joint hypothesis satisfiability and strictly positive mean co-channel interference. -/
theorem exists_libnet_2d_poisson_witness :
    ∃ (P : Measure (Measure (EuclideanSpace ℝ (Fin 2))))
      (ψ : Measure (EuclideanSpace ℝ (Fin 2)) → Measure (EuclideanSpace ℝ (Fin 2))),
      IsProbabilityMeasure P ∧
        IsPoissonRandomMeasure P ψ (volume.withDensity (fun _ ↦ ENNReal.ofReal (1 / 100))) ∧
        Integrable (fun ω ↦ cochannelInterference
          (annularKernel2D 10 (π / 4) (pathLossExponent (π / 3)) 2) (ψ ω)) P ∧
        ∫ ω, cochannelInterference
          (annularKernel2D 10 (π / 4) (pathLossExponent (π / 3)) 2) (ψ ω) ∂P =
          lemma2Formula (1 / 100) 10 (π / 4) (pathLossExponent (π / 3)) 2 ∧
        0 < lemma2Formula (1 / 100) 10 (π / 4) (pathLossExponent (π / 3)) 2 := by
  let Λ : Measure (EuclideanSpace ℝ (Fin 2)) :=
    volume.withDensity (fun _ ↦ ENNReal.ofReal (1 / 100))
  have hψ : IsPoissonRandomMeasure Λ.poissonLaw id Λ := Measure.isPoissonRandomMeasure_poissonLaw Λ
  have hprob : IsProbabilityMeasure Λ.poissonLaw := hψ.isProbabilityMeasure
  let β : ℝ := pathLossExponent (π / 3)
  have hβ : 1 < β := one_lt_pathLossExponent (by positivity) (by linarith [Real.pi_pos])
  have hθf₀ : (0 : ℝ) ≤ π / 4 := by positivity
  have hθf : π / 4 < π / 2 := by linarith [Real.pi_pos]
  have htan : (2 : ℝ) ≤ 10 * Real.tan (π / 4) := by rw [Real.tan_pi_div_four]; norm_num
  have hmain := lemma2_mean_interference (by norm_num : (0 : ℝ) < 10) hθf₀ hθf
    (by norm_num : (0 : ℝ) ≤ 2) htan (by norm_num : (0 : ℝ) ≤ 1 / 100) hβ hψ
  have hpos : 0 < lemma2Formula (1 / 100) 10 (π / 4) β 2 := by
    rw [lemma2Formula_def]
    have hcos_pos : 0 < Real.cos (π / 4) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθf⟩
    have hcos_sq : Real.cos (π / 4) ^ 2 = 1 / 2 := by
      rw [Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hterm2 : (10 : ℝ) ^ (2 - 2 * β) * Real.cos (π / 4) ^ (2 * β - 2) =
        (200 : ℝ) ^ (1 - β) := by
      have h10 : (10 : ℝ) ^ (2 - 2 * β) = (100 : ℝ) ^ (1 - β) := by
        rw [show (100 : ℝ) = (10 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
          show (2 : ℝ) * (1 - β) = 2 - 2 * β by ring]
      have hcos_pow : Real.cos (π / 4) ^ (2 * β - 2) = (2 : ℝ) ^ (1 - β) := by
        have h2 : (2 : ℝ) ^ (1 - β) = (1 / 2 : ℝ) ^ (β - 1) := by
          rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num),
            show -(β - 1) = 1 - β by ring]
        rw [h2, ← hcos_sq, ← Real.rpow_natCast (Real.cos (π / 4)) 2,
          ← Real.rpow_mul hcos_pos.le, show ((2 : ℕ) : ℝ) * (β - 1) = 2 * β - 2 by norm_num; ring]
      rw [h10, hcos_pow, ← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
    rw [show (10 : ℝ) ^ 2 + 2 ^ 2 = 104 by norm_num, mul_assoc π (10 ^ (2 - 2 * β)), hterm2]
    have hrpow_lt : (200 : ℝ) ^ (1 - β) < (104 : ℝ) ^ (1 - β) :=
      Real.rpow_lt_rpow_of_neg (by norm_num) (by norm_num) (by linarith)
    have hdiff : 0 < π * (104 : ℝ) ^ (1 - β) / (β - 1) -
        π * (200 : ℝ) ^ (1 - β) / (β - 1) := by
      rw [← sub_div, ← mul_sub]
      exact div_pos (mul_pos Real.pi_pos (sub_pos.mpr hrpow_lt)) (by linarith)
    exact mul_pos (by norm_num) hdiff
  exact ⟨Λ.poissonLaw, id, hprob, hψ, hmain.1, hmain.2, hpos⟩

end Papers.arxiv_1712_04687
