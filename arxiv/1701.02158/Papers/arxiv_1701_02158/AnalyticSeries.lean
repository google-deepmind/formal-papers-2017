module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yilmaz Simsek, "Combinatorial applications of the special numbers and polynomials",
arXiv:1701.02158v1 (2017-01-09; published in Filomat 32 (2018), no. 20, 6869–6877,
DOI: 10.2298/FIL1820869S), https://arxiv.org/abs/1701.02158. Original paper copyright (c) 2017
Yilmaz Simsek, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical definitions, statements, and proofs translated and formalized in Lean 4; no endorsement
by the original author is implied. See README.md. -/

public import Papers.arxiv_1701_02158.CombinatorialSum

import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.Analytic.TaylorSeries

/-!
# Convergent Analytic Generating Series and Iterated-Derivative Identities

This module establishes the convergent analytic counterparts of the Section 1 generating functions
and derivative formulas from Yilmaz Simsek, *"Combinatorial applications of the special numbers
and polynomials"* (`arXiv:1701.02158v1`):

- Real iterated-derivative formula
  $\left.\frac{\mathrm{d}^n}{\mathrm{d}t^n} (e^t + 1)^k\right|_{t = 0} = B(n, k)$ (Eq. (1.7)).
- Zero-avoidance bound $\lambda e^z + 1 \ne 0$ for nonzero $\lambda \in \mathbb{C}$ and
  zero-free disk and convergent complex Taylor series for the first-kind Apostol--Euler
  polynomials $E_n^{(k)}(x; \lambda)$ (Eq. (1.1)), including the $\lambda = 1$ ($\|z\| < \pi$)
  and $\lambda = 0$ (entire) specializations.
- Convergent entire exponential generating series for the second-kind Euler numbers of negative
  order $E_n^{*(-k)}$ (Eq. (1.2)).
- Convergent entire exponential generating series for the $\lambda$-Stirling numbers
  $S_2(n, v; \lambda)$ (Eq. (1.3)), $\lambda$-array polynomials $S_v^n(x; \lambda)$
  (Eq. (1.4)), central factorial numbers $T(n, k)$ (Eq. (1.5)), and the numbers
  $y_1(n, k; \lambda)$ (Eq. (1.6)) and $y_2(n, k; \lambda)$ (Eq. (1.9)).

## Main declarations

- `Papers.arxiv_1701_02158.iteratedDeriv_exp_add_one_pow_zero`: iterated-derivative formula for
  `B(n, k)`.
- `Papers.arxiv_1701_02158.cexp_mul_add_one_ne_zero_of_norm_lt`, `hasSum_apostolEulerPoly`,
  `hasSum_apostolEulerPoly_one`, `hasSum_apostolEulerPoly_zero`:
  zero-free disk and convergent Taylor series for `apostolEulerPoly`.
- `Papers.arxiv_1701_02158.hasSum_secondEulerNegNum`: entire Taylor series for
  `secondEulerNegNum`.
- `Papers.arxiv_1701_02158.hasSum_lambdaStirlingSecond`, `hasSum_lambdaArrayPoly`,
  `hasSum_centralFactorialT`, `hasSum_y1Num`, `hasSum_y2Num`: entire convergent exponential
  generating series for Section 1 special numbers and polynomials.

## Source correspondence

- Eq. (1.1) (`arXiv:1701.02158v1`, Section 1):
  `cexp_mul_add_one_ne_zero_of_norm_lt`, `hasSum_apostolEulerPoly`,
  `hasSum_apostolEulerPoly_one`, `hasSum_apostolEulerPoly_zero`.
- Eq. (1.2) (`arXiv:1701.02158v1`, Section 1): `hasSum_secondEulerNegNum`.
- Eqs. (1.3), (1.4) (`arXiv:1701.02158v1`, Section 1):
  `hasSum_lambdaStirlingSecond`, `hasSum_lambdaArrayPoly`.
- Eq. (1.5) (`arXiv:1701.02158v1`, Section 1): `hasSum_centralFactorialT`.
- Eqs. (1.6), (1.7), (1.9) (`arXiv:1701.02158v1`, Section 1):
  `iteratedDeriv_exp_add_one_pow_zero`, `hasSum_y1Num`, `hasSum_y2Num`.
-/

public section

namespace Papers.arxiv_1701_02158

open Finset Complex Topology
open scoped PowerSeries

private lemma taylorSeries_complex_exp_zero :
    TauCeti.taylorSeries Complex.exp 0 = PowerSeries.exp ℂ := by
  ext n
  have hexp : HasFPowerSeriesAt Complex.exp (NormedSpace.expSeries ℂ ℂ) 0 := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.exp_hasFPowerSeriesAt_zero
  rw [hexp.coeff_taylorSeries, PowerSeries.coeff_exp, eq_ratCast]
  change (NormedSpace.expSeries ℂ ℂ n) (fun _ ↦ 1) = _
  rw [NormedSpace.expSeries_apply_eq]
  simp

private lemma taylorSeries_complex_cexp_mul_zero (x : ℂ) :
    TauCeti.taylorSeries (fun z : ℂ ↦ Complex.exp (x * z)) 0 =
      PowerSeries.rescale x (PowerSeries.exp ℂ) := by
  ext n
  have hdiff : Differentiable ℂ (fun z : ℂ ↦ Complex.exp (x * z)) :=
    Complex.differentiable_exp.comp (differentiable_id.const_mul x)
  have hderiv : ∀ m : ℕ, iteratedDeriv m (fun z : ℂ ↦ Complex.exp (x * z)) =
      fun z : ℂ ↦ x ^ m * Complex.exp (x * z) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [iteratedDeriv_succ, ih]
      ext z
      have hd : HasDerivAt (fun w : ℂ ↦ x ^ m * Complex.exp (x * w))
          (x ^ m * (Complex.exp (x * z) * x)) z := by
        refine HasDerivAt.const_mul (x ^ m) ?_
        have hl : HasDerivAt (fun w : ℂ ↦ x * w) x z := by
          simpa using (hasDerivAt_id z).const_mul x
        exact (Complex.hasDerivAt_exp (x * z)).comp z hl
      rw [hd.deriv, pow_succ]
      ring
  have han : AnalyticAt ℂ (fun z : ℂ ↦ Complex.exp (x * z)) 0 := hdiff.analyticAt 0
  rw [han.hasFPowerSeriesAt.coeff_taylorSeries, FormalMultilinearSeries.coeff_ofScalars,
    hderiv n]
  simp [PowerSeries.coeff_rescale, PowerSeries.coeff_exp, div_eq_inv_mul, mul_comm]

/-- Real iterated-derivative formula for $B(n, k)$ (Eq. (1.7)):
$\left.\frac{\mathrm{d}^n}{\mathrm{d}t^n} (e^t + 1)^k\right|_{t = 0} = B(n, k)$. -/
theorem iteratedDeriv_exp_add_one_pow_zero (n k : ℕ) :
    iteratedDeriv n (fun t : ℝ ↦ (Real.exp t + 1) ^ k) 0 =
      (combinatorialSumB n k : ℝ) := by
  have hts_real : TauCeti.taylorSeries (fun t : ℝ ↦ (Real.exp t + 1) ^ k) 0 =
      (k.factorial : ℝ) • y1Series k (1 : ℝ) := by
    have ha : AnalyticAt ℝ (fun t : ℝ ↦ Real.exp t + 1) 0 :=
      (analyticAt_rexp (x := 0)).add analyticAt_const
    have hts_exp : TauCeti.taylorSeries Real.exp 0 = PowerSeries.exp ℝ := by
      ext m
      have hexp : HasFPowerSeriesAt Real.exp (NormedSpace.expSeries ℝ ℝ) 0 := by
        rw [Real.exp_eq_exp_ℝ]
        exact NormedSpace.exp_hasFPowerSeriesAt_zero
      rw [hexp.coeff_taylorSeries, PowerSeries.coeff_exp, eq_ratCast]
      change (NormedSpace.expSeries ℝ ℝ m) (fun _ ↦ 1) = _
      rw [NormedSpace.expSeries_apply_eq]
      simp
    have hsum : (fun t : ℝ ↦ Real.exp t + 1) = Real.exp + fun _ ↦ (1 : ℝ) := rfl
    rw [show (fun t : ℝ ↦ (Real.exp t + 1) ^ k) = (fun t : ℝ ↦ Real.exp t + 1) ^ k from rfl,
      TauCeti.taylorSeries_pow ha k, hsum,
      TauCeti.taylorSeries_add (analyticAt_rexp (x := 0)) analyticAt_const,
      hts_exp, TauCeti.taylorSeries_const, map_one, y1Series_def,
      show (PowerSeries.C (1 : ℝ)) = 1 from map_one _, one_mul, smul_smul,
      ← map_natCast (algebraMap ℚ ℝ) k.factorial, ← map_mul,
      mul_one_div_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), map_one, one_smul]
  have ha_pow : AnalyticAt ℝ (fun t : ℝ ↦ (Real.exp t + 1) ^ k) 0 :=
    ((analyticAt_rexp (x := 0)).add analyticAt_const).pow k
  have hcoeff := ha_pow.hasFPowerSeriesAt.coeff_taylorSeries n
  rw [hts_real, FormalMultilinearSeries.coeff_ofScalars, PowerSeries.coeff_smul, smul_eq_mul,
    coeff_y1Series, eq_ratCast] at hcoeff
  have hB : (combinatorialSumB n k : ℝ) = (k.factorial : ℝ) * y1Num n k (1 : ℝ) := by
    simpa using combinatorialSumB_eq_factorial_mul_y1Num (R := ℝ) n k
  have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [hB]
  push_cast at hcoeff
  field_simp [hn0] at hcoeff
  linarith

/-- For every nonzero $\lambda \in \mathbb{C}$ and every $z \in \mathbb{C}$ with
$\lVert z \rVert < \lVert \log(-\lambda) \rVert$, we have $\lambda e^z + 1 \ne 0$
(Eq. (1.1)). -/
theorem cexp_mul_add_one_ne_zero_of_norm_lt {lam z : ℂ} (hlam : lam ≠ 0)
    (hz : ‖z‖ < ‖Complex.log (-lam)‖) :
    lam * Complex.exp z + 1 ≠ 0 := by
  intro hzero
  have hexp : Complex.exp z = Complex.exp (-Complex.log (-lam)) := by
    have hmlam : -lam ≠ 0 := neg_ne_zero.mpr hlam
    rw [Complex.exp_neg, Complex.exp_log hmlam]
    exact eq_inv_of_mul_eq_one_right (by linear_combination -hzero)
  rcases Complex.exp_eq_exp_iff_exists_int.mp hexp with ⟨m, hm⟩
  have hre : z.re = (-Complex.log (-lam)).re := by
    have h := congrArg Complex.re hm
    simpa using h
  have him : z.im = (-Complex.log (-lam)).im + 2 * Real.pi * (m : ℝ) := by
    have h := congrArg Complex.im hm
    simpa [mul_assoc, mul_left_comm, mul_comm] using h
  have him_abs : |(Complex.log (-lam)).im| ≤ |z.im| := by
    rw [Complex.log_im, him, Complex.neg_im, Complex.log_im]
    rcases le_or_gt m (-1) with hm_neg | hm_gt
    · have hm_real : (m : ℝ) ≤ -1 := by exact_mod_cast hm_neg
      have harg_le := Complex.arg_le_pi (-lam)
      have harg_gt := Complex.neg_pi_lt_arg (-lam)
      have hneg_pi : -Real.pi ≤ (-lam).arg := le_of_lt harg_gt
      have hm_le : 2 * Real.pi * (m : ℝ) ≤ -2 * Real.pi := by nlinarith [Real.pi_pos]
      have hval_lt : -(-lam).arg + 2 * Real.pi * (m : ℝ) ≤ -Real.pi := by linarith
      have hval_neg : -(-lam).arg + 2 * Real.pi * (m : ℝ) < 0 := by linarith [Real.pi_pos]
      rw [abs_of_neg hval_neg]
      rcases le_or_gt 0 (-lam).arg with hpos | hneg
      · rw [abs_of_nonneg hpos]; linarith
      · rw [abs_of_neg hneg]; linarith
    · rcases eq_or_ne m 0 with rfl | hm_ne0
      · simp
      · have hm_pos : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
        have harg_le := Complex.arg_le_pi (-lam)
        have harg_gt := Complex.neg_pi_lt_arg (-lam)
        have hm_ge : 2 * Real.pi ≤ 2 * Real.pi * (m : ℝ) := by nlinarith [Real.pi_pos]
        have hval_pos : Real.pi ≤ -(-lam).arg + 2 * Real.pi * (m : ℝ) := by linarith
        rw [abs_of_nonneg (le_trans Real.pi_pos.le hval_pos)]
        rcases le_or_gt 0 (-lam).arg with hpos | hneg
        · rw [abs_of_nonneg hpos]; linarith
        · rw [abs_of_neg hneg]; linarith
  have hsq : ‖Complex.log (-lam)‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    have hre_sq : z.re * z.re = (Complex.log (-lam)).re * (Complex.log (-lam)).re := by
      rw [hre, Complex.neg_re]
      ring
    have him_sq : (Complex.log (-lam)).im * (Complex.log (-lam)).im ≤ z.im * z.im := by
      rw [← sq, ← sq, ← sq_abs (Complex.log (-lam)).im, ← sq_abs z.im]
      exact pow_le_pow_left₀ (abs_nonneg _) him_abs 2
    linarith
  have hnorm_le : ‖Complex.log (-lam)‖ ≤ ‖z‖ := by
    nlinarith [norm_nonneg (Complex.log (-lam)), norm_nonneg z]
  linarith

/-- Convergent complex exponential generating series for the first-kind Apostol--Euler polynomials
(Eq. (1.1)): for $\lambda \ne 0$ and $\lVert z \rVert < \lVert \log(-\lambda) \rVert$,
$\sum_{n=0}^{\infty} E_n^{(k)}(x; \lambda) \frac{z^n}{n!} =
\left(\frac{2}{\lambda e^z + 1}\right)^k e^{x z}$. -/
theorem hasSum_apostolEulerPoly (x : ℂ) (k : ℕ) {lam z : ℂ} (hlam : lam ≠ 0)
    (hz : ‖z‖ < ‖Complex.log (-lam)‖) :
    HasSum (fun n : ℕ ↦
        apostolEulerPoly n x k lam (by
          refine isUnit_iff_ne_zero.mpr fun h1 ↦ ?_
          have h0 : ‖Complex.log (-lam)‖ = 0 := by
            have heq : -lam = 1 := by linear_combination -h1
            rw [heq, Complex.log_one, norm_zero]
          linarith [norm_nonneg z]) * z ^ n / (n.factorial : ℂ))
      ((2 / (lam * Complex.exp z + 1)) ^ k * Complex.exp (x * z)) := by
  have hunit : IsUnit (lam + 1) := by
    refine isUnit_iff_ne_zero.mpr fun h1 ↦ ?_
    have heq : -lam = 1 := by linear_combination -h1
    have h0 : ‖Complex.log (-lam)‖ = 0 := by rw [heq, Complex.log_one, norm_zero]
    linarith [norm_nonneg z]
  let r : ℝ := ‖Complex.log (-lam)‖
  let f : ℂ → ℂ := fun w ↦ (2 / (lam * Complex.exp w + 1)) ^ k * Complex.exp (x * w)
  have hf_diff : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) r) := by
    intro w hw
    have hw_lt : ‖w‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hw
    have hne : lam * Complex.exp w + 1 ≠ 0 :=
      cexp_mul_add_one_ne_zero_of_norm_lt hlam hw_lt
    have h1 : DifferentiableAt ℂ (fun u : ℂ ↦ 2 / (lam * Complex.exp u + 1)) w :=
      (differentiableAt_const (2 : ℂ)).div
        ((Complex.differentiableAt_exp.const_mul lam).add_const 1) hne
    exact ((h1.pow k).mul ((differentiableAt_id.const_mul x).cexp)).differentiableWithinAt
  have hr_pos : 0 < r := lt_of_le_of_lt (norm_nonneg z) hz
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) r := Metric.mem_ball_self hr_pos
  have ha_f : AnalyticAt ℂ f 0 :=
    (hf_diff.analyticOnNhd Metric.isOpen_ball) 0 h0_mem
  have hg_an : AnalyticAt ℂ (fun w : ℂ ↦ 2 / (lam * Complex.exp w + 1)) 0 := by
    have hne0 : lam * Complex.exp 0 + 1 ≠ 0 := by
      have hz0 : ‖(0 : ℂ)‖ < ‖Complex.log (-lam)‖ := by
        rw [norm_zero]
        exact hr_pos
      exact cexp_mul_add_one_ne_zero_of_norm_lt hlam hz0
    exact analyticAt_const.div ((analyticAt_const.mul analyticAt_cexp).add analyticAt_const) hne0
  have hts_g : TauCeti.taylorSeries (fun w : ℂ ↦ 2 / (lam * Complex.exp w + 1)) 0 =
      apostolEulerGenSeries (0 : ℂ) 1 lam hunit := by
    have hden_an : AnalyticAt ℂ (fun w : ℂ ↦ lam * Complex.exp w + 1) 0 :=
      (analyticAt_const.mul analyticAt_cexp).add analyticAt_const
    have hprod_ev : ((fun w : ℂ ↦ lam * Complex.exp w + 1) *
        (fun w : ℂ ↦ 2 / (lam * Complex.exp w + 1))) =ᶠ[𝓝 0] fun _ ↦ (2 : ℂ) := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr_pos] with w hw
      have hw_lt : ‖w‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hw
      rw [Pi.mul_apply]
      exact mul_div_cancel₀ _ (cexp_mul_add_one_ne_zero_of_norm_lt hlam hw_lt)
    have hts_den : TauCeti.taylorSeries (fun w : ℂ ↦ lam * Complex.exp w + 1) 0 =
        PowerSeries.C lam * PowerSeries.exp ℂ + 1 := by
      have heq : (fun w : ℂ ↦ lam * Complex.exp w + 1) =
          ((fun _ ↦ lam) * Complex.exp) + fun _ ↦ (1 : ℂ) := rfl
      rw [heq, TauCeti.taylorSeries_add (analyticAt_const.mul analyticAt_cexp) analyticAt_const,
        TauCeti.taylorSeries_mul analyticAt_const analyticAt_cexp, TauCeti.taylorSeries_const,
        taylorSeries_complex_exp_zero, TauCeti.taylorSeries_const, map_one]
    have hts_prod : (PowerSeries.C lam * PowerSeries.exp ℂ + 1) *
        TauCeti.taylorSeries (fun w : ℂ ↦ 2 / (lam * Complex.exp w + 1)) 0 =
        PowerSeries.C (2 : ℂ) := by
      rw [← hts_den, ← TauCeti.taylorSeries_mul hden_an hg_an,
        TauCeti.taylorSeries_congr hprod_ev, TauCeti.taylorSeries_const]
    have hunit_ser : IsUnit (PowerSeries.C lam * PowerSeries.exp ℂ + 1) :=
      isUnit_C_mul_exp_add_one lam hunit
    apply hunit_ser.mul_left_injective
    have h1 := exp_mul_add_one_pow_mul_apostolEulerGenSeries (0 : ℂ) 1 lam hunit
    simp only [pow_one, PowerSeries.rescale_zero_apply, PowerSeries.constantCoeff_exp] at h1
    change TauCeti.taylorSeries (fun w : ℂ ↦ 2 / (lam * Complex.exp w + 1)) 0 *
        (PowerSeries.C lam * PowerSeries.exp ℂ + 1) =
      apostolEulerGenSeries (0 : ℂ) 1 lam hunit *
        (PowerSeries.C lam * PowerSeries.exp ℂ + 1)
    rw [mul_comm _ (PowerSeries.C lam * PowerSeries.exp ℂ + 1),
      mul_comm (apostolEulerGenSeries (0 : ℂ) 1 lam hunit), hts_prod, h1, map_one,
      mul_one, map_ofNat]
  have hts_f : TauCeti.taylorSeries f 0 = apostolEulerGenSeries x k lam hunit := by
    have hh_an : AnalyticAt ℂ (fun w : ℂ ↦ Complex.exp (x * w)) 0 :=
      (analyticAt_const.mul analyticAt_id).cexp
    have hf_eq : f = (fun w : ℂ ↦ 2 / (lam * Complex.exp w + 1)) ^ k *
        (fun w : ℂ ↦ Complex.exp (x * w)) := rfl
    rw [hf_eq, TauCeti.taylorSeries_mul (hg_an.pow k) hh_an, TauCeti.taylorSeries_pow hg_an k,
      hts_g, taylorSeries_complex_cexp_mul_zero, apostolEulerGenSeries_eq_zero_mul_exp]
    simp [apostolEulerGenSeries_def]
  have hball := Complex.hasSum_taylorSeries_on_ball hf_diff (mem_ball_zero_iff.mpr hz)
  refine hball.congr_fun fun n ↦ ?_
  have hcoeff := ha_f.hasFPowerSeriesAt.coeff_taylorSeries n
  rw [hts_f, FormalMultilinearSeries.coeff_ofScalars, coeff_apostolEulerGenSeries,
    eq_ratCast] at hcoeff
  have hfac : (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0 =
      apostolEulerPoly n x k lam hunit / (n.factorial : ℂ) := by
    have hn0 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    push_cast at hcoeff
    field_simp [hn0] at hcoeff ⊢
    exact hcoeff.symm
  rw [sub_zero, smul_eq_mul, smul_eq_mul, mul_left_comm, hfac]
  ring

/-- Specialization of `hasSum_apostolEulerPoly` at $\lambda = 1$ on the open disk
$\lVert z \rVert < \pi$ (Eq. (1.1)). -/
theorem hasSum_apostolEulerPoly_one (x : ℂ) (k : ℕ) {z : ℂ} (hz : ‖z‖ < Real.pi) :
    HasSum (fun n : ℕ ↦
        apostolEulerPoly n x k (1 : ℂ) (by norm_num) * z ^ n / (n.factorial : ℂ))
      ((2 / (Complex.exp z + 1)) ^ k * Complex.exp (x * z)) := by
  have hz_log : ‖z‖ < ‖Complex.log (-(1 : ℂ))‖ := by
    simpa [Complex.log_neg_one, abs_of_pos Real.pi_pos] using hz
  simpa using hasSum_apostolEulerPoly x k (by norm_num : (1 : ℂ) ≠ 0) hz_log

private lemma hasSum_of_entire_taylor {f : ℂ → ℂ} {S : ℂ⟦X⟧} {c : ℕ → ℂ}
    (hf : Differentiable ℂ f) (hts : TauCeti.taylorSeries f 0 = S)
    (hc : ∀ n, PowerSeries.coeff n S = c n / (n.factorial : ℂ)) (z : ℂ) :
    HasSum (fun n : ℕ ↦ c n * z ^ n / (n.factorial : ℂ)) (f z) := by
  have hent := Complex.hasSum_taylorSeries_of_entire hf 0 z
  refine hent.congr_fun fun n ↦ ?_
  have hcoeff := (hf.analyticAt 0).hasFPowerSeriesAt.coeff_taylorSeries n
  rw [hts, FormalMultilinearSeries.coeff_ofScalars, hc n] at hcoeff
  have hn0 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hfac : (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0 = c n / (n.factorial : ℂ) := by
    field_simp [hn0] at hcoeff ⊢
    exact hcoeff.symm
  rw [sub_zero, smul_eq_mul, smul_eq_mul, mul_left_comm, hfac]
  ring

/-- Entire complex convergence of `apostolEulerPoly` at $\lambda = 0$ for every $z \in \mathbb{C}$
(Eq. (1.1)). -/
theorem hasSum_apostolEulerPoly_zero (x : ℂ) (k : ℕ) (z : ℂ) :
    HasSum (fun n : ℕ ↦
        apostolEulerPoly n x k (0 : ℂ) (by norm_num) * z ^ n / (n.factorial : ℂ))
      ((2 : ℂ) ^ k * Complex.exp (x * z)) := by
  let f : ℂ → ℂ := fun w ↦ (2 : ℂ) ^ k * Complex.exp (x * w)
  have hf_diff : Differentiable ℂ f :=
    (Complex.differentiable_exp.comp (differentiable_id.const_mul x)).const_mul _
  have hts : TauCeti.taylorSeries f 0 = apostolEulerGenSeries x k (0 : ℂ) (by norm_num) := by
    have hf_eq : f = (fun _ ↦ (2 : ℂ) ^ k) * (fun w : ℂ ↦ Complex.exp (x * w)) := rfl
    have hh_an : AnalyticAt ℂ (fun w : ℂ ↦ Complex.exp (x * w)) 0 :=
      (analyticAt_const.mul analyticAt_id).cexp
    rw [hf_eq, TauCeti.taylorSeries_mul analyticAt_const hh_an,
      TauCeti.taylorSeries_const, taylorSeries_complex_cexp_mul_zero]
    have hunit_ser : IsUnit (PowerSeries.C (0 : ℂ) * PowerSeries.exp ℂ + 1) :=
      isUnit_C_mul_exp_add_one (0 : ℂ) (by norm_num)
    apply hunit_ser.mul_right_injective
    have h1 := exp_mul_add_one_pow_mul_apostolEulerGenSeries x k (0 : ℂ) (by norm_num)
    have hpow1 : (PowerSeries.C (0 : ℂ) * PowerSeries.exp ℂ + 1) ^ k = 1 := by
      simp
    have hmul1 : (PowerSeries.C (0 : ℂ) * PowerSeries.exp ℂ + 1) *
        (PowerSeries.C ((2 : ℂ) ^ k) * PowerSeries.rescale x (PowerSeries.exp ℂ)) =
        (2 : ℂ⟦X⟧) ^ k * PowerSeries.rescale x (PowerSeries.exp ℂ) := by
      simp [map_pow, map_ofNat]
    have hmul2 : (PowerSeries.C (0 : ℂ) * PowerSeries.exp ℂ + 1) *
        apostolEulerGenSeries x k (0 : ℂ) (by norm_num) =
        (2 : ℂ⟦X⟧) ^ k * PowerSeries.rescale x (PowerSeries.exp ℂ) := by
      simpa using h1
    exact hmul1.trans hmul2.symm
  refine hasSum_of_entire_taylor hf_diff hts (fun n ↦ ?_) z
  rw [coeff_apostolEulerGenSeries, eq_ratCast]
  push_cast
  ring

/-- Convergent complex exponential generating series for second-kind Euler numbers of negative
order (Eq. (1.2)): $\sum_{n=0}^{\infty} E_n^{*(-k)} \frac{z^n}{n!} = (\cosh z)^k$ for every
$z \in \mathbb{C}$. -/
theorem hasSum_secondEulerNegNum (k : ℕ) (z : ℂ) :
    HasSum (fun n : ℕ ↦ (secondEulerNegNum n k : ℂ) * z ^ n / (n.factorial : ℂ))
      (Complex.cosh z ^ k) := by
  let f : ℂ → ℂ := fun w ↦ Complex.cosh w ^ k
  have hcosh_diff : Differentiable ℂ Complex.cosh := Complex.differentiable_cosh
  have hf_diff : Differentiable ℂ f := hcosh_diff.pow k
  have hts_cosh : TauCeti.taylorSeries Complex.cosh 0 = PowerSeries.cosh ℂ := by
    have hcosh_eq : Complex.cosh =
        (fun _ ↦ (1 / 2 : ℂ)) * (Complex.exp + fun w : ℂ ↦ Complex.exp (-w)) := by
      ext w
      rw [Pi.mul_apply, Pi.add_apply, Complex.cosh]
      ring
    have hexp_neg : TauCeti.taylorSeries (fun w : ℂ ↦ Complex.exp (-w)) 0 =
        PowerSeries.evalNegHom (PowerSeries.exp ℂ) := by
      simpa [PowerSeries.evalNegHom] using taylorSeries_complex_cexp_mul_zero (-1 : ℂ)
    have hneg_an : AnalyticAt ℂ (fun w : ℂ ↦ Complex.exp (-w)) 0 :=
      analyticAt_id.neg.cexp
    rw [hcosh_eq, TauCeti.taylorSeries_mul analyticAt_const (analyticAt_cexp.add hneg_an),
      TauCeti.taylorSeries_const, TauCeti.taylorSeries_add analyticAt_cexp hneg_an,
      taylorSeries_complex_exp_zero, hexp_neg, PowerSeries.cosh_def]
    congr 1
    simp [eq_ratCast]
  have hts_f : TauCeti.taylorSeries f 0 = secondEulerNegSeries ℂ k := by
    rw [show f = Complex.cosh ^ k from rfl, TauCeti.taylorSeries_pow (hcosh_diff.analyticAt 0) k,
      hts_cosh, secondEulerNegSeries_def]
  have hent := Complex.hasSum_taylorSeries_of_entire hf_diff 0 z
  refine hent.congr_fun fun n ↦ ?_
  have hcoeff := (hf_diff.analyticAt 0).hasFPowerSeriesAt.coeff_taylorSeries n
  rw [hts_f, FormalMultilinearSeries.coeff_ofScalars, coeff_secondEulerNegSeries,
    eq_ratCast] at hcoeff
  have hfac : (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0 =
      (secondEulerNegNum n k : ℂ) / (n.factorial : ℂ) := by
    have hn0 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    push_cast at hcoeff
    field_simp [hn0] at hcoeff ⊢
    exact hcoeff.symm
  rw [sub_zero, smul_eq_mul, smul_eq_mul, mul_left_comm, hfac]
  ring

/-- Convergent complex exponential generating series for $\lambda$-Stirling numbers of the second
kind (Eq. (1.3)):
$\sum_{n=0}^{\infty} S_2(n, v; \lambda) \frac{z^n}{n!} = \frac{(\lambda e^z - 1)^v}{v!}$. -/
theorem hasSum_lambdaStirlingSecond (v : ℕ) (lam z : ℂ) :
    HasSum (fun n : ℕ ↦ lambdaStirlingSecond n v lam * z ^ n / (n.factorial : ℂ))
      ((lam * Complex.exp z - 1) ^ v / (v.factorial : ℂ)) := by
  let f : ℂ → ℂ := fun w ↦ (lam * Complex.exp w - 1) ^ v / (v.factorial : ℂ)
  have hf_diff : Differentiable ℂ f :=
    (((Complex.differentiable_exp.const_mul lam).sub_const 1).pow v).div_const _
  have hts : TauCeti.taylorSeries f 0 = lambdaStirlingSecondSeries v lam := by
    have hsub_an : AnalyticAt ℂ (fun w : ℂ ↦ lam * Complex.exp w - 1) 0 :=
      (analyticAt_const.mul analyticAt_cexp).sub analyticAt_const
    have hts_sub : TauCeti.taylorSeries (fun w : ℂ ↦ lam * Complex.exp w - 1) 0 =
        PowerSeries.C lam * PowerSeries.exp ℂ - 1 := by
      have heq : (fun w : ℂ ↦ lam * Complex.exp w - 1) =
          ((fun _ ↦ lam) * Complex.exp) + fun _ ↦ (-1 : ℂ) := by
        ext w; simp [sub_eq_add_neg]
      rw [heq, TauCeti.taylorSeries_add (analyticAt_const.mul analyticAt_cexp) analyticAt_const,
        TauCeti.taylorSeries_mul analyticAt_const analyticAt_cexp, TauCeti.taylorSeries_const,
        taylorSeries_complex_exp_zero, TauCeti.taylorSeries_const, map_neg, map_one, sub_eq_add_neg]
    have hf_eq : f = (fun _ ↦ (1 / (v.factorial : ℂ))) *
        (fun w : ℂ ↦ lam * Complex.exp w - 1) ^ v := by
      ext w; simp [f, div_eq_inv_mul]
    rw [hf_eq, TauCeti.taylorSeries_mul analyticAt_const (hsub_an.pow v),
      TauCeti.taylorSeries_const, TauCeti.taylorSeries_pow hsub_an v, hts_sub,
      lambdaStirlingSecondSeries_def, PowerSeries.smul_eq_C_mul]
    simp
  refine hasSum_of_entire_taylor hf_diff hts (fun n ↦ ?_) z
  rw [coeff_lambdaStirlingSecondSeries, eq_ratCast]
  push_cast; ring

/-- Convergent complex exponential generating series for $\lambda$-array polynomials
(Eq. (1.4)):
$\sum_{n=0}^{\infty} S_v^n(x; \lambda) \frac{z^n}{n!} = \frac{(\lambda e^z - 1)^v}{v!} e^{x z}$. -/
theorem hasSum_lambdaArrayPoly (x : ℂ) (v : ℕ) (lam z : ℂ) :
    HasSum (fun n : ℕ ↦ lambdaArrayPoly n x v lam * z ^ n / (n.factorial : ℂ))
      ((lam * Complex.exp z - 1) ^ v / (v.factorial : ℂ) * Complex.exp (x * z)) := by
  let f : ℂ → ℂ := fun w ↦ (lam * Complex.exp w - 1) ^ v / (v.factorial : ℂ) * Complex.exp (x * w)
  have hf_diff : Differentiable ℂ f :=
    ((((Complex.differentiable_exp.const_mul lam).sub_const 1).pow v).div_const _).mul
      (Complex.differentiable_exp.comp (differentiable_id.const_mul x))
  have hts : TauCeti.taylorSeries f 0 = lambdaArraySeries x v lam := by
    have h1_an : AnalyticAt ℂ (fun w : ℂ ↦ (lam * Complex.exp w - 1) ^ v / (v.factorial : ℂ)) 0 :=
      (((analyticAt_const.mul analyticAt_cexp).sub analyticAt_const).pow v).div
        analyticAt_const (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero v))
    have h2_an : AnalyticAt ℂ (fun w : ℂ ↦ Complex.exp (x * w)) 0 :=
      (analyticAt_const.mul analyticAt_id).cexp
    have hts1 : TauCeti.taylorSeries
        (fun w : ℂ ↦ (lam * Complex.exp w - 1) ^ v / (v.factorial : ℂ)) 0 =
        lambdaStirlingSecondSeries v lam := by
      have hsub_an : AnalyticAt ℂ (fun w : ℂ ↦ lam * Complex.exp w - 1) 0 :=
        (analyticAt_const.mul analyticAt_cexp).sub analyticAt_const
      have hts_sub : TauCeti.taylorSeries (fun w : ℂ ↦ lam * Complex.exp w - 1) 0 =
          PowerSeries.C lam * PowerSeries.exp ℂ - 1 := by
        have heq : (fun w : ℂ ↦ lam * Complex.exp w - 1) =
            ((fun _ ↦ lam) * Complex.exp) + fun _ ↦ (-1 : ℂ) := by
          ext w; simp [sub_eq_add_neg]
        rw [heq, TauCeti.taylorSeries_add (analyticAt_const.mul analyticAt_cexp) analyticAt_const,
          TauCeti.taylorSeries_mul analyticAt_const analyticAt_cexp, TauCeti.taylorSeries_const,
          taylorSeries_complex_exp_zero, TauCeti.taylorSeries_const, map_neg, map_one,
          sub_eq_add_neg]
      have heq : (fun w : ℂ ↦ (lam * Complex.exp w - 1) ^ v / (v.factorial : ℂ)) =
          (fun _ ↦ (1 / (v.factorial : ℂ))) * (fun w : ℂ ↦ lam * Complex.exp w - 1) ^ v := by
        ext w; simp [div_eq_inv_mul]
      rw [heq, TauCeti.taylorSeries_mul analyticAt_const (hsub_an.pow v),
        TauCeti.taylorSeries_const, TauCeti.taylorSeries_pow hsub_an v, hts_sub,
        lambdaStirlingSecondSeries_def, PowerSeries.smul_eq_C_mul]
      simp
    rw [show f = (fun w : ℂ ↦ (lam * Complex.exp w - 1) ^ v / (v.factorial : ℂ)) *
        (fun w : ℂ ↦ Complex.exp (x * w)) from rfl,
      TauCeti.taylorSeries_mul h1_an h2_an, hts1, taylorSeries_complex_cexp_mul_zero,
      lambdaArraySeries_def]
  refine hasSum_of_entire_taylor hf_diff hts (fun n ↦ ?_) z
  rw [coeff_lambdaArraySeries, eq_ratCast]
  push_cast; ring

/-- Convergent complex exponential generating series for central factorial numbers $T(n, k)$
(Eq. (1.5)):
$\sum_{n=0}^{\infty} T(n, k) \frac{z^{2n}}{(2n)!} = \frac{1}{(2k)!} (e^z + e^{-z} - 2)^k$. -/
theorem hasSum_centralFactorialT (k : ℕ) (z : ℂ) :
    HasSum (fun n : ℕ ↦
        (centralFactorialT n k : ℂ) * z ^ (2 * n) / ((2 * n).factorial : ℂ))
      ((Complex.exp z + Complex.exp (-z) - 2) ^ k / ((2 * k).factorial : ℂ)) := by
  let f : ℂ → ℂ := fun w ↦ (Complex.exp w + Complex.exp (-w) - 2) ^ k / ((2 * k).factorial : ℂ)
  have hf_diff : Differentiable ℂ f :=
    (((Complex.differentiable_exp.add
      (Complex.differentiable_exp.comp differentiable_id.neg)).sub_const 2).pow k).div_const _
  have hts : TauCeti.taylorSeries f 0 = centralFactorialTSeries ℂ k := by
    have hneg_an : AnalyticAt ℂ (fun w : ℂ ↦ Complex.exp (-w)) 0 := analyticAt_id.neg.cexp
    have hbase_an : AnalyticAt ℂ (fun w : ℂ ↦ Complex.exp w + Complex.exp (-w) - 2) 0 :=
      (analyticAt_cexp.add hneg_an).sub analyticAt_const
    have hts_neg : TauCeti.taylorSeries (fun w : ℂ ↦ Complex.exp (-w)) 0 =
        PowerSeries.evalNegHom (PowerSeries.exp ℂ) := by
      simpa [PowerSeries.evalNegHom] using taylorSeries_complex_cexp_mul_zero (-1 : ℂ)
    have hts_base : TauCeti.taylorSeries (fun w : ℂ ↦ Complex.exp w + Complex.exp (-w) - 2) 0 =
        PowerSeries.exp ℂ + PowerSeries.evalNegHom (PowerSeries.exp ℂ) - 2 := by
      have heq : (fun w : ℂ ↦ Complex.exp w + Complex.exp (-w) - 2) =
          (Complex.exp + fun w : ℂ ↦ Complex.exp (-w)) + fun _ ↦ (-2 : ℂ) := by
        ext w; simp [sub_eq_add_neg]
      rw [heq, TauCeti.taylorSeries_add (analyticAt_cexp.add hneg_an) analyticAt_const,
        TauCeti.taylorSeries_add analyticAt_cexp hneg_an, taylorSeries_complex_exp_zero, hts_neg,
        TauCeti.taylorSeries_const, map_neg, map_ofNat, sub_eq_add_neg]
    have hf_eq : f = (fun _ ↦ (1 / ((2 * k).factorial : ℂ))) *
        (fun w : ℂ ↦ Complex.exp w + Complex.exp (-w) - 2) ^ k := by
      ext w; simp [f, div_eq_inv_mul]
    rw [hf_eq, TauCeti.taylorSeries_mul analyticAt_const (hbase_an.pow k),
      TauCeti.taylorSeries_const, TauCeti.taylorSeries_pow hbase_an k, hts_base,
      centralFactorialTSeries_eq_pow, PowerSeries.smul_eq_C_mul]
    simp
  have hent := Complex.hasSum_taylorSeries_of_entire hf_diff 0 z
  have heven : HasSum (fun n : ℕ ↦
      (if Even n then (centralFactorialT (n / 2) k : ℂ) * z ^ n / (n.factorial : ℂ)
        else 0)) (f z) := by
    refine hent.congr_fun fun n ↦ ?_
    have hcoeff := (hf_diff.analyticAt 0).hasFPowerSeriesAt.coeff_taylorSeries n
    rw [hts, FormalMultilinearSeries.coeff_ofScalars] at hcoeff
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have h2m : m + m = 2 * m := by omega
      rw [h2m, ite_eq_left (even_two_mul m)]
      rw [h2m, coeff_centralFactorialTSeries_two_mul, eq_ratCast] at hcoeff
      have hn0 : ((2 * m).factorial : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * m))
      push_cast at hcoeff
      have hfac : ((2 * m).factorial : ℂ)⁻¹ * iteratedDeriv (2 * m) f 0 =
          (centralFactorialT m k : ℂ) / ((2 * m).factorial : ℂ) := by
        field_simp [hn0] at hcoeff ⊢
        exact hcoeff.symm
      rw [sub_zero, smul_eq_mul, smul_eq_mul, mul_left_comm, hfac,
        Nat.mul_div_right _ (by norm_num)]
      ring
    · rw [ite_eq_right (Nat.not_even_iff_odd.mpr (odd_two_mul_add_one m))]
      rw [coeff_centralFactorialTSeries_two_mul_add_one] at hcoeff
      have h0 : iteratedDeriv (2 * m + 1) f 0 = 0 := by
        have hn0 : ((2 * m + 1).factorial : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * m + 1))
        exact (div_eq_zero_iff.mp hcoeff.symm).resolve_right hn0
      simp [h0]
  have heven_inj : Function.Injective (fun m : ℕ ↦ 2 * m) := fun a b (h : 2 * a = 2 * b) ↦ by omega
  have hcomp : HasSum (fun m : ℕ ↦
      if Even (2 * m) then (centralFactorialT ((2 * m) / 2) k : ℂ) *
        z ^ (2 * m) / ((2 * m).factorial : ℂ) else 0) (f z) := by
    refine (Function.Injective.hasSum_iff heven_inj ?_).mpr heven
    intro n hn
    have hnot : ¬ Even n := by
      rintro ⟨m, hm⟩
      exact hn ⟨m, show 2 * m = n by omega⟩
    simp [hnot]
  refine hcomp.congr_fun fun m ↦ ?_
  simp [Nat.mul_div_right _ (by norm_num : 0 < 2)]

/-- Convergent complex exponential generating series for $y_1(n, k; \lambda)$ (Eq. (1.6)):
$\sum_{n=0}^{\infty} y_1(n, k; \lambda) \frac{z^n}{n!} = \frac{1}{k!} (\lambda e^z + 1)^k$. -/
theorem hasSum_y1Num (k : ℕ) (lam z : ℂ) :
    HasSum (fun n : ℕ ↦ y1Num n k lam * z ^ n / (n.factorial : ℂ))
      ((lam * Complex.exp z + 1) ^ k / (k.factorial : ℂ)) := by
  let f : ℂ → ℂ := fun w ↦ (lam * Complex.exp w + 1) ^ k / (k.factorial : ℂ)
  have hf_diff : Differentiable ℂ f :=
    (((Complex.differentiable_exp.const_mul lam).add_const 1).pow k).div_const _
  have hts : TauCeti.taylorSeries f 0 = y1Series k lam := by
    have hbase_an : AnalyticAt ℂ (fun w : ℂ ↦ lam * Complex.exp w + 1) 0 :=
      (analyticAt_const.mul analyticAt_cexp).add analyticAt_const
    have hts_base : TauCeti.taylorSeries (fun w : ℂ ↦ lam * Complex.exp w + 1) 0 =
        PowerSeries.C lam * PowerSeries.exp ℂ + 1 := by
      have heq : (fun w : ℂ ↦ lam * Complex.exp w + 1) =
          ((fun _ ↦ lam) * Complex.exp) + fun _ ↦ (1 : ℂ) := rfl
      rw [heq, TauCeti.taylorSeries_add (analyticAt_const.mul analyticAt_cexp) analyticAt_const,
        TauCeti.taylorSeries_mul analyticAt_const analyticAt_cexp, TauCeti.taylorSeries_const,
        taylorSeries_complex_exp_zero, TauCeti.taylorSeries_const, map_one]
    have hf_eq : f = (fun _ ↦ (1 / (k.factorial : ℂ))) *
        (fun w : ℂ ↦ lam * Complex.exp w + 1) ^ k := by
      ext w; simp [f, div_eq_inv_mul]
    rw [hf_eq, TauCeti.taylorSeries_mul analyticAt_const (hbase_an.pow k),
      TauCeti.taylorSeries_const, TauCeti.taylorSeries_pow hbase_an k, hts_base,
      y1Series_def, PowerSeries.smul_eq_C_mul]
    simp
  refine hasSum_of_entire_taylor hf_diff hts (fun n ↦ ?_) z
  rw [coeff_y1Series, eq_ratCast]
  push_cast; ring

/-- Convergent complex exponential generating series for $y_2(n, k; \lambda)$ (Eq. (1.9)):
$\sum_{n=0}^{\infty} y_2(n, k; \lambda) \frac{z^n}{n!} =
\frac{1}{(2k)!} (\lambda e^z + \lambda^{-1} e^{-z} + 2)^k$. -/
theorem hasSum_y2Num (k : ℕ) (lam : ℂˣ) (z : ℂ) :
    HasSum (fun n : ℕ ↦ y2Num n k lam * z ^ n / (n.factorial : ℂ))
      (((lam : ℂ) * Complex.exp z + ((lam⁻¹ : ℂˣ) : ℂ) * Complex.exp (-z) + 2) ^ k /
        ((2 * k).factorial : ℂ)) := by
  let f : ℂ → ℂ := fun w ↦
    ((lam : ℂ) * Complex.exp w + ((lam⁻¹ : ℂˣ) : ℂ) * Complex.exp (-w) + 2) ^ k /
      ((2 * k).factorial : ℂ)
  have hneg_diff : Differentiable ℂ (fun w : ℂ ↦ Complex.exp (-w)) :=
    Complex.differentiable_exp.comp differentiable_id.neg
  have hf_diff : Differentiable ℂ f :=
    ((((Complex.differentiable_exp.const_mul (lam : ℂ)).add
      (hneg_diff.const_mul ((lam⁻¹ : ℂˣ) : ℂ))).add_const 2).pow k).div_const _
  have hts : TauCeti.taylorSeries f 0 = y2Series k lam := by
    have hneg_an : AnalyticAt ℂ (fun w : ℂ ↦ Complex.exp (-w)) 0 := analyticAt_id.neg.cexp
    have h1_an : AnalyticAt ℂ (fun w : ℂ ↦ (lam : ℂ) * Complex.exp w) 0 :=
      analyticAt_const.mul analyticAt_cexp
    have h2_an : AnalyticAt ℂ (fun w : ℂ ↦ ((lam⁻¹ : ℂˣ) : ℂ) * Complex.exp (-w)) 0 :=
      analyticAt_const.mul hneg_an
    have hbase_an : AnalyticAt ℂ
        (fun w : ℂ ↦ (lam : ℂ) * Complex.exp w + ((lam⁻¹ : ℂˣ) : ℂ) * Complex.exp (-w) + 2) 0 :=
      (h1_an.add h2_an).add analyticAt_const
    have hts_neg : TauCeti.taylorSeries (fun w : ℂ ↦ Complex.exp (-w)) 0 =
        PowerSeries.evalNegHom (PowerSeries.exp ℂ) := by
      simpa [PowerSeries.evalNegHom] using taylorSeries_complex_cexp_mul_zero (-1 : ℂ)
    have hts_base : TauCeti.taylorSeries
        (fun w : ℂ ↦ (lam : ℂ) * Complex.exp w + ((lam⁻¹ : ℂˣ) : ℂ) * Complex.exp (-w) + 2) 0 =
        PowerSeries.C (lam : ℂ) * PowerSeries.exp ℂ +
          PowerSeries.C ((lam⁻¹ : ℂˣ) : ℂ) * PowerSeries.evalNegHom (PowerSeries.exp ℂ) + 2 := by
      have heq : (fun w : ℂ ↦
            (lam : ℂ) * Complex.exp w + ((lam⁻¹ : ℂˣ) : ℂ) * Complex.exp (-w) + 2) =
          (((fun _ ↦ (lam : ℂ)) * Complex.exp) +
            ((fun _ ↦ ((lam⁻¹ : ℂˣ) : ℂ)) * fun w : ℂ ↦ Complex.exp (-w))) + fun _ ↦ (2 : ℂ) :=
        rfl
      rw [heq, TauCeti.taylorSeries_add (analyticAt_const.mul analyticAt_cexp |>.add
          (analyticAt_const.mul hneg_an)) analyticAt_const,
        TauCeti.taylorSeries_add (analyticAt_const.mul analyticAt_cexp)
          (analyticAt_const.mul hneg_an),
        TauCeti.taylorSeries_mul analyticAt_const analyticAt_cexp,
        TauCeti.taylorSeries_mul analyticAt_const hneg_an,
        TauCeti.taylorSeries_const, TauCeti.taylorSeries_const, TauCeti.taylorSeries_const,
        taylorSeries_complex_exp_zero, hts_neg, map_ofNat]
    have hf_eq : f = (fun _ ↦ (1 / ((2 * k).factorial : ℂ))) *
        (fun w : ℂ ↦
          (lam : ℂ) * Complex.exp w + ((lam⁻¹ : ℂˣ) : ℂ) * Complex.exp (-w) + 2) ^ k := by
      ext w; simp [f, div_eq_inv_mul]
    rw [hf_eq, TauCeti.taylorSeries_mul analyticAt_const (hbase_an.pow k),
      TauCeti.taylorSeries_const, TauCeti.taylorSeries_pow hbase_an k, hts_base,
      y2Series_def, PowerSeries.smul_eq_C_mul]
    simp
  refine hasSum_of_entire_taylor hf_diff hts (fun n ↦ ?_) z
  rw [coeff_y2Series, eq_ratCast]
  push_cast; ring

end Papers.arxiv_1701_02158
