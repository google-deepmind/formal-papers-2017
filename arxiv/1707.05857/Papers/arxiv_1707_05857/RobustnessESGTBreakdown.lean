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

public import Papers.arxiv_1707_05857.RobustnessESGT

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# ESt Location Loss, Huber–Zhang–Li Conditions, and Breakdown Point

This module formalizes in Lean with standard axioms Section 3.2.1 and Corollary 3.5 of
`arXiv:1707.05857v1` (`MCOA3.tex`,
lines 377–391):

1. **Location loss & Huber–Zhang–Li conditions 1–3**: `estLocLoss`, coercivity, sublinear tail
   growth, and `HasHuberZhangLiLoss (estLocLoss ε ν)`.
2. **Redescending / monotonicity properties (HZL condition 4)**:
   `isRedescendingOnPos_estScoreTheta`, negative half-line monotonicity
   (`monotoneOn_estScoreTheta_Ico_neg` and `antitoneOn_estScoreTheta_Iio_neg`), and
   `counterexample_est_loc_score_neg_interval_increasing` refuting line 385's prose statement that
   `ψ_ESt` decreases on `[-√ν(1 + ε), 0)`.
3. **Finite-sample breakdown point (Corollary 3.5)**: `sampleBreakdownCount_estLocLoss = (n + 1)/2`
   and `sampleBreakdownPoint_estLocLoss = ⌈n / 2⌉ / n` for all `ε ∈ (-1, 1)`, `ν > 0`, `n ≥ 1`.

## Main declarations

* `Papers.arxiv_1707_05857.estLocLoss`, `hasHuberZhangLiLoss_estLocLoss`,
  `isRedescendingOnPos_estScoreTheta`, `monotoneOn_estScoreTheta_Ico_neg`,
  `counterexample_est_loc_score_neg_interval_increasing`, `sampleBreakdownCount_estLocLoss`,
  `sampleBreakdownPoint_estLocLoss`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators Topology Matrix

namespace Papers.arxiv_1707_05857

private theorem tendsto_sq_atBot' : Tendsto (fun x : ℝ ↦ x ^ 2) atBot atTop := by
  have h : Tendsto (fun x : ℝ ↦ (-x) ^ 2) atBot atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp Filter.tendsto_neg_atBot_atTop
  simpa only [neg_sq] using h

private theorem min_skew_le_one_sub_sign_mul' (ε x : ℝ) :
    min (1 - ε) (1 + ε) ≤ 1 - Real.sign x * ε := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Real.sign_of_neg hx]; exact (min_le_right _ _).trans_eq (by ring)
  · rw [Real.sign_zero, zero_mul, sub_zero]
    exact (le_total 0 ε).elim (fun h ↦ min_le_of_left_le (by linarith))
      (fun h ↦ min_le_of_right_le (by linarith))
  · rw [Real.sign_of_pos hx, one_mul]; exact min_le_left _ _

private theorem one_sub_sign_mul_le_max_skew' (ε x : ℝ) :
    1 - Real.sign x * ε ≤ max (1 - ε) (1 + ε) := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Real.sign_of_neg hx]; exact (by ring : 1 - -1 * ε = 1 + ε).trans_le (le_max_right _ _)
  · rw [Real.sign_zero, zero_mul, sub_zero]
    exact (le_total 0 ε).elim (fun h ↦ le_max_of_le_right (by linarith))
      (fun h ↦ le_max_of_le_left (by linarith))
  · rw [Real.sign_of_pos hx, one_mul]; exact le_max_left _ _

/-! ### 5. Location Objective, Redescending Score, and Breakdown Point (Section 3.2.1) -/

/-- Centered $\mathrm{ESt}$ location objective function
$\rho_{\mathrm{ESt}}(x) = \frac{\nu + 1}{2}\log\bigl(1 + \frac{x^2}{\nu(1 - \mathrm{sign}(x)
\varepsilon)^2}\bigr)$ from Section 3.2.1 (`MCOA3.tex`, lines 379–386). -/
def estLocLoss (ε ν x : ℝ) : ℝ :=
  ((ν + 1) / 2) * Real.log (1 + x ^ 2 / (ν * (1 - Real.sign x * ε) ^ 2))

/-- Unfolding identity for `estLocLoss`. -/
theorem estLocLoss_def (ε ν x : ℝ) :
    estLocLoss ε ν x = ((ν + 1) / 2) * Real.log (1 + x ^ 2 / (ν * (1 - Real.sign x * ε) ^ 2)) := by
  unfold estLocLoss; rfl

/-- Huber–Zhang–Li condition 1 (`MCOA3.tex`, line 382): $\rho_{\mathrm{ESt}}(0) = 0$. -/
@[simp, grind =]
theorem estLocLoss_zero (ε ν : ℝ) : estLocLoss ε ν 0 = 0 := by simp [estLocLoss]

/-- Symmetry of `estLocLoss 0 ν` when $\varepsilon = 0$. -/
private theorem estLocLoss_zero_neg (ν x : ℝ) : estLocLoss 0 ν (-x) = estLocLoss 0 ν x := by
  simp [estLocLoss_def]

/-- Nonnegativity of `estLocLoss ε ν x` for $\varepsilon \in (-1, 1)$ and $\nu > 0$. -/
theorem estLocLoss_nonneg {ε ν : ℝ} (hε : ε ∈ Ioo (-1) 1) (hν : 0 < ν) (x : ℝ) :
    0 ≤ estLocLoss ε ν x := by
  rw [estLocLoss_def]
  have hs_pos : 0 < 1 - Real.sign x * ε :=
    lt_of_lt_of_le (lt_min (by linarith [hε.2]) (by linarith [hε.1]))
      (min_skew_le_one_sub_sign_mul' ε x)
  exact mul_nonneg (by linarith) (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))

/-- Continuity of `estLocLoss ε ν` on $\mathbb{R}$ (including across the seam $x = 0$) for
$\varepsilon \in (-1, 1)$ and $\nu > 0$. -/
theorem continuous_estLocLoss {ε ν : ℝ} (_hε : ε ∈ Ioo (-1) 1) (hν : 0 < ν) :
    Continuous (estLocLoss ε ν) := by
  let g : ℝ → ℝ := fun x ↦ if x ≤ 0 then x / (1 + ε) else x / (1 - ε)
  have hg_cont : Continuous g := Continuous.if_le (by fun_prop) (by fun_prop)
    continuous_id continuous_const (fun x hx ↦ by simp [hx])
  have heq : estLocLoss ε ν = fun x ↦ ((ν + 1) / 2) * Real.log (1 + g x ^ 2 / ν) := by
    funext x; rw [estLocLoss_def]; congr 2
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · dsimp [g]; rw [ite_eq_left hx.le, Real.sign_of_neg hx, div_pow, div_div]; congr 2; ring
    · simp [g]
    · dsimp [g]
      rw [ite_eq_right (not_le.mpr hx), Real.sign_of_pos hx, one_mul, div_pow, div_div, mul_comm]
  rw [heq]
  have hinner : Continuous fun x : ℝ ↦ (1 : ℝ) + g x ^ 2 / ν :=
    continuous_const.add ((hg_cont.pow 2).div_const ν)
  exact continuous_const.mul (Real.continuousOn_log.comp_continuous hinner fun x ↦
    (add_pos_of_pos_of_nonneg one_pos (div_nonneg (sq_nonneg _) hν.le)).ne')

/-- Derivative of `estLocLoss ε ν` at any $x \ne 0$ equals `estScoreTheta ε ν x` (`MCOA3.tex`,
line 379). -/
theorem hasDerivAt_estLocLoss {ε ν x : ℝ} (hε : ε ∈ Ioo (-1) 1) (hν : 0 < ν) (hx : x ≠ 0) :
    HasDerivAt (estLocLoss ε ν) (estScoreTheta ε ν x) x := by
  let s := 1 - Real.sign x * ε
  have hs_pos : 0 < s := lt_of_lt_of_le (lt_min (by linarith [hε.2]) (by linarith [hε.1]))
    (min_skew_le_one_sub_sign_mul' ε x)
  let c := ν * s ^ 2; have hc_pos : 0 < c := by dsimp [c]; positivity
  have harg_pos : 0 < 1 + x ^ 2 / c := by positivity
  have hq : HasDerivAt (fun t ↦ 1 + t ^ 2 / c) (2 * x / c) x :=
    (((hasDerivAt_id x).fun_pow 2).congr_deriv (by simp) |>.div_const c).const_add (1 : ℝ)
  have heq : estLocLoss ε ν =ᶠ[nhds x] fun t ↦ ((ν + 1) / 2) * Real.log (1 + t ^ 2 / c) := by
    rcases hx.lt_or_gt with hlt | hgt
    · filter_upwards [Iio_mem_nhds hlt] with t (ht : t < 0)
      simp only [estLocLoss_def, c, s, Real.sign_of_neg ht, Real.sign_of_neg hlt]
    · filter_upwards [Ioi_mem_nhds hgt] with t (ht : 0 < t)
      simp only [estLocLoss_def, c, s, Real.sign_of_pos ht, Real.sign_of_pos hgt]
  refine (((hq.log harg_pos.ne').const_mul ((ν + 1) / 2)).congr_of_eventuallyEq heq).congr_deriv ?_
  rw [estScoreTheta_def]
  change ((ν + 1) / 2) * (2 * x / c / (1 + x ^ 2 / c)) = (ν + 1) * x / (c + x ^ 2)
  have hc_ne : c ≠ 0 := hc_pos.ne'; have harg_ne : 1 + x ^ 2 / c ≠ 0 := harg_pos.ne'
  have hden_ne : c + x ^ 2 ≠ 0 := by positivity
  field_simp

/-- Right-tail coercivity of `estLocLoss ε ν`: $\lim_{x \to +\infty} \rho_{\mathrm{ESt}}(x) =
+\infty$. -/
theorem tendsto_estLocLoss_atTop {ε ν : ℝ} (hε : ε ∈ Ioo (-1) 1) (hν : 0 < ν) :
    Tendsto (estLocLoss ε ν) atTop atTop := by
  have ha : 0 < 1 - ε := by linarith [hε.2]
  have hlog : Tendsto (fun x : ℝ ↦ Real.log (1 + x ^ 2 / (ν * (1 - ε) ^ 2))) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left atTop (1 : ℝ)
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const (by positivity)))
  refine (hlog.const_mul_atTop (by linarith : (0 : ℝ) < (ν + 1) / 2)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x (hx : 0 < x)
  rw [estLocLoss_def, Real.sign_of_pos hx, one_mul]

/-- Left-tail coercivity of `estLocLoss ε ν`: $\lim_{x \to -\infty} \rho_{\mathrm{ESt}}(x) =
+\infty$. -/
theorem tendsto_estLocLoss_atBot {ε ν : ℝ} (hε : ε ∈ Ioo (-1) 1) (hν : 0 < ν) :
    Tendsto (estLocLoss ε ν) atBot atTop := by
  have hb : 0 < 1 + ε := by linarith [hε.1]
  have hlog : Tendsto (fun x : ℝ ↦ Real.log (1 + x ^ 2 / (ν * (1 + ε) ^ 2))) atBot atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left atBot (1 : ℝ)
      (tendsto_sq_atBot'.atTop_div_const (by positivity)))
  refine (hlog.const_mul_atTop (by linarith : (0 : ℝ) < (ν + 1) / 2)).congr' ?_
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with x (hx : x < 0)
  rw [estLocLoss_def, Real.sign_of_neg hx, show (1 : ℝ) - -1 * ε = 1 + ε by ring]

private theorem log_le_four_sqrt_sqrt {y : ℝ} (hy : 1 ≤ y) : Real.log y ≤ 4 * √(√y) := by
  have hy_pos : 0 < y := by linarith
  let z := √(√y); have hz_pos : 0 < z := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hy_pos)
  have hz4 : z ^ 4 = y := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg y),
      Real.sq_sqrt hy_pos.le]
  calc Real.log y = Real.log (z ^ 4) := by rw [hz4]
    _ = 4 * Real.log z := by rw [Real.log_pow]; norm_num
    _ ≤ 4 * (z - 1) := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hz_pos) (by norm_num)
    _ ≤ 4 * z := by linarith

private theorem tendsto_half_mul_log_div_atTop {ν c : ℝ} (hν : 0 < ν) (hc : 0 < c) :
    Tendsto (fun u : ℝ ↦ ((ν + 1) / 2) * Real.log (1 + u ^ 2 / c) / u) atTop (𝓝 0) := by
  let a : ℝ := max 1 (1 / c); have ha_ge1 : 1 ≤ a := le_max_left _ _
  have ha_ge_inv : c⁻¹ ≤ a := by rw [← one_div]; exact le_max_right 1 (1 / c)
  have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one ha_ge1
  let C : ℝ := ((ν + 1) / 2) * (4 * √(√(2 * a)))
  have hlim : Tendsto (fun u : ℝ ↦ C * (√u)⁻¹) atTop (𝓝 (C * 0)) :=
    tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_id))
  rw [mul_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with u (hu : 0 < u)
    exact div_nonneg (mul_nonneg (by linarith)
      (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))) hu.le
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with u (hu : 1 ≤ u)
    have hu_pos : 0 < u := by linarith
    have harg1 : 1 ≤ 1 + u ^ 2 / c := le_add_of_nonneg_right (by positivity)
    have harg_le : 1 + u ^ 2 / c ≤ (2 * a) * u ^ 2 := by
      have h1u : 1 ≤ a * u ^ 2 := by nlinarith [show 1 ≤ u ^ 2 by nlinarith]
      have hcu : u ^ 2 / c ≤ a * u ^ 2 := by
        rw [div_eq_mul_inv, mul_comm]; exact mul_le_mul_of_nonneg_right ha_ge_inv (sq_nonneg u)
      linarith
    have hsqrt1 : √(1 + u ^ 2 / c) ≤ √(2 * a) * u := by
      calc √(1 + u ^ 2 / c) ≤ √((2 * a) * u ^ 2) := Real.sqrt_le_sqrt harg_le
        _ = √(2 * a) * u := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hu_pos.le]
    have hsqrt2 : √(√(1 + u ^ 2 / c)) ≤ √(√(2 * a)) * √u :=
      (Real.sqrt_le_sqrt hsqrt1).trans_eq (Real.sqrt_mul (Real.sqrt_nonneg _) _)
    have hlog_le : Real.log (1 + u ^ 2 / c) ≤ 4 * √(√(2 * a)) * √u := by
      calc Real.log (1 + u ^ 2 / c) ≤ 4 * √(√(1 + u ^ 2 / c)) := log_le_four_sqrt_sqrt harg1
        _ ≤ 4 * (√(√(2 * a)) * √u) := mul_le_mul_of_nonneg_left hsqrt2 (by norm_num)
        _ = 4 * √(√(2 * a)) * √u := by ring
    have hdiv_sqrt : √u / u = (√u)⁻¹ :=
      div_eq_of_eq_mul hu_pos.ne'
        ((inv_mul_eq_iff_eq_mul₀ (Real.sqrt_pos.mpr hu_pos).ne').mpr
          (Real.mul_self_sqrt hu_pos.le).symm).symm
    dsimp [C]
    calc ((ν + 1) / 2) * Real.log (1 + u ^ 2 / c) / u
        ≤ ((ν + 1) / 2) * (4 * √(√(2 * a)) * √u) / u :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_le (by linarith)) hu_pos.le
      _ = ((ν + 1) / 2) * (4 * √(√(2 * a))) * (√u)⁻¹ := by rw [← hdiv_sqrt]; ring

/-- Right-tail sublinearity of `estLocLoss ε ν`: $\lim_{x \to +\infty} \rho_{\mathrm{ESt}}(x) / |x|
= 0$. -/
theorem tendsto_estLocLoss_div_abs_atTop {ε ν : ℝ} (hε : ε ∈ Ioo (-1) 1) (hν : 0 < ν) :
    Tendsto (fun x ↦ estLocLoss ε ν x / |x|) atTop (𝓝 0) := by
  have ha : 0 < 1 - ε := by linarith [hε.2]
  refine (tendsto_half_mul_log_div_atTop hν (by positivity : 0 < ν * (1 - ε) ^ 2)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x (hx : 0 < x)
  rw [estLocLoss_def, Real.sign_of_pos hx, one_mul, abs_of_pos hx]

/-- Left-tail sublinearity of `estLocLoss ε ν`: $\lim_{x \to -\infty} \rho_{\mathrm{ESt}}(x) / |x|
= 0$. -/
theorem tendsto_estLocLoss_div_abs_atBot {ε ν : ℝ} (hε : ε ∈ Ioo (-1) 1) (hν : 0 < ν) :
    Tendsto (fun x ↦ estLocLoss ε ν x / |x|) atBot (𝓝 0) := by
  have hb : 0 < 1 + ε := by linarith [hε.1]
  refine ((tendsto_half_mul_log_div_atTop hν (by positivity : 0 < ν * (1 + ε) ^ 2)).comp
    Filter.tendsto_neg_atBot_atTop).congr' ?_
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with x (hx : x < 0)
  dsimp only [Function.comp_apply]
  rw [estLocLoss_def, Real.sign_of_neg hx, abs_of_neg hx, neg_sq,
    show (1 : ℝ) - -1 * ε = 1 + ε by ring]

/-- Verification of all three Huber–Zhang–Li sublinear coercive loss conditions (1)–(3) for
`estLocLoss ε ν` (`MCOA3.tex`, lines 381–384). -/
theorem hasHuberZhangLiLoss_estLocLoss {ε ν : ℝ} (hε : ε ∈ Ioo (-1) 1) (hν : 0 < ν) :
    HasHuberZhangLiLoss (estLocLoss ε ν) :=
  hasHuberZhangLiLoss_iff_atTop_atBot.mpr
    ⟨estLocLoss_zero ε ν, tendsto_estLocLoss_atTop hε hν, tendsto_estLocLoss_atBot hε hν,
      tendsto_estLocLoss_div_abs_atTop hε hν, tendsto_estLocLoss_div_abs_atBot hε hν⟩

/-- Huber–Zhang–Li condition 2 (`MCOA3.tex`, line 383): $\lim_{|x| \to \infty}
\rho_{\mathrm{ESt}}(x) = +\infty$. -/
theorem tendsto_estLocLoss_cocompact {ε ν : ℝ} (hε : ε ∈ Ioo (-1) 1) (hν : 0 < ν) :
    Tendsto (estLocLoss ε ν) (Filter.cocompact ℝ) atTop :=
  (hasHuberZhangLiLoss_estLocLoss hε hν).2.1

/-- Huber–Zhang–Li condition 3 (`MCOA3.tex`, line 384): $\lim_{|x| \to \infty}
\rho_{\mathrm{ESt}}(x) / |x| = 0$. -/
theorem tendsto_estLocLoss_div_abs_cocompact {ε ν : ℝ} (hε : ε ∈ Ioo (-1) 1) (hν : 0 < ν) :
    Tendsto (fun x ↦ estLocLoss ε ν x / |x|) (Filter.cocompact ℝ) (𝓝 0) :=
  (hasHuberZhangLiLoss_estLocLoss hε hν).2.2

/-- Derivative of $\psi_\theta(x)$ on $(0, \infty)$ (`MCOA3.tex`, line 385):
$\psi_\theta'(x) = \frac{(\nu + 1)[\nu(1 - \varepsilon)^2 + x^2] - 2x^2(\nu + 1)}
{[\nu(1 - \varepsilon)^2 + x^2]^2}$. -/
theorem hasDerivAt_estScoreTheta_of_pos {ε ν x : ℝ} (hε : ε ∈ Ioo (-1) 1) (hν : 0 < ν)
    (hx : 0 < x) :
    HasDerivAt (estScoreTheta ε ν)
      (((ν + 1) * (ν * (1 - ε) ^ 2 + x ^ 2) - 2 * x ^ 2 * (ν + 1)) /
        (ν * (1 - ε) ^ 2 + x ^ 2) ^ 2) x := by
  have ha : 0 < 1 - ε := by linarith [hε.2]
  have hden_ne : ν * (1 - ε) ^ 2 + x ^ 2 ≠ 0 := by positivity
  have hnum : HasDerivAt (fun t : ℝ ↦ (ν + 1) * t) (ν + 1) x := by
    simpa using (hasDerivAt_id x).const_mul (ν + 1)
  have hden : HasDerivAt (fun t : ℝ ↦ ν * (1 - ε) ^ 2 + t ^ 2) (2 * x) x :=
    (((hasDerivAt_id x).fun_pow 2).congr_deriv (by simp)).const_add (ν * (1 - ε) ^ 2)
  have heq : estScoreTheta ε ν =ᶠ[nhds x] fun t ↦ (ν + 1) * t / (ν * (1 - ε) ^ 2 + t ^ 2) := by
    filter_upwards [Ioi_mem_nhds hx] with t (ht : 0 < t); exact estScoreTheta_of_pos ht
  refine ((hnum.div hden hden_ne).congr_of_eventuallyEq heq).congr_deriv (by ring)

/-- Derivative of $\psi_\theta(x)$ on $(-\infty, 0)$ (`MCOA3.tex`, line 385):
$\psi_\theta'(x) = \frac{(\nu + 1)[\nu(1 + \varepsilon)^2 + x^2] - 2x^2(\nu + 1)}
{[\nu(1 + \varepsilon)^2 + x^2]^2}$. -/
theorem hasDerivAt_estScoreTheta_of_neg {ε ν x : ℝ} (hε : ε ∈ Ioo (-1) 1) (hν : 0 < ν)
    (hx : x < 0) :
    HasDerivAt (estScoreTheta ε ν)
      (((ν + 1) * (ν * (1 + ε) ^ 2 + x ^ 2) - 2 * x ^ 2 * (ν + 1)) /
        (ν * (1 + ε) ^ 2 + x ^ 2) ^ 2) x := by
  have hb : 0 < 1 + ε := by linarith [hε.1]
  have hden_ne : ν * (1 + ε) ^ 2 + x ^ 2 ≠ 0 := by positivity
  have hnum : HasDerivAt (fun t : ℝ ↦ (ν + 1) * t) (ν + 1) x := by
    simpa using (hasDerivAt_id x).const_mul (ν + 1)
  have hden : HasDerivAt (fun t : ℝ ↦ ν * (1 + ε) ^ 2 + t ^ 2) (2 * x) x :=
    (((hasDerivAt_id x).fun_pow 2).congr_deriv (by simp)).const_add (ν * (1 + ε) ^ 2)
  have heq : estScoreTheta ε ν =ᶠ[nhds x] fun t ↦ (ν + 1) * t / (ν * (1 + ε) ^ 2 + t ^ 2) := by
    filter_upwards [Iio_mem_nhds hx] with t (ht : t < 0); exact estScoreTheta_of_neg ht
  refine ((hnum.div hden hden_ne).congr_of_eventuallyEq heq).congr_deriv (by ring)

private theorem rational_score_le_of_mul_le {ν c x y : ℝ} (hν : 0 < ν) (hc : 0 < c)
    (hxy : x ≤ y) (hmul : x * y ≤ c) :
    (ν + 1) * x / (c + x ^ 2) ≤ (ν + 1) * y / (c + y ^ 2) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hdiff : (ν + 1) * y * (c + x ^ 2) - (ν + 1) * x * (c + y ^ 2) =
      (ν + 1) * (y - x) * (c - x * y) := by ring
  linarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ ν + 1) (sub_nonneg.mpr hxy))
    (sub_nonneg.mpr hmul)]

private theorem rational_score_ge_of_mul_ge {ν c x y : ℝ} (hν : 0 < ν) (hc : 0 < c)
    (hxy : x ≤ y) (hmul : c ≤ x * y) :
    (ν + 1) * y / (c + y ^ 2) ≤ (ν + 1) * x / (c + x ^ 2) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hdiff : (ν + 1) * x * (c + y ^ 2) - (ν + 1) * y * (c + x ^ 2) =
      (ν + 1) * (y - x) * (x * y - c) := by ring
  linarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ ν + 1) (sub_nonneg.mpr hxy))
    (sub_nonneg.mpr hmul)]

/-- `estScoreTheta ε ν` is nondecreasing on $(0, \sqrt{\nu}(1 - \varepsilon)]$ (`MCOA3.tex`,
line 385). -/
theorem monotoneOn_estScoreTheta_Ioc_pos {ε ν : ℝ} (hε : ε ∈ Ioo (-1) 1) (hν : 0 < ν) :
    MonotoneOn (estScoreTheta ε ν) (Set.Ioc 0 (√ν * (1 - ε))) := by
  intro x hx y hy hxy; have ha : 0 < 1 - ε := by linarith [hε.2]
  rw [estScoreTheta_of_pos hx.1, estScoreTheta_of_pos hy.1]
  refine rational_score_le_of_mul_le hν (by positivity) hxy ?_
  calc x * y ≤ (√ν * (1 - ε)) * (√ν * (1 - ε)) := mul_le_mul hx.2 hy.2 hy.1.le (by positivity)
    _ = (√ν) ^ 2 * (1 - ε) ^ 2 := by ring
    _ = ν * (1 - ε) ^ 2 := by rw [Real.sq_sqrt hν.le]

/-- `estScoreTheta ε ν` is nonincreasing on $(\sqrt{\nu}(1 - \varepsilon), \infty)$ (`MCOA3.tex`,
line 385). -/
theorem antitoneOn_estScoreTheta_Ioi_pos {ε ν : ℝ} (hε : ε ∈ Ioo (-1) 1) (hν : 0 < ν) :
    AntitoneOn (estScoreTheta ε ν) (Set.Ioi (√ν * (1 - ε))) := by
  intro x hx y hy hxy; have ha : 0 < 1 - ε := by linarith [hε.2]
  have hx0_pos : 0 < √ν * (1 - ε) := by positivity
  rw [estScoreTheta_of_pos (lt_trans hx0_pos hx), estScoreTheta_of_pos (lt_trans hx0_pos hy)]
  refine rational_score_ge_of_mul_ge hν (by positivity) hxy ?_
  calc ν * (1 - ε) ^ 2 = (√ν) ^ 2 * (1 - ε) ^ 2 := by rw [Real.sq_sqrt hν.le]
    _ = (√ν * (1 - ε)) * (√ν * (1 - ε)) := by ring
    _ ≤ x * y := mul_le_mul hx.le hy.le hx0_pos.le (lt_trans hx0_pos hx).le

/-- Huber–Zhang–Li condition 4 (`MCOA3.tex`, line 385): `estScoreTheta ε ν` is redescending on
$(0, \infty)$ with turning point $x_0 = \sqrt{\nu}(1 - \varepsilon) > 0$. -/
theorem isRedescendingOnPos_estScoreTheta {ε ν : ℝ} (hε : ε ∈ Ioo (-1) 1) (hν : 0 < ν) :
    IsRedescendingOnPos (estScoreTheta ε ν) :=
  ⟨√ν * (1 - ε), mul_pos (Real.sqrt_pos.mpr hν) (by linarith [hε.2]),
    monotoneOn_estScoreTheta_Ioc_pos hε hν, antitoneOn_estScoreTheta_Ioi_pos hε hν⟩

/-- On the negative half-line, `estScoreTheta ε ν` is nonincreasing on
$(-\infty, -\sqrt{\nu}(1 + \varepsilon))$ (`MCOA3.tex`, line 385). -/
theorem antitoneOn_estScoreTheta_Iio_neg {ε ν : ℝ} (hε : ε ∈ Ioo (-1) 1) (hν : 0 < ν) :
    AntitoneOn (estScoreTheta ε ν) (Set.Iio (-(√ν * (1 + ε)))) := by
  intro x hx y hy hxy; have hb : 0 < 1 + ε := by linarith [hε.1]
  have hx0_pos : 0 < √ν * (1 + ε) := by positivity
  rw [estScoreTheta_of_neg (lt_trans hx (neg_lt_zero.mpr hx0_pos)),
    estScoreTheta_of_neg (lt_trans hy (neg_lt_zero.mpr hx0_pos))]
  refine rational_score_ge_of_mul_ge hν (by positivity) hxy ?_
  calc ν * (1 + ε) ^ 2 = (√ν) ^ 2 * (1 + ε) ^ 2 := by rw [Real.sq_sqrt hν.le]
    _ = (√ν * (1 + ε)) * (√ν * (1 + ε)) := by ring
    _ ≤ (-x) * (-y) :=
      mul_le_mul (by linarith [hx.out]) (by linarith [hy.out]) hx0_pos.le (by linarith [hy.out])
    _ = x * y := by ring

/-- On the negative half-line, `estScoreTheta ε ν` is nondecreasing on
$[-\sqrt{\nu}(1 + \varepsilon), 0)$ (`MCOA3.tex`, line 385, which mistakenly states "decreases").
-/
theorem monotoneOn_estScoreTheta_Ico_neg {ε ν : ℝ} (hε : ε ∈ Ioo (-1) 1) (hν : 0 < ν) :
    MonotoneOn (estScoreTheta ε ν) (Set.Ico (-(√ν * (1 + ε))) 0) := by
  intro x hx y hy hxy; have hb : 0 < 1 + ε := by linarith [hε.1]
  have hx0_pos : 0 < √ν * (1 + ε) := by positivity
  rw [estScoreTheta_of_neg hx.2, estScoreTheta_of_neg hy.2]
  refine rational_score_le_of_mul_le hν (by positivity) hxy ?_
  calc x * y = (-x) * (-y) := by ring
    _ ≤ (√ν * (1 + ε)) * (√ν * (1 + ε)) :=
      mul_le_mul (by linarith [hx.1]) (by linarith [hy.1]) (by linarith [hy.2]) hx0_pos.le
    _ = (√ν) ^ 2 * (1 + ε) ^ 2 := by ring
    _ = ν * (1 + ε) ^ 2 := by rw [Real.sq_sqrt hν.le]

/-- Counterexample to line 385 of `MCOA3.tex` ("It decreases on the interval
`-\sqrt{\nu}(1 + \varepsilon) ≤ x < 0`"): for every `ε ∈ (-1, 1)` and `ν > 0`, `estScoreTheta ε ν`
strictly increases from `x₁ = -√ν(1 + ε)` to `x₂ = -√ν(1 + ε) / 2` (and concretely at
`ε = 0, ν = 1`: `estScoreTheta 0 1 (-1) = -1 < -4 / 5 = estScoreTheta 0 1 (-1 / 2)`). -/
theorem counterexample_est_loc_score_neg_interval_increasing :
    (∀ {ε ν : ℝ}, ε ∈ Ioo (-1) 1 → 0 < ν →
      let x₁ := -(√ν * (1 + ε));
      let x₂ := -(√ν * (1 + ε)) / 2;
      -(√ν * (1 + ε)) ≤ x₁ ∧ x₁ < x₂ ∧ x₂ < 0 ∧
        estScoreTheta ε ν x₁ < estScoreTheta ε ν x₂) ∧
    (estScoreTheta 0 1 (-1) = -1 ∧ estScoreTheta 0 1 (-1 / 2) = -4 / 5 ∧
      (-1 : ℝ) < -4 / 5) := by
  refine ⟨fun {ε ν} hε hν ↦ ?_, ?_⟩
  · intro x₁ x₂
    have hb : 0 < 1 + ε := by linarith [hε.1]
    have hx_pos : 0 < √ν * (1 + ε) := by positivity
    have hx₁_neg : x₁ < 0 := by dsimp [x₁]; linarith
    have hx₂_neg : x₂ < 0 := by dsimp [x₂]; linarith
    refine ⟨le_rfl, by dsimp [x₁, x₂]; linarith, hx₂_neg, ?_⟩
    rw [estScoreTheta_of_neg hx₁_neg, estScoreTheta_of_neg hx₂_neg]
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hsqν : (√ν) ^ 2 = ν := Real.sq_sqrt hν.le
    dsimp [x₁, x₂]
    have hdiff :
        (ν + 1) * (-(√ν * (1 + ε)) / 2) * (ν * (1 + ε) ^ 2 + (-(√ν * (1 + ε))) ^ 2) -
          (ν + 1) * (-(√ν * (1 + ε))) *
            (ν * (1 + ε) ^ 2 + (-(√ν * (1 + ε)) / 2) ^ 2) =
        (1 / 4 : ℝ) * (ν + 1) * (√ν * (1 + ε)) * (ν * (1 + ε) ^ 2) := by
      calc _ = (ν + 1) * (√ν * (1 + ε)) *
            (-(1 / 2 : ℝ) * (ν * (1 + ε) ^ 2 + (√ν) ^ 2 * (1 + ε) ^ 2) +
              (ν * (1 + ε) ^ 2 + (1 / 4 : ℝ) * (√ν) ^ 2 * (1 + ε) ^ 2)) := by ring
        _ = (1 / 4 : ℝ) * (ν + 1) * (√ν * (1 + ε)) * (ν * (1 + ε) ^ 2) := by
            rw [hsqν]; ring
    have hpos : 0 < (1 / 4 : ℝ) * (ν + 1) * (√ν * (1 + ε)) * (ν * (1 + ε) ^ 2) := by positivity
    linarith
  · rw [estScoreTheta_of_neg (by norm_num : (-1 : ℝ) < 0),
      estScoreTheta_of_neg (by norm_num : (-1 / 2 : ℝ) < 0)]
    norm_num

private theorem estLocLoss_log_bounds {ε ν : ℝ} (hε : ε ∈ Ioo (-1) 1) (hν : 0 < ν) (u : ℝ) :
    ((ν + 1) / 2) * Real.log (1 + u ^ 2 / (ν * (max (1 - ε) (1 + ε)) ^ 2)) ≤ estLocLoss ε ν u ∧
      estLocLoss ε ν u ≤
        ((ν + 1) / 2) * Real.log (1 + u ^ 2 / (ν * (min (1 - ε) (1 + ε)) ^ 2)) := by
  let smin := min (1 - ε) (1 + ε); let smax := max (1 - ε) (1 + ε)
  have hsmin_pos : 0 < smin := lt_min (by linarith [hε.2]) (by linarith [hε.1])
  have hs_ge : smin ≤ 1 - Real.sign u * ε := min_skew_le_one_sub_sign_mul' ε u
  have hs_le : 1 - Real.sign u * ε ≤ smax := one_sub_sign_mul_le_max_skew' ε u
  have hs_pos : 0 < 1 - Real.sign u * ε := lt_of_lt_of_le hsmin_pos hs_ge
  have hden_ge : ν * smin ^ 2 ≤ ν * (1 - Real.sign u * ε) ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsmin_pos.le hs_ge 2) hν.le
  have hden_le : ν * (1 - Real.sign u * ε) ^ 2 ≤ ν * smax ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs_pos.le hs_le 2) hν.le
  rw [estLocLoss_def]
  refine ⟨mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_) (by linarith),
    mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_) (by linarith)⟩
  · linarith [div_le_div_of_nonneg_left (sq_nonneg u)
      (by positivity : 0 < ν * (1 - Real.sign u * ε) ^ 2) hden_le]
  · linarith [div_le_div_of_nonneg_left (sq_nonneg u) (by positivity : 0 < ν * smin ^ 2) hden_ge]

private theorem estLocLoss_sub_translate_le {ε ν : ℝ} (hε : ε ∈ Ioo (-1) 1) (hν : 0 < ν)
    (a θ : ℝ) :
    let cmin := ν * (min (1 - ε) (1 + ε)) ^ 2; let cmax := ν * (max (1 - ε) (1 + ε)) ^ 2
    estLocLoss ε ν a - estLocLoss ε ν (a - θ) ≤
      ((ν + 1) / 2) * Real.log (2 * (cmax / cmin) * (1 + θ ^ 2 / cmin)) := by
  intro cmin cmax
  have hsmin_pos : 0 < min (1 - ε) (1 + ε) := lt_min (by linarith [hε.2]) (by linarith [hε.1])
  have hcmin_pos : 0 < cmin := by dsimp [cmin]; positivity
  have hcmin_le_cmax : cmin ≤ cmax :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsmin_pos.le min_le_max 2) hν.le
  have hb_a := (estLocLoss_log_bounds hε hν a).2
  have hb_sub := (estLocLoss_log_bounds hε hν (a - θ)).1
  have h1 : 0 < 1 + (a - θ) ^ 2 / cmax := by positivity
  have h2 : 0 < 2 * (cmax / cmin) * (1 + θ ^ 2 / cmin) :=
    have hr_pos : 0 < cmax / cmin := div_pos (lt_of_lt_of_le hcmin_pos hcmin_le_cmax) hcmin_pos
    by positivity
  have hprod : 1 + a ^ 2 / cmin ≤
      (1 + (a - θ) ^ 2 / cmax) * (2 * (cmax / cmin) * (1 + θ ^ 2 / cmin)) := by
    have ha_sq : a ^ 2 ≤ 2 * (a - θ) ^ 2 + 2 * θ ^ 2 := by nlinarith [sq_nonneg (a - 2 * θ)]
    have h_step1 : 1 + a ^ 2 / cmin ≤ 2 * (1 + (a - θ) ^ 2 / cmin) * (1 + θ ^ 2 / cmin) := by
      have hdiv := div_le_div_of_nonneg_right ha_sq hcmin_pos.le
      rw [add_div, mul_div_assoc, mul_div_assoc] at hdiv
      linarith [show 0 ≤ ((a - θ) ^ 2 / cmin) * (θ ^ 2 / cmin) by positivity]
    have h_step2 : 1 + (a - θ) ^ 2 / cmin ≤ (cmax / cmin) * (1 + (a - θ) ^ 2 / cmax) := by
      have hcmin_ne : cmin ≠ 0 := hcmin_pos.ne'
      have hcmax_ne : cmax ≠ 0 := (lt_of_lt_of_le hcmin_pos hcmin_le_cmax).ne'
      have hratio : 1 ≤ cmax / cmin := (one_le_div hcmin_pos).mpr hcmin_le_cmax
      have hterm : (a - θ) ^ 2 / cmin = (cmax / cmin) * ((a - θ) ^ 2 / cmax) := by field_simp
      linarith
    calc 1 + a ^ 2 / cmin ≤ 2 * (1 + (a - θ) ^ 2 / cmin) * (1 + θ ^ 2 / cmin) := h_step1
      _ ≤ 2 * ((cmax / cmin) * (1 + (a - θ) ^ 2 / cmax)) * (1 + θ ^ 2 / cmin) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_step2 zero_le_two) (by positivity)
      _ = (1 + (a - θ) ^ 2 / cmax) * (2 * (cmax / cmin) * (1 + θ ^ 2 / cmin)) := by ring
  have hlog : Real.log (1 + a ^ 2 / cmin) ≤
      Real.log (1 + (a - θ) ^ 2 / cmax) + Real.log (2 * (cmax / cmin) * (1 + θ ^ 2 / cmin)) := by
    rw [← Real.log_mul h1.ne' h2.ne']; exact Real.log_le_log (by positivity) hprod
  have hhalf : 0 < (ν + 1) / 2 := by linarith
  nlinarith

private theorem quot_sq_lt_of_lin_lt {ν s₁ s₂ A B u v : ℝ} (hν : 0 < ν) (hs₁ : 0 < s₁)
    (hs₂ : 0 < s₂) (hA : 0 ≤ A) (hu : |u| ≤ A) (hv : B ≤ |v|) (hlin : A * s₁ < B * s₂) :
    u ^ 2 / (ν * s₂ ^ 2) < v ^ 2 / (ν * s₁ ^ 2) := by
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have hB : 0 < B := pos_of_mul_pos_left (lt_of_le_of_lt (mul_nonneg hA hs₁.le) hlin) hs₂.le
  have hsq1 : u ^ 2 ≤ A ^ 2 := by rw [← sq_abs u]; exact pow_le_pow_left₀ (abs_nonneg u) hu 2
  have hsq2 : B ^ 2 ≤ v ^ 2 := by rw [← sq_abs v]; exact pow_le_pow_left₀ hB.le hv 2
  have hsq3 : (A * s₁) ^ 2 < (B * s₂) ^ 2 :=
    pow_lt_pow_left₀ hlin (mul_nonneg hA hs₁.le) (by norm_num)
  have hmul1 : u ^ 2 * (ν * s₁ ^ 2) ≤ (A * s₁) ^ 2 * ν := by
    nlinarith [mul_le_mul_of_nonneg_right hsq1 (by positivity : 0 ≤ ν * s₁ ^ 2)]
  have hmul2 : (B * s₂) ^ 2 * ν ≤ v ^ 2 * (ν * s₂ ^ 2) := by
    nlinarith [mul_le_mul_of_nonneg_right hsq2 (by positivity : 0 ≤ ν * s₂ ^ 2)]
  linarith only [hmul1, hmul2, mul_lt_mul_of_pos_right hsq3 hν]

private theorem log_pow_lt_of_bound {D A B E : ℝ} {m : ℕ} (hA : 1 < A) (hB : 0 < B) (hE : 0 < E)
    (hBA : B ≤ D * A) (hKA : D ^ m * E < A) :
    (m : ℝ) * Real.log B + Real.log E < ((m + 1 : ℕ) : ℝ) * Real.log A := by
  have hA_pos : 0 < A := by linarith
  have hlt : B ^ m * E < A ^ (m + 1) := by
    calc B ^ m * E ≤ (D * A) ^ m * E :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hB.le hBA m) hE.le
      _ = A ^ m * (D ^ m * E) := by rw [mul_pow]; ring
      _ < A ^ m * A := mul_lt_mul_of_pos_left hKA (pow_pos hA_pos m)
      _ = A ^ (m + 1) := by ring
  have hlog := Real.log_lt_log (by positivity) hlt
  rw [Real.log_mul (pow_pos hB m).ne' hE.ne', Real.log_pow, Real.log_pow] at hlog; linarith

/-- Non-breakdown below the threshold $m < (n + 1) / 2$ for the $\mathrm{ESt}$ location
$M$-estimator (`MCOA3.tex`, Corollary 3.5). -/
theorem not_locationMBreaksAt_estLocLoss {ε ν : ℝ} (hε : ε ∈ Ioo (-1) 1) (hν : 0 < ν)
    {n m : ℕ} (hm : m < (n + 1) / 2) (x : Fin n → ℝ) :
    ¬ LocationMBreaksAt (estLocLoss ε ν) x m := by
  have hm_maj : 2 * m + 1 ≤ n := by omega
  have hhalf : 0 < (ν + 1) / 2 := by linarith
  have hsmin_pos : 0 < min (1 - ε) (1 + ε) := lt_min (by linarith [hε.2]) (by linarith [hε.1])
  let cmin := ν * (min (1 - ε) (1 + ε)) ^ 2; let cmax := ν * (max (1 - ε) (1 + ε)) ^ 2
  have hcmin_pos : 0 < cmin := by dsimp [cmin]; positivity
  have hcmax_pos : 0 < cmax := mul_pos hν (sq_pos_of_pos (lt_of_lt_of_le hsmin_pos min_le_max))
  have hcmin_le_cmax : cmin ≤ cmax :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsmin_pos.le min_le_max 2) hν.le
  have hratio : 1 ≤ cmax / cmin := (one_le_div hcmin_pos).mpr hcmin_le_cmax
  let Mx := ∑ i : Fin n, |x i|; let B0 := ∑ i : Fin n, estLocLoss ε ν (x i)
  have hMx_nonneg : 0 ≤ Mx := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  have hB0_nonneg : 0 ≤ B0 := Finset.sum_nonneg fun i _ ↦ estLocLoss_nonneg hε hν _
  let D := 2 * (cmax / cmin) ^ 2 * (1 + Mx) ^ 2
  let K := cmax * D ^ m * Real.exp (2 * B0 / (ν + 1))
  have hK_nonneg : 0 ≤ K := by dsimp [K, D]; positivity
  refine not_locationMBreaksAt_of_uniform_coercive
    ⟨Mx + K + 2, by linarith only [hMx_nonneg, hK_nonneg], fun x' hx' θ hθ ↦ ?_⟩
  let C : Finset (Fin n) := Finset.univ.filter fun i ↦ x' i ≠ x i
  let U : Finset (Fin n) := Finset.univ \ C
  have hUC_sum : U.card + C.card = n := by
    simpa [U] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ C)
  have hU_card : m + 1 ≤ U.card := by have : C.card ≤ m := hx'; omega
  have habs_sub_ge : K + 2 ≤ |θ| - Mx := by linarith only [hθ]
  have habs_sub_ge2 : 2 ≤ |θ| - Mx := by linarith only [habs_sub_ge, hK_nonneg]
  let A := 1 + (|θ| - Mx) ^ 2 / cmax
  have hA_gt1 : 1 < A :=
    lt_add_of_pos_right 1 (div_pos (sq_pos_of_pos (by linarith only [habs_sub_ge2])) hcmax_pos)
  have hU_mem : ∀ i ∈ U, x' i = x i := fun i hi ↦ by simpa [U, C] using hi
  have hU_term : ∀ i ∈ U, ((ν + 1) / 2) * Real.log A ≤ estLocLoss ε ν (x' i - θ) := by
    intro i hi; rw [hU_mem i hi]; dsimp [A]
    have hxi_le : |x i| ≤ Mx :=
      Finset.single_le_sum (fun j _ ↦ abs_nonneg (x j)) (Finset.mem_univ i)
    have hdist : |θ| - Mx ≤ |x i - θ| := by
      have htri : |θ| ≤ |x i| + |x i - θ| := by
        rw [show |θ| = |x i - (x i - θ)| by congr 1; ring]; exact abs_sub (x i) (x i - θ)
      linarith only [htri, hxi_le]
    have hsq : (|θ| - Mx) ^ 2 ≤ (x i - θ) ^ 2 := by
      rw [← sq_abs (x i - θ)]; exact pow_le_pow_left₀ (by linarith only [habs_sub_ge2]) hdist 2
    have hlb := (estLocLoss_log_bounds hε hν (x i - θ)).1
    have harg_le : 1 + (|θ| - Mx) ^ 2 / cmax ≤ 1 + (x i - θ) ^ 2 / cmax := by
      linarith only [div_le_div_of_nonneg_right hsq hcmax_pos.le]
    have hlog_mono := Real.log_le_log (by positivity : 0 < 1 + (|θ| - Mx) ^ 2 / cmax) harg_le
    dsimp [cmax] at hlog_mono ⊢; nlinarith only [hlb, hlog_mono, hhalf]
  have hC_term : ∀ i ∈ C,
      -(((ν + 1) / 2) * Real.log (2 * (cmax / cmin) * (1 + θ ^ 2 / cmin))) ≤
        estLocLoss ε ν (x' i - θ) - estLocLoss ε ν (x' i) := fun i _ ↦ by
    have htr := estLocLoss_sub_translate_le hε hν (x' i) θ; dsimp only at htr; linarith only [htr]
  have hsum_split : sampleLocationLoss (estLocLoss ε ν) x' θ -
      sampleLocationLoss (estLocLoss ε ν) x' 0 =
      (∑ i ∈ U, (estLocLoss ε ν (x' i - θ) - estLocLoss ε ν (x' i))) +
        ∑ i ∈ C, (estLocLoss ε ν (x' i - θ) - estLocLoss ε ν (x' i)) := by
    simp only [sampleLocationLoss_apply, sub_zero, ← Finset.sum_sub_distrib]
    exact (Finset.sum_sdiff (Finset.subset_univ C)).symm
  have hU_sum : (U.card : ℝ) * (((ν + 1) / 2) * Real.log A) ≤
      ∑ i ∈ U, estLocLoss ε ν (x' i - θ) := by
    simpa [nsmul_eq_mul] using Finset.card_nsmul_le_sum U _ _ hU_term
  have hU_init : ∑ i ∈ U, estLocLoss ε ν (x' i) ≤ B0 := by
    rw [Finset.sum_congr rfl fun i hi ↦ by rw [hU_mem i hi]]
    exact Finset.sum_le_univ_sum_of_nonneg fun i ↦ estLocLoss_nonneg hε hν (x i)
  have hC_sum : (C.card : ℝ) * (-(((ν + 1) / 2) *
      Real.log (2 * (cmax / cmin) * (1 + θ ^ 2 / cmin)))) ≤
      ∑ i ∈ C, (estLocLoss ε ν (x' i - θ) - estLocLoss ε ν (x' i)) := by
    simpa [nsmul_eq_mul] using Finset.card_nsmul_le_sum C _ _ hC_term
  have hU_mono := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hU_card)
    (mul_nonneg hhalf.le (Real.log_nonneg hA_gt1.le))
  have hC_mono : (m : ℝ) * (-(((ν + 1) / 2) * Real.log (2 * (cmax / cmin) * (1 + θ ^ 2 / cmin)))) ≤
      (C.card : ℝ) * (-(((ν + 1) / 2) * Real.log (2 * (cmax / cmin) * (1 + θ ^ 2 / cmin)))) := by
    have hlogC := mul_nonneg hhalf.le (Real.log_nonneg (by
      nlinarith only [hratio, show 0 ≤ θ ^ 2 / cmin by positivity] :
        1 ≤ 2 * (cmax / cmin) * (1 + θ ^ 2 / cmin)))
    nlinarith only [show (C.card : ℝ) ≤ m from Nat.cast_le.mpr hx', hlogC]
  have h_base_le : 2 * (cmax / cmin) * (1 + θ ^ 2 / cmin) ≤ D * A := by
    have hθ_le : |θ| ≤ (1 + Mx) * (|θ| - Mx) := by nlinarith only [habs_sub_ge2, hMx_nonneg]
    have hθ_sq : θ ^ 2 ≤ (1 + Mx) ^ 2 * (|θ| - Mx) ^ 2 := by
      rw [← sq_abs θ]; nlinarith only [hθ_le, abs_nonneg θ, habs_sub_ge2, hMx_nonneg]
    have hcmin_ne : cmin ≠ 0 := hcmin_pos.ne'; have hcmax_ne : cmax ≠ 0 := hcmax_pos.ne'
    have h1 : 1 + θ ^ 2 / cmin ≤ (cmax / cmin) * (1 + Mx) ^ 2 * A := by
      dsimp [A]; have hdiv := div_le_div_of_nonneg_right hθ_sq hcmin_pos.le
      have heq : (cmax / cmin) * (1 + Mx) ^ 2 * (1 + (|θ| - Mx) ^ 2 / cmax) =
          (cmax / cmin) * (1 + Mx) ^ 2 + (1 + Mx) ^ 2 * (|θ| - Mx) ^ 2 / cmin := by field_simp
      linarith only [hdiv, heq,
        show 1 ≤ (cmax / cmin) * (1 + Mx) ^ 2 by nlinarith only [hratio, hMx_nonneg]]
    calc 2 * (cmax / cmin) * (1 + θ ^ 2 / cmin)
        ≤ 2 * (cmax / cmin) * ((cmax / cmin) * (1 + Mx) ^ 2 * A) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = D * A := by dsimp [D]; ring
  have hK_lt_A : D ^ m * Real.exp (2 * B0 / (ν + 1)) < A := by
    have hsub_sq : |θ| - Mx ≤ (|θ| - Mx) ^ 2 := by nlinarith only [habs_sub_ge2]
    have hK_lt : cmax * (D ^ m * Real.exp (2 * B0 / (ν + 1))) < (|θ| - Mx) ^ 2 := by
      dsimp [K] at habs_sub_ge; linarith only [habs_sub_ge, hsub_sq]
    dsimp [A]; linarith only [(lt_div_iff₀' hcmax_pos).mpr hK_lt]
  have hlog_strict := log_pow_lt_of_bound hA_gt1 (by positivity) (Real.exp_pos _) h_base_le hK_lt_A
  rw [Real.log_exp] at hlog_strict
  have hdiff_pos : 0 < ((m + 1 : ℕ) : ℝ) * (((ν + 1) / 2) * Real.log A) - B0 +
      (m : ℝ) * (-(((ν + 1) / 2) * Real.log (2 * (cmax / cmin) * (1 + θ ^ 2 / cmin)))) := by
    have hν1_ne : ν + 1 ≠ 0 := by linarith only [hν]
    have heq1 : ((ν + 1) / 2) * (2 * B0 / (ν + 1)) = B0 := by field_simp
    linarith only [mul_lt_mul_of_pos_left hlog_strict hhalf, heq1]
  have hU_lb : ((m + 1 : ℕ) : ℝ) * (((ν + 1) / 2) * Real.log A) - B0 ≤
      ∑ i ∈ U, (estLocLoss ε ν (x' i - θ) - estLocLoss ε ν (x' i)) := by
    rw [Finset.sum_sub_distrib]; linarith only [hU_mono, hU_sum, hU_init]
  linarith only [hsum_split, hU_lb, hC_mono.trans hC_sum, hdiff_pos]

private theorem estLocLoss_neg_skew_neg (ε ν u : ℝ) :
    estLocLoss (-ε) ν (-u) = estLocLoss ε ν u := by
  rw [estLocLoss_def, estLocLoss_def, Real.sign_neg, neg_sq]; congr 2; ring

private theorem estLocLoss_zero_skew (ν u : ℝ) :
    estLocLoss 0 ν u = ((ν + 1) / 2) * Real.log (1 + u ^ 2 / ν) := by
  simp [estLocLoss_def]

private theorem locationMBreaksAt_estLocLoss_of_nonneg_skew {ε ν : ℝ} (hε : ε ∈ Ioo (-1) 1)
    (hε0 : 0 ≤ ε) (hν : 0 < ν) {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ) :
    LocationMBreaksAt (estLocLoss ε ν) x ((n + 1) / 2) := by
  let k : ℕ := (n + 1) / 2; have hhalf : 0 < (ν + 1) / 2 := by linarith
  have hk_ge1 : 1 ≤ k := by dsimp [k]; omega
  have hk_le_n : k ≤ n := by dsimp [k]; omega
  have hnk_le_k : n - k ≤ k := by dsimp [k]; omega
  obtain ⟨S, -, hS_card⟩ :=
    Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n))) (by simpa using hk_le_n)
  let U : Finset (Fin n) := Finset.univ \ S
  have hU_card : U.card = n - k := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
    simp only [Finset.card_univ, Fintype.card_fin, hS_card] at h1; dsimp [U]; omega
  let Mx := ∑ i : Fin n, |x i|; have hMx_nonneg : 0 ≤ Mx := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hMx_le (i : Fin n) : |x i| ≤ Mx :=
    Finset.single_le_sum (fun j _ ↦ abs_nonneg (x j)) (Finset.mem_univ i)
  by_cases heven0 : ε = 0 ∧ n - k = k
  · rcases heven0 with ⟨rfl, hnk_eq⟩
    let σ : U ≃ S := (Finset.equivFinOfCardEq (hU_card.trans hnk_eq)).trans
      (Finset.equivFinOfCardEq hS_card).symm
    intro R hR; let y : ℝ := 2 * R + 2 * Mx + 1
    let x' : Fin n → ℝ := fun i ↦ if hi : i ∈ S then y - x (σ.symm ⟨i, hi⟩) else x i
    have hx'_corrupt : CorruptAtMost k x x' := by
      rw [corruptAtMost_iff, ← hS_card]; refine Finset.card_le_card fun i hi ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      dsimp only [x'] at hi; by_contra hnot; exact hi (dite_eq_right hnot)
    have hsymm_loss (θ : ℝ) : sampleLocationLoss (estLocLoss 0 ν) x' (y - θ) =
        sampleLocationLoss (estLocLoss 0 ν) x' θ := by
      simp only [sampleLocationLoss_apply]
      rw [← Finset.sum_sdiff (Finset.subset_univ S), ← Finset.sum_sdiff (Finset.subset_univ S)]
      have hbij : ∀ (P Q : Finset (Fin n)) (e : P ≃ Q),
          (∀ i (hi : i ∈ P), x' i - (y - θ) = -(x' (e ⟨i, hi⟩).1 - θ)) →
          ∑ i ∈ P, estLocLoss 0 ν (x' i - (y - θ)) = ∑ j ∈ Q, estLocLoss 0 ν (x' j - θ) := by
        intro P Q e he
        refine Finset.sum_bij (fun i hi ↦ (e ⟨i, hi⟩).1) (fun i hi ↦ (e ⟨i, hi⟩).2)
          (fun i₁ hi₁ i₂ hi₂ h ↦ Subtype.mk.inj (e.injective (Subtype.ext h)))
          (fun j hj ↦ ⟨(e.symm ⟨j, hj⟩).1, (e.symm ⟨j, hj⟩).2, by simp⟩)
          (fun i hi ↦ by rw [he i hi, estLocLoss_zero_neg])
      have hU_eq := hbij U S σ fun i hi ↦ by
        have hxi : x' i = x i := dite_eq_right (Finset.mem_sdiff.mp hi).2
        have hσj : x' (σ ⟨i, hi⟩).1 = y - x (σ.symm (σ ⟨i, hi⟩)).1 := dite_eq_left (σ ⟨i, hi⟩).2
        rw [hxi, hσj, Equiv.symm_apply_apply]; ring
      have hS_eq := hbij S U σ.symm fun j hj ↦ by
        have hxi : x' (σ.symm ⟨j, hj⟩).1 = x (σ.symm ⟨j, hj⟩).1 :=
          dite_eq_right (Finset.mem_sdiff.mp (σ.symm ⟨j, hj⟩).2).2
        have hxj : x' j = y - x (σ.symm ⟨j, hj⟩).1 := dite_eq_left hj
        rw [hxi, hxj]; ring
      change (∑ i ∈ U, _) + (∑ j ∈ S, _) = (∑ i ∈ U, _) + (∑ j ∈ S, _); rw [hU_eq, hS_eq, add_comm]
    obtain ⟨θ_hat, hmin⟩ := exists_isMinOn_sampleLocationLoss (by omega : 0 < n)
      (continuous_estLocLoss hε hν) (tendsto_estLocLoss_atTop hε hν)
      (tendsto_estLocLoss_atBot hε hν) (estLocLoss_nonneg hε hν) x'
    by_cases hgt : R < |θ_hat|
    · exact ⟨x', hx'_corrupt, θ_hat, hmin, hgt⟩
    · push Not at hgt
      refine ⟨x', hx'_corrupt, y - θ_hat, fun θ hθ ↦ by rw [hsymm_loss]; exact hmin hθ, ?_⟩
      have hsub := abs_sub_abs_le_abs_sub y θ_hat
      rw [abs_of_pos (by dsimp [y]; linarith only [hR, hMx_nonneg] : 0 < y)] at hsub
      dsimp [y] at hsub; linarith only [hsub, hgt, hMx_nonneg]
  · refine locationMBreaksAt_of_witness_lt_inf_Icc (by omega : 0 < n)
      (continuous_estLocLoss hε hν) (estLocLoss_nonneg hε hν) (tendsto_estLocLoss_atTop hε hν)
      (tendsto_estLocLoss_atBot hε hν) fun R hR ↦ ?_
    have hcorrupt_of (y : ℝ) : CorruptAtMost k x (fun i ↦ if i ∈ S then y else x i) := by
      rw [corruptAtMost_iff, ← hS_card]; refine Finset.card_le_card fun i hi ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      by_contra hnot; exact hi (ite_eq_right hnot)
    have hloss_y (y : ℝ) :
        sampleLocationLoss (estLocLoss ε ν) (fun i ↦ if i ∈ S then y else x i) y =
          ∑ i ∈ U, estLocLoss ε ν (x i - y) := by
      rw [sampleLocationLoss_apply, ← Finset.sum_sdiff (Finset.subset_univ S)]
      have hS_zero : ∑ i ∈ S, estLocLoss ε ν ((if i ∈ S then y else x i) - y) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by rw [ite_eq_left hi, sub_self, estLocLoss_zero]
      rw [hS_zero, add_zero]
      exact Finset.sum_congr rfl fun i hi ↦ by rw [ite_eq_right (Finset.mem_sdiff.mp hi).2]
    have hloss_θ (y θ : ℝ) : (k : ℝ) * estLocLoss ε ν (y - θ) ≤
        sampleLocationLoss (estLocLoss ε ν) (fun i ↦ if i ∈ S then y else x i) θ := by
      rw [sampleLocationLoss_apply, ← Finset.sum_sdiff (Finset.subset_univ S)]
      have hU_nn : 0 ≤ ∑ i ∈ Finset.univ \ S, estLocLoss ε ν ((if i ∈ S then y else x i) - θ) :=
        Finset.sum_nonneg fun i _ ↦ estLocLoss_nonneg hε hν _
      have hS_eq : ∑ i ∈ S, estLocLoss ε ν ((if i ∈ S then y else x i) - θ) =
          (k : ℝ) * estLocLoss ε ν (y - θ) := by
        rw [Finset.sum_congr rfl fun i hi ↦ by rw [ite_eq_left hi], Finset.sum_const, hS_card,
          nsmul_eq_mul]
      linarith only [hU_nn, hS_eq]
    rcases hε0.eq_or_lt with hε_zero | hε_pos
    · have hnk_lt : n - k < k := by
        by_contra hge; exact heven0 ⟨hε_zero.symm, Nat.le_antisymm hnk_le_k (not_lt.mp hge)⟩
      rcases U.eq_empty_or_nonempty with hU_emp | hU_ne
      · let y : ℝ := R + 1
        refine ⟨fun i ↦ if i ∈ S then y else x i, hcorrupt_of y, y, fun θ hθ ↦ ?_⟩
        rw [hloss_y, hU_emp, Finset.sum_empty]
        have hρ_pos : 0 < estLocLoss ε ν (y - θ) := by
          rw [← hε_zero, estLocLoss_zero_skew]
          exact mul_pos hhalf (Real.log_pos (lt_add_of_pos_right 1
            (div_pos (sq_pos_of_ne_zero (by dsimp [y]; linarith only [hθ.2])) hν)))
        linarith only [hloss_θ y θ, mul_pos (Nat.cast_pos.mpr hk_ge1) hρ_pos]
      · let r : ℕ := n - k
        have hr_ge1 : 1 ≤ r := by dsimp [r]; rw [← hU_card]; exact Finset.card_pos.mpr hU_ne
        let y : ℝ := 2 * R + Mx + ν * (4 ^ r) + 2
        refine ⟨fun i ↦ if i ∈ S then y else x i, hcorrupt_of y, y, fun θ hθ ↦ ?_⟩
        have hy_θ : y - R ≤ y - θ := by linarith only [hθ.2]
        have h4r_nonneg : 0 ≤ ν * (4 ^ r) := by positivity
        have hyR_ge2 : 2 ≤ y - R := by dsimp [y]; linarith only [hR, hMx_nonneg, h4r_nonneg]
        have hyR_pos : 0 < y - R := by linarith only [hyR_ge2]
        have hρ_lb : ((ν + 1) / 2) * Real.log (1 + (y - R) ^ 2 / ν) ≤ estLocLoss ε ν (y - θ) := by
          rw [← hε_zero, estLocLoss_zero_skew]
          refine mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_) hhalf.le
          exact add_le_add le_rfl
            (div_le_div_of_nonneg_right (by nlinarith only [hy_θ, hyR_pos]) hν.le)
        have hρ_ub : ∀ i ∈ U, estLocLoss ε ν (x i - y) ≤
            ((ν + 1) / 2) * Real.log (1 + (y + Mx) ^ 2 / ν) := by
          intro i _; have hxi_abs := abs_le.mp (hMx_le i)
          rw [← hε_zero, estLocLoss_zero_skew]
          refine mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_) hhalf.le
          have hy_nonneg : 0 ≤ y - Mx := by dsimp [y]; linarith only [hR, h4r_nonneg]
          exact add_le_add le_rfl
            (div_le_div_of_nonneg_right (by nlinarith only [hxi_abs.1, hxi_abs.2, hy_nonneg])
              hν.le)
        let A : ℝ := 1 + (y - R) ^ 2 / ν
        have hA_gt1 : 1 < A := by dsimp [A]; linarith only [show 0 < (y - R) ^ 2 / ν by positivity]
        have hB_le : 1 + (y + Mx) ^ 2 / ν ≤ 4 * A := by
          have hyMx_le : y + Mx ≤ 2 * (y - R) := by dsimp [y]; linarith only [h4r_nonneg]
          have hsq : (y + Mx) ^ 2 ≤ 4 * (y - R) ^ 2 := by
            nlinarith only [hyMx_le, hyR_pos, hMx_nonneg, hR, h4r_nonneg]
          have hdiv := div_le_div_of_nonneg_right hsq hν.le
          rw [mul_div_assoc] at hdiv; dsimp [A]; linarith only [hdiv]
        have h4r_lt_A : (4 : ℝ) ^ r * 1 < A := by
          have hlin : y - R ≤ (y - R) ^ 2 := by nlinarith only [hyR_ge2]
          have hgt : ν * (4 ^ r) < y - R := by dsimp [y]; linarith only [hR, hMx_nonneg]
          have hdiv2 := div_le_div_of_nonneg_right hlin hν.le
          dsimp [A]; linarith only [(lt_div_iff₀' hν).mpr hgt, hdiv2]
        have hlog_lt := log_pow_lt_of_bound hA_gt1 (by positivity) zero_lt_one hB_le h4r_lt_A
        rw [Real.log_one, add_zero] at hlog_lt
        have hsum_ub : ∑ i ∈ U, estLocLoss ε ν (x i - y) ≤
            (r : ℝ) * (((ν + 1) / 2) * Real.log (1 + (y + Mx) ^ 2 / ν)) := by
          have h := Finset.sum_le_card_nsmul U _ _ hρ_ub; rwa [hU_card, nsmul_eq_mul] at h
        have hlogA_nonneg := mul_nonneg hhalf.le (Real.log_nonneg hA_gt1.le)
        have hcast_k : ((r + 1 : ℕ) : ℝ) ≤ k := Nat.cast_le.mpr hnk_lt
        nlinarith only
          [hloss_y y, hloss_θ y θ, hsum_ub, hlog_lt, hhalf, hρ_lb, hlogA_nonneg, hcast_k]
    · have ha : 0 < 1 - ε := by linarith [hε.2]
      have hb : 0 < 1 + ε := by linarith [hε.1]
      let y : ℝ := max (R + Mx + 2) ((R * (1 + ε) + Mx * (1 - ε)) / (2 * ε) + 1)
      refine ⟨fun i ↦ if i ∈ S then y else x i, hcorrupt_of y, y, fun θ hθ ↦ ?_⟩
      have hy_ge1 : R + Mx + 2 ≤ y := le_max_left _ _
      have hy_ge2 : (R * (1 + ε) + Mx * (1 - ε)) / (2 * ε) + 1 ≤ y := le_max_right _ _
      have hy_θ : y - R ≤ y - θ := by linarith only [hθ.2]
      have hy_θ_pos : 0 < y - θ := by linarith only [hy_θ, hy_ge1, hMx_nonneg]
      have hρ_θ_pos : 0 < estLocLoss ε ν (y - θ) := by
        rw [estLocLoss_def, Real.sign_of_pos hy_θ_pos, one_mul]
        exact mul_pos hhalf (Real.log_pos (lt_add_of_pos_right 1
          (div_pos (sq_pos_of_ne_zero hy_θ_pos.ne') (by positivity))))
      have hterm_lt : ∀ i ∈ U, estLocLoss ε ν (x i - y) < estLocLoss ε ν (y - θ) := by
        intro i _; have hxi_abs := abs_le.mp (hMx_le i)
        have hxi_y_neg : x i - y < 0 := by linarith only [hxi_abs.2, hy_ge1, hR]
        rw [estLocLoss_def, estLocLoss_def, Real.sign_of_neg hxi_y_neg,
          Real.sign_of_pos hy_θ_pos, one_mul, show (1 : ℝ) - -1 * ε = 1 + ε by ring]
        refine mul_lt_mul_of_pos_left (Real.log_lt_log (by positivity) ?_) hhalf
        have hlin : (y + Mx) * (1 - ε) < (y - R) * (1 + ε) := by
          have hmul := (div_lt_iff₀ (by linarith only [hε_pos] : 0 < 2 * ε)).mp
            (by linarith only [hy_ge2] : (R * (1 + ε) + Mx * (1 - ε)) / (2 * ε) < y)
          linarith only [hmul]
        have hquot := quot_sq_lt_of_lin_lt hν ha hb (by linarith only [hy_ge1, hR, hMx_nonneg])
          (by rw [abs_of_neg hxi_y_neg]; linarith only [hxi_abs.1])
          (by rw [abs_of_pos hy_θ_pos]; linarith only [hy_θ]) hlin
        linarith only [hquot]
      have hU_sum_lt : ∑ i ∈ U, estLocLoss ε ν (x i - y) < (k : ℝ) * estLocLoss ε ν (y - θ) := by
        rcases U.eq_empty_or_nonempty with hU_emp | hU_ne
        · rw [hU_emp, Finset.sum_empty]; exact mul_pos (Nat.cast_pos.mpr hk_ge1) hρ_θ_pos
        · have h1 := Finset.sum_lt_sum_of_nonempty hU_ne hterm_lt
          rw [Finset.sum_const, hU_card, nsmul_eq_mul] at h1
          have hcast : ((n - k : ℕ) : ℝ) ≤ k := Nat.cast_le.mpr hnk_le_k
          nlinarith only [h1, hcast, hρ_θ_pos]
      linarith only [hloss_y y, hloss_θ y θ, hU_sum_lt]

/-- Breakdown occurs at $k = (n + 1) / 2$ for the $\mathrm{ESt}$ location $M$-estimator for all
$1 \le n$, $\varepsilon \in (-1, 1)$, and $\nu > 0$ (`MCOA3.tex`, Corollary 3.5). -/
theorem locationMBreaksAt_estLocLoss {ε ν : ℝ} (hε : ε ∈ Ioo (-1) 1) (hν : 0 < ν)
    {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ) :
    LocationMBreaksAt (estLocLoss ε ν) x ((n + 1) / 2) := by
  rcases le_total 0 ε with hε0 | hε0
  · exact locationMBreaksAt_estLocLoss_of_nonneg_skew hε hε0 hν hn x
  · have hε_neg : -ε ∈ Ioo (-1) 1 := ⟨by linarith [hε.2], by linarith [hε.1]⟩
    intro R hR
    obtain ⟨x', hx'_corrupt, θ_hat, hmin, hgt⟩ :=
      locationMBreaksAt_estLocLoss_of_nonneg_skew hε_neg (by linarith) hν hn (fun i ↦ -x i) R hR
    refine ⟨fun i ↦ -x' i, ?_, -θ_hat, fun θ _ ↦ ?_, by simpa using hgt⟩
    · rw [corruptAtMost_iff] at hx'_corrupt ⊢; convert hx'_corrupt using 2; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact not_congr (neg_eq_iff_eq_neg (a := x' i) (b := x i))
    · have hmin' := hmin (a := -θ) trivial
      simp only [Set.mem_ofPred_eq, sampleLocationLoss_apply] at hmin' ⊢
      have hsum_eq : ∀ t : ℝ, (∑ i : Fin n, estLocLoss ε ν (-x' i - t)) =
          ∑ i : Fin n, estLocLoss (-ε) ν (x' i - (-t)) := fun t ↦
        Finset.sum_congr rfl fun i _ ↦ by rw [← estLocLoss_neg_skew_neg]; congr 1; ring
      change ∑ i : Fin n, estLocLoss ε ν (-x' i - (-θ_hat)) ≤
        ∑ i : Fin n, estLocLoss ε ν (-x' i - θ)
      rw [hsum_eq (-θ_hat), hsum_eq θ]; simpa only [neg_neg] using hmin'

/-- Corollary 3.5, exact breakdown count: for any sample of size $n \ge 1$,
$m^*(x) = \lfloor (n + 1) / 2 \rfloor = \lceil n / 2 \rceil$. -/
theorem sampleBreakdownCount_estLocLoss {ε ν : ℝ} (hε : ε ∈ Ioo (-1) 1) (hν : 0 < ν)
    {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ) :
    sampleBreakdownCount (estLocLoss ε ν) x = (n + 1) / 2 :=
  sampleBreakdownCount_eq_of_not_breaks_of_breaks
    (fun _ hm ↦ not_locationMBreaksAt_estLocLoss hε hν hm x)
    (locationMBreaksAt_estLocLoss hε hν hn x)

/-- Corollary 3.5, exact finite-sample replacement breakdown point:
$\varepsilon^*(x) = \lceil n / 2 \rceil / n$ (which equals $1/2$ for even $n$ and $(n + 1)/(2n)$ for
odd $n$). -/
theorem sampleBreakdownPoint_estLocLoss {ε ν : ℝ} (hε : ε ∈ Ioo (-1) 1) (hν : 0 < ν)
    {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ) :
    sampleBreakdownPoint (estLocLoss ε ν) x = (((n + 1) / 2 : ℕ) : ℝ) / (n : ℝ) := by
  rw [sampleBreakdownPoint_def, sampleBreakdownCount_estLocLoss hε hν hn x]

/-- For even sample sizes $n \ge 2$, the $\mathrm{ESt}$ location replacement breakdown point is
identically $1/2$. -/
theorem sampleBreakdownPoint_estLocLoss_even {ε ν : ℝ} (hε : ε ∈ Ioo (-1) 1) (hν : 0 < ν)
    {n : ℕ} (hn : 1 ≤ n) (heven : Even n) (x : Fin n → ℝ) :
    sampleBreakdownPoint (estLocLoss ε ν) x = 1 / 2 := by
  rw [sampleBreakdownPoint_estLocLoss hε hν hn x]; rcases heven with ⟨k, rfl⟩
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [show (k + k + 1) / 2 = k by omega]; push_cast; field_simp; ring

/-- For odd sample sizes $n = 2k + 1$, the $\mathrm{ESt}$ location replacement breakdown point is
$(n + 1)/(2n)$. -/
theorem sampleBreakdownPoint_estLocLoss_odd {ε ν : ℝ} (hε : ε ∈ Ioo (-1) 1) (hν : 0 < ν)
    {n : ℕ} (hodd : Odd n) (x : Fin n → ℝ) :
    sampleBreakdownPoint (estLocLoss ε ν) x = ((n : ℝ) + 1) / (2 * (n : ℝ)) := by
  rcases hodd with ⟨k, rfl⟩; rw [sampleBreakdownPoint_estLocLoss hε hν (by omega) x]
  have hn_ne : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [show (2 * k + 1 + 1) / 2 = k + 1 by omega]; push_cast; field_simp; ring

end Papers.arxiv_1707_05857
