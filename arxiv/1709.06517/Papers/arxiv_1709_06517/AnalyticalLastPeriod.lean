module

public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_1709_06517.VasicekAndBondModel
public import TauCeti.Probability.Finance.BlackScholes.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Analytical Last-Period Pricing Formula for Unified Two-Factor Corporate Bonds

Formalizes the closed-form analytical pricing formula on the final coupon interval
$(T_{N-1}, T_N)$ in Section 2 (Equations (2.5)–(2.7) and Remark 1) of Hyong-chol O,
Jong-Chol Kim, and Il-Gwang Jon, *"Numerical analysis for a unified 2 factor model of
structural and reduced form types for corporate bonds with fixed discrete coupon"*
(`arXiv:1709.06517v2`).

## Main declarations

* `Papers.arxiv_1709_06517.effectiveInstantaneousVar`: instantaneous two-factor log-ratio
  variance $\sigma^2(u) = S_V^2 + 2\rho S_V S_r \tilde{B}(u, T_N) + S_r^2 \tilde{B}(u, T_N)^2$.
* `Papers.arxiv_1709_06517.effectiveIntegratedVar`: cumulative variance
  $\int_t^\tau \sigma^2(u)\,du$.
* `Papers.arxiv_1709_06517.dPlusTwoFactor`, `Papers.arxiv_1709_06517.dMinusTwoFactor`:
  standardized distance-to-default arguments $d^\pm(x, t, \tau)$ in Equation (2.7) and their
  exact identification with `TauCeti.BlackScholes.dPlus` and `TauCeti.BlackScholes.dMinus`.
* `Papers.arxiv_1709_06517.stdNormalCDF`: standard normal cumulative distribution function
  $N_1(z) = \Phi(z)$ on `ProbabilityTheory.gaussianReal 0 1`.
* `Papers.arxiv_1709_06517.lastPeriodReducedPrice`,
  `Papers.arxiv_1709_06517.lastPeriodBondPrice`: reduced pricing function $u_{N-1}(x, t)$ in
  Equation (2.6) and last-period corporate bond price $B_{N-1}(V, r, t)$ in Equation (2.5),
  together with the pure structural limit ($\lambda_{N-1} = 0$, Agliardi [1]), the one-factor
  constant-rate reduction ($S_r = 0$, $a_1 = a_2 r$, Remark 1), and strict positivity.

## Source correspondence

* Equation (2.5) (Section 2, line 180): `lastPeriodBondPrice`, `lastPeriodBondPrice_self`,
  `lastPeriodBondPrice_structural_limit`, `lastPeriodBondPrice_const_rate_oneFactor`,
  `lastPeriodBondPrice_pos`.
* Equation (2.6) (Section 2, lines 183–192): `lastPeriodReducedPrice`,
  `lastPeriodReducedPrice_self`, `lastPeriodReducedPrice_structural_limit`,
  `lastPeriodReducedPrice_oneFactor_variance`, `lastPeriodReducedPrice_pos`.
* Equation (2.7) (Section 2, lines 194–202): `effectiveInstantaneousVar`,
  `effectiveIntegratedVar`, `dPlusTwoFactor`, `dMinusTwoFactor`, `stdNormalCDF`,
  `dPlusTwoFactor_eq_blackScholes_dPlus`, `dMinusTwoFactor_eq_blackScholes_dMinus`.
* Remark 1 (Section 2, line 174): `lastPeriodReducedPrice_structural_limit`,
  `lastPeriodBondPrice_structural_limit`, `lastPeriodReducedPrice_oneFactor_variance`,
  `lastPeriodBondPrice_const_rate_oneFactor`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set

namespace Papers.arxiv_1709_06517

/-! ### Effective two-factor variance (Equation (2.7)) -/

/-- Instantaneous variance $\sigma^2(u) = S_V^2 + 2\rho S_V S_r \tilde{B}(u, T_N) +
S_r^2 \tilde{B}^2(u, T_N)$ of the discounted firm value $V / Z(r, t; T_N)$ (Section 2,
line 201). -/
def effectiveInstantaneousVar (SV Sr ρ a₂ u TN : ℝ) : ℝ :=
  SV ^ 2 + 2 * ρ * SV * Sr * vasicekB a₂ u TN + Sr ^ 2 * vasicekB a₂ u TN ^ 2

/-- Unfolding lemma for `effectiveInstantaneousVar`. -/
theorem effectiveInstantaneousVar_def (SV Sr ρ a₂ u TN : ℝ) :
    effectiveInstantaneousVar SV Sr ρ a₂ u TN =
      SV ^ 2 + 2 * ρ * SV * Sr * vasicekB a₂ u TN + Sr ^ 2 * vasicekB a₂ u TN ^ 2 :=
  rfl

/-- For correlation $|\rho| \le 1$, the instantaneous variance $\sigma^2(u)$ is nonnegative. -/
theorem effectiveInstantaneousVar_nonneg (SV Sr : ℝ) {ρ : ℝ} (hρ : |ρ| ≤ 1)
    (a₂ u TN : ℝ) :
    0 ≤ effectiveInstantaneousVar SV Sr ρ a₂ u TN := by
  rw [abs_le] at hρ
  have hρ2 : ρ ^ 2 ≤ 1 := by nlinarith
  have hid : effectiveInstantaneousVar SV Sr ρ a₂ u TN =
      (SV + ρ * Sr * vasicekB a₂ u TN) ^ 2 +
        (1 - ρ ^ 2) * (Sr * vasicekB a₂ u TN) ^ 2 := by
    rw [effectiveInstantaneousVar_def]
    ring
  rw [hid]
  exact add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr hρ2) (sq_nonneg _))

/-- For $|\rho| < 1$ and $S_V \ne 0$, the instantaneous variance $\sigma^2(u)$ is strictly
positive. -/
theorem effectiveInstantaneousVar_pos {SV : ℝ} (hSV : SV ≠ 0) (Sr : ℝ) {ρ : ℝ}
    (hρ : |ρ| < 1) (a₂ u TN : ℝ) :
    0 < effectiveInstantaneousVar SV Sr ρ a₂ u TN := by
  rw [abs_lt] at hρ
  have hρ2 : ρ ^ 2 < 1 := by nlinarith
  have hid : effectiveInstantaneousVar SV Sr ρ a₂ u TN =
      (SV + ρ * Sr * vasicekB a₂ u TN) ^ 2 +
        (1 - ρ ^ 2) * (Sr * vasicekB a₂ u TN) ^ 2 := by
    rw [effectiveInstantaneousVar_def]
    ring
  rw [hid]
  by_cases hB : Sr * vasicekB a₂ u TN = 0
  · have hB' : ρ * Sr * vasicekB a₂ u TN = 0 := by linear_combination ρ * hB
    rw [hB, hB', add_zero]
    linarith [sq_pos_of_ne_zero hSV]
  · have h2 : 0 < (1 - ρ ^ 2) * (Sr * vasicekB a₂ u TN) ^ 2 :=
      mul_pos (sub_pos.mpr hρ2) (sq_pos_of_ne_zero hB)
    linarith [sq_nonneg (SV + ρ * Sr * vasicekB a₂ u TN)]

/-- In the one-factor constant-rate specialization ($S_r = 0$, Remark 1), the instantaneous
variance reduces to $S_V^2$. -/
@[simp]
theorem effectiveInstantaneousVar_oneFactor (SV ρ a₂ u TN : ℝ) :
    effectiveInstantaneousVar SV 0 ρ a₂ u TN = SV ^ 2 := by
  simp [effectiveInstantaneousVar_def]

/-- Continuity of the instantaneous variance $u \mapsto \sigma^2(u)$. -/
private theorem continuous_effectiveInstantaneousVar (SV Sr ρ a₂ TN : ℝ) :
    Continuous fun u ↦ effectiveInstantaneousVar SV Sr ρ a₂ u TN := by
  have hB : Continuous fun u ↦ vasicekB a₂ u TN := by
    simp only [vasicekB_def]
    fun_prop
  simp only [effectiveInstantaneousVar_def]
  fun_prop

/-- Cumulative variance $\int_t^\tau \sigma^2(u)\,du$ over $[t, \tau]$ entering Equation (2.7). -/
def effectiveIntegratedVar (SV Sr ρ a₂ t τ TN : ℝ) : ℝ :=
  ∫ u in t..τ, effectiveInstantaneousVar SV Sr ρ a₂ u TN

/-- Unfolding lemma for `effectiveIntegratedVar`. -/
theorem effectiveIntegratedVar_def (SV Sr ρ a₂ t τ TN : ℝ) :
    effectiveIntegratedVar SV Sr ρ a₂ t τ TN =
      ∫ u in t..τ, effectiveInstantaneousVar SV Sr ρ a₂ u TN :=
  rfl

/-- At zero horizon $\tau = t$, the cumulative variance vanishes. -/
@[simp]
theorem effectiveIntegratedVar_self (SV Sr ρ a₂ t TN : ℝ) :
    effectiveIntegratedVar SV Sr ρ a₂ t t TN = 0 := by
  simp [effectiveIntegratedVar_def]

/-- For $t \le \tau$ and $|\rho| \le 1$, the cumulative variance is nonnegative. -/
theorem effectiveIntegratedVar_nonneg (SV Sr : ℝ) {ρ : ℝ} (hρ : |ρ| ≤ 1)
    (a₂ : ℝ) {t τ : ℝ} (htτ : t ≤ τ) (TN : ℝ) :
    0 ≤ effectiveIntegratedVar SV Sr ρ a₂ t τ TN := by
  rw [effectiveIntegratedVar_def]
  exact intervalIntegral.integral_nonneg htτ fun u _ ↦
    effectiveInstantaneousVar_nonneg SV Sr hρ a₂ u TN

/-- For $t < \tau$, $|\rho| < 1$, and $S_V \ne 0$, the cumulative variance is strictly
positive. -/
theorem effectiveIntegratedVar_pos {SV : ℝ} (hSV : SV ≠ 0) (Sr : ℝ) {ρ : ℝ}
    (hρ : |ρ| < 1) (a₂ : ℝ) {t τ : ℝ} (htτ : t < τ) (TN : ℝ) :
    0 < effectiveIntegratedVar SV Sr ρ a₂ t τ TN := by
  rw [effectiveIntegratedVar_def]
  refine intervalIntegral.integral_pos htτ
    (continuous_effectiveInstantaneousVar SV Sr ρ a₂ TN).continuousOn
    (fun u _ ↦ (effectiveInstantaneousVar_pos hSV Sr hρ a₂ u TN).le) ?_
  exact ⟨t, left_mem_Icc.mpr htτ.le, effectiveInstantaneousVar_pos hSV Sr hρ a₂ t TN⟩

/-- In the one-factor constant-rate specialization ($S_r = 0$, Remark 1), the cumulative
variance over $[t, \tau]$ equals $S_V^2 (\tau - t)$. -/
@[simp]
theorem effectiveIntegratedVar_oneFactor (SV ρ a₂ t τ TN : ℝ) :
    effectiveIntegratedVar SV 0 ρ a₂ t τ TN = SV ^ 2 * (τ - t) := by
  simp [effectiveIntegratedVar_def, mul_comm]

/-! ### Two-factor standardized distance-to-default arguments (Equation (2.7)) -/

/-- Upper standardized distance-to-default argument $d^+(x, t, \tau)$ in Equation (2.7):
$$d^+(x, t, \tau) = \frac{\ln x - b(\tau - t) + \frac{1}{2}\int_t^\tau \sigma^2(u)\,du}
  {\sqrt{\int_t^\tau \sigma^2(u)\,du}}.$$ -/
def dPlusTwoFactor (SV Sr ρ a₂ b x t τ TN : ℝ) : ℝ :=
  let v := effectiveIntegratedVar SV Sr ρ a₂ t τ TN
  (Real.log x - b * (τ - t) + v / 2) / Real.sqrt v

/-- Unfolding lemma for `dPlusTwoFactor`. -/
theorem dPlusTwoFactor_def (SV Sr ρ a₂ b x t τ TN : ℝ) :
    dPlusTwoFactor SV Sr ρ a₂ b x t τ TN =
      (Real.log x - b * (τ - t) + effectiveIntegratedVar SV Sr ρ a₂ t τ TN / 2) /
        Real.sqrt (effectiveIntegratedVar SV Sr ρ a₂ t τ TN) :=
  rfl

/-- Lower standardized distance-to-default argument $d^-(x, t, \tau)$ in Equation (2.7):
$$d^-(x, t, \tau) = \frac{\ln x - b(\tau - t) - \frac{1}{2}\int_t^\tau \sigma^2(u)\,du}
  {\sqrt{\int_t^\tau \sigma^2(u)\,du}}.$$ -/
def dMinusTwoFactor (SV Sr ρ a₂ b x t τ TN : ℝ) : ℝ :=
  let v := effectiveIntegratedVar SV Sr ρ a₂ t τ TN
  (Real.log x - b * (τ - t) - v / 2) / Real.sqrt v

/-- Unfolding lemma for `dMinusTwoFactor`. -/
theorem dMinusTwoFactor_def (SV Sr ρ a₂ b x t τ TN : ℝ) :
    dMinusTwoFactor SV Sr ρ a₂ b x t τ TN =
      (Real.log x - b * (τ - t) - effectiveIntegratedVar SV Sr ρ a₂ t τ TN / 2) /
        Real.sqrt (effectiveIntegratedVar SV Sr ρ a₂ t τ TN) :=
  rfl

/-- When $v = \int_t^\tau \sigma^2(u)\,du > 0$, $d^+(x, t, \tau) - d^-(x, t, \tau) = \sqrt{v}$. -/
theorem dPlusTwoFactor_sub_dMinusTwoFactor {SV Sr ρ a₂ t τ TN : ℝ}
    (hv : 0 < effectiveIntegratedVar SV Sr ρ a₂ t τ TN) (b x : ℝ) :
    dPlusTwoFactor SV Sr ρ a₂ b x t τ TN - dMinusTwoFactor SV Sr ρ a₂ b x t τ TN =
      Real.sqrt (effectiveIntegratedVar SV Sr ρ a₂ t τ TN) := by
  rw [dPlusTwoFactor_def, dMinusTwoFactor_def]
  have hsqrt_ne : Real.sqrt (effectiveIntegratedVar SV Sr ρ a₂ t τ TN) ≠ 0 :=
    (Real.sqrt_pos.mpr hv).ne'
  rw [← sub_div]
  have hnum :
      (Real.log x - b * (τ - t) + effectiveIntegratedVar SV Sr ρ a₂ t τ TN / 2) -
        (Real.log x - b * (τ - t) - effectiveIntegratedVar SV Sr ρ a₂ t τ TN / 2) =
        effectiveIntegratedVar SV Sr ρ a₂ t τ TN := by
    ring
  rw [hnum, div_eq_iff hsqrt_ne, Real.mul_self_sqrt hv.le]

/-- When $v = \int_t^\tau \sigma^2(u)\,du > 0$, $d^-(x, t, \tau) = d^+(x, t, \tau) - \sqrt{v}$. -/
theorem dMinusTwoFactor_eq_dPlusTwoFactor_sub {SV Sr ρ a₂ t τ TN : ℝ}
    (hv : 0 < effectiveIntegratedVar SV Sr ρ a₂ t τ TN) (b x : ℝ) :
    dMinusTwoFactor SV Sr ρ a₂ b x t τ TN =
      dPlusTwoFactor SV Sr ρ a₂ b x t τ TN -
        Real.sqrt (effectiveIntegratedVar SV Sr ρ a₂ t τ TN) := by
  linarith [dPlusTwoFactor_sub_dMinusTwoFactor hv b x]

/-- Bridge between `dPlusTwoFactor` and `TauCeti.BlackScholes.dPlus`: for nonzero cumulative
variance $v = \int_t^\tau \sigma^2(u)\,du$, $d^+(x, t, \tau)$ equals
`TauCeti.BlackScholes.dPlus x (-b * (τ - t) / v) 1 1 v`. -/
theorem dPlusTwoFactor_eq_blackScholes_dPlus {SV Sr ρ a₂ t τ TN : ℝ}
    (hv : effectiveIntegratedVar SV Sr ρ a₂ t τ TN ≠ 0) (b x : ℝ) :
    dPlusTwoFactor SV Sr ρ a₂ b x t τ TN =
      TauCeti.BlackScholes.dPlus x (-b * (τ - t) / effectiveIntegratedVar SV Sr ρ a₂ t τ TN)
        1 1 (effectiveIntegratedVar SV Sr ρ a₂ t τ TN) := by
  rw [dPlusTwoFactor_def, TauCeti.BlackScholes.dPlus_def]
  simp only [div_one, one_pow, one_mul]
  congr 1
  field_simp [hv]
  ring

/-- Bridge between `dMinusTwoFactor` and `TauCeti.BlackScholes.dMinus`: for nonzero cumulative
variance $v = \int_t^\tau \sigma^2(u)\,du$, $d^-(x, t, \tau)$ equals
`TauCeti.BlackScholes.dMinus x (-b * (τ - t) / v) 1 1 v`. -/
theorem dMinusTwoFactor_eq_blackScholes_dMinus {SV Sr ρ a₂ t τ TN : ℝ}
    (hv : effectiveIntegratedVar SV Sr ρ a₂ t τ TN ≠ 0) (b x : ℝ) :
    dMinusTwoFactor SV Sr ρ a₂ b x t τ TN =
      TauCeti.BlackScholes.dMinus x (-b * (τ - t) / effectiveIntegratedVar SV Sr ρ a₂ t τ TN)
        1 1 (effectiveIntegratedVar SV Sr ρ a₂ t τ TN) := by
  rw [dMinusTwoFactor_def, TauCeti.BlackScholes.dMinus_eq]
  simp only [div_one, one_pow, one_mul]
  congr 1
  field_simp [hv]
  ring

/-- At zero payout rate $b = 0$, `dPlusTwoFactor` identifies unconditionally with
`TauCeti.BlackScholes.dPlus x 0 1 1 v`. -/
theorem dPlusTwoFactor_zero_drift_eq_blackScholes_dPlus (SV Sr ρ a₂ x t τ TN : ℝ) :
    dPlusTwoFactor SV Sr ρ a₂ 0 x t τ TN =
      TauCeti.BlackScholes.dPlus x 0 1 1 (effectiveIntegratedVar SV Sr ρ a₂ t τ TN) := by
  rw [dPlusTwoFactor_def, TauCeti.BlackScholes.dPlus_def]
  simp only [zero_mul, sub_zero, div_one, one_pow, zero_add, one_mul]
  ring

/-- At zero payout rate $b = 0$, `dMinusTwoFactor` identifies unconditionally with
`TauCeti.BlackScholes.dMinus x 0 1 1 v`. -/
theorem dMinusTwoFactor_zero_drift_eq_blackScholes_dMinus (SV Sr ρ a₂ x t τ TN : ℝ) :
    dMinusTwoFactor SV Sr ρ a₂ 0 x t τ TN =
      TauCeti.BlackScholes.dMinus x 0 1 1 (effectiveIntegratedVar SV Sr ρ a₂ t τ TN) := by
  rw [dMinusTwoFactor_def, TauCeti.BlackScholes.dMinus_eq]
  simp only [zero_mul, sub_zero, div_one, one_pow, one_mul]
  ring

/-- One-factor reduction ($S_r = 0$) of `dPlusTwoFactor`. -/
theorem dPlusTwoFactor_oneFactor (SV ρ a₂ b x t τ TN : ℝ) :
    dPlusTwoFactor SV 0 ρ a₂ b x t τ TN =
      (Real.log x - b * (τ - t) + SV ^ 2 * (τ - t) / 2) / Real.sqrt (SV ^ 2 * (τ - t)) := by
  simp [dPlusTwoFactor_def]

/-- One-factor reduction ($S_r = 0$) of `dMinusTwoFactor`. -/
theorem dMinusTwoFactor_oneFactor (SV ρ a₂ b x t τ TN : ℝ) :
    dMinusTwoFactor SV 0 ρ a₂ b x t τ TN =
      (Real.log x - b * (τ - t) - SV ^ 2 * (τ - t) / 2) / Real.sqrt (SV ^ 2 * (τ - t)) := by
  simp [dMinusTwoFactor_def]

/-! ### Standard normal cumulative distribution function -/

/-- Standard normal cumulative distribution function $N_1(z) = \Phi(z)$ defined via
`ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) z`. -/
def stdNormalCDF (z : ℝ) : ℝ :=
  cdf (gaussianReal 0 1) z

/-- Unfolding lemma for `stdNormalCDF`. -/
theorem stdNormalCDF_def (z : ℝ) :
    stdNormalCDF z = cdf (gaussianReal 0 1) z :=
  rfl

/-- Symmetry of the standard normal CDF: $N_1(-z) = 1 - N_1(z)$. -/
theorem stdNormalCDF_neg (z : ℝ) :
    stdNormalCDF (-z) = 1 - stdNormalCDF z :=
  TauCeti.Probability.cdf_gaussianReal_zero_one_neg z

/-- At zero, $N_1(0) = 1 / 2$. -/
@[simp]
theorem stdNormalCDF_zero : stdNormalCDF 0 = 1 / 2 :=
  TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero

/-- Nonnegativity of $N_1(z)$. -/
theorem stdNormalCDF_nonneg (z : ℝ) : 0 ≤ stdNormalCDF z :=
  cdf_nonneg _ z

/-- Strict positivity of $N_1(z)$. -/
theorem stdNormalCDF_pos (z : ℝ) : 0 < stdNormalCDF z :=
  TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero z

/-- Upper bound $N_1(z) \le 1$. -/
theorem stdNormalCDF_le_one (z : ℝ) : stdNormalCDF z ≤ 1 :=
  cdf_le_one _ z

/-- Strict upper bound $N_1(z) < 1$. -/
theorem stdNormalCDF_lt_one (z : ℝ) : stdNormalCDF z < 1 :=
  TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero z

/-! ### Last-period reduced price and bond price (Equations (2.5)–(2.6)) -/

/-- Reduced pricing function $u_{N-1}(x, t)$ on the last coupon interval $[T_{N-1}, T_N)$
(Equation (2.6)):
$$u_{N-1}(x, t) = e^{-\lambda_{N-1}(T_N - t)} \left[(F + C_N) N_1(d^-(x / (F + C_N), t, T_N))
  + \delta x e^{-b(T_N - t)} N_1(-d^+(x / (F + C_N), t, T_N))\right]$$
$$+ \lambda_{N-1}\int_t^{T_N} e^{-\lambda_{N-1}(\tau - t)} \left[(F + C_N)
  N_1(d^-(\delta x / (F + C_N), t, \tau)) + \delta x e^{-b(T_N - t)}
  N_1(-d^+(\delta x / (F + C_N), t, \tau))\right]d\tau.$$ -/
def lastPeriodReducedPrice (SV Sr ρ a₂ b lam F CN delta x t TN : ℝ) : ℝ :=
  exp (-lam * (TN - t)) *
    ((F + CN) * stdNormalCDF (dMinusTwoFactor SV Sr ρ a₂ b (x / (F + CN)) t TN TN) +
      delta * x * exp (-b * (TN - t)) *
        stdNormalCDF (-dPlusTwoFactor SV Sr ρ a₂ b (x / (F + CN)) t TN TN)) +
  lam * ∫ τ in t..TN, exp (-lam * (τ - t)) *
    ((F + CN) * stdNormalCDF (dMinusTwoFactor SV Sr ρ a₂ b (delta * x / (F + CN)) t τ TN) +
      delta * x * exp (-b * (TN - t)) *
        stdNormalCDF (-dPlusTwoFactor SV Sr ρ a₂ b (delta * x / (F + CN)) t τ TN))

/-- Unfolding lemma for `lastPeriodReducedPrice`. -/
theorem lastPeriodReducedPrice_def (SV Sr ρ a₂ b lam F CN delta x t TN : ℝ) :
    lastPeriodReducedPrice SV Sr ρ a₂ b lam F CN delta x t TN =
      exp (-lam * (TN - t)) *
        ((F + CN) * stdNormalCDF (dMinusTwoFactor SV Sr ρ a₂ b (x / (F + CN)) t TN TN) +
          delta * x * exp (-b * (TN - t)) *
            stdNormalCDF (-dPlusTwoFactor SV Sr ρ a₂ b (x / (F + CN)) t TN TN)) +
      lam * ∫ τ in t..TN, exp (-lam * (τ - t)) *
        ((F + CN) * stdNormalCDF (dMinusTwoFactor SV Sr ρ a₂ b (delta * x / (F + CN)) t τ TN) +
          delta * x * exp (-b * (TN - t)) *
            stdNormalCDF (-dPlusTwoFactor SV Sr ρ a₂ b (delta * x / (F + CN)) t τ TN)) :=
  rfl

/-- Last-period corporate bond price $B_{N-1}(V, r, t) = Z(r, t; T_N) \cdot
u_{N-1}(V / Z(r, t; T_N), t)$ on $(T_{N-1}, T_N)$ (Equation (2.5)). -/
def lastPeriodBondPrice (a₁ a₂ SV Sr ρ b lam F CN delta V r t TN : ℝ) : ℝ :=
  vasicekZeroCouponBond a₁ a₂ Sr r t TN *
    lastPeriodReducedPrice SV Sr ρ a₂ b lam F CN delta
      (V / vasicekZeroCouponBond a₁ a₂ Sr r t TN) t TN

/-- Unfolding lemma for `lastPeriodBondPrice`. -/
theorem lastPeriodBondPrice_def (a₁ a₂ SV Sr ρ b lam F CN delta V r t TN : ℝ) :
    lastPeriodBondPrice a₁ a₂ SV Sr ρ b lam F CN delta V r t TN =
      vasicekZeroCouponBond a₁ a₂ Sr r t TN *
        lastPeriodReducedPrice SV Sr ρ a₂ b lam F CN delta
          (V / vasicekZeroCouponBond a₁ a₂ Sr r t TN) t TN :=
  rfl

/-- Algebraic simplification of `lastPeriodReducedPrice` at the boundary $t = T_N$, where the
integral term vanishes and the exponential discount factors equal $1$. Note that Equations
(2.5)–(2.6) are stated for $t < T_N$; evaluating at $t = T_N$ lies outside that domain and
reflects Lean's `x / 0 = 0` totalization inside `dPlusTwoFactor` and `dMinusTwoFactor` (giving
`((F + CN) + delta * x) / 2` via `stdNormalCDF 0 = 1 / 2`) rather than the terminal payoff
`terminalBondPayoff`. -/
@[simp]
theorem lastPeriodReducedPrice_self (SV Sr ρ a₂ b lam F CN delta x TN : ℝ) :
    lastPeriodReducedPrice SV Sr ρ a₂ b lam F CN delta x TN TN =
      (F + CN) * stdNormalCDF (dMinusTwoFactor SV Sr ρ a₂ b (x / (F + CN)) TN TN TN) +
        delta * x * stdNormalCDF (-dPlusTwoFactor SV Sr ρ a₂ b (x / (F + CN)) TN TN TN) := by
  simp [lastPeriodReducedPrice_def]

/-- Algebraic simplification at $t = T_N$: $B_{N-1}(V, r, T_N) = u_{N-1}(V, T_N)$ because
$Z(r, T_N; T_N) = 1$ (reflecting Lean's `x / 0 = 0` totalization outside the $t < T_N$ domain of
Equations (2.5)–(2.6), rather than `terminalBondPayoff`). -/
@[simp]
theorem lastPeriodBondPrice_self (a₁ a₂ SV Sr ρ b lam F CN delta V r TN : ℝ) :
    lastPeriodBondPrice a₁ a₂ SV Sr ρ b lam F CN delta V r TN TN =
      lastPeriodReducedPrice SV Sr ρ a₂ b lam F CN delta V TN TN := by
  simp [lastPeriodBondPrice_def]

/-- **Pure structural limit ($\lambda_{N-1} = 0$, Agliardi [1], Remark 1)**: when the
unexpected-default intensity vanishes, $u_{N-1}(x, t)$ reduces to the closed-form structural
two-factor corporate bond formula. -/
theorem lastPeriodReducedPrice_structural_limit
    (SV Sr ρ a₂ b F CN delta x t TN : ℝ) :
    lastPeriodReducedPrice SV Sr ρ a₂ b 0 F CN delta x t TN =
      (F + CN) * stdNormalCDF (dMinusTwoFactor SV Sr ρ a₂ b (x / (F + CN)) t TN TN) +
        delta * x * exp (-b * (TN - t)) *
          stdNormalCDF (-dPlusTwoFactor SV Sr ρ a₂ b (x / (F + CN)) t TN TN) := by
  simp [lastPeriodReducedPrice_def]

/-- **Pure structural limit for $B_{N-1}(V, r, t)$ ($\lambda_{N-1} = 0$, Remark 1)**. -/
theorem lastPeriodBondPrice_structural_limit
    (a₁ a₂ SV Sr ρ b F CN delta V r t TN : ℝ) :
    lastPeriodBondPrice a₁ a₂ SV Sr ρ b 0 F CN delta V r t TN =
      vasicekZeroCouponBond a₁ a₂ Sr r t TN *
        ((F + CN) *
            stdNormalCDF
              (dMinusTwoFactor SV Sr ρ a₂ b
                (V / vasicekZeroCouponBond a₁ a₂ Sr r t TN / (F + CN)) t TN TN) +
          delta * (V / vasicekZeroCouponBond a₁ a₂ Sr r t TN) * exp (-b * (TN - t)) *
            stdNormalCDF
              (-dPlusTwoFactor SV Sr ρ a₂ b
                (V / vasicekZeroCouponBond a₁ a₂ Sr r t TN / (F + CN)) t TN TN)) := by
  rw [lastPeriodBondPrice_def, lastPeriodReducedPrice_structural_limit]

/-- **One-factor variance simplification ($S_r = 0$, Remark 1)**: when short-rate volatility
vanishes, the cumulative variance in every $d^\pm$ argument of $u_{N-1}(x, t)$ simplifies to
$S_V^2 (\tau - t)$. -/
theorem lastPeriodReducedPrice_oneFactor_variance
    (SV ρ a₂ b lam F CN delta x t TN : ℝ) :
    lastPeriodReducedPrice SV 0 ρ a₂ b lam F CN delta x t TN =
      exp (-lam * (TN - t)) *
        ((F + CN) *
            stdNormalCDF
              ((Real.log (x / (F + CN)) - b * (TN - t) - SV ^ 2 * (TN - t) / 2) /
                Real.sqrt (SV ^ 2 * (TN - t))) +
          delta * x * exp (-b * (TN - t)) *
            stdNormalCDF
              (-((Real.log (x / (F + CN)) - b * (TN - t) + SV ^ 2 * (TN - t) / 2) /
                Real.sqrt (SV ^ 2 * (TN - t))))) +
      lam * ∫ τ in t..TN, exp (-lam * (τ - t)) *
        ((F + CN) *
            stdNormalCDF
              ((Real.log (delta * x / (F + CN)) - b * (τ - t) - SV ^ 2 * (τ - t) / 2) /
                Real.sqrt (SV ^ 2 * (τ - t))) +
          delta * x * exp (-b * (TN - t)) *
            stdNormalCDF
              (-((Real.log (delta * x / (F + CN)) - b * (τ - t) + SV ^ 2 * (τ - t) / 2) /
                Real.sqrt (SV ^ 2 * (τ - t))))) := by
  rw [lastPeriodReducedPrice_def]
  simp only [dMinusTwoFactor_oneFactor, dPlusTwoFactor_oneFactor]

/-- **One-factor constant-rate reduction ($a_2 \ne 0$, $a_1 = a_2 r$, $S_r = 0$, Remark 1)**:
$B_{N-1}(V, r, t)$ factors through the deterministic discount factor
`TauCeti.Finance.bondPrice (fun _ ↦ r) 1 t / TauCeti.Finance.bondPrice (fun _ ↦ r) 1 TN` and the
one-factor reduced price $u_{N-1}(\cdot, t)$ with variance $S_V^2 (\tau - t)$. -/
theorem lastPeriodBondPrice_const_rate_oneFactor {a₂ : ℝ} (ha₂ : a₂ ≠ 0)
    (SV ρ b lam F CN delta V r t TN : ℝ) :
    lastPeriodBondPrice (a₂ * r) a₂ SV 0 ρ b lam F CN delta V r t TN =
      (TauCeti.Finance.bondPrice (fun _ ↦ r) 1 t /
        TauCeti.Finance.bondPrice (fun _ ↦ r) 1 TN) *
        lastPeriodReducedPrice SV 0 ρ a₂ b lam F CN delta
          (V / (TauCeti.Finance.bondPrice (fun _ ↦ r) 1 t /
            TauCeti.Finance.bondPrice (fun _ ↦ r) 1 TN)) t TN := by
  rw [lastPeriodBondPrice_def, vasicekZeroCouponBond_const_rate_eq_bondPrice ha₂]

/-- **Positivity of the reduced last-period pricing function $u_{N-1}(x, t)$**: for
$F + C_N > 0$, $\delta \ge 0$, $x > 0$, $\lambda_{N-1} \ge 0$, and $t \le T_N$,
$u_{N-1}(x, t) > 0$. -/
theorem lastPeriodReducedPrice_pos (SV Sr ρ a₂ b : ℝ) {lam F CN delta x t TN : ℝ}
    (hlam : 0 ≤ lam) (hFCN : 0 < F + CN) (hdelta : 0 ≤ delta) (hx : 0 < x)
    (htTN : t ≤ TN) :
    0 < lastPeriodReducedPrice SV Sr ρ a₂ b lam F CN delta x t TN := by
  rw [lastPeriodReducedPrice_def]
  have h1_a : 0 < (F + CN) *
      stdNormalCDF (dMinusTwoFactor SV Sr ρ a₂ b (x / (F + CN)) t TN TN) :=
    mul_pos hFCN (stdNormalCDF_pos _)
  have h1_b : 0 ≤ delta * x * exp (-b * (TN - t)) *
      stdNormalCDF (-dPlusTwoFactor SV Sr ρ a₂ b (x / (F + CN)) t TN TN) := by
    refine mul_nonneg (mul_nonneg (mul_nonneg hdelta hx.le) (exp_pos _).le) ?_
    exact stdNormalCDF_nonneg _
  have h1 : 0 < exp (-lam * (TN - t)) *
      ((F + CN) * stdNormalCDF (dMinusTwoFactor SV Sr ρ a₂ b (x / (F + CN)) t TN TN) +
        delta * x * exp (-b * (TN - t)) *
          stdNormalCDF (-dPlusTwoFactor SV Sr ρ a₂ b (x / (F + CN)) t TN TN)) :=
    mul_pos (exp_pos _) (by linarith)
  have hint : 0 ≤ ∫ τ in t..TN, exp (-lam * (τ - t)) *
      ((F + CN) * stdNormalCDF (dMinusTwoFactor SV Sr ρ a₂ b (delta * x / (F + CN)) t τ TN) +
        delta * x * exp (-b * (TN - t)) *
          stdNormalCDF (-dPlusTwoFactor SV Sr ρ a₂ b (delta * x / (F + CN)) t τ TN)) := by
    refine intervalIntegral.integral_nonneg htTN fun τ _ ↦ ?_
    refine mul_nonneg (exp_pos _).le (add_nonneg ?_ ?_)
    · exact mul_nonneg hFCN.le (stdNormalCDF_nonneg _)
    · exact mul_nonneg (mul_nonneg (mul_nonneg hdelta hx.le) (exp_pos _).le)
        (stdNormalCDF_nonneg _)
  linarith [mul_nonneg hlam hint]

/-- **Positivity of the last-period corporate bond price $B_{N-1}(V, r, t)$** (Equation (2.5)):
for $F + C_N > 0$, $\delta \ge 0$, $V > 0$, $\lambda_{N-1} \ge 0$, and $t \le T_N$,
$B_{N-1}(V, r, t) > 0$. -/
theorem lastPeriodBondPrice_pos (a₁ a₂ SV Sr ρ b : ℝ) {lam F CN delta V r t TN : ℝ}
    (hlam : 0 ≤ lam) (hFCN : 0 < F + CN) (hdelta : 0 ≤ delta) (hV : 0 < V)
    (htTN : t ≤ TN) :
    0 < lastPeriodBondPrice a₁ a₂ SV Sr ρ b lam F CN delta V r t TN := by
  rw [lastPeriodBondPrice_def]
  have hZ : 0 < vasicekZeroCouponBond a₁ a₂ Sr r t TN :=
    vasicekZeroCouponBond_pos a₁ a₂ Sr r t TN
  exact mul_pos hZ
    (lastPeriodReducedPrice_pos SV Sr ρ a₂ b hlam hFCN hdelta (div_pos hV hZ) htTN)

end Papers.arxiv_1709_06517
