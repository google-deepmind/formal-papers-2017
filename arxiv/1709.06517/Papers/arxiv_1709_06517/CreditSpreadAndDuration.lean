module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Basic
public import Papers.arxiv_1709_06517.VasicekAndBondModel

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Benchmark Stability, Credit Spread, and Duration for Unified Two-Factor Corporate Bonds

Formalizes Section 4 of Hyong-chol O, Jong-Chol Kim, and Il-Gwang Jon,
*"Numerical analysis for a unified 2 factor model of structural and reduced form types for
corporate bonds with fixed discrete coupon"* (`arXiv:1709.06517v2`).

## Main declarations

* `Papers.arxiv_1709_06517.TwoFactorBenchmarkParams`,
  `Papers.arxiv_1709_06517.section4BenchmarkParams`,
  `Papers.arxiv_1709_06517.section4Benchmark_cfl_bounds`: Section 4 preamble benchmark parameter
  set and verification of the explicit finite-difference CFL and Péclet stability inequalities
  (3.8) for short rates $r \in [0, 0.2]$.
* `Papers.arxiv_1709_06517.creditSpread`,
  `Papers.arxiv_1709_06517.bond_eq_riskFree_mul_exp_neg_creditSpread`,
  `Papers.arxiv_1709_06517.bond_eq_exp_neg_rate_add_creditSpread`,
  `Papers.arxiv_1709_06517.creditSpread_nonneg`,
  `Papers.arxiv_1709_06517.creditSpread_pos`,
  `Papers.arxiv_1709_06517.creditSpread_antitone_in_bond`: Section 4.2 credit spread
  $CS = -(\ln C - \ln Z)/(T - t)$, exponential yield-spread identities, positivity under credit
  risk, and antitonicity in bond price.
* `Papers.arxiv_1709_06517.riskFreeCouponBond2`,
  `Papers.arxiv_1709_06517.corporateCreditSpread2`,
  `Papers.arxiv_1709_06517.corporateCreditSpread2_zero_coupon_continuous`,
  `Papers.arxiv_1709_06517.corporateCreditSpread2_coupon_jump`,
  `Papers.arxiv_1709_06517.corporateCreditSpread2_coupon_jump_pos`: two-coupon risk-free bond
  price (4.1), corporate bond credit spread (4.2), continuity across $T_1$ in the zero-coupon
  case $C_1 = 0$, and exact coupon-date jump formula at $t = T_1$ when $C_1 > 0$.
* `Papers.arxiv_1709_06517.duration`,
  `Papers.arxiv_1709_06517.duration_constRateZeroCouponBond`,
  `Papers.arxiv_1709_06517.constRateCouponBondPrice`,
  `Papers.arxiv_1709_06517.constRateCouponBondDuration`,
  `Papers.arxiv_1709_06517.duration_constRateCouponBond_eq`,
  `Papers.arxiv_1709_06517.constRateCouponBondDuration_weights_sum_one`,
  `Papers.arxiv_1709_06517.constRateCouponBondDuration_bounds`: Section 4.3 short-rate
  duration $D = -(1/B)\partial_r B$ in (4.3), constant-rate zero-coupon duration $T - t$, and
  discrete coupon bond duration (4.4) as a convex combination of times to payment.
* `Papers.arxiv_1709_06517.duration_vasicekZeroCouponBond`,
  `Papers.arxiv_1709_06517.duration_of_reduced_lastPeriod`,
  `Papers.arxiv_1709_06517.duration_of_reduced_lastPeriod_le_vasicekB`: Vasicek zero-coupon
  bond duration $\tilde{B}(t, T)$ and the reduced last-period corporate bond duration elasticity
  formula $D = \tilde{B}(t, T_N)(1 - y u'(y)/u(y))$ for $y = V / Z(r, t; T_N)$.

## Source correspondence

* Section 4 preamble parameter block (lines 399–409): `TwoFactorBenchmarkParams`,
  `section4BenchmarkParams`, `section4Benchmark_cfl_bounds`.
* Section 4.2 credit spread definition and identities (lines 489–496): `creditSpread`,
  `creditSpread_eq_neg_log_div`, `bond_eq_riskFree_mul_exp_neg_creditSpread`,
  `bond_eq_exp_neg_rate_add_creditSpread`, `creditSpread_nonneg`, `creditSpread_pos`,
  `creditSpread_antitone_in_bond`, `creditSpread_monotone_in_riskFree`.
* Equations (4.1)–(4.2) (Section 4.2, lines 501–536): `riskFreeCouponBond2`,
  `corporateCreditSpread2`, `corporateCreditSpread2_zero_coupon_continuous`,
  `corporateCreditSpread2_coupon_jump`, `corporateCreditSpread2_coupon_jump_pos`.
* Equations (4.3)–(4.4) (Section 4.3, lines 549–582): `duration`,
  `duration_constRateZeroCouponBond`, `constRateCouponBondPrice`, `constRateCouponBondDuration`,
  `duration_constRateCouponBond_eq`, `constRateCouponBondDuration_weights_sum_one`,
  `constRateCouponBondDuration_bounds`, `duration_vasicekZeroCouponBond`,
  `duration_of_reduced_lastPeriod`, `duration_of_reduced_lastPeriod_le_vasicekB`.

## Formalization notes

* Equation (4.2) (`NA_4_unified_2_factor_fixed_discrete_coupon.TEX`, line 511) prints
  $P(r,t:T_1,C_1,T_2,C_2)$ on the left-hand side (copied from Equation (4.1)) instead of $CS$,
  and writes $T - t$ in the denominator for final maturity $T_2 - t$. `corporateCreditSpread2`
  uses the intended denominator $T_2 - t$.
-/

@[expose] public section

noncomputable section

open Real Set

namespace Papers.arxiv_1709_06517

/-! ### Section 4 preamble: Benchmark parameters and explicit finite-difference CFL stability -/

/-- Parameter bundle for a two-coupon unified two-factor corporate bond model and its explicit
finite-difference lattice discretization $(\Delta t, \Delta r, \Delta x)$. -/
structure TwoFactorBenchmarkParams where
  /-- First coupon payment date $T_1$. -/
  T₁ : ℝ
  /-- Second (final) coupon and principal payment date $T_2$. -/
  T₂ : ℝ
  /-- Vasicek short-rate drift intercept $a_1$. -/
  a₁ : ℝ
  /-- Vasicek short-rate mean-reversion speed $a_2$. -/
  a₂ : ℝ
  /-- Short-rate volatility $S_r$. -/
  Sr : ℝ
  /-- Firm-value payout/dividend yield $b$. -/
  b : ℝ
  /-- Firm-value volatility $S_V$. -/
  SV : ℝ
  /-- Instantaneous Brownian correlation $\rho$. -/
  ρ : ℝ
  /-- Default intensity $\lambda_0$ on $[0, T_1)$. -/
  lam₀ : ℝ
  /-- Default intensity $\lambda_1$ on $[T_1, T_2)$. -/
  lam₁ : ℝ
  /-- Fractional recovery rate $\delta$ upon default. -/
  delta : ℝ
  /-- Bond face value $F$. -/
  F : ℝ
  /-- First coupon payment $C_1$ at $T_1$. -/
  C₁ : ℝ
  /-- Second coupon payment $C_2$ at $T_2$. -/
  C₂ : ℝ
  /-- Explicit finite-difference time step $\Delta t$. -/
  dt : ℝ
  /-- Explicit finite-difference short-rate step $\Delta r$. -/
  dr : ℝ
  /-- Explicit finite-difference log-firm-value step $\Delta x$. -/
  dx : ℝ

/-- The Section 4 preamble numerical benchmark parameter set (lines 399–409):
$T_1 = 0.5$, $T_2 = 1$, $a_1 = 0.379 \times 0.098$, $a_2 = 0.379$, $S_r = 0.077$, $b = 0.05$,
$S_V = 1.0$, $\rho = 0$, $\lambda_0 = 0.1$, $\lambda_1 = 0.3$, $\delta = 0.5$, $F = 10$,
$C_1 = C_2 = 1.0$, $\Delta t = 0.005$, $\Delta r = 0.02$, and $\Delta x = \ln 2$. -/
def section4BenchmarkParams : TwoFactorBenchmarkParams where
  T₁ := 1 / 2
  T₂ := 1
  a₁ := (379 / 1000) * (98 / 1000)
  a₂ := 379 / 1000
  Sr := 77 / 1000
  b := 1 / 20
  SV := 1
  ρ := 0
  lam₀ := 1 / 10
  lam₁ := 3 / 10
  delta := 1 / 2
  F := 10
  C₁ := 1
  C₂ := 1
  dt := 1 / 200
  dr := 1 / 50
  dx := Real.log 2

/-- Unfolding lemma for `section4BenchmarkParams`. -/
theorem section4BenchmarkParams_def :
    section4BenchmarkParams =
      { T₁ := 1 / 2
        T₂ := 1
        a₁ := (379 / 1000) * (98 / 1000)
        a₂ := 379 / 1000
        Sr := 77 / 1000
        b := 1 / 20
        SV := 1
        ρ := 0
        lam₀ := 1 / 10
        lam₁ := 3 / 10
        delta := 1 / 2
        F := 10
        C₁ := 1
        C₂ := 1
        dt := 1 / 200
        dr := 1 / 50
        dx := Real.log 2 } :=
  rfl

/-- **Benchmark CFL and Péclet stability verification**: for `section4BenchmarkParams` ($\rho = 0$)
and every short rate $r \in [0, 0.2]$, the explicit finite-difference stability conditions (3.8)
hold strictly:
1. $\mu_x + \mu_r = \frac{S_V^2 \Delta t}{\Delta x^2} + \frac{S_r^2 \Delta t}{\Delta r^2} < 1$,
2. $\frac{\Delta x}{2 S_V^2}\left|r - b - \frac{S_V^2}{2}\right| < \frac{1}{2}$,
3. $\frac{|a_1 - a_2 r|}{2 S_r^2}\Delta r < \frac{1}{2}$,
4. the reported rounded mesh ratios satisfy $0.0104 + 0.9625 < 1$. -/
theorem section4Benchmark_cfl_bounds {r : ℝ} (hr : r ∈ Icc (0 : ℝ) (1 / 5)) :
    let p := section4BenchmarkParams
    p.SV ^ 2 * p.dt / p.dx ^ 2 + p.Sr ^ 2 * p.dt / p.dr ^ 2 < 1 ∧
      p.dx / (2 * p.SV ^ 2) * |r - p.b - p.SV ^ 2 / 2| < 1 / 2 ∧
      |vasicekDrift p.a₁ p.a₂ r| / (2 * p.Sr ^ 2) * p.dr < 1 / 2 ∧
      (104 : ℝ) / 10000 + 9625 / 10000 < 1 := by
  dsimp only
  rw [section4BenchmarkParams_def]
  dsimp only
  have hlog_gt : (69 / 100 : ℝ) < Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hlog_lt : Real.log 2 < (7 / 10 : ℝ) := by
    linarith [Real.log_two_lt_d9]
  have hlog_sq_gt : (4761 / 10000 : ℝ) < (Real.log 2) ^ 2 := by
    nlinarith
  have hmux :
      (1 : ℝ) ^ 2 * (1 / 200) / (Real.log 2) ^ 2 < 11 / 1000 := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have hmur :
      (77 / 1000 : ℝ) ^ 2 * (1 / 200) / (1 / 50) ^ 2 < 75 / 1000 := by
    norm_num
  have hr0 : 0 ≤ r := hr.1
  have hr1 : r ≤ 1 / 5 := hr.2
  have habs_x : |r - 1 / 20 - (1 : ℝ) ^ 2 / 2| ≤ 11 / 20 := by
    rw [abs_le]
    constructor <;> linarith
  have hpeclet_x :
      Real.log 2 / (2 * (1 : ℝ) ^ 2) * |r - 1 / 20 - (1 : ℝ) ^ 2 / 2| < 1 / 2 := by
    nlinarith
  have habs_r : |vasicekDrift ((379 / 1000) * (98 / 1000)) (379 / 1000) r| ≤
      (379 / 1000) * (102 / 1000) := by
    rw [vasicekDrift_def, abs_le]
    constructor <;> linarith
  have hpeclet_r :
      |vasicekDrift ((379 / 1000) * (98 / 1000)) (379 / 1000) r| /
        (2 * (77 / 1000 : ℝ) ^ 2) * (1 / 50) < 1 / 2 := by
    calc
      |vasicekDrift ((379 / 1000) * (98 / 1000)) (379 / 1000) r| /
          (2 * (77 / 1000 : ℝ) ^ 2) * (1 / 50)
        ≤ ((379 / 1000) * (102 / 1000)) / (2 * (77 / 1000 : ℝ) ^ 2) * (1 / 50) := by
          gcongr
      _ < 1 / 2 := by norm_num
  exact ⟨by linarith, hpeclet_x, hpeclet_r, by norm_num⟩

/-! ### Section 4.2: Credit spread and two-coupon corporate bond spread (Equations (4.1)–(4.2)) -/

/-- The credit spread $CS = -\frac{\ln C - \ln Z}{T - t}$ of a defaultable bond with price $C$
relative to a risk-free bond with price $Z$ and common maturity $T$ at time $t$. -/
def creditSpread (C Z t T : ℝ) : ℝ :=
  -(Real.log C - Real.log Z) / (T - t)

/-- Unfolding lemma for `creditSpread`. -/
theorem creditSpread_def (C Z t T : ℝ) :
    creditSpread C Z t T = -(Real.log C - Real.log Z) / (T - t) :=
  rfl

/-- When the defaultable bond price equals the risk-free bond price, the credit spread is zero. -/
@[simp]
theorem creditSpread_self (Z t T : ℝ) : creditSpread Z Z t T = 0 := by
  simp [creditSpread_def]

/-- For strictly positive bond prices $C, Z > 0$, the credit spread equals
$-\ln(C / Z) / (T - t)$. -/
theorem creditSpread_eq_neg_log_div {C Z : ℝ} (hC : 0 < C) (hZ : 0 < Z) (t T : ℝ) :
    creditSpread C Z t T = -Real.log (C / Z) / (T - t) := by
  rw [creditSpread_def, Real.log_div hC.ne' hZ.ne']

/-- **Exponential credit-spread pricing identity**: for $C, Z > 0$ and $t \ne T$,
$$C = Z \exp\bigl(-CS \cdot (T - t)\bigr).$$ -/
theorem bond_eq_riskFree_mul_exp_neg_creditSpread {C Z t T : ℝ}
    (hC : 0 < C) (hZ : 0 < Z) (htT : t ≠ T) :
    C = Z * Real.exp (-creditSpread C Z t T * (T - t)) := by
  have hTt : T - t ≠ 0 := sub_ne_zero.mpr htT.symm
  have hexp : -creditSpread C Z t T * (T - t) = Real.log C - Real.log Z := by
    rw [creditSpread_def]
    field_simp [hTt]
  rw [hexp, Real.exp_sub, Real.exp_log hC, Real.exp_log hZ]
  field_simp [hZ.ne']

/-- **Constant-rate yield-plus-spread decomposition**: when the risk-free zero-coupon bond is
$Z = e^{-r(T - t)}$ and $C > 0$, $t \ne T$, we have $C = e^{-(r + CS)(T - t)}$. -/
theorem bond_eq_exp_neg_rate_add_creditSpread {C r t T : ℝ} (hC : 0 < C) (htT : t ≠ T) :
    C = Real.exp (-(r + creditSpread C (Real.exp (-r * (T - t))) t T) * (T - t)) := by
  calc
    C = Real.exp (-r * (T - t)) *
          Real.exp (-creditSpread C (Real.exp (-r * (T - t))) t T * (T - t)) :=
        bond_eq_riskFree_mul_exp_neg_creditSpread hC (Real.exp_pos _) htT
    _ = Real.exp (-r * (T - t) +
          -creditSpread C (Real.exp (-r * (T - t))) t T * (T - t)) := by
        rw [← Real.exp_add]
    _ = Real.exp (-(r + creditSpread C (Real.exp (-r * (T - t))) t T) * (T - t)) := by
        congr 1
        ring

/-- When $0 < C \le Z$ and $t < T$, the credit spread is nonnegative. -/
theorem creditSpread_nonneg {C Z t T : ℝ} (hC : 0 < C) (hCZ : C ≤ Z) (htT : t < T) :
    0 ≤ creditSpread C Z t T := by
  rw [creditSpread_def]
  apply div_nonneg _ (sub_pos.mpr htT).le
  linarith [Real.log_le_log hC hCZ]

/-- When $0 < C < Z$ and $t < T$ (strict credit risk discount), the credit spread is strictly
positive. -/
theorem creditSpread_pos {C Z t T : ℝ} (hC : 0 < C) (hCZ : C < Z) (htT : t < T) :
    0 < creditSpread C Z t T := by
  rw [creditSpread_def]
  apply div_pos _ (sub_pos.mpr htT)
  linarith [Real.log_lt_log hC hCZ]

/-- **Monotonicity in defaultable bond price (Figure 4.5)**: for $0 < C_1 \le C_2$ and $t < T$,
a higher corporate bond price yields a lower credit spread. -/
theorem creditSpread_antitone_in_bond {C₁ C₂ : ℝ} (Z t T : ℝ)
    (hC₁ : 0 < C₁) (hC₁₂ : C₁ ≤ C₂) (htT : t < T) :
    creditSpread C₂ Z t T ≤ creditSpread C₁ Z t T := by
  rw [creditSpread_def, creditSpread_def]
  apply div_le_div_of_nonneg_right _ (sub_pos.mpr htT).le
  linarith [Real.log_le_log hC₁ hC₁₂]

/-- **Monotonicity in risk-free bond price**: for $0 < Z_1 \le Z_2$ and $t < T$, a higher
risk-free benchmark price increases the credit spread. -/
theorem creditSpread_monotone_in_riskFree (C : ℝ) {Z₁ Z₂ : ℝ} (t T : ℝ)
    (hZ₁ : 0 < Z₁) (hZ₁₂ : Z₁ ≤ Z₂) (htT : t < T) :
    creditSpread C Z₁ t T ≤ creditSpread C Z₂ t T := by
  rw [creditSpread_def, creditSpread_def]
  apply div_le_div_of_nonneg_right _ (sub_pos.mpr htT).le
  linarith [Real.log_le_log hZ₁ hZ₁₂]

/-- Present price $P(r, t; T_1, C_1, T_2, C_2)$ of the default-free two-coupon government bond
paying coupon $C_1$ at $T_1$ and coupon $C_2$ plus face value $F$ at $T_2$ (Equation (4.1)). -/
def riskFreeCouponBond2 (a₁ a₂ Sr F T₁ C₁ T₂ C₂ r t : ℝ) : ℝ :=
  if T₁ ≤ t then
    (F + C₂) * vasicekZeroCouponBond a₁ a₂ Sr r t T₂
  else
    (F + C₂) * vasicekZeroCouponBond a₁ a₂ Sr r t T₂ +
      C₁ * vasicekZeroCouponBond a₁ a₂ Sr r t T₁

/-- Unfolding lemma for `riskFreeCouponBond2`. -/
theorem riskFreeCouponBond2_def (a₁ a₂ Sr F T₁ C₁ T₂ C₂ r t : ℝ) :
    riskFreeCouponBond2 a₁ a₂ Sr F T₁ C₁ T₂ C₂ r t =
      if T₁ ≤ t then
        (F + C₂) * vasicekZeroCouponBond a₁ a₂ Sr r t T₂
      else
        (F + C₂) * vasicekZeroCouponBond a₁ a₂ Sr r t T₂ +
          C₁ * vasicekZeroCouponBond a₁ a₂ Sr r t T₁ :=
  rfl

/-- Post-coupon formula ($T_1 \le t$) for `riskFreeCouponBond2`. -/
theorem riskFreeCouponBond2_of_ge {a₁ a₂ Sr F T₁ C₁ T₂ C₂ r t : ℝ} (ht : T₁ ≤ t) :
    riskFreeCouponBond2 a₁ a₂ Sr F T₁ C₁ T₂ C₂ r t =
      (F + C₂) * vasicekZeroCouponBond a₁ a₂ Sr r t T₂ := by
  rw [riskFreeCouponBond2_def, ite_eq_left_iff.mpr (fun h ↦ absurd ht h)]

/-- Pre-coupon formula ($t < T_1$) for `riskFreeCouponBond2`. -/
theorem riskFreeCouponBond2_of_lt {a₁ a₂ Sr F T₁ C₁ T₂ C₂ r t : ℝ} (ht : t < T₁) :
    riskFreeCouponBond2 a₁ a₂ Sr F T₁ C₁ T₂ C₂ r t =
      (F + C₂) * vasicekZeroCouponBond a₁ a₂ Sr r t T₂ +
        C₁ * vasicekZeroCouponBond a₁ a₂ Sr r t T₁ := by
  rw [riskFreeCouponBond2_def, ite_eq_right_iff.mpr (fun h ↦ absurd ht (not_lt.mpr h))]

/-- Strict positivity of the two-coupon risk-free bond price whenever $F + C_2 > 0$ and
$C_1 \ge 0$. -/
theorem riskFreeCouponBond2_pos {a₁ a₂ Sr F T₁ C₁ T₂ C₂ r t : ℝ}
    (hFC : 0 < F + C₂) (hC₁ : 0 ≤ C₁) :
    0 < riskFreeCouponBond2 a₁ a₂ Sr F T₁ C₁ T₂ C₂ r t := by
  rw [riskFreeCouponBond2_def]
  split_ifs
  · exact mul_pos hFC (vasicekZeroCouponBond_pos a₁ a₂ Sr r t T₂)
  · exact add_pos_of_pos_of_nonneg
      (mul_pos hFC (vasicekZeroCouponBond_pos a₁ a₂ Sr r t T₂))
      (mul_nonneg hC₁ (vasicekZeroCouponBond_pos a₁ a₂ Sr r t T₁).le)

/-- Credit spread of a two-coupon corporate bond with pre-coupon price $B_0$ (for $t < T_1$) and
post-coupon price $B_1$ (for $T_1 \le t \le T_2$) relative to `riskFreeCouponBond2`
(Equation (4.2)). -/
def corporateCreditSpread2 (a₁ a₂ Sr F T₁ C₁ T₂ C₂ B₀ B₁ r t : ℝ) : ℝ :=
  if T₁ ≤ t then
    creditSpread B₁ (riskFreeCouponBond2 a₁ a₂ Sr F T₁ C₁ T₂ C₂ r t) t T₂
  else
    creditSpread B₀ (riskFreeCouponBond2 a₁ a₂ Sr F T₁ C₁ T₂ C₂ r t) t T₂

/-- Unfolding lemma for `corporateCreditSpread2`. -/
theorem corporateCreditSpread2_def (a₁ a₂ Sr F T₁ C₁ T₂ C₂ B₀ B₁ r t : ℝ) :
    corporateCreditSpread2 a₁ a₂ Sr F T₁ C₁ T₂ C₂ B₀ B₁ r t =
      if T₁ ≤ t then
        creditSpread B₁ (riskFreeCouponBond2 a₁ a₂ Sr F T₁ C₁ T₂ C₂ r t) t T₂
      else
        creditSpread B₀ (riskFreeCouponBond2 a₁ a₂ Sr F T₁ C₁ T₂ C₂ r t) t T₂ :=
  rfl

/-- Post-coupon formula ($T_1 \le t$) for `corporateCreditSpread2`. -/
theorem corporateCreditSpread2_of_ge {a₁ a₂ Sr F T₁ C₁ T₂ C₂ B₀ B₁ r t : ℝ} (ht : T₁ ≤ t) :
    corporateCreditSpread2 a₁ a₂ Sr F T₁ C₁ T₂ C₂ B₀ B₁ r t =
      creditSpread B₁ ((F + C₂) * vasicekZeroCouponBond a₁ a₂ Sr r t T₂) t T₂ := by
  rw [corporateCreditSpread2_def, ite_eq_left_iff.mpr (fun h ↦ absurd ht h),
    riskFreeCouponBond2_of_ge ht]

/-- Pre-coupon formula ($t < T_1$) for `corporateCreditSpread2`. -/
theorem corporateCreditSpread2_of_lt {a₁ a₂ Sr F T₁ C₁ T₂ C₂ B₀ B₁ r t : ℝ} (ht : t < T₁) :
    corporateCreditSpread2 a₁ a₂ Sr F T₁ C₁ T₂ C₂ B₀ B₁ r t =
      creditSpread B₀
        ((F + C₂) * vasicekZeroCouponBond a₁ a₂ Sr r t T₂ +
          C₁ * vasicekZeroCouponBond a₁ a₂ Sr r t T₁) t T₂ := by
  rw [corporateCreditSpread2_def, ite_eq_right_iff.mpr (fun h ↦ absurd ht (not_lt.mpr h)),
    riskFreeCouponBond2_of_lt ht]

/-- **Zero-coupon continuity across $T_1$ (Figure 4.7)**: when $C_1 = 0$ and the corporate bond
price has no jump ($B_0 = B_1$) at $t = T_1$, the pre-coupon credit spread expression coincides
with the post-coupon credit spread. -/
theorem corporateCreditSpread2_zero_coupon_continuous
    {a₁ a₂ Sr F T₁ T₂ C₂ B₀ B₁ r : ℝ} (hB : B₀ = B₁) :
    creditSpread B₀
        ((F + C₂) * vasicekZeroCouponBond a₁ a₂ Sr r T₁ T₂ +
          0 * vasicekZeroCouponBond a₁ a₂ Sr r T₁ T₁) T₁ T₂ =
      corporateCreditSpread2 a₁ a₂ Sr F T₁ 0 T₂ C₂ B₀ B₁ r T₁ := by
  rw [corporateCreditSpread2_of_ge le_rfl, hB]
  simp

/-- **Exact coupon-date jump formula for credit spread (Figures 4.5–4.8)**: at $t = T_1$, let
$P_{\mathrm{post}} = (F + C_2) Z(r, T_1; T_2)$ and $P_{\mathrm{pre}} = P_{\mathrm{post}} + C_1$.
For strictly positive prices and $T_1 \ne T_2$, the post-coupon minus pre-coupon jump in credit
spread is
$$\frac{\ln(B_0 / B_1) - \ln(1 + C_1 / P_{\mathrm{post}})}{T_2 - T_1}.$$ -/
theorem corporateCreditSpread2_coupon_jump
    {a₁ a₂ Sr F T₁ C₁ T₂ C₂ B₀ B₁ r : ℝ}
    (hB₀ : 0 < B₀) (hB₁ : 0 < B₁)
    (hP : 0 < (F + C₂) * vasicekZeroCouponBond a₁ a₂ Sr r T₁ T₂)
    (hPC : 0 < (F + C₂) * vasicekZeroCouponBond a₁ a₂ Sr r T₁ T₂ + C₁)
    (hT : T₁ ≠ T₂) :
    corporateCreditSpread2 a₁ a₂ Sr F T₁ C₁ T₂ C₂ B₀ B₁ r T₁ -
        creditSpread B₀
          ((F + C₂) * vasicekZeroCouponBond a₁ a₂ Sr r T₁ T₂ +
            C₁ * vasicekZeroCouponBond a₁ a₂ Sr r T₁ T₁) T₁ T₂ =
      (Real.log (B₀ / B₁) -
        Real.log (1 + C₁ / ((F + C₂) * vasicekZeroCouponBond a₁ a₂ Sr r T₁ T₂))) /
        (T₂ - T₁) := by
  set P := (F + C₂) * vasicekZeroCouponBond a₁ a₂ Sr r T₁ T₂
  have hT' : T₂ - T₁ ≠ 0 := sub_ne_zero.mpr hT.symm
  have hdiv : (P + C₁) / P = 1 + C₁ / P := by
    field_simp [hP.ne']
  rw [corporateCreditSpread2_of_ge le_rfl, vasicekZeroCouponBond_self, mul_one,
    creditSpread_def, creditSpread_def, Real.log_div hB₀.ne' hB₁.ne',
    ← hdiv, Real.log_div hPC.ne' hP.ne']
  field_simp [hT']
  ring

/-- **Strict upward jump of credit spread on coupon payment in the solvent regime (Figure 4.7)**:
when the corporate bond pays its coupon cleanly ($B_0 = B_1 + C_1$ with $C_1 > 0$) and trades
below the risk-free bond ($0 < B_1 < (F + C_2) Z(r, T_1; T_2)$) before maturity $T_1 < T_2$, the
credit spread strictly increases across $t = T_1$. -/
theorem corporateCreditSpread2_coupon_jump_pos
    {a₁ a₂ Sr F T₁ C₁ T₂ C₂ B₀ B₁ r : ℝ}
    (hB₀_eq : B₀ = B₁ + C₁) (hC₁ : 0 < C₁) (hB₁ : 0 < B₁)
    (hrisk : B₁ < (F + C₂) * vasicekZeroCouponBond a₁ a₂ Sr r T₁ T₂)
    (hT : T₁ < T₂) :
    0 < corporateCreditSpread2 a₁ a₂ Sr F T₁ C₁ T₂ C₂ B₀ B₁ r T₁ -
      creditSpread B₀
        ((F + C₂) * vasicekZeroCouponBond a₁ a₂ Sr r T₁ T₂ +
          C₁ * vasicekZeroCouponBond a₁ a₂ Sr r T₁ T₁) T₁ T₂ := by
  set P := (F + C₂) * vasicekZeroCouponBond a₁ a₂ Sr r T₁ T₂
  have hP : 0 < P := lt_trans hB₁ hrisk
  have hB₀ : 0 < B₀ := by linarith
  have hPC : 0 < P + C₁ := by linarith
  rw [corporateCreditSpread2_coupon_jump hB₀ hB₁ hP hPC hT.ne]
  apply div_pos _ (sub_pos.mpr hT)
  have hratio : 1 + C₁ / P < B₀ / B₁ := by
    have hB₀_div : B₀ / B₁ = 1 + C₁ / B₁ := by
      rw [hB₀_eq]
      field_simp [hB₁.ne']
    rw [hB₀_div]
    linarith [div_lt_div_of_pos_left hC₁ hB₁ hrisk]
  linarith [Real.log_lt_log (by positivity) hratio]

/-! ### Section 4.3: Short-rate duration of government and corporate bonds (Eqs. (4.3)–(4.4)) -/

/-- Short-rate duration $D(B, r) = -\frac{1}{B(r)} \partial_r B(r)$ of a bond price function
$r \mapsto B(r)$ (Equation (4.3)). -/
def duration (B : ℝ → ℝ) (r : ℝ) : ℝ :=
  -(1 / B r) * deriv B r

/-- Unfolding lemma for `duration`. -/
theorem duration_def (B : ℝ → ℝ) (r : ℝ) :
    duration B r = -(1 / B r) * deriv B r :=
  rfl

/-- Scaling a bond price by a nonzero constant $c \ne 0$ leaves its duration invariant. -/
theorem duration_const_mul {c : ℝ} (hc : c ≠ 0) (B : ℝ → ℝ) (r : ℝ) :
    duration (fun ρ ↦ c * B ρ) r = duration B r := by
  rw [duration_def, duration_def, deriv_const_mul_field]
  field_simp [hc]

/-- **Constant-rate zero-coupon bond duration**: for $Z(r) = e^{-r(T - t)}$, the duration is
$T - t$. -/
theorem duration_constRateZeroCouponBond (r t T : ℝ) :
    duration (fun ρ ↦ Real.exp (-ρ * (T - t))) r = T - t := by
  have hlin : HasDerivAt (fun ρ ↦ -ρ * (T - t)) (-(T - t)) r := by
    simpa using ((hasDerivAt_id r).neg.mul_const (T - t))
  have hexp : HasDerivAt (fun ρ ↦ Real.exp (-ρ * (T - t)))
      (Real.exp (-r * (T - t)) * -(T - t)) r :=
    hlin.exp
  rw [duration_def, hexp.deriv]
  have hne : Real.exp (-r * (T - t)) ≠ 0 := Real.exp_ne_zero _
  field_simp [hne]

/-- Price $B(t) = \sum_{i=1}^n C_i e^{-r(t_i - t)}$ of a discrete coupon government bond under a
constant short rate $r$. -/
def constRateCouponBondPrice {n : ℕ} (C t_pay : Fin n → ℝ) (r t : ℝ) : ℝ :=
  ∑ i, C i * Real.exp (-r * (t_pay i - t))

/-- Unfolding lemma for `constRateCouponBondPrice`. -/
theorem constRateCouponBondPrice_def {n : ℕ} (C t_pay : Fin n → ℝ) (r t : ℝ) :
    constRateCouponBondPrice C t_pay r t =
      ∑ i, C i * Real.exp (-r * (t_pay i - t)) :=
  rfl

/-- Closed-form Macaulay / short-rate duration
$$D = \sum_{i=1}^n \frac{C_i e^{-r(t_i - t)}}{B(t)}(t_i - t)$$
of a constant-rate discrete coupon bond (Equation (4.4)). -/
def constRateCouponBondDuration {n : ℕ} (C t_pay : Fin n → ℝ) (r t : ℝ) : ℝ :=
  ∑ i, (C i * Real.exp (-r * (t_pay i - t)) / constRateCouponBondPrice C t_pay r t) *
    (t_pay i - t)

/-- Unfolding lemma for `constRateCouponBondDuration`. -/
theorem constRateCouponBondDuration_def {n : ℕ} (C t_pay : Fin n → ℝ) (r t : ℝ) :
    constRateCouponBondDuration C t_pay r t =
      ∑ i, (C i * Real.exp (-r * (t_pay i - t)) / constRateCouponBondPrice C t_pay r t) *
        (t_pay i - t) :=
  rfl

/-- Short-rate derivative of `constRateCouponBondPrice`. -/
theorem hasDerivAt_constRateCouponBondPrice {n : ℕ} (C t_pay : Fin n → ℝ) (r t : ℝ) :
    HasDerivAt (fun ρ ↦ constRateCouponBondPrice C t_pay ρ t)
      (-∑ i, C i * Real.exp (-r * (t_pay i - t)) * (t_pay i - t)) r := by
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      HasDerivAt (fun ρ ↦ C i * Real.exp (-ρ * (t_pay i - t)))
        (-(C i * Real.exp (-r * (t_pay i - t)) * (t_pay i - t))) r := by
    intro i _
    have hlin : HasDerivAt (fun ρ ↦ -ρ * (t_pay i - t)) (-(t_pay i - t)) r := by
      simpa using ((hasDerivAt_id r).neg.mul_const (t_pay i - t))
    have hexp := hlin.exp.const_mul (C i)
    convert hexp using 1
    ring
  have hsum := HasDerivAt.fun_sum hterm
  convert hsum using 1
  · exact funext fun ρ ↦ constRateCouponBondPrice_def C t_pay ρ t
  · rw [Finset.sum_neg_distrib]

/-- **Discrete coupon bond duration formula (Equation (4.4))**: when $B(t) \ne 0$, the duration
$D = -(1/B)\partial_r B$ equals `constRateCouponBondDuration`. -/
theorem duration_constRateCouponBond_eq {n : ℕ} (C t_pay : Fin n → ℝ) {r t : ℝ}
    (hB : constRateCouponBondPrice C t_pay r t ≠ 0) :
    duration (fun ρ ↦ constRateCouponBondPrice C t_pay ρ t) r =
      constRateCouponBondDuration C t_pay r t := by
  rw [duration_def, (hasDerivAt_constRateCouponBondPrice C t_pay r t).deriv,
    constRateCouponBondDuration_def]
  have hmul :
      -(1 / constRateCouponBondPrice C t_pay r t) *
          (-∑ i, C i * Real.exp (-r * (t_pay i - t)) * (t_pay i - t)) =
        (∑ i, C i * Real.exp (-r * (t_pay i - t)) * (t_pay i - t)) /
          constRateCouponBondPrice C t_pay r t := by
    field_simp [hB]
  rw [hmul, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- **Partition-of-unity property of coupon present-value weights**: when $B(t) \ne 0$, the
coupon weights $w_i = C_i e^{-r(t_i - t)} / B(t)$ sum to $1$. -/
theorem constRateCouponBondDuration_weights_sum_one {n : ℕ} (C t_pay : Fin n → ℝ) {r t : ℝ}
    (hB : constRateCouponBondPrice C t_pay r t ≠ 0) :
    (∑ i, C i * Real.exp (-r * (t_pay i - t)) / constRateCouponBondPrice C t_pay r t) = 1 := by
  rw [← Finset.sum_div, ← constRateCouponBondPrice_def, div_self hB]

/-- **Convex-combination bounds on coupon bond duration**: for nonnegative cash flows $C_i \ge 0$
with $B(t) > 0$, if every time to payment lies in $[\tau_{\min}, \tau_{\max}]$, then so does
`constRateCouponBondDuration`. -/
theorem constRateCouponBondDuration_bounds {n : ℕ} {C t_pay : Fin n → ℝ} {r t τ_min τ_max : ℝ}
    (hC : ∀ i, 0 ≤ C i) (hB : 0 < constRateCouponBondPrice C t_pay r t)
    (hτ : ∀ i, τ_min ≤ t_pay i - t ∧ t_pay i - t ≤ τ_max) :
    τ_min ≤ constRateCouponBondDuration C t_pay r t ∧
      constRateCouponBondDuration C t_pay r t ≤ τ_max := by
  have hw_nonneg : ∀ i,
      0 ≤ C i * Real.exp (-r * (t_pay i - t)) / constRateCouponBondPrice C t_pay r t := by
    intro i
    exact div_nonneg (mul_nonneg (hC i) (Real.exp_pos _).le) hB.le
  have hw_sum := constRateCouponBondDuration_weights_sum_one C t_pay hB.ne'
  rw [constRateCouponBondDuration_def]
  constructor
  · calc
      τ_min = (∑ i, C i * Real.exp (-r * (t_pay i - t)) /
          constRateCouponBondPrice C t_pay r t) * τ_min := by rw [hw_sum, one_mul]
      _ = ∑ i, (C i * Real.exp (-r * (t_pay i - t)) /
          constRateCouponBondPrice C t_pay r t) * τ_min := by rw [Finset.sum_mul]
      _ ≤ ∑ i, (C i * Real.exp (-r * (t_pay i - t)) /
          constRateCouponBondPrice C t_pay r t) * (t_pay i - t) :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hτ i).1 (hw_nonneg i)
  · calc
      ∑ i, (C i * Real.exp (-r * (t_pay i - t)) /
          constRateCouponBondPrice C t_pay r t) * (t_pay i - t)
        ≤ ∑ i, (C i * Real.exp (-r * (t_pay i - t)) /
          constRateCouponBondPrice C t_pay r t) * τ_max :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hτ i).2 (hw_nonneg i)
      _ = (∑ i, C i * Real.exp (-r * (t_pay i - t)) /
          constRateCouponBondPrice C t_pay r t) * τ_max := by rw [Finset.sum_mul]
      _ = τ_max := by rw [hw_sum, one_mul]

/-- **Vasicek zero-coupon bond duration (Figure 4.9(b))**: when the short rate follows the
Vasicek process, the duration of the zero-coupon government bond $Z(r, t; T)$ equals the affine
coefficient $\tilde{B}(t, T)$. -/
theorem duration_vasicekZeroCouponBond (a₁ a₂ Sr r t T : ℝ) :
    duration (fun ρ ↦ vasicekZeroCouponBond a₁ a₂ Sr ρ t T) r = vasicekB a₂ t T := by
  rw [duration_def, (hasDerivAt_vasicekZeroCouponBond_rate a₁ a₂ Sr r t T).deriv]
  have hZ : vasicekZeroCouponBond a₁ a₂ Sr r t T ≠ 0 :=
    (vasicekZeroCouponBond_pos a₁ a₂ Sr r t T).ne'
  field_simp [hZ]

/-- For positive mean-reversion speed $a_2 > 0$ and $t < T$, the Vasicek zero-coupon bond
duration is strictly positive. -/
theorem duration_vasicekZeroCouponBond_pos {a₂ t T : ℝ} (ha₂ : 0 < a₂) (htT : t < T)
    (a₁ Sr r : ℝ) :
    0 < duration (fun ρ ↦ vasicekZeroCouponBond a₁ a₂ Sr ρ t T) r := by
  rw [duration_vasicekZeroCouponBond]
  exact vasicekB_pos ha₂ htT

/-- **Reduced last-period corporate bond duration elasticity formula (Figure 4.10)**:
when a corporate bond has the scaling form $B(r) = Z(r, t; T_N) u(V / Z(r, t; T_N))$ for a
reduced pricing function $u$ differentiable at $y = V / Z(r, t; T_N)$ with $u(y) \ne 0$, its
short-rate duration is
$$D(B, r) = \tilde{B}(t, T_N)\left(1 - \frac{y \, u'(y)}{u(y)}\right), \qquad
y = \frac{V}{Z(r, t; T_N)}.$$ -/
theorem duration_of_reduced_lastPeriod {a₁ a₂ Sr V r t TN : ℝ} {u : ℝ → ℝ}
    (hu_diff : DifferentiableAt ℝ u (V / vasicekZeroCouponBond a₁ a₂ Sr r t TN))
    (hu_ne : u (V / vasicekZeroCouponBond a₁ a₂ Sr r t TN) ≠ 0) :
    let Z := vasicekZeroCouponBond a₁ a₂ Sr r t TN
    duration (fun ρ ↦
      vasicekZeroCouponBond a₁ a₂ Sr ρ t TN * u (V / vasicekZeroCouponBond a₁ a₂ Sr ρ t TN)) r =
      vasicekB a₂ t TN * (1 - (V / Z) * deriv u (V / Z) / u (V / Z)) := by
  dsimp only
  have hZ_pos : 0 < vasicekZeroCouponBond a₁ a₂ Sr r t TN :=
    vasicekZeroCouponBond_pos a₁ a₂ Sr r t TN
  have hZ_ne : vasicekZeroCouponBond a₁ a₂ Sr r t TN ≠ 0 := hZ_pos.ne'
  have hZ_deriv :
      HasDerivAt (fun ρ ↦ vasicekZeroCouponBond a₁ a₂ Sr ρ t TN)
        (-vasicekB a₂ t TN * vasicekZeroCouponBond a₁ a₂ Sr r t TN) r :=
    hasDerivAt_vasicekZeroCouponBond_rate a₁ a₂ Sr r t TN
  have hratio_deriv :
      HasDerivAt (fun ρ ↦ V / vasicekZeroCouponBond a₁ a₂ Sr ρ t TN)
        (vasicekB a₂ t TN * (V / vasicekZeroCouponBond a₁ a₂ Sr r t TN)) r := by
    have hdiv := (hasDerivAt_const r V).div hZ_deriv hZ_ne
    convert hdiv using 1
    field_simp [hZ_ne]
    ring
  have hu_comp :
      HasDerivAt (fun ρ ↦ u (V / vasicekZeroCouponBond a₁ a₂ Sr ρ t TN))
        (deriv u (V / vasicekZeroCouponBond a₁ a₂ Sr r t TN) *
          (vasicekB a₂ t TN * (V / vasicekZeroCouponBond a₁ a₂ Sr r t TN))) r :=
    hu_diff.hasDerivAt.comp r hratio_deriv
  have hprod :
      HasDerivAt (fun ρ ↦
          vasicekZeroCouponBond a₁ a₂ Sr ρ t TN * u (V / vasicekZeroCouponBond a₁ a₂ Sr ρ t TN))
        (-vasicekB a₂ t TN * vasicekZeroCouponBond a₁ a₂ Sr r t TN *
            u (V / vasicekZeroCouponBond a₁ a₂ Sr r t TN) +
          vasicekZeroCouponBond a₁ a₂ Sr r t TN *
            (deriv u (V / vasicekZeroCouponBond a₁ a₂ Sr r t TN) *
              (vasicekB a₂ t TN * (V / vasicekZeroCouponBond a₁ a₂ Sr r t TN)))) r :=
    hZ_deriv.mul hu_comp
  rw [duration_def, hprod.deriv]
  field_simp [hZ_ne, hu_ne]
  ring

/-- **Risk-free duration upper bound (Figure 4.10)**: for a reduced last-period corporate bond
$B(r) = Z(r, t; T_N) u(V / Z(r, t; T_N))$ with $a_2 > 0$, $t \le T_N$, $u(y) > 0$, and
nonnegative firm-value sensitivity $y u'(y) \ge 0$, the corporate bond duration never exceeds
the risk-free Vasicek zero-coupon duration $\tilde{B}(t, T_N)$. -/
theorem duration_of_reduced_lastPeriod_le_vasicekB {a₁ a₂ Sr V r t TN : ℝ} {u : ℝ → ℝ}
    (ha₂ : 0 < a₂) (htT : t ≤ TN)
    (hu_diff : DifferentiableAt ℝ u (V / vasicekZeroCouponBond a₁ a₂ Sr r t TN))
    (hu_pos : 0 < u (V / vasicekZeroCouponBond a₁ a₂ Sr r t TN))
    (hsen : 0 ≤ (V / vasicekZeroCouponBond a₁ a₂ Sr r t TN) *
      deriv u (V / vasicekZeroCouponBond a₁ a₂ Sr r t TN)) :
    duration (fun ρ ↦
      vasicekZeroCouponBond a₁ a₂ Sr ρ t TN * u (V / vasicekZeroCouponBond a₁ a₂ Sr ρ t TN)) r ≤
      vasicekB a₂ t TN := by
  rw [duration_of_reduced_lastPeriod hu_diff hu_pos.ne']
  have hB_nonneg : 0 ≤ vasicekB a₂ t TN := vasicekB_nonneg ha₂ htT
  have helast : 0 ≤
      (V / vasicekZeroCouponBond a₁ a₂ Sr r t TN) *
        deriv u (V / vasicekZeroCouponBond a₁ a₂ Sr r t TN) /
        u (V / vasicekZeroCouponBond a₁ a₂ Sr r t TN) :=
    div_nonneg hsen hu_pos.le
  nlinarith

end Papers.arxiv_1709_06517
