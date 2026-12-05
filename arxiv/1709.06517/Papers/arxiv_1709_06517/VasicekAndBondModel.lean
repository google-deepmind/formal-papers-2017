module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Probability.Finance.Bond.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Vasicek Zero-Coupon Bond and Unified Two-Factor Fixed Discrete Coupon Bond PDE Model

Formalizes Section 2 (Equations (2.1)–(2.4), Remark 1) and the log-price transformation of
Section 3 (Equation (3.1)) of Hyong-chol O, Jong-Chol Kim, and Il-Gwang Jon,
*"Numerical analysis for a unified 2 factor model of structural and reduced form types for
corporate bonds with fixed discrete coupon"* (`arXiv:1709.06517v2`).

## Main declarations

* `Papers.arxiv_1709_06517.vasicekDrift`: mean-reverting Vasicek short-rate drift
  $a_r(r) = a_1 - a_2 r$.
* `Papers.arxiv_1709_06517.vasicekB`, `Papers.arxiv_1709_06517.vasicekA`,
  `Papers.arxiv_1709_06517.vasicekZeroCouponBond`: affine Vasicek zero-coupon bond pricing
  functions $\tilde{B}(t, T)$, $\tilde{A}(t, T)$, and $Z(r, t; T)$ in (2.2)–(2.3).
* `Papers.arxiv_1709_06517.vasicekZeroCouponBond_solves_pde`: proof that $Z(r, t; T)$ satisfies
  the Vasicek pricing PDE (2.1) with terminal condition $Z(r, T; T) = 1$.
* `Papers.arxiv_1709_06517.vasicekZeroCouponBond_const_rate_eq_bondPrice`: constant-rate
  reduction ($a_1 = a_2 r$, $S_r = 0$) connecting $Z(r, t; T)$ to `TauCeti.Finance.bondPrice`
  (Remark 1).
* `Papers.arxiv_1709_06517.unexpectedDefaultRecovery`: unexpected default payoff ceiling
  $\Phi_i(r, t) = \sum_{k=i+1}^N C_k Z(r, t; T_k) + F Z(r, t; T_N)$ in (2.4).
* `Papers.arxiv_1709_06517.terminalBondPayoff`, `Papers.arxiv_1709_06517.couponDatePayoff`:
  terminal payoff at $T_N$ and structural/jump interface condition at coupon dates $T_{i+1}$ in
  (2.4).
* `Papers.arxiv_1709_06517.twoFactorBondPDEOp`, `Papers.arxiv_1709_06517.logPriceBondPDEOp`,
  `Papers.arxiv_1709_06517.logPriceBondPDEOp_eq_twoFactorBondPDEOp`: the two-factor corporate bond
  PDE operator (2.4) in $(V, r, t)$ coordinates and its exact equivalence under $V = e^x$ with the
  constant-diffusion PDE operator (3.1) in $(x, r, t)$ coordinates.

## Source correspondence

* Equations (2.1)–(2.3) (Section 2, lines 112–125): `vasicekDrift`, `vasicekB`,
  `vasicekA`, `vasicekZeroCouponBond`, `vasicekZeroCouponBond_self`,
  `vasicekZeroCouponBond_solves_pde`.
* Remark 1 (Section 2, line 174): `vasicekZeroCouponBond_const_rate_eq_bondPrice`,
  `twoFactorBondPDEOp_structural_limit`.
* Equation (2.4) (Section 2, lines 153–170): `unexpectedDefaultRecovery`, `terminalBondPayoff`,
  `couponDatePayoff`, `twoFactorBondPDEOp`.
* Equation (3.1) (Section 3, lines 210–222): `logPriceBondPDEOp`,
  `logPriceBondPDEOp_eq_twoFactorBondPDEOp`.

## Formalization notes

* Equation (2.3) (`NA_4_unified_2_factor_fixed_discrete_coupon.TEX`, line 124) prints
  $\tilde{B}(t, T) = (1 - e^{a_2(T - t)}) / a_2$ with $+a_2(T - t)$ in the exponent, and Equation
  (2.2) prints $\tilde{A}(r, T)$ for $\tilde{A}(t, T)$ while Equation (2.1) omits
  $\partial Z / \partial r$ after $a_r(r, t)$. Using the standard Vasicek exponent $-a_2(T - t)$
  restores exact satisfaction of the Vasicek PDE (2.1) and agreement with Figure 4.9(b); see
  `README.md` (`## Formalization Notes`, Item 1) and `ErrataCounterexamples.lean`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Set

namespace Papers.arxiv_1709_06517

/-! ### Vasicek short-rate drift and affine zero-coupon bond pricing (Equations (2.1)–(2.3)) -/

/-- The mean-reverting Vasicek short-rate drift $a_r(r) = a_1 - a_2 r$. -/
def vasicekDrift (a₁ a₂ r : ℝ) : ℝ :=
  a₁ - a₂ * r

/-- Unfolding lemma for `vasicekDrift`. -/
theorem vasicekDrift_def (a₁ a₂ r : ℝ) : vasicekDrift a₁ a₂ r = a₁ - a₂ * r :=
  rfl

/-- At zero mean-reversion parameters, the Vasicek drift vanishes. -/
@[simp]
theorem vasicekDrift_zero (r : ℝ) : vasicekDrift 0 0 r = 0 := by
  simp [vasicekDrift_def]

/-- The affine Vasicek duration coefficient
$\tilde{B}(t, T) = \frac{1 - e^{-a_2(T - t)}}{a_2}$ for mean-reversion speed $a_2$. -/
def vasicekB (a₂ t T : ℝ) : ℝ :=
  (1 - exp (-a₂ * (T - t))) / a₂

/-- Unfolding lemma for `vasicekB`. -/
theorem vasicekB_def (a₂ t T : ℝ) :
    vasicekB a₂ t T = (1 - exp (-a₂ * (T - t))) / a₂ :=
  rfl

/-- At maturity $t = T$, the affine coefficient $\tilde{B}(T, T)$ vanishes. -/
@[simp]
theorem vasicekB_self (a₂ T : ℝ) : vasicekB a₂ T T = 0 := by
  simp [vasicekB_def]

/-- For positive mean-reversion speed $a_2 > 0$ and $t < T$, $\tilde{B}(t, T) > 0$. -/
theorem vasicekB_pos {a₂ t T : ℝ} (ha₂ : 0 < a₂) (htT : t < T) :
    0 < vasicekB a₂ t T := by
  rw [vasicekB_def]
  apply div_pos _ ha₂
  have hneg : -a₂ * (T - t) < 0 := by nlinarith
  linarith [exp_lt_one_iff.mpr hneg]

/-- For positive mean-reversion speed $a_2 > 0$ and $t \le T$, $0 \le \tilde{B}(t, T)$. -/
theorem vasicekB_nonneg {a₂ t T : ℝ} (ha₂ : 0 < a₂) (htT : t ≤ T) :
    0 ≤ vasicekB a₂ t T := by
  rcases eq_or_lt_of_le htT with rfl | hlt
  · simp
  · exact (vasicekB_pos ha₂ hlt).le

/-- The time derivative of $\tilde{B}(t, T)$ satisfies the Riccati ODE
$\partial_t \tilde{B}(t, T) = a_2 \tilde{B}(t, T) - 1$ whenever $a_2 \ne 0$. -/
theorem hasDerivAt_vasicekB {a₂ : ℝ} (ha₂ : a₂ ≠ 0) (t T : ℝ) :
    HasDerivAt (fun s ↦ vasicekB a₂ s T) (a₂ * vasicekB a₂ t T - 1) t := by
  have hlin : HasDerivAt (fun s ↦ -a₂ * (T - s)) a₂ t := by
    have hsub : HasDerivAt (fun s ↦ T - s) (-1) t := (hasDerivAt_id t).const_sub T
    simpa [mul_comm] using hsub.const_mul (-a₂)
  have hexp : HasDerivAt (fun s ↦ exp (-a₂ * (T - s))) (exp (-a₂ * (T - t)) * a₂) t :=
    hlin.exp
  have hnum : HasDerivAt (fun s ↦ 1 - exp (-a₂ * (T - s))) (-(exp (-a₂ * (T - t)) * a₂)) t :=
    hexp.const_sub 1
  have hdiv := hnum.div_const a₂
  convert hdiv using 1
  · exact funext fun s ↦ vasicekB_def a₂ s T
  · rw [vasicekB_def]
    field_simp [ha₂]
    ring

/-- The affine Vasicek intercept coefficient
$\tilde{A}(t, T) = -\int_t^T \left[a_1 \tilde{B}(u, T) - \frac{1}{2} S_r^2 \tilde{B}^2(u, T)\right]
du$. -/
def vasicekA (a₁ a₂ Sᵣ t T : ℝ) : ℝ :=
  -∫ u in t..T, (a₁ * vasicekB a₂ u T - Sᵣ ^ 2 * vasicekB a₂ u T ^ 2 / 2)

/-- Unfolding lemma for `vasicekA`. -/
theorem vasicekA_def (a₁ a₂ Sᵣ t T : ℝ) :
    vasicekA a₁ a₂ Sᵣ t T =
      -∫ u in t..T, (a₁ * vasicekB a₂ u T - Sᵣ ^ 2 * vasicekB a₂ u T ^ 2 / 2) :=
  rfl

/-- At maturity $t = T$, the affine intercept $\tilde{A}(T, T)$ vanishes. -/
@[simp]
theorem vasicekA_self (a₁ a₂ Sᵣ T : ℝ) : vasicekA a₁ a₂ Sᵣ T T = 0 := by
  simp [vasicekA_def]

/-- Continuity of the integrand defining $\tilde{A}(t, T)$. -/
private theorem continuous_vasicekA_integrand (a₁ a₂ Sᵣ T : ℝ) :
    Continuous fun u ↦ a₁ * vasicekB a₂ u T - Sᵣ ^ 2 * vasicekB a₂ u T ^ 2 / 2 := by
  have hB : Continuous fun u ↦ vasicekB a₂ u T := by
    unfold vasicekB
    fun_prop
  fun_prop

/-- The time derivative of $\tilde{A}(t, T)$ satisfies
$\partial_t \tilde{A}(t, T) = a_1 \tilde{B}(t, T) - \frac{1}{2} S_r^2 \tilde{B}(t, T)^2$. -/
theorem hasDerivAt_vasicekA (a₁ a₂ Sᵣ t T : ℝ) :
    HasDerivAt (fun s ↦ vasicekA a₁ a₂ Sᵣ s T)
      (a₁ * vasicekB a₂ t T - Sᵣ ^ 2 * vasicekB a₂ t T ^ 2 / 2) t := by
  have hcont := continuous_vasicekA_integrand a₁ a₂ Sᵣ T
  have hint := intervalIntegral.integral_hasDerivAt_left
    (hcont.intervalIntegrable t T) (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
  convert hint.neg using 1
  · exact funext fun s ↦ vasicekA_def a₁ a₂ Sᵣ s T
  · ring

/-- Price $Z(r, t; T) = \exp(\tilde{A}(t, T) - \tilde{B}(t, T) r)$ of a default-free zero-coupon
bond with maturity $T$ and face value $1$ in the Vasicek short-rate model (Equation (2.2)). -/
def vasicekZeroCouponBond (a₁ a₂ Sᵣ r t T : ℝ) : ℝ :=
  exp (vasicekA a₁ a₂ Sᵣ t T - vasicekB a₂ t T * r)

/-- Unfolding lemma for `vasicekZeroCouponBond`. -/
theorem vasicekZeroCouponBond_def (a₁ a₂ Sᵣ r t T : ℝ) :
    vasicekZeroCouponBond a₁ a₂ Sᵣ r t T =
      exp (vasicekA a₁ a₂ Sᵣ t T - vasicekB a₂ t T * r) :=
  rfl

/-- The Vasicek zero-coupon bond price is strictly positive. -/
theorem vasicekZeroCouponBond_pos (a₁ a₂ Sᵣ r t T : ℝ) :
    0 < vasicekZeroCouponBond a₁ a₂ Sᵣ r t T :=
  exp_pos _

/-- Terminal condition $Z(r, T; T) = 1$ of Equation (2.1). -/
@[simp]
theorem vasicekZeroCouponBond_self (a₁ a₂ Sᵣ r T : ℝ) :
    vasicekZeroCouponBond a₁ a₂ Sᵣ r T T = 1 := by
  simp [vasicekZeroCouponBond_def]

/-- First short-rate derivative $\partial_r Z(r, t; T) = -\tilde{B}(t, T) Z(r, t; T)$. -/
theorem hasDerivAt_vasicekZeroCouponBond_rate (a₁ a₂ Sᵣ r t T : ℝ) :
    HasDerivAt (fun ρ ↦ vasicekZeroCouponBond a₁ a₂ Sᵣ ρ t T)
      (-vasicekB a₂ t T * vasicekZeroCouponBond a₁ a₂ Sᵣ r t T) r := by
  have hlin : HasDerivAt (fun ρ ↦ vasicekA a₁ a₂ Sᵣ t T - vasicekB a₂ t T * ρ)
      (-vasicekB a₂ t T) r := by
    simpa using ((hasDerivAt_id r).const_mul (vasicekB a₂ t T)).const_sub (vasicekA a₁ a₂ Sᵣ t T)
  convert hlin.exp using 1
  · exact funext fun ρ ↦ vasicekZeroCouponBond_def a₁ a₂ Sᵣ ρ t T
  · rw [vasicekZeroCouponBond_def]
    ring

/-- Second short-rate derivative $\partial_{rr} Z(r, t; T) = \tilde{B}^2(t, T) Z(r, t; T)$. -/
theorem hasDerivAt_vasicekZeroCouponBond_rate_second (a₁ a₂ Sᵣ r t T : ℝ) :
    HasDerivAt (fun ρ ↦ -vasicekB a₂ t T * vasicekZeroCouponBond a₁ a₂ Sᵣ ρ t T)
      (vasicekB a₂ t T ^ 2 * vasicekZeroCouponBond a₁ a₂ Sᵣ r t T) r := by
  have h1 := (hasDerivAt_vasicekZeroCouponBond_rate a₁ a₂ Sᵣ r t T).const_mul (-vasicekB a₂ t T)
  convert h1 using 1
  ring

/-- Time derivative
$\partial_t Z(r, t; T) = (\partial_t \tilde{A}(t, T) - \partial_t \tilde{B}(t, T) r) Z(r, t; T)$. -/
theorem hasDerivAt_vasicekZeroCouponBond_time {a₂ : ℝ} (ha₂ : a₂ ≠ 0)
    (a₁ Sᵣ r t T : ℝ) :
    HasDerivAt (fun s ↦ vasicekZeroCouponBond a₁ a₂ Sᵣ r s T)
      (((a₁ * vasicekB a₂ t T - Sᵣ ^ 2 * vasicekB a₂ t T ^ 2 / 2) -
        (a₂ * vasicekB a₂ t T - 1) * r) * vasicekZeroCouponBond a₁ a₂ Sᵣ r t T) t := by
  have hA := hasDerivAt_vasicekA a₁ a₂ Sᵣ t T
  have hB := (hasDerivAt_vasicekB ha₂ t T).mul_const r
  have hexp := (hA.sub hB).exp
  have hfun : ((fun s ↦ vasicekA a₁ a₂ Sᵣ s T) - fun s ↦ vasicekB a₂ s T * r) =
      fun s ↦ vasicekA a₁ a₂ Sᵣ s T - vasicekB a₂ s T * r := rfl
  rw [hfun] at hexp
  convert hexp using 1
  · exact funext fun s ↦ vasicekZeroCouponBond_def a₁ a₂ Sᵣ r s T
  · rw [vasicekZeroCouponBond_def]
    ring

/-- **Vasicek zero-coupon bond PDE verification (Equation (2.1))**:
for $a_2 \ne 0$, $Z(r, t; T) = \exp(\tilde{A}(t, T) - \tilde{B}(t, T) r)$ solves
$$\frac{\partial Z}{\partial t} + \frac{1}{2} S_r^2 \frac{\partial^2 Z}{\partial r^2}
  + (a_1 - a_2 r) \frac{\partial Z}{\partial r} - r Z = 0.$$ -/
theorem vasicekZeroCouponBond_solves_pde {a₂ : ℝ} (ha₂ : a₂ ≠ 0) (a₁ Sᵣ r t T : ℝ) :
    deriv (fun s ↦ vasicekZeroCouponBond a₁ a₂ Sᵣ r s T) t +
      (1 / 2) * Sᵣ ^ 2 *
        deriv (deriv (fun ρ ↦ vasicekZeroCouponBond a₁ a₂ Sᵣ ρ t T)) r +
      vasicekDrift a₁ a₂ r *
        deriv (fun ρ ↦ vasicekZeroCouponBond a₁ a₂ Sᵣ ρ t T) r -
      r * vasicekZeroCouponBond a₁ a₂ Sᵣ r t T = 0 := by
  have hZt : deriv (fun s ↦ vasicekZeroCouponBond a₁ a₂ Sᵣ r s T) t =
      ((a₁ * vasicekB a₂ t T - Sᵣ ^ 2 * vasicekB a₂ t T ^ 2 / 2) -
        (a₂ * vasicekB a₂ t T - 1) * r) * vasicekZeroCouponBond a₁ a₂ Sᵣ r t T :=
    (hasDerivAt_vasicekZeroCouponBond_time ha₂ a₁ Sᵣ r t T).deriv
  have hZr_fn : deriv (fun ρ ↦ vasicekZeroCouponBond a₁ a₂ Sᵣ ρ t T) =
      fun ρ ↦ -vasicekB a₂ t T * vasicekZeroCouponBond a₁ a₂ Sᵣ ρ t T :=
    funext fun ρ ↦ (hasDerivAt_vasicekZeroCouponBond_rate a₁ a₂ Sᵣ ρ t T).deriv
  have hZrr : deriv (deriv (fun ρ ↦ vasicekZeroCouponBond a₁ a₂ Sᵣ ρ t T)) r =
      vasicekB a₂ t T ^ 2 * vasicekZeroCouponBond a₁ a₂ Sᵣ r t T := by
    rw [hZr_fn]
    exact (hasDerivAt_vasicekZeroCouponBond_rate_second a₁ a₂ Sᵣ r t T).deriv
  rw [hZt, hZrr, congrFun hZr_fn r, vasicekDrift_def]
  ring

/-- **Constant-rate reduction (Remark 1)**: when $a_2 \ne 0$, $a_1 = a_2 r$, and $S_r = 0$, the
zero-coupon bond price is $e^{-r(T - t)}$, matching the deterministic discount factor
`TauCeti.Finance.bondPrice (fun _ ↦ r) 1 t / TauCeti.Finance.bondPrice (fun _ ↦ r) 1 T`. -/
theorem vasicekZeroCouponBond_const_rate_eq_bondPrice {a₂ : ℝ} (ha₂ : a₂ ≠ 0) (r t T : ℝ) :
    vasicekZeroCouponBond (a₂ * r) a₂ 0 r t T =
      TauCeti.Finance.bondPrice (fun _ ↦ r) 1 t /
        TauCeti.Finance.bondPrice (fun _ ↦ r) 1 T := by
  have hB_deriv : ∀ u ∈ uIcc t T,
      HasDerivAt (fun s ↦ r * vasicekB a₂ s T + r * s)
        (a₂ * r * vasicekB a₂ u T - 0 ^ 2 * vasicekB a₂ u T ^ 2 / 2) u := by
    intro u _
    have h1 := (hasDerivAt_vasicekB ha₂ u T).const_mul r
    have h2 := (hasDerivAt_id u).const_mul r
    have hsum := h1.add h2
    have hfun : ((fun s ↦ r * vasicekB a₂ s T) + fun s ↦ r * id s) =
        fun s ↦ r * vasicekB a₂ s T + r * s := rfl
    rw [hfun] at hsum
    convert hsum using 1
    ring
  have hint : ∫ u in t..T, (a₂ * r * vasicekB a₂ u T - 0 ^ 2 * vasicekB a₂ u T ^ 2 / 2) =
      (r * vasicekB a₂ T T + r * T) - (r * vasicekB a₂ t T + r * t) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt hB_deriv ?_
    exact (continuous_vasicekA_integrand (a₂ * r) a₂ 0 T).intervalIntegrable t T
  rw [vasicekZeroCouponBond_def, vasicekA_def, hint, vasicekB_self]
  simp only [TauCeti.Finance.bondPrice_const, one_mul, ← exp_sub]
  congr 1
  ring

/-! ### Unified two-factor corporate bond model and log-price transformation (Eqs. (2.4), (3.1)) -/

/-- Unexpected default recovery benchmark on $(T_i, T_{i+1})$ (Equation (2.4)):
$$\Phi_i(r, t) = \sum_{j=i+1}^{N} C_j Z(r, t; T_j) + F Z(r, t; T_N)
  = \sum_{k=i}^{M} C_{k+1} Z(r, t; T_{k+1}) + F Z(r, t; T_{M+1}),$$
for $N = M + 1$ coupon dates $T_0 < T_1 < \dots < T_{M+1}$ (`T : Fin (M + 2) → ℝ`) and fixed
coupons $C_1, \dots, C_{M+1}$ (`C : Fin (M + 1) → ℝ`, where `C k` denotes $C_{k+1}$ paid at
`T k.succ`). -/
def unexpectedDefaultRecovery {M : ℕ} (a₁ a₂ Sᵣ : ℝ) (T : Fin (M + 2) → ℝ)
    (C : Fin (M + 1) → ℝ) (F : ℝ) (i : Fin (M + 1)) (r t : ℝ) : ℝ :=
  (∑ k ∈ Finset.Ici i, C k * vasicekZeroCouponBond a₁ a₂ Sᵣ r t (T k.succ)) +
    F * vasicekZeroCouponBond a₁ a₂ Sᵣ r t (T (Fin.last (M + 1)))

/-- Unfolding lemma for `unexpectedDefaultRecovery`. -/
theorem unexpectedDefaultRecovery_def {M : ℕ} (a₁ a₂ Sᵣ : ℝ) (T : Fin (M + 2) → ℝ)
    (C : Fin (M + 1) → ℝ) (F : ℝ) (i : Fin (M + 1)) (r t : ℝ) :
    unexpectedDefaultRecovery a₁ a₂ Sᵣ T C F i r t =
      (∑ k ∈ Finset.Ici i, C k * vasicekZeroCouponBond a₁ a₂ Sᵣ r t (T k.succ)) +
        F * vasicekZeroCouponBond a₁ a₂ Sᵣ r t (T (Fin.last (M + 1))) :=
  rfl

/-- On the final period $i = N - 1$ (`Fin.last M`),
$\Phi_{N-1}(r, t) = (F + C_N) Z(r, t; T_N)$. -/
@[simp]
theorem unexpectedDefaultRecovery_last {M : ℕ} (a₁ a₂ Sᵣ : ℝ) (T : Fin (M + 2) → ℝ)
    (C : Fin (M + 1) → ℝ) (F r t : ℝ) :
    unexpectedDefaultRecovery a₁ a₂ Sᵣ T C F (Fin.last M) r t =
      (F + C (Fin.last M)) * vasicekZeroCouponBond a₁ a₂ Sᵣ r t (T (Fin.last (M + 1))) := by
  have hsing : Finset.Ici (Fin.last M) = {Fin.last M} := by
    ext k
    simp only [Finset.mem_Ici, Finset.mem_singleton]
    exact ⟨fun h ↦ le_antisymm (Fin.le_last k) h, fun h ↦ h ▸ le_rfl⟩
  rw [unexpectedDefaultRecovery_def, hsing, Finset.sum_singleton, Fin.succ_last]
  ring

/-- When coupons $C_k \ge 0$ and face value $F \ge 0$, the unexpected default benchmark
$\Phi_i(r, t)$ is nonnegative. -/
theorem unexpectedDefaultRecovery_nonneg {M : ℕ} (a₁ a₂ Sᵣ : ℝ) (T : Fin (M + 2) → ℝ)
    {C : Fin (M + 1) → ℝ} (hC : ∀ k, 0 ≤ C k) {F : ℝ} (hF : 0 ≤ F) (i : Fin (M + 1))
    (r t : ℝ) :
    0 ≤ unexpectedDefaultRecovery a₁ a₂ Sᵣ T C F i r t := by
  rw [unexpectedDefaultRecovery_def]
  refine add_nonneg (Finset.sum_nonneg fun k _ ↦ ?_) ?_
  · exact mul_nonneg (hC k) (vasicekZeroCouponBond_pos a₁ a₂ Sᵣ r t (T k.succ)).le
  · exact mul_nonneg hF (vasicekZeroCouponBond_pos a₁ a₂ Sᵣ r t (T (Fin.last (M + 1)))).le

/-- Terminal bond payoff at maturity $t = T_N$ (Equation (2.4)):
$$B_{N-1}(V, r, T_N) = (F + C_N)\mathbf{1}_{\{V \ge F + C_N\}}
  + \delta V \mathbf{1}_{\{V < F + C_N\}}.$$ -/
def terminalBondPayoff (F CN δ V : ℝ) : ℝ :=
  if F + CN ≤ V then F + CN else δ * V

/-- Unfolding lemma for `terminalBondPayoff`. -/
theorem terminalBondPayoff_def (F CN δ V : ℝ) :
    terminalBondPayoff F CN δ V = if F + CN ≤ V then F + CN else δ * V :=
  rfl

/-- Coupon-date interface payoff at $t = T_{i+1}$ for $0 \le i \le N - 2$ (Equation (2.4)):
$$B_i(V, r, T_{i+1}) = (B_{i+1} + C_{i+1})\mathbf{1}_{\{V \ge B_{i+1} + C_{i+1}\}}
  + \delta V \mathbf{1}_{\{V < B_{i+1} + C_{i+1}\}}.$$ -/
def couponDatePayoff (Bnext Cnext δ V : ℝ) : ℝ :=
  if Bnext + Cnext ≤ V then Bnext + Cnext else δ * V

/-- Unfolding lemma for `couponDatePayoff`. -/
theorem couponDatePayoff_def (Bnext Cnext δ V : ℝ) :
    couponDatePayoff Bnext Cnext δ V = if Bnext + Cnext ≤ V then Bnext + Cnext else δ * V :=
  rfl

/-- When $0 \le \delta \le 1$, $0 \le V$, and $0 \le B_{i+1} + C_{i+1}$, the coupon-date payoff
never exceeds the solvent value $B_{i+1} + C_{i+1}$ and is nonnegative. -/
theorem couponDatePayoff_bounds {Bnext Cnext δ V : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hV : 0 ≤ V) (hBC : 0 ≤ Bnext + Cnext) :
    0 ≤ couponDatePayoff Bnext Cnext δ V ∧ couponDatePayoff Bnext Cnext δ V ≤ Bnext + Cnext := by
  rw [couponDatePayoff_def]
  split_ifs with h
  · exact ⟨hBC, le_rfl⟩
  · push Not at h
    refine ⟨mul_nonneg hδ0 hV, ?_⟩
    nlinarith

/-- Parabolic PDE differential operator of the unified two-factor corporate bond model (Equation
(2.4)) in $(V, r, t)$ coordinates, evaluated at $(V, r, t)$ from the time derivative $B_t$,
spatial derivatives $B_V, B_{VV}, B_{Vr}$, short-rate derivatives $B_r, B_{rr}$, and function
value $B_0$. -/
def twoFactorBondPDEOp
    (SV Sr ρ b a₁ a₂ lam delta Phi V r B0 Bt BV BVV BVr Br Brr : ℝ) : ℝ :=
  Bt + (1 / 2) * (SV ^ 2 * V ^ 2 * BVV + 2 * ρ * SV * Sr * V * BVr + Sr ^ 2 * Brr) +
    (r - b) * V * BV + vasicekDrift a₁ a₂ r * Br - (r + lam) * B0 +
    lam * min (delta * V) Phi

/-- Unfolding lemma for `twoFactorBondPDEOp`. -/
theorem twoFactorBondPDEOp_def
    (SV Sr ρ b a₁ a₂ lam delta Phi V r B0 Bt BV BVV BVr Br Brr : ℝ) :
    twoFactorBondPDEOp SV Sr ρ b a₁ a₂ lam delta Phi V r B0 Bt BV BVV BVr Br Brr =
      Bt + (1 / 2) * (SV ^ 2 * V ^ 2 * BVV + 2 * ρ * SV * Sr * V * BVr + Sr ^ 2 * Brr) +
        (r - b) * V * BV + vasicekDrift a₁ a₂ r * Br - (r + lam) * B0 +
        lam * min (delta * V) Phi :=
  rfl

/-- Structural model limit ($\lambda = 0$, Agliardi [1], Remark 1): the inhomogeneous
default-recovery term disappears and the discount rate reduces to $r$. -/
theorem twoFactorBondPDEOp_structural_limit
    (SV Sr ρ b a₁ a₂ delta Phi V r B0 Bt BV BVV BVr Br Brr : ℝ) :
    twoFactorBondPDEOp SV Sr ρ b a₁ a₂ 0 delta Phi V r B0 Bt BV BVV BVr Br Brr =
      Bt + (1 / 2) * (SV ^ 2 * V ^ 2 * BVV + 2 * ρ * SV * Sr * V * BVr + Sr ^ 2 * Brr) +
        (r - b) * V * BV + vasicekDrift a₁ a₂ r * Br - r * B0 := by
  simp [twoFactorBondPDEOp_def]

/-- Constant-coefficient log-space PDE operator (Equation (3.1)) obtained under the change of
variables $V = e^x$, evaluated at $(x, r, t)$ from $B_t, B_x, B_{xx}, B_{xr}, B_r, B_{rr}$ and
function value $B_0$. -/
def logPriceBondPDEOp
    (Sx Sr ρ b a₁ a₂ lam delta Phi x r B0 Bt Bx Bxx Bxr Br Brr : ℝ) : ℝ :=
  Bt + (1 / 2) * (Sx ^ 2 * Bxx + 2 * ρ * Sx * Sr * Bxr + Sr ^ 2 * Brr) +
    (r - b - Sx ^ 2 / 2) * Bx + vasicekDrift a₁ a₂ r * Br - (r + lam) * B0 +
    lam * min (delta * exp x) Phi

/-- Unfolding lemma for `logPriceBondPDEOp`. -/
theorem logPriceBondPDEOp_def
    (Sx Sr ρ b a₁ a₂ lam delta Phi x r B0 Bt Bx Bxx Bxr Br Brr : ℝ) :
    logPriceBondPDEOp Sx Sr ρ b a₁ a₂ lam delta Phi x r B0 Bt Bx Bxx Bxr Br Brr =
      Bt + (1 / 2) * (Sx ^ 2 * Bxx + 2 * ρ * Sx * Sr * Bxr + Sr ^ 2 * Brr) +
        (r - b - Sx ^ 2 / 2) * Bx + vasicekDrift a₁ a₂ r * Br - (r + lam) * B0 +
        lam * min (delta * exp x) Phi :=
  rfl

/-- **Exact equivalence of $(V, r, t)$ PDE (2.4) and log-space $(x, r, t)$ PDE (3.1)**:
under $V = e^x$, the chain-rule relations $B_x = V B_V$, $B_{xx} = V B_V + V^2 B_{VV}$, and
$B_{xr} = V B_{Vr}$ identify `logPriceBondPDEOp` identically with `twoFactorBondPDEOp`. -/
theorem logPriceBondPDEOp_eq_twoFactorBondPDEOp
    (Sx Sr ρ b a₁ a₂ lam delta Phi x r B0 Bt BV BVV BVr Br Brr : ℝ) :
    logPriceBondPDEOp Sx Sr ρ b a₁ a₂ lam delta Phi x r B0 Bt
        (exp x * BV) (exp x * BV + exp x ^ 2 * BVV) (exp x * BVr) Br Brr =
      twoFactorBondPDEOp Sx Sr ρ b a₁ a₂ lam delta Phi (exp x) r B0 Bt BV BVV BVr Br Brr := by
  rw [logPriceBondPDEOp_def, twoFactorBondPDEOp_def]
  ring

end Papers.arxiv_1709_06517
