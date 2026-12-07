module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arezoo Khatibi, Omid Khatibi, "Criteria for
   the Application of Double Exponential Transformation", arXiv:1704.05752 (v2),
   https://arxiv.org/abs/1704.05752. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Ooura–Mori Double-Exponential Transformation for Fourier Integrals

This module formalizes the Ooura–Mori double-exponential coordinate transformation
$\varphi_k : \mathbb{R} \to (0, \infty)$ used in Section 5 of Arezoo Khatibi and Omid Khatibi,
*Criteria for the Application of Double Exponential Transformation* (`arXiv:1704.05752v2`),
together with its global real-analyticity and smoothness, positivity, asymptotic expansion
$\varphi_k(t) - t \to 0$ as $t \to +\infty$, double-exponential derivative decay
$|\varphi_k'(t)| = O(\exp(-c e^{-t}))$ for $0 < c < k / 2$ as $t \to -\infty$ and sharpness at
$c = k / 2$, global monotonicity and surjectivity onto $(0, \infty)$ for $k \ge 2$, and improper
Lebesgue pullback identities for Fourier sine and cosine integrals.

## Main declarations

- `Papers.arxiv_1704_05752.oouraMoriMap`, `Papers.arxiv_1704_05752.oouraMoriDeriv`,
  `Papers.arxiv_1704_05752.oouraMoriSecondTerm`, `Papers.arxiv_1704_05752.oouraMoriSinPullback`,
  `Papers.arxiv_1704_05752.oouraMoriCosPullback`,
  `Papers.arxiv_1704_05752.oouraMoriSinQuadTrunc`, `Papers.arxiv_1704_05752.oouraMoriSinQuadInf`:
  Ooura–Mori coordinate map, derivative, pullbacks, and truncated/infinite sine quadrature sums,
  with `_def` and `0` evaluation API lemmas.
- `Papers.arxiv_1704_05752.oouraMoriMap_pos`, `Papers.arxiv_1704_05752.oouraMoriMap_eq_inv_dslope`,
  `Papers.arxiv_1704_05752.analyticAt_oouraMoriMap`,
  `Papers.arxiv_1704_05752.contDiff_oouraMoriMap`,
  `Papers.arxiv_1704_05752.hasDerivAt_oouraMoriMap`,
  `Papers.arxiv_1704_05752.continuous_oouraMoriDeriv`: positivity, removable-singularity `dslope`
  representation, global real-analyticity, $C^\infty$ smoothness, and everywhere differentiability.
- `Papers.arxiv_1704_05752.tendsto_oouraMoriMap_atBot`,
  `Papers.arxiv_1704_05752.tendsto_oouraMoriMap_atTop`,
  `Papers.arxiv_1704_05752.abs_oouraMoriMap_sub_le`,
  `Papers.arxiv_1704_05752.tendsto_oouraMoriMap_sub_id_atTop`: global asymptotic behavior as
  $t \to -\infty$ and $t \to +\infty$.
- `Papers.arxiv_1704_05752.oouraMoriDeriv_pos_of_two_le`,
  `Papers.arxiv_1704_05752.strictMono_oouraMoriMap_of_two_le`,
  `Papers.arxiv_1704_05752.range_oouraMoriMap_of_two_le`: strict positivity of $\varphi_k'$, strict
  monotonicity of $\varphi_k$, and surjectivity onto $(0, \infty)$ when $k \ge 2$.
- `Papers.arxiv_1704_05752.exp_gt_mul_of_two_mul_lt`,
  `Papers.arxiv_1704_05752.tendsto_abs_one_sub_exp_div_atBot`,
  `Papers.arxiv_1704_05752.exists_abs_one_sub_exp_gt_half_atBot`,
  `Papers.arxiv_1704_05752.exists_abs_one_sub_exp_gt_half_atTop`,
  `Papers.arxiv_1704_05752.tendsto_sub_mul_exp_neg_atBot`,
  `Papers.arxiv_1704_05752.tendsto_neg_sub_mul_exp_neg_atBot`,
  `Papers.arxiv_1704_05752.tendsto_abs_oouraMoriSecondTerm_mul_exp_atBot`,
  `Papers.arxiv_1704_05752.exists_abs_oouraMoriSecondTerm_le_doubleExp`,
  `Papers.arxiv_1704_05752.tendsto_abs_oouraMoriDeriv_mul_exp_atBot`,
  `Papers.arxiv_1704_05752.exists_abs_oouraMoriDeriv_le_doubleExp`,
  `Papers.arxiv_1704_05752.exists_abs_oouraMoriDeriv_le_quarter`,
  `Papers.arxiv_1704_05752.tendsto_oouraMoriDeriv_atBot`,
  `Papers.arxiv_1704_05752.tendsto_abs_oouraMoriDeriv_mul_exp_half_atBot`: double-exponential
  derivative decay for $0 < c < k / 2$ and sharpness at $c = k / 2$.
- `Papers.arxiv_1704_05752.integral_oouraMori_sin_eq`,
  `Papers.arxiv_1704_05752.integral_oouraMori_cos_eq`,
  `Papers.arxiv_1704_05752.integrable_oouraMori_pullback_iff`,
  `Papers.arxiv_1704_05752.integral_oouraMori_pullback_eq`,
  `Papers.arxiv_1704_05752.integrable_oouraMori_sin_pullback_iff`,
  `Papers.arxiv_1704_05752.integrable_oouraMori_cos_pullback_iff`,
  `Papers.arxiv_1704_05752.integral_oouraMori_sin_eq_of_two_le`,
  `Papers.arxiv_1704_05752.integral_oouraMori_cos_eq_of_two_le`,
  `Papers.arxiv_1704_05752.oouraMori_exp_sin_pullback_eq`: Fourier sine and cosine pullback
  identities.
-/

public section

noncomputable section

namespace Papers.arxiv_1704_05752

open Filter MeasureTheory Set intervalIntegral
open scoped Topology Real

/-! ### 1. Definitions and Basic Evaluation API -/

/-- Ooura–Mori double-exponential coordinate map
$\varphi_k(t) = \frac{t}{1 - \exp(-k \sinh t)}$ for $t \neq 0$, extended by $1 / k$ at $t = 0$. -/
@[expose]
def oouraMoriMap (k t : ℝ) : ℝ :=
  if t = 0 then 1 / k else t / (1 - Real.exp (-k * Real.sinh t))

/-- Derivative function $\varphi_k'(t)$ of the Ooura–Mori coordinate map, extended by $1 / 2$ at
$t = 0$. -/
@[expose]
def oouraMoriDeriv (k t : ℝ) : ℝ :=
  if t = 0 then 1 / 2
  else 1 / (1 - Real.exp (-k * Real.sinh t)) -
    k * t * Real.cosh t * Real.exp (-k * Real.sinh t) / (1 - Real.exp (-k * Real.sinh t)) ^ 2

/-- Second derivative term
$A(t) = \frac{k t \cosh t \, \exp(-k \sinh t)}{(1 - \exp(-k \sinh t))^2}$ in $\varphi_k'(t)$. -/
@[expose]
def oouraMoriSecondTerm (k t : ℝ) : ℝ :=
  k * t * Real.cosh t * Real.exp (-k * Real.sinh t) / (1 - Real.exp (-k * Real.sinh t)) ^ 2

/-- Ooura–Mori Fourier sine pullback integrand
$f(M \varphi_k(t) / w) \sin(M \varphi_k(t)) \frac{M \varphi_k'(t)}{w}$. -/
@[expose]
def oouraMoriSinPullback (f : ℝ → ℝ) (k M w t : ℝ) : ℝ :=
  f (M * oouraMoriMap k t / w) * Real.sin (M * oouraMoriMap k t) * (M * oouraMoriDeriv k t / w)

/-- Ooura–Mori shifted Fourier cosine pullback integrand
$f(M \varphi_k(t - \frac{\pi}{2M}) / w) \cos(M \varphi_k(t - \frac{\pi}{2M}))
\frac{M \varphi_k'(t - \frac{\pi}{2M})}{w}$. -/
@[expose]
def oouraMoriCosPullback (f : ℝ → ℝ) (k M w t : ℝ) : ℝ :=
  f (M * oouraMoriMap k (t - Real.pi / (2 * M)) / w) *
    Real.cos (M * oouraMoriMap k (t - Real.pi / (2 * M))) *
    (M * oouraMoriDeriv k (t - Real.pi / (2 * M)) / w)

/-- Truncated $(2N + 1)$-node Ooura–Mori Fourier sine quadrature rule with step size $h$. -/
@[expose]
def oouraMoriSinQuadTrunc (f : ℝ → ℝ) (k M w h : ℝ) (N : ℕ) : ℝ :=
  h * ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), oouraMoriSinPullback f k M w (j * h)

/-- Infinite Ooura–Mori Fourier sine quadrature series with step size $h$. -/
@[expose]
def oouraMoriSinQuadInf (f : ℝ → ℝ) (k M w h : ℝ) : ℝ :=
  ∑' j : ℤ, h * oouraMoriSinPullback f k M w (j * h)

/-- Defining formula for `oouraMoriMap`. -/
theorem oouraMoriMap_def (k t : ℝ) :
    oouraMoriMap k t = if t = 0 then 1 / k else t / (1 - Real.exp (-k * Real.sinh t)) := rfl

/-- Defining formula for `oouraMoriDeriv`. -/
theorem oouraMoriDeriv_def (k t : ℝ) :
    oouraMoriDeriv k t =
      if t = 0 then 1 / 2
      else 1 / (1 - Real.exp (-k * Real.sinh t)) -
        k * t * Real.cosh t * Real.exp (-k * Real.sinh t) /
          (1 - Real.exp (-k * Real.sinh t)) ^ 2 := rfl

/-- Defining formula for `oouraMoriSecondTerm`. -/
theorem oouraMoriSecondTerm_def (k t : ℝ) :
    oouraMoriSecondTerm k t =
      k * t * Real.cosh t * Real.exp (-k * Real.sinh t) /
        (1 - Real.exp (-k * Real.sinh t)) ^ 2 := rfl

/-- Defining formula for `oouraMoriSinPullback`. -/
theorem oouraMoriSinPullback_def (f : ℝ → ℝ) (k M w t : ℝ) :
    oouraMoriSinPullback f k M w t =
      f (M * oouraMoriMap k t / w) * Real.sin (M * oouraMoriMap k t) *
        (M * oouraMoriDeriv k t / w) := rfl

/-- Defining formula for `oouraMoriCosPullback`. -/
theorem oouraMoriCosPullback_def (f : ℝ → ℝ) (k M w t : ℝ) :
    oouraMoriCosPullback f k M w t =
      f (M * oouraMoriMap k (t - Real.pi / (2 * M)) / w) *
        Real.cos (M * oouraMoriMap k (t - Real.pi / (2 * M))) *
        (M * oouraMoriDeriv k (t - Real.pi / (2 * M)) / w) := rfl

/-- Defining formula for `oouraMoriSinQuadTrunc`. -/
theorem oouraMoriSinQuadTrunc_def (f : ℝ → ℝ) (k M w h : ℝ) (N : ℕ) :
    oouraMoriSinQuadTrunc f k M w h N =
      h * ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), oouraMoriSinPullback f k M w (j * h) := rfl

/-- Defining formula for `oouraMoriSinQuadInf`. -/
theorem oouraMoriSinQuadInf_def (f : ℝ → ℝ) (k M w h : ℝ) :
    oouraMoriSinQuadInf f k M w h = ∑' j : ℤ, h * oouraMoriSinPullback f k M w (j * h) := rfl

/-- Value of `oouraMoriMap` at $t = 0$. -/
@[simp, grind =]
theorem oouraMoriMap_zero (k : ℝ) : oouraMoriMap k 0 = 1 / k := by
  simp [oouraMoriMap_def]

/-- Value of `oouraMoriDeriv` at $t = 0$. -/
@[simp, grind =]
theorem oouraMoriDeriv_zero (k : ℝ) : oouraMoriDeriv k 0 = 1 / 2 := by
  simp [oouraMoriDeriv_def]

/-- Value of `oouraMoriSecondTerm` at $t = 0$. -/
@[simp, grind =]
theorem oouraMoriSecondTerm_zero (k : ℝ) : oouraMoriSecondTerm k 0 = 0 := by
  simp [oouraMoriSecondTerm_def]

/-- Evaluation of `oouraMoriMap` away from $t = 0$. -/
theorem oouraMoriMap_of_ne_zero {k t : ℝ} (ht : t ≠ 0) :
    oouraMoriMap k t = t / (1 - Real.exp (-k * Real.sinh t)) := by
  rw [oouraMoriMap_def, ite_eq_right fun h ↦ absurd h ht]

/-- Evaluation of `oouraMoriDeriv` away from $t = 0$. -/
theorem oouraMoriDeriv_of_ne_zero {k t : ℝ} (ht : t ≠ 0) :
    oouraMoriDeriv k t =
      1 / (1 - Real.exp (-k * Real.sinh t)) - oouraMoriSecondTerm k t := by
  rw [oouraMoriDeriv_def, ite_eq_right fun h ↦ absurd h ht, oouraMoriSecondTerm_def]

/-- Truncated Ooura–Mori sine quadrature vanishes when the integrand is identically zero. -/
@[simp, grind =]
theorem oouraMoriSinQuadTrunc_zero_left (k M w h : ℝ) (N : ℕ) :
    oouraMoriSinQuadTrunc (fun _ ↦ 0) k M w h N = 0 := by
  simp [oouraMoriSinQuadTrunc_def, oouraMoriSinPullback_def]

/-- Truncated Ooura–Mori sine quadrature vanishes when step size $h = 0$. -/
@[simp, grind =]
theorem oouraMoriSinQuadTrunc_zero_step (f : ℝ → ℝ) (k M w : ℝ) (N : ℕ) :
    oouraMoriSinQuadTrunc f k M w 0 N = 0 := by
  simp [oouraMoriSinQuadTrunc_def]

/-- Infinite Ooura–Mori sine quadrature vanishes when the integrand is identically zero. -/
@[simp, grind =]
theorem oouraMoriSinQuadInf_zero_left (k M w h : ℝ) :
    oouraMoriSinQuadInf (fun _ ↦ 0) k M w h = 0 := by
  simp [oouraMoriSinQuadInf_def, oouraMoriSinPullback_def]

/-- Infinite Ooura–Mori sine quadrature vanishes when step size $h = 0$. -/
@[simp, grind =]
theorem oouraMoriSinQuadInf_zero_step (f : ℝ → ℝ) (k M w : ℝ) :
    oouraMoriSinQuadInf f k M w 0 = 0 := by
  simp [oouraMoriSinQuadInf_def]

/-! ### 2. Smoothness, Positivity, and Global Asymptotics -/

private lemma one_sub_exp_neg_mul_sinh_ne_zero {k t : ℝ} (hk : 0 < k) (ht : t ≠ 0) :
    1 - Real.exp (-k * Real.sinh t) ≠ 0 := by
  rcases lt_or_gt_of_ne ht with ht' | ht'
  · have hsinh : Real.sinh t < 0 := Real.sinh_neg_iff.mpr ht'
    have hexp : 1 < Real.exp (-k * Real.sinh t) :=
      Real.one_lt_exp_iff.mpr (mul_pos_of_neg_of_neg (neg_lt_zero.mpr hk) hsinh)
    linarith
  · have hsinh : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht'
    have hexp : Real.exp (-k * Real.sinh t) < 1 :=
      Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hk) hsinh)
    linarith

/-- For $k > 0$, `oouraMoriMap k t` is strictly positive for all $t \in \mathbb{R}$. -/
theorem oouraMoriMap_pos {k : ℝ} (hk : 0 < k) (t : ℝ) : 0 < oouraMoriMap k t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [oouraMoriMap_of_ne_zero ht.ne]
    have hexp : 1 < Real.exp (-k * Real.sinh t) :=
      Real.one_lt_exp_iff.mpr
        (mul_pos_of_neg_of_neg (neg_lt_zero.mpr hk) (Real.sinh_neg_iff.mpr ht))
    exact div_pos_of_neg_of_neg ht (by linarith)
  · rw [oouraMoriMap_zero]
    exact one_div_pos.mpr hk
  · rw [oouraMoriMap_of_ne_zero ht.ne']
    have hexp : Real.exp (-k * Real.sinh t) < 1 :=
      Real.exp_lt_one_iff.mpr
        (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hk) (Real.sinh_pos_iff.mpr ht))
    exact div_pos ht (by linarith)

private lemma hasDerivAt_one_sub_exp_neg_mul_sinh (k s : ℝ) :
    HasDerivAt (fun x ↦ 1 - Real.exp (-k * Real.sinh x))
      (k * Real.cosh s * Real.exp (-k * Real.sinh s)) s := by
  have h1 : HasDerivAt (fun x ↦ -k * Real.sinh x) (-k * Real.cosh s) s :=
    (Real.hasDerivAt_sinh s).const_mul (-k)
  exact (h1.exp.const_sub 1).congr_deriv (by ring)

/-- Divided-difference representation
$\varphi_k(t) = (\mathrm{dslope}(s \mapsto 1 - \exp(-k \sinh s), 0)(t))^{-1}$. -/
theorem oouraMoriMap_eq_inv_dslope (k t : ℝ) :
    oouraMoriMap k t = (dslope (fun s ↦ 1 - Real.exp (-k * Real.sinh s)) 0 t)⁻¹ := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [oouraMoriMap_zero, dslope_same, (hasDerivAt_one_sub_exp_neg_mul_sinh k 0).deriv]
    simp [one_div]
  · rw [oouraMoriMap_of_ne_zero ht, dslope_of_ne _ ht, slope_def_field]
    simp only [sub_zero, Real.sinh_zero, mul_zero, Real.exp_zero, sub_self]
    rw [inv_div]

private lemma analyticAt_one_sub_exp_neg_mul_sinh (k t : ℝ) :
    AnalyticAt ℝ (fun s ↦ 1 - Real.exp (-k * Real.sinh s)) t := by
  have hexp : AnalyticAt ℝ Real.exp (-k * Real.sinh t) :=
    Real.exp_eq_exp_ℝ ▸ NormedSpace.exp_analytic (-k * Real.sinh t)
  have hinner : AnalyticAt ℝ (fun s ↦ -k * Real.sinh s) t :=
    analyticAt_const.mul Real.analyticAt_sinh
  have hcomp : AnalyticAt ℝ (Real.exp ∘ fun s ↦ -k * Real.sinh s) t :=
    AnalyticAt.comp_of_eq (g := Real.exp) (f := fun s ↦ -k * Real.sinh s) hexp hinner rfl
  exact analyticAt_const.sub hcomp

private lemma dslope_one_sub_exp_ne_zero {k : ℝ} (hk : 0 < k) (t : ℝ) :
    dslope (fun s ↦ 1 - Real.exp (-k * Real.sinh s)) 0 t ≠ 0 := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [dslope_same, (hasDerivAt_one_sub_exp_neg_mul_sinh k 0).deriv]
    simp [hk.ne']
  · rw [dslope_of_ne _ ht, slope_def_field]
    simp only [sub_zero, Real.sinh_zero, mul_zero, Real.exp_zero, sub_self]
    exact div_ne_zero (one_sub_exp_neg_mul_sinh_ne_zero hk ht) ht

/-- For $k > 0$, `oouraMoriMap k` is real-analytic at every $t \in \mathbb{R}$. -/
theorem analyticAt_oouraMoriMap {k : ℝ} (hk : 0 < k) (t : ℝ) :
    AnalyticAt ℝ (oouraMoriMap k) t := by
  have hfn : oouraMoriMap k =
      fun s ↦ (dslope (fun x ↦ 1 - Real.exp (-k * Real.sinh x)) 0 s)⁻¹ :=
    funext (oouraMoriMap_eq_inv_dslope k)
  rw [hfn]
  exact ((analyticAt_one_sub_exp_neg_mul_sinh k t).dslope 0).inv
    (dslope_one_sub_exp_ne_zero hk t)

/-- For $k > 0$, `oouraMoriMap k` is smooth ($C^n$ for all $n \le \infty$) on
$\mathbb{R}$. -/
@[fun_prop]
theorem contDiff_oouraMoriMap {k : ℝ} (hk : 0 < k) {n : WithTop ℕ∞} :
    ContDiff ℝ n (oouraMoriMap k) :=
  (contDiff_iff_contDiffAt.mpr fun t ↦ (analyticAt_oouraMoriMap hk t).contDiffAt).of_le le_top

private lemma abs_sinh_sub_self_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |Real.sinh t - t| ≤ t ^ 3 := by
  have hp : |Real.exp t - ∑ m ∈ Finset.range 3, t ^ m / m.factorial| ≤
      |t| ^ 3 * ((3 : ℕ).succ / ((3 : ℕ).factorial * 3)) :=
    Real.exp_bound (by rwa [abs_of_nonneg ht0]) (by norm_num)
  have hn : |Real.exp (-t) - ∑ m ∈ Finset.range 3, (-t) ^ m / m.factorial| ≤
      |-t| ^ 3 * ((3 : ℕ).succ / ((3 : ℕ).factorial * 3)) :=
    Real.exp_bound (by rwa [abs_neg, abs_of_nonneg ht0]) (by norm_num)
  have hp' : |Real.exp t - (1 + t + t ^ 2 / 2)| ≤ t ^ 3 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hp
    rw [abs_of_nonneg ht0] at hp
    refine (le_trans (le_of_eq ?_) hp).trans ?_
    · congr 1; ring
    · nlinarith [pow_nonneg ht0 3]
  have hn' : |Real.exp (-t) - (1 - t + t ^ 2 / 2)| ≤ t ^ 3 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hn
    rw [abs_neg, abs_of_nonneg ht0] at hn
    refine (le_trans (le_of_eq ?_) hn).trans ?_
    · congr 1; ring
    · nlinarith [pow_nonneg ht0 3]
  have hsinh : Real.sinh t - t =
      ((Real.exp t - (1 + t + t ^ 2 / 2)) - (Real.exp (-t) - (1 - t + t ^ 2 / 2))) / 2 := by
    rw [Real.sinh_eq]; ring
  rw [hsinh, abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
  linarith [abs_sub (Real.exp t - (1 + t + t ^ 2 / 2)) (Real.exp (-t) - (1 - t + t ^ 2 / 2))]

private lemma tendsto_oouraMoriMap_slope_zero_right {k : ℝ} (hk : 0 < k) :
    Tendsto (fun t : ℝ ↦ t⁻¹ * (oouraMoriMap k t - oouraMoriMap k 0)) (𝓝[>] 0) (𝓝 (1 / 2)) := by
  let g : ℝ → ℝ := fun s ↦ 1 - Real.exp (-k * Real.sinh s)
  let num : ℝ → ℝ := fun t ↦ (Real.exp (-k * Real.sinh t) - 1 + k * t) / t ^ 2
  let den : ℝ → ℝ := fun t ↦ k * dslope g 0 t
  have hnum_bound : ∀ t ∈ Ioo (0 : ℝ) (min 1 (1 / (2 * k))),
      |num t - k ^ 2 / 2| ≤ (8 * k ^ 3 + k + 3 * k ^ 2 / 2) * t := by
    intro t ⟨ht0, htm⟩
    have ht1 : t ≤ 1 := le_trans htm.le (min_le_left _ _)
    have htk : t ≤ 1 / (2 * k) := le_trans htm.le (min_le_right _ _)
    have hsinh_sub : |Real.sinh t - t| ≤ t ^ 3 := abs_sinh_sub_self_le ht0.le ht1
    have hsinh_pos : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht0
    have hsinh_le : Real.sinh t ≤ 2 * t := by
      have h1 : Real.sinh t - t ≤ t ^ 3 := (abs_le.mp hsinh_sub).2
      have h2 : t ^ 3 ≤ t := by nlinarith [sq_nonneg t]
      linarith
    set u : ℝ := -k * Real.sinh t
    have hu_abs : |u| ≤ 1 := by
      rw [abs_mul, abs_neg, abs_of_pos hk, abs_of_pos hsinh_pos]
      calc k * Real.sinh t ≤ k * (2 * t) := mul_le_mul_of_nonneg_left hsinh_le hk.le
        _ ≤ k * (2 * (1 / (2 * k))) := by gcongr
        _ = 1 := by field_simp [hk.ne']
    have hexp_u : |Real.exp u - (1 + u + u ^ 2 / 2)| ≤ |u| ^ 3 := by
      have hb := Real.exp_bound hu_abs (by norm_num : 0 < 3)
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hb
      refine (le_trans (le_of_eq ?_) hb).trans ?_
      · congr 1; ring
      · nlinarith [pow_nonneg (abs_nonneg u) 3]
    have hu_cube : |u| ^ 3 ≤ 8 * k ^ 3 * t ^ 3 := by
      have habs : |u| ≤ 2 * k * t := by
        rw [abs_mul, abs_neg, abs_of_pos hk, abs_of_pos hsinh_pos]
        nlinarith
      calc |u| ^ 3 ≤ (2 * k * t) ^ 3 := pow_le_pow_left₀ (abs_nonneg u) habs 3
        _ = 8 * k ^ 3 * t ^ 3 := by ring
    have hsq_diff : |Real.sinh t ^ 2 - t ^ 2| ≤ 3 * t ^ 3 := by
      rw [show Real.sinh t ^ 2 - t ^ 2 = (Real.sinh t - t) * (Real.sinh t + t) by ring, abs_mul]
      have hsum_le : |Real.sinh t + t| ≤ 3 := by
        rw [abs_of_pos (by linarith)]
        linarith
      calc |Real.sinh t - t| * |Real.sinh t + t| ≤ t ^ 3 * 3 :=
            mul_le_mul hsinh_sub hsum_le (abs_nonneg _) (pow_nonneg ht0.le 3)
        _ = 3 * t ^ 3 := by ring
    have hdecomp : Real.exp u - 1 + k * t - k ^ 2 / 2 * t ^ 2 =
        (Real.exp u - (1 + u + u ^ 2 / 2)) - k * (Real.sinh t - t) +
          k ^ 2 / 2 * (Real.sinh t ^ 2 - t ^ 2) := by
      dsimp [u]; ring
    have hnum_mul : |Real.exp u - 1 + k * t - k ^ 2 / 2 * t ^ 2| ≤
        (8 * k ^ 3 + k + 3 * k ^ 2 / 2) * t ^ 3 := by
      rw [hdecomp]
      have htri1 := abs_add_le
        ((Real.exp u - (1 + u + u ^ 2 / 2)) - k * (Real.sinh t - t))
        (k ^ 2 / 2 * (Real.sinh t ^ 2 - t ^ 2))
      have htri2 := abs_sub (Real.exp u - (1 + u + u ^ 2 / 2)) (k * (Real.sinh t - t))
      have hk_term : |k * (Real.sinh t - t)| ≤ k * t ^ 3 := by
        rw [abs_mul, abs_of_pos hk]
        exact mul_le_mul_of_nonneg_left hsinh_sub hk.le
      have hk2_term : |k ^ 2 / 2 * (Real.sinh t ^ 2 - t ^ 2)| ≤ (3 * k ^ 2 / 2) * t ^ 3 := by
        rw [abs_mul, abs_of_pos (by positivity)]
        nlinarith
      linarith
    have hnum_eq : num t - k ^ 2 / 2 =
        (Real.exp u - 1 + k * t - k ^ 2 / 2 * t ^ 2) / t ^ 2 := by
      dsimp [num, u]
      field_simp [ht0.ne']
    rw [hnum_eq, abs_div, abs_of_pos (sq_pos_of_pos ht0), div_le_iff₀ (sq_pos_of_pos ht0)]
    calc |Real.exp u - 1 + k * t - k ^ 2 / 2 * t ^ 2|
        ≤ (8 * k ^ 3 + k + 3 * k ^ 2 / 2) * t ^ 3 := hnum_mul
      _ = (8 * k ^ 3 + k + 3 * k ^ 2 / 2) * t * t ^ 2 := by ring
  have hnum_tendsto : Tendsto num (𝓝[>] 0) (𝓝 (k ^ 2 / 2)) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    set C : ℝ := 8 * k ^ 3 + k + 3 * k ^ 2 / 2
    have hC : 0 < C := by positivity
    refine ⟨min (min 1 (1 / (2 * k))) (ε / C), by positivity, fun t ht hdist ↦ ?_⟩
    rw [Real.dist_eq, sub_zero] at hdist
    have ht_pos : 0 < t := ht
    rw [abs_of_pos ht_pos] at hdist
    have ht_mem : t ∈ Ioo (0 : ℝ) (min 1 (1 / (2 * k))) :=
      ⟨ht_pos, lt_of_lt_of_le hdist (min_le_left _ _)⟩
    rw [Real.dist_eq]
    calc |num t - k ^ 2 / 2| ≤ C * t := hnum_bound t ht_mem
      _ < C * (ε / C) := mul_lt_mul_of_pos_left
          (lt_of_lt_of_le hdist (min_le_right _ _)) hC
      _ = ε := mul_div_cancel₀ ε hC.ne'
  have hden_cont : ContinuousAt den 0 :=
    continuousAt_const.mul ((analyticAt_one_sub_exp_neg_mul_sinh k 0).dslope 0).continuousAt
  have hden_val : den 0 = k ^ 2 := by
    dsimp [den, g]
    rw [dslope_same, (hasDerivAt_one_sub_exp_neg_mul_sinh k 0).deriv]
    simp; ring
  have hden_tendsto : Tendsto den (𝓝[>] 0) (𝓝 (k ^ 2)) :=
    hden_val ▸ hden_cont.continuousWithinAt
  have hratio : Tendsto (fun t ↦ num t / den t) (𝓝[>] 0) (𝓝 ((k ^ 2 / 2) / k ^ 2)) :=
    hnum_tendsto.div hden_tendsto (pow_ne_zero 2 hk.ne')
  have hlim_eq : (k ^ 2 / 2) / k ^ 2 = 1 / 2 := by
    field_simp [hk.ne']
  rw [hlim_eq] at hratio
  refine hratio.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : t ≠ 0 := ne_of_gt ht
  have hdenom_ne : 1 - Real.exp (-k * Real.sinh t) ≠ 0 := one_sub_exp_neg_mul_sinh_ne_zero hk ht0
  dsimp [num, den, g]
  rw [oouraMoriMap_of_ne_zero ht0, oouraMoriMap_zero, dslope_of_ne _ ht0, slope_def_field]
  simp only [sub_zero, Real.sinh_zero, mul_zero, Real.exp_zero, sub_self]
  have hneg_mul : -k * Real.sinh t = -(k * Real.sinh t) := by ring
  rw [hneg_mul]
  field_simp [ht0, hk.ne', (by rwa [← hneg_mul] : 1 - Real.exp (-(k * Real.sinh t)) ≠ 0)]
  ring

/-- For $k > 0$, `oouraMoriMap k` has derivative `oouraMoriDeriv k t` at
every $t \in \mathbb{R}$. -/
theorem hasDerivAt_oouraMoriMap {k : ℝ} (hk : 0 < k) (t : ℝ) :
    HasDerivAt (oouraMoriMap k) (oouraMoriDeriv k t) t := by
  rcases eq_or_ne t 0 with rfl | ht
  · have hdiff : DifferentiableAt ℝ (oouraMoriMap k) 0 :=
      (analyticAt_oouraMoriMap hk 0).differentiableAt
    have hd : deriv (oouraMoriMap k) 0 = 1 / 2 :=
      tendsto_nhds_unique
        (by simpa [smul_eq_mul, zero_add] using hdiff.hasDerivAt.tendsto_slope_zero_right)
        (tendsto_oouraMoriMap_slope_zero_right hk)
    rw [oouraMoriDeriv_zero, ← hd]
    exact hdiff.hasDerivAt
  · have hev : oouraMoriMap k =ᶠ[𝓝 t] fun s ↦ s / (1 - Real.exp (-k * Real.sinh s)) := by
      filter_upwards [eventually_ne_nhds ht] with s hs
      exact oouraMoriMap_of_ne_zero hs
    have hnum : HasDerivAt (fun s : ℝ ↦ s) 1 t := hasDerivAt_id t
    have hden := hasDerivAt_one_sub_exp_neg_mul_sinh k t
    have hden_ne := one_sub_exp_neg_mul_sinh_ne_zero hk ht
    have hdiv := hnum.div hden hden_ne
    refine (hdiv.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [oouraMoriDeriv_def, ite_eq_right fun h ↦ absurd h ht]
    have hneg_mul : -k * Real.sinh t = -(k * Real.sinh t) := by ring
    rw [hneg_mul]
    field_simp [(by rwa [← hneg_mul] : 1 - Real.exp (-(k * Real.sinh t)) ≠ 0)]

/-- For $k > 0$, `oouraMoriDeriv k` is continuous on $\mathbb{R}$. -/
@[continuity, fun_prop]
theorem continuous_oouraMoriDeriv {k : ℝ} (hk : 0 < k) : Continuous (oouraMoriDeriv k) := by
  have hfn : oouraMoriDeriv k = deriv (oouraMoriMap k) :=
    funext fun t ↦ (hasDerivAt_oouraMoriMap hk t).deriv.symm
  rw [hfn]
  exact (contDiff_oouraMoriMap hk (n := 2)).continuous_deriv (by norm_num)

/-- For $k > 0$, $\varphi_k(t) \to 0$ as $t \to -\infty$. -/
theorem tendsto_oouraMoriMap_atBot {k : ℝ} (hk : 0 < k) :
    Tendsto (oouraMoriMap k) atBot (𝓝 0) := by
  have hupper : ∀ t ≤ -1, oouraMoriMap k t ≤ 8 / (k * (-t)) := by
    intro t ht
    have ht_neg : t < 0 := by linarith
    have hnt_pos : 0 < -t := by linarith
    have hexp_t : Real.exp t ≤ 1 := Real.exp_le_one_iff.mpr ht_neg.le
    have hexp_nt_ge2 : 2 ≤ Real.exp (-t) := by
      linarith [Real.add_one_le_exp (-t)]
    have hsinh_le : Real.sinh t ≤ -Real.exp (-t) / 4 := by
      rw [Real.sinh_eq]
      linarith
    set u : ℝ := -k * Real.sinh t
    have hu_ge : (k / 4) * Real.exp (-t) ≤ u := by
      dsimp [u]
      nlinarith
    have hu_pos : 0 < u := by
      have : 0 < (k / 4) * Real.exp (-t) := mul_pos (div_pos hk (by norm_num)) (Real.exp_pos _)
      linarith
    have hexp_nt_sq : (-t) ^ 2 / 2 ≤ Real.exp (-t) := by
      have hsum := Real.sum_le_exp_of_nonneg hnt_pos.le 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
      nlinarith
    have hexp_u_sub : (k / 8) * (-t) ^ 2 ≤ Real.exp u - 1 := by
      have h1 : u < Real.exp u - 1 := by linarith [Real.add_one_lt_exp hu_pos.ne']
      have h2 : (k / 8) * (-t) ^ 2 ≤ (k / 4) * Real.exp (-t) := by nlinarith
      linarith
    have hpos_den : 0 < (k / 8) * (-t) ^ 2 :=
      mul_pos (div_pos hk (by norm_num)) (sq_pos_of_pos hnt_pos)
    rw [oouraMoriMap_of_ne_zero ht_neg.ne]
    have hdiv_eq : t / (1 - Real.exp (-k * Real.sinh t)) = (-t) / (Real.exp u - 1) := by
      change t / (1 - Real.exp u) = (-t) / (Real.exp u - 1)
      rw [div_eq_div_iff (by linarith) (by linarith)]
      ring
    rw [hdiv_eq]
    calc (-t) / (Real.exp u - 1)
        ≤ (-t) / ((k / 8) * (-t) ^ 2) :=
          div_le_div_of_nonneg_left hnt_pos.le hpos_den hexp_u_sub
      _ = 8 / (k * (-t)) := by field_simp [hk.ne', hnt_pos.ne']
  have hlim : Tendsto (fun t : ℝ ↦ 8 / (k * (-t))) atBot (𝓝 0) := by
    have hmul : Tendsto (fun t : ℝ ↦ k * (-t)) atBot atTop :=
      tendsto_neg_atBot_atTop.const_mul_atTop hk
    simpa using tendsto_const_nhds.div_atTop hmul
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · exact Eventually.of_forall fun t ↦ (oouraMoriMap_pos hk t).le
  · filter_upwards [eventually_le_atBot (-1)] with t ht
    exact hupper t ht

/-- For $k > 0$, $\varphi_k(t) \to +\infty$ as $t \to +\infty$. -/
theorem tendsto_oouraMoriMap_atTop {k : ℝ} (hk : 0 < k) :
    Tendsto (oouraMoriMap k) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ tendsto_id
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [oouraMoriMap_of_ne_zero ht.ne']
  have hsinh : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht
  have hexp_pos : 0 < Real.exp (-k * Real.sinh t) := Real.exp_pos _
  have hexp_lt : Real.exp (-k * Real.sinh t) < 1 :=
    Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hk) hsinh)
  exact le_div_self ht.le (by linarith) (by linarith)

/-- Quantitative asymptotic bound $|\varphi_k(t) - t| \le 2 t \exp(-k \sinh t)$ for $t > 0$ when
$\exp(-k \sinh t) \le 1 / 2$. -/
theorem abs_oouraMoriMap_sub_le (k : ℝ) {t : ℝ} (ht : 0 < t)
    (hexp : Real.exp (-k * Real.sinh t) ≤ 1 / 2) :
    |oouraMoriMap k t - t| ≤ 2 * t * Real.exp (-k * Real.sinh t) := by
  set e : ℝ := Real.exp (-k * Real.sinh t)
  have he_pos : 0 < e := Real.exp_pos _
  have hden : 1 / 2 ≤ 1 - e := by linarith
  rw [oouraMoriMap_of_ne_zero ht.ne']
  have hdiff : t / (1 - e) - t = t * e / (1 - e) := by
    field_simp [(by linarith : 1 - e ≠ 0)]
    ring
  rw [hdiff, abs_of_nonneg (div_nonneg (mul_nonneg ht.le he_pos.le) (by linarith))]
  calc t * e / (1 - e) ≤ t * e / (1 / 2) :=
        div_le_div_of_nonneg_left (mul_nonneg ht.le he_pos.le) (by norm_num) hden
    _ = 2 * t * e := by ring

/-- For $k > 0$, $\varphi_k(t) - t \to 0$ as $t \to +\infty$. -/
theorem tendsto_oouraMoriMap_sub_id_atTop {k : ℝ} (hk : 0 < k) :
    Tendsto (fun t ↦ oouraMoriMap k t - t) atTop (𝓝 0) := by
  have hsinh_atTop : Tendsto Real.sinh atTop atTop := Real.sinhOrderIso.tendsto_atTop
  have hexp_atTop : Tendsto (fun t ↦ Real.exp (-k * Real.sinh t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (hsinh_atTop.const_mul_atTop_of_neg (neg_lt_zero.mpr hk))
  have hev_exp : ∀ᶠ t in atTop, Real.exp (-k * Real.sinh t) ≤ 1 / 2 :=
    hexp_atTop.eventually (Iic_mem_nhds (by norm_num))
  have hupper : ∀ᶠ t in atTop, |oouraMoriMap k t - t| ≤ 16 / (k ^ 2 * t) := by
    filter_upwards [eventually_gt_atTop 0, hev_exp] with t ht hexp
    have h1 := abs_oouraMoriMap_sub_le k ht hexp
    have hsinh_ge : t / 2 ≤ Real.sinh t := by
      have hp := Real.add_one_le_exp t
      have hn : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.le)
      rw [Real.sinh_eq]
      linarith
    have hexp_le : Real.exp (-k * Real.sinh t) ≤ Real.exp (-(k / 2) * t) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hexp_pos_ge : (k / 2 * t) ^ 2 / 2 ≤ Real.exp ((k / 2) * t) := by
      have hkt : 0 ≤ k / 2 * t := mul_nonneg (half_pos hk).le ht.le
      have hsum := Real.sum_le_exp_of_nonneg hkt 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
      nlinarith
    have hexp_neg_le : Real.exp (-(k / 2) * t) ≤ 8 / (k ^ 2 * t ^ 2) := by
      rw [show -(k / 2) * t = -((k / 2) * t) by ring, Real.exp_neg, ← one_div]
      have hpos : 0 < (k / 2 * t) ^ 2 / 2 := by positivity
      calc 1 / Real.exp (k / 2 * t)
          ≤ 1 / ((k / 2 * t) ^ 2 / 2) := one_div_le_one_div_of_le hpos hexp_pos_ge
        _ = 8 / (k ^ 2 * t ^ 2) := by ring
    calc |oouraMoriMap k t - t|
        ≤ 2 * t * Real.exp (-k * Real.sinh t) := h1
      _ ≤ 2 * t * (8 / (k ^ 2 * t ^ 2)) :=
          mul_le_mul_of_nonneg_left (hexp_le.trans hexp_neg_le) (by positivity)
      _ = 16 / (k ^ 2 * t) := by field_simp [hk.ne', ht.ne']; ring
  have hlim : Tendsto (fun t : ℝ ↦ 16 / (k ^ 2 * t)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (sq_pos_of_pos hk))
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [Real.norm_eq_abs]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun t ↦ abs_nonneg _) hupper

private lemma sinh_lt_mul_cosh_of_pos {s : ℝ} (hs : 0 < s) : Real.sinh s < s * Real.cosh s := by
  let φ : ℝ → ℝ := fun x ↦ x * Real.cosh x - Real.sinh x
  have hderiv : ∀ x, HasDerivAt φ (x * Real.sinh x) x := fun x ↦ by
    have h1 := (hasDerivAt_id x).mul (Real.hasDerivAt_cosh x)
    have h2 := Real.hasDerivAt_sinh x
    exact (h1.sub h2).congr_deriv (by simp)
  obtain ⟨c, hc, hslope⟩ :=
    exists_hasDerivAt_eq_slope φ (fun x ↦ x * Real.sinh x) hs
      (fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt)
      (fun x _ ↦ hderiv x)
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hc_pos : 0 < c * Real.sinh c := mul_pos hc.1 (Real.sinh_pos_iff.mpr hc.1)
  rw [hφ0, sub_zero, sub_zero, eq_div_iff hs.ne'] at hslope
  have hφs : 0 < φ s := by nlinarith
  dsimp [φ] at hφs
  linarith

private lemma lt_cosh_self (t : ℝ) : t < Real.cosh t := by
  rcases lt_or_ge t 0 with ht | ht
  · exact lt_trans ht (Real.cosh_pos t)
  · have hp : 1 + t + t ^ 2 / 2 ≤ Real.exp t := by
      have hsum := Real.sum_le_exp_of_nonneg ht 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
      linarith
    have hn : 0 < Real.exp (-t) := Real.exp_pos (-t)
    rw [Real.cosh_eq]
    have hsq : 0 ≤ (t - 1) ^ 2 := sq_nonneg (t - 1)
    linarith

/-- When $k \ge 2$, the derivative $\varphi_k'(t)$ is strictly positive for all
$t \in \mathbb{R}$. -/
theorem oouraMoriDeriv_pos_of_two_le {k : ℝ} (hk : 2 ≤ k) (t : ℝ) : 0 < oouraMoriDeriv k t := by
  have hk_pos : 0 < k := by linarith
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [oouraMoriDeriv_def, ite_eq_right fun h ↦ absurd h ht.ne]
    set s : ℝ := -t
    have hs : 0 < s := neg_pos.mpr ht
    set u : ℝ := k * Real.sinh s
    have hu : 0 < u := mul_pos hk_pos (Real.sinh_pos_iff.mpr hs)
    have h1 : 1 - Real.exp (-u) ≤ u := by linarith [Real.add_one_le_exp (-u)]
    have h2 : u < k * s * Real.cosh s := by
      dsimp [u]
      rw [mul_assoc]
      exact mul_lt_mul_of_pos_left (sinh_lt_mul_cosh_of_pos hs) hk_pos
    have hnum : 0 < Real.exp u * (k * s * Real.cosh s - (1 - Real.exp (-u))) :=
      mul_pos (Real.exp_pos _) (by linarith)
    have hden_ne : 1 - Real.exp (-k * Real.sinh t) ≠ 0 :=
      one_sub_exp_neg_mul_sinh_ne_zero hk_pos ht.ne
    have hden_sq : 0 < (1 - Real.exp (-k * Real.sinh t)) ^ 2 := sq_pos_of_ne_zero hden_ne
    have hsinh_t : Real.sinh t = -Real.sinh s := by simp [s]
    have hcosh_t : Real.cosh t = Real.cosh s := by simp [s]
    have hku : -k * Real.sinh t = u := by rw [hsinh_t]; dsimp [u]; ring
    have hden_u_ne : 1 - Real.exp u ≠ 0 := by rwa [← hku]
    have heq : 1 / (1 - Real.exp (-k * Real.sinh t)) -
        k * t * Real.cosh t * Real.exp (-k * Real.sinh t) /
          (1 - Real.exp (-k * Real.sinh t)) ^ 2 =
        (Real.exp u * (k * s * Real.cosh s - (1 - Real.exp (-u)))) /
          (1 - Real.exp (-k * Real.sinh t)) ^ 2 := by
      rw [hku, hcosh_t, show t = -s by simp [s], Real.exp_neg]
      field_simp [(Real.exp_pos u).ne', hden_u_ne]
      ring
    rw [heq]
    exact div_pos hnum hden_sq
  · rw [oouraMoriDeriv_zero]
    norm_num
  · rw [oouraMoriDeriv_def, ite_eq_right fun h ↦ absurd h ht.ne']
    let h : ℝ → ℝ := fun x ↦ Real.exp (k * Real.sinh x) - 1 - k * x * Real.cosh x
    have hderiv : ∀ x, HasDerivAt h
        (k * Real.cosh x * (Real.exp (k * Real.sinh x) - 1) - k * x * Real.sinh x) x := by
      intro x
      have h1 := ((Real.hasDerivAt_sinh x).const_mul k).exp
      have h2 := ((hasDerivAt_id x).const_mul k).mul (Real.hasDerivAt_cosh x)
      exact ((h1.sub_const 1).sub h2).congr_deriv (by simp; ring)
    obtain ⟨c, hc, hslope⟩ :=
      exists_hasDerivAt_eq_slope h
        (fun x ↦ k * Real.cosh x * (Real.exp (k * Real.sinh x) - 1) - k * x * Real.sinh x)
        ht (fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt) (fun x _ ↦ hderiv x)
    have hc_pos : 0 < c := hc.1
    have hsinh_c : 0 < Real.sinh c := Real.sinh_pos_iff.mpr hc_pos
    have hkc_pos : 0 < k * Real.sinh c := mul_pos hk_pos hsinh_c
    have hexp_c : k * Real.sinh c < Real.exp (k * Real.sinh c) - 1 := by
      linarith [Real.add_one_lt_exp hkc_pos.ne']
    have hcosh_c : c < Real.cosh c := lt_cosh_self c
    have hkcosh_c : c < k * Real.cosh c := by nlinarith [Real.cosh_pos c]
    have hderiv_pos : 0 <
        k * Real.cosh c * (Real.exp (k * Real.sinh c) - 1) - k * c * Real.sinh c := by
      have hstep1 : k * Real.cosh c * (k * Real.sinh c) <
          k * Real.cosh c * (Real.exp (k * Real.sinh c) - 1) :=
        mul_lt_mul_of_pos_left hexp_c (mul_pos hk_pos (Real.cosh_pos c))
      have hstep2 : c * (k * Real.sinh c) < k * Real.cosh c * (k * Real.sinh c) :=
        mul_lt_mul_of_pos_right hkcosh_c hkc_pos
      linarith
    have hh0 : h 0 = 0 := by simp [h]
    rw [hh0, sub_zero, sub_zero, eq_div_iff ht.ne'] at hslope
    have hht : 0 < h t := by nlinarith
    have hden_ne : 1 - Real.exp (-k * Real.sinh t) ≠ 0 :=
      one_sub_exp_neg_mul_sinh_ne_zero hk_pos ht.ne'
    have heq : 1 / (1 - Real.exp (-k * Real.sinh t)) -
        k * t * Real.cosh t * Real.exp (-k * Real.sinh t) /
          (1 - Real.exp (-k * Real.sinh t)) ^ 2 =
        (Real.exp (-k * Real.sinh t) * h t) / (1 - Real.exp (-k * Real.sinh t)) ^ 2 := by
      dsimp [h]
      rw [neg_mul] at hden_ne ⊢
      rw [Real.exp_neg]
      field_simp [(Real.exp_pos (k * Real.sinh t)).ne', hden_ne]
    rw [heq]
    exact div_pos (mul_pos (Real.exp_pos _) hht) (sq_pos_of_ne_zero hden_ne)

/-- When $k \ge 2$, `oouraMoriMap k` is strictly increasing on $\mathbb{R}$. -/
theorem strictMono_oouraMoriMap_of_two_le {k : ℝ} (hk : 2 ≤ k) :
    StrictMono (oouraMoriMap k) := by
  have hk_pos : 0 < k := by linarith
  refine strictMono_of_deriv_pos (fun t ↦ ?_)
  rw [(hasDerivAt_oouraMoriMap hk_pos t).deriv]
  exact oouraMoriDeriv_pos_of_two_le hk t

/-- When $k \ge 2$, the range of `oouraMoriMap k` on $\mathbb{R}$ equals
$(0, \infty)$. -/
theorem range_oouraMoriMap_of_two_le {k : ℝ} (hk : 2 ≤ k) :
    Set.range (oouraMoriMap k) = Set.Ioi 0 := by
  have hk_pos : 0 < k := by linarith
  ext y
  refine ⟨by rintro ⟨t, rfl⟩; exact oouraMoriMap_pos hk_pos t, fun hy ↦ ?_⟩
  obtain ⟨a, ha⟩ := ((tendsto_oouraMoriMap_atBot hk_pos).eventually
    (eventually_lt_nhds hy)).exists
  obtain ⟨b, hb⟩ := ((tendsto_oouraMoriMap_atTop hk_pos).eventually
    (eventually_gt_atTop y)).exists
  have hab : a ≤ b :=
    (strictMono_oouraMoriMap_of_two_le hk).le_iff_le.mp (ha.le.trans hb.le)
  have hcont : Continuous (oouraMoriMap k) :=
    (contDiff_oouraMoriMap hk_pos (n := 1)).continuous
  exact image_subset_range _ _
    (intermediate_value_Icc hab hcont.continuousOn ⟨ha.le, hb.le⟩)

/-! ### 3. Double-Exponential Decay as $t \to -\infty$ and Sharpness -/

/-- Quadratic-discriminant exponential lower bound: for every $a > 0$ and $t > 2a$,
$a t < e^t$. -/
theorem exp_gt_mul_of_two_mul_lt {a t : ℝ} (ha : 0 < a) (ht : 2 * a < t) :
    a * t < Real.exp t := by
  have ht0 : 0 ≤ t := by linarith
  have hexp : 1 + t + t ^ 2 / 2 ≤ Real.exp t := by
    have hsum := Real.sum_le_exp_of_nonneg ht0 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
    linarith
  have hquad : 0 < (t - (a - 1)) ^ 2 - ((a - 1) ^ 2 - 2) := by
    rcases lt_or_ge ((a - 1) ^ 2) 2 with hΔ | hΔ
    · linarith [sq_nonneg (t - (a - 1))]
    · have ha1 : 0 < a - 1 := by
        by_contra! hle
        have habs : |a - 1| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
        have hsq : (a - 1) ^ 2 < 1 := by nlinarith [sq_abs (a - 1)]
        linarith
      have hdiff_lt : a + 1 < t - (a - 1) := by linarith
      have hsq_gt : (a + 1) ^ 2 < (t - (a - 1)) ^ 2 := by nlinarith
      have hdiff_pos : 0 < (a + 1) ^ 2 - ((a - 1) ^ 2 - 2) := by
        ring_nf; linarith
      linarith
  have hlin : a * t < 1 + t + t ^ 2 / 2 := by
    have hident : 1 + t + t ^ 2 / 2 - a * t = ((t - (a - 1)) ^ 2 - ((a - 1) ^ 2 - 2)) / 2 := by
      ring
    linarith
  exact lt_of_lt_of_le hlin hexp

/-- For $k > 0$, $\frac{|1 - \exp(-k \sinh t)|}{\exp(-k \sinh t)} \to 1$ as $t \to -\infty$. -/
theorem tendsto_abs_one_sub_exp_div_atBot {k : ℝ} (hk : 0 < k) :
    Tendsto (fun t ↦ |1 - Real.exp (-k * Real.sinh t)| / Real.exp (-k * Real.sinh t))
      atBot (𝓝 1) := by
  have hsinh : Tendsto Real.sinh atBot atBot := Real.sinhOrderIso.tendsto_atBot
  have hexp_atTop : Tendsto (fun t ↦ Real.exp (-k * Real.sinh t)) atBot atTop :=
    Real.tendsto_exp_atTop.comp (hsinh.const_mul_atBot_of_neg (neg_lt_zero.mpr hk))
  have hinv : Tendsto (fun t ↦ (Real.exp (-k * Real.sinh t))⁻¹) atBot (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hexp_atTop
  have hsub : Tendsto (fun t ↦ 1 - (Real.exp (-k * Real.sinh t))⁻¹) atBot (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub hinv
  rw [sub_zero] at hsub
  refine hsub.congr' ?_
  filter_upwards [hexp_atTop.eventually (eventually_ge_atTop 1)] with t ht
  have he_pos : 0 < Real.exp (-k * Real.sinh t) := Real.exp_pos _
  rw [abs_of_nonpos (by linarith)]
  field_simp [he_pos.ne']
  ring

/-- For $k > 0$, there exists $t_0 \in \mathbb{R}$ such that for all $t < t_0$,
$\frac{1}{2} \exp(-k \sinh t) < |1 - \exp(-k \sinh t)|$. -/
theorem exists_abs_one_sub_exp_gt_half_atBot {k : ℝ} (hk : 0 < k) :
    ∃ t₀ : ℝ, ∀ t < t₀,
      (1 / 2 : ℝ) * Real.exp (-k * Real.sinh t) < |1 - Real.exp (-k * Real.sinh t)| := by
  obtain ⟨t₀, ht₀⟩ := eventually_atBot.mp
    ((tendsto_abs_one_sub_exp_div_atBot hk).eventually
      (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
  refine ⟨t₀, fun t ht ↦ ?_⟩
  have hratio : 1 / 2 < |1 - Real.exp (-k * Real.sinh t)| / Real.exp (-k * Real.sinh t) :=
    ht₀ t ht.le
  exact (lt_div_iff₀ (Real.exp_pos _)).mp hratio

/-- For $k > 0$, there exists $t_0 \in \mathbb{R}$ such that for all $t > t_0$,
$\frac{1}{2} \exp(-k \sinh t) < |1 - \exp(-k \sinh t)|$. -/
theorem exists_abs_one_sub_exp_gt_half_atTop {k : ℝ} (hk : 0 < k) :
    ∃ t₀ : ℝ, ∀ t > t₀,
      (1 / 2 : ℝ) * Real.exp (-k * Real.sinh t) < |1 - Real.exp (-k * Real.sinh t)| := by
  have hsinh : Tendsto Real.sinh atTop atTop := Real.sinhOrderIso.tendsto_atTop
  have hexp : Tendsto (fun t ↦ Real.exp (-k * Real.sinh t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (hsinh.const_mul_atTop_of_neg (neg_lt_zero.mpr hk))
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.mp
    (hexp.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 2 / 3)))
  refine ⟨t₀, fun t ht ↦ ?_⟩
  have he_lt : Real.exp (-k * Real.sinh t) < 2 / 3 := ht₀ t ht.le
  have he_pos : 0 < Real.exp (-k * Real.sinh t) := Real.exp_pos _
  rw [abs_of_pos (by linarith)]
  linarith

/-- For $c > 0$, $t - c e^{-t} \to -\infty$ as $t \to -\infty$. -/
theorem tendsto_sub_mul_exp_neg_atBot {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ ↦ t - c * Real.exp (-t)) atBot atBot := by
  refine tendsto_atBot_mono (fun t ↦ ?_) tendsto_id
  change t - c * Real.exp (-t) ≤ t
  have hpos : 0 ≤ c * Real.exp (-t) := mul_nonneg hc.le (Real.exp_pos _).le
  linarith

/-- For $c > 0$, $-t - c e^{-t} \to -\infty$ as $t \to -\infty$. -/
theorem tendsto_neg_sub_mul_exp_neg_atBot {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ ↦ -t - c * Real.exp (-t)) atBot atBot := by
  refine tendsto_atBot_mono' atBot ?_ tendsto_id
  filter_upwards [eventually_lt_atBot (-(4 / c))] with t ht
  change -t - c * Real.exp (-t) ≤ t
  have hlt : 2 * (2 / c) < -t := by
    calc 2 * (2 / c) = 4 / c := by ring
      _ < -t := by linarith
  have hmul : (2 / c) * (-t) < Real.exp (-t) :=
    exp_gt_mul_of_two_mul_lt (div_pos two_pos hc) hlt
  have hcmul : 2 * (-t) < c * Real.exp (-t) := by
    calc 2 * (-t) = c * ((2 / c) * (-t)) := by field_simp [hc.ne']
      _ < c * Real.exp (-t) := mul_lt_mul_of_pos_left hmul hc
  linarith

/-- For $k > 0$ and $c < k / 2$, the second term in $\varphi_k'(t)$ satisfies
$|A(t)| \exp(c e^{-t}) \to 0$ as $t \to -\infty$. -/
theorem tendsto_abs_oouraMoriSecondTerm_mul_exp_atBot {k c : ℝ} (hk : 0 < k) (hck : c < k / 2) :
    Tendsto (fun t ↦ |oouraMoriSecondTerm k t| * Real.exp (c * Real.exp (-t))) atBot (𝓝 0) := by
  obtain ⟨t₀, ht₀⟩ := exists_abs_one_sub_exp_gt_half_atBot hk
  set δ : ℝ := k / 2 - c
  have hδ : 0 < δ := sub_pos.mpr hck
  have hdiff_atBot : Tendsto (fun t : ℝ ↦ 2 * (-t - (δ / 2) * Real.exp (-t))) atBot atBot :=
    (tendsto_neg_sub_mul_exp_neg_atBot (half_pos hδ)).const_mul_atBot two_pos
  have hlim : Tendsto
      (fun t : ℝ ↦ 4 * k * Real.exp (k / 2) *
        Real.exp (2 * (-t - (δ / 2) * Real.exp (-t)))) atBot (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp hdiff_atBot).const_mul (4 * k * Real.exp (k / 2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun t ↦ mul_nonneg (abs_nonneg _) (Real.exp_pos _).le) ?_
  filter_upwards [eventually_lt_atBot (min 0 t₀)] with t ht
  have ht_neg : t < 0 := lt_of_lt_of_le ht (min_le_left _ _)
  have ht_t0 : t < t₀ := lt_of_lt_of_le ht (min_le_right _ _)
  have hden_gt := ht₀ t ht_t0
  have he_pos : 0 < Real.exp (-k * Real.sinh t) := Real.exp_pos _
  have hden_sq : (1 / 4 : ℝ) * Real.exp (-k * Real.sinh t) ^ 2 ≤
      (1 - Real.exp (-k * Real.sinh t)) ^ 2 := by
    have habs_sq : (1 - Real.exp (-k * Real.sinh t)) ^ 2 =
        |1 - Real.exp (-k * Real.sinh t)| ^ 2 := (sq_abs _).symm
    rw [habs_sq]
    nlinarith
  have hinv_den : 1 / (1 - Real.exp (-k * Real.sinh t)) ^ 2 ≤
      4 * Real.exp (2 * k * Real.sinh t) := by
    have hpos_sq : 0 < (1 / 4 : ℝ) * Real.exp (-k * Real.sinh t) ^ 2 := by positivity
    have h1 := one_div_le_one_div_of_le hpos_sq hden_sq
    rw [neg_mul] at h1 ⊢
    calc 1 / (1 - Real.exp (-(k * Real.sinh t))) ^ 2
        ≤ 1 / ((1 / 4 : ℝ) * Real.exp (-(k * Real.sinh t)) ^ 2) := h1
      _ = 4 * Real.exp (2 * k * Real.sinh t) := by
          rw [show 2 * k * Real.sinh t = (2 : ℕ) * (k * Real.sinh t) by ring,
            Real.exp_neg, Real.exp_nat_mul]
          field_simp [(Real.exp_pos (k * Real.sinh t)).ne']
  have habs_sec : |oouraMoriSecondTerm k t| =
      k * (-t) * Real.cosh t * Real.exp (-k * Real.sinh t) /
        (1 - Real.exp (-k * Real.sinh t)) ^ 2 := by
    rw [oouraMoriSecondTerm_def, abs_div, abs_of_pos (sq_pos_of_ne_zero
      (one_sub_exp_neg_mul_sinh_ne_zero hk ht_neg.ne))]
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos hk, abs_of_neg ht_neg,
      abs_of_pos (Real.cosh_pos t), abs_of_pos he_pos]
  have hnt_le : -t ≤ Real.exp (-t) := (Real.add_one_le_exp (-t)).trans' (by linarith)
  have hcosh_le : Real.cosh t ≤ Real.exp (-t) := by
    have hexp_t : Real.exp t < 1 := Real.exp_lt_one_iff.mpr ht_neg
    have hexp_nt : 1 < Real.exp (-t) := Real.one_lt_exp_iff.mpr (neg_pos.mpr ht_neg)
    rw [Real.cosh_eq]
    linarith
  have hksinh_le : Real.exp (k * Real.sinh t) ≤
      Real.exp (k / 2) * Real.exp (-(k / 2) * Real.exp (-t)) := by
    have hexp_t : Real.exp t ≤ 1 := (Real.exp_lt_one_iff.mpr ht_neg).le
    have harg : k * Real.sinh t ≤ k / 2 + -(k / 2) * Real.exp (-t) := by
      rw [Real.sinh_eq]
      nlinarith
    exact (Real.exp_le_exp.mpr harg).trans_eq (Real.exp_add _ _)
  have hexp_combine : Real.exp (-k * Real.sinh t) * Real.exp (2 * k * Real.sinh t) =
      Real.exp (k * Real.sinh t) := by
    rw [← Real.exp_add]
    congr 1; ring
  have hexp_nt_combine : Real.exp (-t) * Real.exp (-t) * Real.exp (-(k / 2) * Real.exp (-t)) *
      Real.exp (c * Real.exp (-t)) = Real.exp (2 * (-t - (δ / 2) * Real.exp (-t))) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1; dsimp [δ]; ring
  calc |oouraMoriSecondTerm k t| * Real.exp (c * Real.exp (-t))
      = k * (-t) * Real.cosh t * Real.exp (-k * Real.sinh t) *
          (1 / (1 - Real.exp (-k * Real.sinh t)) ^ 2) * Real.exp (c * Real.exp (-t)) := by
        rw [habs_sec]; ring
    _ ≤ k * (-t) * Real.cosh t * Real.exp (-k * Real.sinh t) *
          (4 * Real.exp (2 * k * Real.sinh t)) * Real.exp (c * Real.exp (-t)) := by
        have hpos_pref : 0 ≤ k * (-t) * Real.cosh t * Real.exp (-k * Real.sinh t) :=
          mul_nonneg (mul_nonneg (mul_nonneg hk.le (neg_pos.mpr ht_neg).le)
            (Real.cosh_pos t).le) he_pos.le
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hinv_den hpos_pref) (Real.exp_pos _).le
    _ = 4 * k * ((-t) * Real.cosh t) * Real.exp (k * Real.sinh t) *
          Real.exp (c * Real.exp (-t)) := by
        calc k * (-t) * Real.cosh t * Real.exp (-k * Real.sinh t) *
              (4 * Real.exp (2 * k * Real.sinh t)) * Real.exp (c * Real.exp (-t))
            = 4 * k * ((-t) * Real.cosh t) *
                (Real.exp (-k * Real.sinh t) * Real.exp (2 * k * Real.sinh t)) *
                Real.exp (c * Real.exp (-t)) := by ring
          _ = 4 * k * ((-t) * Real.cosh t) * Real.exp (k * Real.sinh t) *
                Real.exp (c * Real.exp (-t)) := by rw [hexp_combine]
    _ ≤ 4 * k * (Real.exp (-t) * Real.exp (-t)) *
          (Real.exp (k / 2) * Real.exp (-(k / 2) * Real.exp (-t))) *
          Real.exp (c * Real.exp (-t)) := by
        have hprod1 : (-t) * Real.cosh t ≤ Real.exp (-t) * Real.exp (-t) :=
          mul_le_mul hnt_le hcosh_le (Real.cosh_pos t).le (Real.exp_pos _).le
        have hprod2 : ((-t) * Real.cosh t) * Real.exp (k * Real.sinh t) ≤
            (Real.exp (-t) * Real.exp (-t)) *
              (Real.exp (k / 2) * Real.exp (-(k / 2) * Real.exp (-t))) :=
          mul_le_mul hprod1 hksinh_le (Real.exp_pos _).le (by positivity)
        have hprod3 : 4 * k * (((-t) * Real.cosh t) * Real.exp (k * Real.sinh t)) ≤
            4 * k * ((Real.exp (-t) * Real.exp (-t)) *
              (Real.exp (k / 2) * Real.exp (-(k / 2) * Real.exp (-t)))) :=
          mul_le_mul_of_nonneg_left hprod2 (by positivity)
        have hprod4 := mul_le_mul_of_nonneg_right hprod3 (Real.exp_pos (c * Real.exp (-t))).le
        linarith
    _ = 4 * k * Real.exp (k / 2) * Real.exp (2 * (-t - (δ / 2) * Real.exp (-t))) := by
        rw [← hexp_nt_combine]; ring

/-- Quantitative double-exponential bound $|A(t)| \le D \exp(-c e^{-t})$ as $t \to -\infty$ for
$c < k / 2$. -/
theorem exists_abs_oouraMoriSecondTerm_le_doubleExp {k c : ℝ} (hk : 0 < k) (hck : c < k / 2) :
    ∃ D > 0, ∃ t₀ : ℝ, ∀ t < t₀,
      |oouraMoriSecondTerm k t| ≤ D * Real.exp (-c * Real.exp (-t)) := by
  obtain ⟨t₀, ht₀⟩ := eventually_atBot.mp
    ((tendsto_abs_oouraMoriSecondTerm_mul_exp_atBot hk hck).eventually
      (Iio_mem_nhds zero_lt_one))
  refine ⟨1, zero_lt_one, t₀, fun t ht ↦ ?_⟩
  have h1 : |oouraMoriSecondTerm k t| * Real.exp (c * Real.exp (-t)) < 1 := ht₀ t ht.le
  rw [one_mul, neg_mul, Real.exp_neg, inv_eq_one_div]
  exact (le_div_iff₀ (Real.exp_pos _)).mpr h1.le

/-- For $k > 0$ and $c < k / 2$, $|\varphi_k'(t)| \exp(c e^{-t}) \to 0$ as $t \to -\infty$. -/
theorem tendsto_abs_oouraMoriDeriv_mul_exp_atBot {k c : ℝ} (hk : 0 < k) (hck : c < k / 2) :
    Tendsto (fun t ↦ |oouraMoriDeriv k t| * Real.exp (c * Real.exp (-t))) atBot (𝓝 0) := by
  obtain ⟨t₀, ht₀⟩ := exists_abs_one_sub_exp_gt_half_atBot hk
  set δ : ℝ := k / 2 - c
  have hδ : 0 < δ := sub_pos.mpr hck
  have hexp_atBot : Tendsto (fun t : ℝ ↦ -δ * Real.exp (-t)) atBot atBot :=
    Real.tendsto_exp_atTop.comp tendsto_neg_atBot_atTop |>.const_mul_atTop_of_neg
      (neg_lt_zero.mpr hδ)
  have hfirst_lim : Tendsto
      (fun t : ℝ ↦ 2 * Real.exp (k / 2) * Real.exp (-δ * Real.exp (-t))) atBot (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp hexp_atBot).const_mul (2 * Real.exp (k / 2))
  have hfirst : Tendsto
      (fun t ↦ (1 / |1 - Real.exp (-k * Real.sinh t)|) * Real.exp (c * Real.exp (-t)))
      atBot (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hfirst_lim
      (Eventually.of_forall fun t ↦ by positivity) ?_
    filter_upwards [eventually_lt_atBot (min 0 t₀)] with t ht
    have ht_neg : t < 0 := lt_of_lt_of_le ht (min_le_left _ _)
    have ht_t0 : t < t₀ := lt_of_lt_of_le ht (min_le_right _ _)
    have hden_gt := ht₀ t ht_t0
    have hinv_le : 1 / |1 - Real.exp (-k * Real.sinh t)| ≤ 2 * Real.exp (k * Real.sinh t) := by
      rw [neg_mul] at hden_gt ⊢
      have hden_pos : 0 < (1 / 2 : ℝ) * Real.exp (-(k * Real.sinh t)) := by positivity
      have h1 := one_div_le_one_div_of_le hden_pos hden_gt.le
      calc 1 / |1 - Real.exp (-(k * Real.sinh t))|
          ≤ 1 / ((1 / 2 : ℝ) * Real.exp (-(k * Real.sinh t))) := h1
        _ = 2 * Real.exp (k * Real.sinh t) := by
            rw [Real.exp_neg]
            field_simp [(Real.exp_pos (k * Real.sinh t)).ne']
    have hksinh_le : Real.exp (k * Real.sinh t) ≤
        Real.exp (k / 2) * Real.exp (-(k / 2) * Real.exp (-t)) := by
      have hexp_t : Real.exp t ≤ 1 := (Real.exp_lt_one_iff.mpr ht_neg).le
      have harg : k * Real.sinh t ≤ k / 2 + -(k / 2) * Real.exp (-t) := by
        rw [Real.sinh_eq]
        nlinarith
      exact (Real.exp_le_exp.mpr harg).trans_eq (Real.exp_add _ _)
    have hexp_prod : Real.exp (-(k / 2) * Real.exp (-t)) * Real.exp (c * Real.exp (-t)) =
        Real.exp (-δ * Real.exp (-t)) := by
      rw [← Real.exp_add]
      congr 1; dsimp [δ]; ring
    calc (1 / |1 - Real.exp (-k * Real.sinh t)|) * Real.exp (c * Real.exp (-t))
        ≤ (2 * Real.exp (k * Real.sinh t)) * Real.exp (c * Real.exp (-t)) :=
          mul_le_mul_of_nonneg_right hinv_le (Real.exp_pos _).le
      _ ≤ (2 * (Real.exp (k / 2) * Real.exp (-(k / 2) * Real.exp (-t)))) *
            Real.exp (c * Real.exp (-t)) := by
          gcongr
      _ = 2 * Real.exp (k / 2) * Real.exp (-δ * Real.exp (-t)) := by
          rw [← hexp_prod]; ring
  have hsum : Tendsto (fun t ↦
      (1 / |1 - Real.exp (-k * Real.sinh t)|) * Real.exp (c * Real.exp (-t)) +
      |oouraMoriSecondTerm k t| * Real.exp (c * Real.exp (-t))) atBot (𝓝 (0 + 0)) :=
    hfirst.add (tendsto_abs_oouraMoriSecondTerm_mul_exp_atBot hk hck)
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun t ↦ mul_nonneg (abs_nonneg _) (Real.exp_pos _).le) ?_
  filter_upwards [eventually_lt_atBot 0] with t ht
  rw [oouraMoriDeriv_of_ne_zero ht.ne]
  have htri : |1 / (1 - Real.exp (-k * Real.sinh t)) - oouraMoriSecondTerm k t| ≤
      1 / |1 - Real.exp (-k * Real.sinh t)| + |oouraMoriSecondTerm k t| := by
    have h1 := abs_sub (1 / (1 - Real.exp (-k * Real.sinh t))) (oouraMoriSecondTerm k t)
    simpa [abs_div] using h1
  have hmul := mul_le_mul_of_nonneg_right htri (Real.exp_pos (c * Real.exp (-t))).le
  linarith

/-- Quantitative double-exponential derivative bound $|\varphi_k'(t)| \le D \exp(-c e^{-t})$ as
$t \to -\infty$ for $c < k / 2$. -/
theorem exists_abs_oouraMoriDeriv_le_doubleExp {k c : ℝ} (hk : 0 < k) (hck : c < k / 2) :
    ∃ D > 0, ∃ t₀ : ℝ, ∀ t < t₀, |oouraMoriDeriv k t| ≤ D * Real.exp (-c * Real.exp (-t)) := by
  obtain ⟨t₀, ht₀⟩ := eventually_atBot.mp
    ((tendsto_abs_oouraMoriDeriv_mul_exp_atBot hk hck).eventually
      (Iio_mem_nhds zero_lt_one))
  refine ⟨1, zero_lt_one, t₀, fun t ht ↦ ?_⟩
  have h1 : |oouraMoriDeriv k t| * Real.exp (c * Real.exp (-t)) < 1 := ht₀ t ht.le
  rw [one_mul, neg_mul, Real.exp_neg, inv_eq_one_div]
  exact (le_div_iff₀ (Real.exp_pos _)).mpr h1.le

/-- Specialized quarter-rate double-exponential derivative bound
$|\varphi_k'(t)| \le D \exp(-(k / 4) e^{-t})$ as $t \to -\infty$ for $k > 0$. -/
theorem exists_abs_oouraMoriDeriv_le_quarter {k : ℝ} (hk : 0 < k) :
    ∃ D > 0, ∃ t₀ : ℝ, ∀ t < t₀,
      |oouraMoriDeriv k t| ≤ D * Real.exp (-(k / 4) * Real.exp (-t)) :=
  exists_abs_oouraMoriDeriv_le_doubleExp hk (by linarith)

/-- For $k > 0$, $\varphi_k'(t) \to 0$ as $t \to -\infty$. -/
theorem tendsto_oouraMoriDeriv_atBot {k : ℝ} (hk : 0 < k) :
    Tendsto (oouraMoriDeriv k) atBot (𝓝 0) := by
  obtain ⟨D, hD, t₀, ht₀⟩ := exists_abs_oouraMoriDeriv_le_quarter hk
  have hexp_atBot : Tendsto (fun t : ℝ ↦ -(k / 4) * Real.exp (-t)) atBot atBot :=
    Real.tendsto_exp_atTop.comp tendsto_neg_atBot_atTop |>.const_mul_atTop_of_neg
      (neg_lt_zero.mpr (by linarith))
  have hlim : Tendsto (fun t : ℝ ↦ D * Real.exp (-(k / 4) * Real.exp (-t))) atBot (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp hexp_atBot).const_mul D
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [Real.norm_eq_abs]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun t ↦ abs_nonneg _) ?_
  filter_upwards [eventually_lt_atBot t₀] with t ht
  exact ht₀ t ht

/-- Sharpness of the decay exponent $k / 2$: for $k > 0$,
$|\varphi_k'(t)| \exp((k / 2) e^{-t}) \to +\infty$ as $t \to -\infty$. -/
theorem tendsto_abs_oouraMoriDeriv_mul_exp_half_atBot {k : ℝ} (hk : 0 < k) :
    Tendsto (fun t ↦ |oouraMoriDeriv k t| * Real.exp ((k / 2) * Real.exp (-t))) atBot atTop := by
  obtain ⟨t₀, ht₀⟩ := exists_abs_one_sub_exp_gt_half_atBot hk
  have hlower_lim : Tendsto (fun t : ℝ ↦ (k / 2) * (-t) - 2 * Real.exp (k / 2)) atBot atTop :=
    (tendsto_neg_atBot_atTop.const_mul_atTop (half_pos hk)).atTop_add tendsto_const_nhds
  refine tendsto_atTop_mono' atBot ?_ hlower_lim
  filter_upwards [eventually_lt_atBot (min 0 t₀)] with t ht
  have ht_neg : t < 0 := lt_of_lt_of_le ht (min_le_left _ _)
  have ht_t0 : t < t₀ := lt_of_lt_of_le ht (min_le_right _ _)
  set u : ℝ := k * Real.sinh t
  have hu_neg : u < 0 := mul_neg_of_pos_of_neg hk (Real.sinh_neg_iff.mpr ht_neg)
  have hexp_nu_gt : 1 < Real.exp (-u) := Real.one_lt_exp_iff.mpr (neg_pos.mpr hu_neg)
  have hden_pos : 0 < Real.exp (-u) - 1 := by linarith
  have hden_lt : Real.exp (-u) - 1 < Real.exp (-u) := by linarith
  have hden_sq_lt : (Real.exp (-u) - 1) ^ 2 < Real.exp (-u) ^ 2 := by nlinarith
  have hden_ne : 1 - Real.exp (-u) ≠ 0 := by linarith
  have hderiv_eq : oouraMoriDeriv k t =
      k * (-t) * Real.cosh t * Real.exp (-u) / (Real.exp (-u) - 1) ^ 2 -
        1 / (Real.exp (-u) - 1) := by
    rw [oouraMoriDeriv_def, ite_eq_right fun h ↦ absurd h ht_neg.ne]
    have hu_eq : -k * Real.sinh t = -u := by dsimp [u]; ring
    rw [hu_eq]
    have hsq : (1 - Real.exp (-u)) ^ 2 = (Real.exp (-u) - 1) ^ 2 := by ring
    rw [hsq]
    field_simp [hden_ne]
    ring
  set E : ℝ := Real.exp ((k / 2) * Real.exp (-t))
  have hE_pos : 0 < E := Real.exp_pos _
  have hexp_u_E : Real.exp u * E = Real.exp ((k / 2) * Real.exp t) := by
    dsimp [u, E]
    rw [← Real.exp_add, Real.sinh_eq]
    congr 1; ring
  have hexp_u_E_ge : 1 ≤ Real.exp u * E := by
    rw [hexp_u_E]
    exact Real.one_le_exp (mul_nonneg (half_pos hk).le (Real.exp_pos t).le)
  have hexp_u_E_le : Real.exp u * E ≤ Real.exp (k / 2) := by
    rw [hexp_u_E]
    have hexp_t : Real.exp t ≤ 1 := (Real.exp_lt_one_iff.mpr ht_neg).le
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hterm1 : (k / 2) * (-t) ≤
      (k * (-t) * Real.cosh t * Real.exp (-u) / (Real.exp (-u) - 1) ^ 2) * E := by
    have hpos_num : 0 < k * (-t) * Real.cosh t * Real.exp (-u) :=
      mul_pos (mul_pos (mul_pos hk (neg_pos.mpr ht_neg)) (Real.cosh_pos t)) (Real.exp_pos _)
    have hdiv_ge : k * (-t) * Real.cosh t * Real.exp (-u) / Real.exp (-u) ^ 2 ≤
        k * (-t) * Real.cosh t * Real.exp (-u) / (Real.exp (-u) - 1) ^ 2 :=
      div_le_div_of_nonneg_left hpos_num.le (sq_pos_of_pos hden_pos) hden_sq_lt.le
    have hexp_cancel : Real.exp (-u) / Real.exp (-u) ^ 2 = Real.exp u := by
      rw [sq, div_mul_cancel_left₀ (Real.exp_pos (-u)).ne', ← Real.exp_neg, neg_neg]
    have hsimp : (k * (-t) * Real.cosh t * Real.exp (-u) / Real.exp (-u) ^ 2) * E =
        k * (-t) * Real.cosh t * (Real.exp u * E) := by
      calc (k * (-t) * Real.cosh t * Real.exp (-u) / Real.exp (-u) ^ 2) * E
          = k * (-t) * Real.cosh t * (Real.exp (-u) / Real.exp (-u) ^ 2) * E := by ring
        _ = k * (-t) * Real.cosh t * (Real.exp u * E) := by rw [hexp_cancel]; ring
    have hcosh_ge : 1 / 2 ≤ Real.cosh t := by
      have hexp_nt : 1 < Real.exp (-t) := Real.one_lt_exp_iff.mpr (neg_pos.mpr ht_neg)
      have hexp_t : 0 < Real.exp t := Real.exp_pos t
      rw [Real.cosh_eq]
      linarith
    have hmul_ge : (k / 2) * (-t) ≤ k * (-t) * Real.cosh t * (Real.exp u * E) := by
      have h1 : k * (-t) * (1 / 2) * 1 ≤ k * (-t) * Real.cosh t * (Real.exp u * E) := by
        have hkt_pos : 0 ≤ k * (-t) := by nlinarith
        have h2 : k * (-t) * (1 / 2) ≤ k * (-t) * Real.cosh t :=
          mul_le_mul_of_nonneg_left hcosh_ge hkt_pos
        have h3 : (k * (-t) * (1 / 2)) * 1 ≤ (k * (-t) * Real.cosh t) * (Real.exp u * E) :=
          mul_le_mul h2 hexp_u_E_ge zero_le_one (by positivity)
        exact h3
      linarith
    have hdiv_ge_E := mul_le_mul_of_nonneg_right hdiv_ge hE_pos.le
    linarith
  have hterm2 : (1 / (Real.exp (-u) - 1)) * E ≤ 2 * Real.exp (k / 2) := by
    have hden_gt : (1 / 2 : ℝ) * Real.exp (-u) < |1 - Real.exp (-u)| := by
      simpa [u] using ht₀ t ht_t0
    have habs_eq : |1 - Real.exp (-u)| = Real.exp (-u) - 1 := by
      rw [abs_of_neg (by linarith)]; ring
    rw [habs_eq] at hden_gt
    have hinv_le : 1 / (Real.exp (-u) - 1) ≤ 2 * Real.exp u := by
      have h1 := one_div_le_one_div_of_le (by positivity : 0 < (1 / 2 : ℝ) * Real.exp (-u))
        hden_gt.le
      calc 1 / (Real.exp (-u) - 1)
          ≤ 1 / ((1 / 2 : ℝ) * Real.exp (-u)) := h1
        _ = 2 * Real.exp u := by
            rw [Real.exp_neg]
            field_simp [(Real.exp_pos u).ne']
    calc (1 / (Real.exp (-u) - 1)) * E ≤ (2 * Real.exp u) * E :=
          mul_le_mul_of_nonneg_right hinv_le hE_pos.le
      _ = 2 * (Real.exp u * E) := by ring
      _ ≤ 2 * Real.exp (k / 2) := mul_le_mul_of_nonneg_left hexp_u_E_le zero_le_two
  have hderiv_E : (k / 2) * (-t) - 2 * Real.exp (k / 2) ≤ oouraMoriDeriv k t * E := by
    rw [hderiv_eq, sub_mul]
    linarith
  have habs_E : oouraMoriDeriv k t * E ≤ |oouraMoriDeriv k t| * E :=
    mul_le_mul_of_nonneg_right (le_abs_self _) hE_pos.le
  exact hderiv_E.trans habs_E

/-! ### 4. Fourier Sine and Cosine Pullback Identities -/

/-- General continuous-integrand Ooura–Mori pullback identity on $(0, \infty)$ for $k > 0$. -/
theorem integral_oouraMori_pullback_eq_of_continuousOn {g : ℝ → ℝ} {k M w : ℝ}
    (hk : 0 < k) (hM : 0 < M) (hw : 0 < w)
    (hg_cont : ContinuousOn g (Set.Ioi 0))
    (hg_int : IntegrableOn g (Set.Ioi 0))
    (hpull_int : Integrable (fun t ↦ g (M * oouraMoriMap k t / w) * (M * oouraMoriDeriv k t / w))) :
    (∫ x in Set.Ioi 0, g x) =
      ∫ t : ℝ, g (M * oouraMoriMap k t / w) * (M * oouraMoriDeriv k t / w) := by
  let ψ : ℝ → ℝ := fun t ↦ M * oouraMoriMap k t / w
  let ψ' : ℝ → ℝ := fun t ↦ M * oouraMoriDeriv k t / w
  have hψ_deriv : ∀ t : ℝ, HasDerivAt ψ (ψ' t) t := fun t ↦
    ((hasDerivAt_oouraMoriMap hk t).const_mul M).div_const w
  have hψ'_cont : Continuous ψ' :=
    ((continuous_oouraMoriDeriv hk).const_mul M).div_const w
  have hψ_pos : ∀ t : ℝ, 0 < ψ t := fun t ↦
    div_pos (mul_pos hM (oouraMoriMap_pos hk t)) hw
  have hcomp : ∀ R : ℝ,
      (∫ t in (-R)..R, g (ψ t) * ψ' t) = ∫ x in ψ (-R)..ψ R, g x := by
    intro R
    have hsub : ψ '' uIcc (-R) R ⊆ Set.Ioi 0 := by
      rintro x ⟨t, _, rfl⟩
      exact hψ_pos t
    exact intervalIntegral.integral_comp_mul_deriv'
      (fun t _ ↦ hψ_deriv t) hψ'_cont.continuousOn (hg_cont.mono hsub)
  have hlhs : Tendsto (fun R : ℝ ↦ ∫ t in (-R)..R, g (ψ t) * ψ' t) atTop
      (𝓝 (∫ t : ℝ, g (ψ t) * ψ' t)) :=
    intervalIntegral_tendsto_integral hpull_int tendsto_neg_atTop_atBot tendsto_id
  have hψ_atBot : Tendsto (fun R : ℝ ↦ ψ (-R)) atTop (𝓝 0) := by
    have h1 := (tendsto_oouraMoriMap_atBot hk).comp tendsto_neg_atTop_atBot
    simpa [ψ] using (h1.const_mul M).div_const w
  have hψ_atTop : Tendsto ψ atTop atTop := by
    have h1 := (tendsto_oouraMoriMap_atTop hk).const_mul_atTop hM
    simpa [ψ, div_eq_mul_inv] using h1.atTop_mul_const (inv_pos.mpr hw)
  have hrhs_dom : Tendsto
      (fun R : ℝ ↦ ∫ x in Set.Ioi 0, (Ioc (ψ (-R)) (ψ R)).indicator g x)
      atTop (𝓝 (∫ x in Set.Ioi 0, g x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖g x‖)
      (Eventually.of_forall fun R ↦
        hg_int.aestronglyMeasurable.indicator measurableSet_Ioc)
      (Eventually.of_forall fun R ↦ Eventually.of_forall fun x ↦
        norm_indicator_le_norm_self g x)
      hg_int.norm ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    refine Eventually.of_forall fun x hx ↦ ?_
    have hx_pos : 0 < x := hx
    have hev1 : ∀ᶠ R in atTop, ψ (-R) < x :=
      hψ_atBot.eventually (eventually_lt_nhds hx_pos)
    have hev2 : ∀ᶠ R in atTop, x ≤ ψ R :=
      hψ_atTop.eventually (eventually_ge_atTop x)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev1, hev2] with R hR1 hR2
    symm
    exact indicator_of_mem (⟨hR1, hR2⟩ : x ∈ Ioc (ψ (-R)) (ψ R)) g
  have hrhs : Tendsto (fun R : ℝ ↦ ∫ x in ψ (-R)..ψ R, g x) atTop
      (𝓝 (∫ x in Set.Ioi 0, g x)) := by
    refine hrhs_dom.congr' ?_
    have hev_le : ∀ᶠ R in atTop, ψ (-R) ≤ ψ R := by
      filter_upwards [hψ_atBot.eventually (eventually_lt_nhds zero_lt_one),
        hψ_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with R hR1 hR2
      exact hR1.le.trans hR2
    filter_upwards [hev_le] with R hR
    have hsub : Ioc (ψ (-R)) (ψ R) ⊆ Set.Ioi 0 := fun x hx ↦
      lt_trans (hψ_pos (-R)) hx.1
    rw [setIntegral_indicator measurableSet_Ioc, inter_eq_self_of_subset_right hsub,
      ← intervalIntegral.integral_of_le hR]
  have hlhs' : Tendsto (fun R : ℝ ↦ ∫ x in ψ (-R)..ψ R, g x) atTop
      (𝓝 (∫ t : ℝ, g (ψ t) * ψ' t)) :=
    hlhs.congr (fun R ↦ hcomp R)
  exact tendsto_nhds_unique hrhs hlhs'

private lemma sin_pullback_eq (f : ℝ → ℝ) {k M w : ℝ} (hw : w ≠ 0) :
    (fun t ↦ (fun x ↦ f x * Real.sin (w * x)) (M * oouraMoriMap k t / w) *
      (M * oouraMoriDeriv k t / w)) = oouraMoriSinPullback f k M w := by
  ext t
  dsimp only
  rw [oouraMoriSinPullback_def,
    show w * (M * oouraMoriMap k t / w) = M * oouraMoriMap k t by field_simp [hw]]

private lemma cos_pullback_shift_eq (f : ℝ → ℝ) {k M w : ℝ} (hw : w ≠ 0) :
    (fun t ↦ (fun x ↦ f x * Real.cos (w * x)) (M * oouraMoriMap k t / w) *
      (M * oouraMoriDeriv k t / w)) =
      fun t ↦ oouraMoriCosPullback f k M w (t + Real.pi / (2 * M)) := by
  ext t
  dsimp only
  rw [oouraMoriCosPullback_def,
    show t + Real.pi / (2 * M) - Real.pi / (2 * M) = t by ring,
    show w * (M * oouraMoriMap k t / w) = M * oouraMoriMap k t by field_simp [hw]]

/-- **Ooura–Mori Fourier sine integral pullback identity** for $k > 0$:
$\int_0^\infty f(x) \sin(w x)\,\mathrm{d}x =
\int_{-\infty}^\infty f(M \varphi_k(t) / w) \sin(M \varphi_k(t))
\frac{M \varphi_k'(t)}{w}\,\mathrm{d}t$. -/
theorem integral_oouraMori_sin_eq {f : ℝ → ℝ} {k M w : ℝ}
    (hk : 0 < k) (hM : 0 < M) (hw : 0 < w)
    (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hf_int : IntegrableOn (fun x ↦ f x * Real.sin (w * x)) (Set.Ioi 0))
    (hpull_int : Integrable (oouraMoriSinPullback f k M w)) :
    (∫ x in Set.Ioi 0, f x * Real.sin (w * x)) =
      ∫ t : ℝ, oouraMoriSinPullback f k M w t := by
  have hg_cont : ContinuousOn (fun x ↦ f x * Real.sin (w * x)) (Set.Ioi 0) :=
    hf_cont.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn
  have hpull_eq := sin_pullback_eq f (k := k) (M := M) hw.ne'
  rw [← hpull_eq]
  exact integral_oouraMori_pullback_eq_of_continuousOn hk hM hw hg_cont hf_int
    (hpull_eq ▸ hpull_int)

/-- **Ooura–Mori shifted Fourier cosine integral pullback identity** for $k > 0$:
$\int_0^\infty f(x) \cos(w x)\,\mathrm{d}x =
\int_{-\infty}^\infty f(M \varphi_k(t - \frac{\pi}{2M}) / w)
\cos(M \varphi_k(t - \frac{\pi}{2M}))
\frac{M \varphi_k'(t - \frac{\pi}{2M})}{w}\,\mathrm{d}t$. -/
theorem integral_oouraMori_cos_eq {f : ℝ → ℝ} {k M w : ℝ}
    (hk : 0 < k) (hM : 0 < M) (hw : 0 < w)
    (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hf_int : IntegrableOn (fun x ↦ f x * Real.cos (w * x)) (Set.Ioi 0))
    (hpull_int : Integrable (oouraMoriCosPullback f k M w)) :
    (∫ x in Set.Ioi 0, f x * Real.cos (w * x)) =
      ∫ t : ℝ, oouraMoriCosPullback f k M w t := by
  have hg_cont : ContinuousOn (fun x ↦ f x * Real.cos (w * x)) (Set.Ioi 0) :=
    hf_cont.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn
  have hshift_eq := cos_pullback_shift_eq f (k := k) (M := M) hw.ne'
  have hpull_shift : Integrable
      (fun t ↦ (fun x ↦ f x * Real.cos (w * x)) (M * oouraMoriMap k t / w) *
        (M * oouraMoriDeriv k t / w)) := by
    rw [hshift_eq]
    exact hpull_int.comp_add_right (Real.pi / (2 * M))
  have hint := integral_oouraMori_pullback_eq_of_continuousOn hk hM hw hg_cont hf_int hpull_shift
  rw [hint, hshift_eq, integral_add_right_eq_self]

private lemma range_scaled_oouraMoriMap {k M w : ℝ} (hk : 2 ≤ k) (hM : 0 < M) (hw : 0 < w) :
    Set.range (fun t ↦ M * oouraMoriMap k t / w) = Set.Ioi 0 := by
  have hk_pos : 0 < k := by linarith
  ext x
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨t, rfl⟩
    exact div_pos (mul_pos hM (oouraMoriMap_pos hk_pos t)) hw
  · have hy : w * x / M ∈ Set.Ioi 0 := div_pos (mul_pos hw hx) hM
    rw [← range_oouraMoriMap_of_two_le hk] at hy
    obtain ⟨t, ht⟩ := hy
    refine ⟨t, ?_⟩
    dsimp only
    rw [ht]
    field_simp [hM.ne', hw.ne']

/-- Monotone ($k \ge 2$) automatic integrability equivalence for Ooura–Mori pullbacks on
$(0, \infty)$, requiring no continuity assumption. -/
theorem integrable_oouraMori_pullback_iff {g : ℝ → ℝ} {k M w : ℝ}
    (hk : 2 ≤ k) (hM : 0 < M) (hw : 0 < w) :
    Integrable (fun t ↦ g (M * oouraMoriMap k t / w) * (M * oouraMoriDeriv k t / w)) ↔
      IntegrableOn g (Set.Ioi 0) := by
  have hk_pos : 0 < k := by linarith
  let ψ : ℝ → ℝ := fun t ↦ M * oouraMoriMap k t / w
  let ψ' : ℝ → ℝ := fun t ↦ M * oouraMoriDeriv k t / w
  have hderiv : ∀ t ∈ (univ : Set ℝ), HasDerivWithinAt ψ (ψ' t) univ t := fun t _ ↦
    (((hasDerivAt_oouraMoriMap hk_pos t).const_mul M).div_const w).hasDerivWithinAt
  have hmono : MonotoneOn ψ univ := by
    intro a _ b _ hab
    dsimp [ψ]
    gcongr
    exact (strictMono_oouraMoriMap_of_two_le hk).monotone hab
  have h := integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn
    MeasurableSet.univ hderiv hmono g
  rw [image_univ, range_scaled_oouraMoriMap hk hM hw, integrableOn_univ] at h
  simpa only [ψ, ψ', smul_eq_mul, mul_comm (M * oouraMoriDeriv k _ / w)] using h.symm

/-- Monotone ($k \ge 2$) improper Ooura–Mori change-of-variables formula on $(0, \infty)$,
requiring no continuity or separate pullback-integrability assumption. -/
theorem integral_oouraMori_pullback_eq {g : ℝ → ℝ} {k M w : ℝ}
    (hk : 2 ≤ k) (hM : 0 < M) (hw : 0 < w) :
    (∫ t : ℝ, g (M * oouraMoriMap k t / w) * (M * oouraMoriDeriv k t / w)) =
      ∫ x in Set.Ioi 0, g x := by
  have hk_pos : 0 < k := by linarith
  let ψ : ℝ → ℝ := fun t ↦ M * oouraMoriMap k t / w
  let ψ' : ℝ → ℝ := fun t ↦ M * oouraMoriDeriv k t / w
  have hderiv : ∀ t ∈ (univ : Set ℝ), HasDerivWithinAt ψ (ψ' t) univ t := fun t _ ↦
    (((hasDerivAt_oouraMoriMap hk_pos t).const_mul M).div_const w).hasDerivWithinAt
  have hmono : MonotoneOn ψ univ := by
    intro a _ b _ hab
    dsimp [ψ]
    gcongr
    exact (strictMono_oouraMoriMap_of_two_le hk).monotone hab
  have h := integral_image_eq_integral_deriv_smul_of_monotoneOn
    MeasurableSet.univ hderiv hmono g
  rw [image_univ, range_scaled_oouraMoriMap hk hM hw, setIntegral_univ] at h
  simpa only [ψ, ψ', smul_eq_mul, mul_comm (M * oouraMoriDeriv k _ / w)] using h.symm

/-- Monotone ($k \ge 2$) automatic integrability equivalence for the Ooura–Mori Fourier sine
pullback on $(0, \infty)$. -/
theorem integrable_oouraMori_sin_pullback_iff {f : ℝ → ℝ} {k M w : ℝ}
    (hk : 2 ≤ k) (hM : 0 < M) (hw : 0 < w) :
    Integrable (oouraMoriSinPullback f k M w) ↔
      IntegrableOn (fun x ↦ f x * Real.sin (w * x)) (Set.Ioi 0) := by
  rw [← sin_pullback_eq f (k := k) (M := M) hw.ne']
  exact integrable_oouraMori_pullback_iff (g := fun x ↦ f x * Real.sin (w * x)) hk hM hw

/-- Monotone ($k \ge 2$) automatic integrability equivalence for the Ooura–Mori shifted Fourier
cosine pullback on $(0, \infty)$. -/
theorem integrable_oouraMori_cos_pullback_iff {f : ℝ → ℝ} {k M w : ℝ}
    (hk : 2 ≤ k) (hM : 0 < M) (hw : 0 < w) :
    Integrable (oouraMoriCosPullback f k M w) ↔
      IntegrableOn (fun x ↦ f x * Real.cos (w * x)) (Set.Ioi 0) := by
  set c : ℝ := Real.pi / (2 * M)
  have htrans : Integrable (oouraMoriCosPullback f k M w) ↔
      Integrable (fun t ↦ oouraMoriCosPullback f k M w (t + c)) :=
    ⟨fun h ↦ h.comp_add_right c, fun h ↦ by simpa [add_assoc] using h.comp_add_right (-c)⟩
  rw [htrans, ← cos_pullback_shift_eq f (k := k) (M := M) hw.ne']
  exact integrable_oouraMori_pullback_iff (g := fun x ↦ f x * Real.cos (w * x)) hk hM hw

/-- Monotone ($k \ge 2$) Ooura–Mori Fourier sine pullback identity without continuity or separate
pullback-integrability hypotheses. -/
theorem integral_oouraMori_sin_eq_of_two_le {f : ℝ → ℝ} {k M w : ℝ}
    (hk : 2 ≤ k) (hM : 0 < M) (hw : 0 < w) :
    (∫ x in Set.Ioi 0, f x * Real.sin (w * x)) =
      ∫ t : ℝ, oouraMoriSinPullback f k M w t := by
  rw [← sin_pullback_eq f (k := k) (M := M) hw.ne']
  exact (integral_oouraMori_pullback_eq hk hM hw).symm

/-- Monotone ($k \ge 2$) Ooura–Mori shifted Fourier cosine pullback identity without continuity
or separate pullback-integrability hypotheses. -/
theorem integral_oouraMori_cos_eq_of_two_le {f : ℝ → ℝ} {k M w : ℝ}
    (hk : 2 ≤ k) (hM : 0 < M) (hw : 0 < w) :
    (∫ x in Set.Ioi 0, f x * Real.cos (w * x)) =
      ∫ t : ℝ, oouraMoriCosPullback f k M w t := by
  rw [← integral_add_right_eq_self (oouraMoriCosPullback f k M w) (Real.pi / (2 * M)),
    ← cos_pullback_shift_eq f (k := k) (M := M) hw.ne']
  exact (integral_oouraMori_pullback_eq hk hM hw).symm

/-- Closed-form benchmark Laplace–Fourier integral
$\int_0^\infty e^{-x} \sin x\,\mathrm{d}x = \frac{1}{2}$. -/
theorem integral_exp_neg_mul_sin_Ioi :
    (∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) * Real.sin x) = 1 / 2 := by
  let F : ℝ → ℝ := fun x ↦ -Real.exp (-x) * (Real.sin x + Real.cos x) / 2
  have hF_deriv : ∀ x : ℝ, HasDerivAt F (Real.exp (-x) * Real.sin x) x := by
    intro x
    have h1 : HasDerivAt (fun t ↦ -Real.exp (-t)) (Real.exp (-x)) x :=
      (((hasDerivAt_neg x).exp).neg).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t ↦ Real.sin t + Real.cos t) (Real.cos x - Real.sin x) x :=
      (Real.hasDerivAt_sin x).add (Real.hasDerivAt_cos x)
    exact ((h1.mul h2).div_const 2).congr_deriv (by ring)
  have hint_Ioi : IntegrableOn (fun x : ℝ ↦ Real.exp (-x) * Real.sin x) (Set.Ioi 0) := by
    refine (integrableOn_exp_neg_Ioi 0).mono' ?_ ?_
    · exact ((Real.continuous_exp.comp continuous_neg).mul Real.continuous_sin).aestronglyMeasurable
    · filter_upwards with x
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos (-x))]
      exact mul_le_of_le_one_right (Real.exp_pos (-x)).le (Real.abs_sin_le_one x)
  have h1 : Tendsto (fun R : ℝ ↦ ∫ x in (0 : ℝ)..R, Real.exp (-x) * Real.sin x) atTop
      (𝓝 (∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) * Real.sin x)) :=
    intervalIntegral_tendsto_integral_Ioi 0 hint_Ioi tendsto_id
  have hF_atTop : Tendsto F atTop (𝓝 0) := by
    have hnorm : ∀ x : ℝ, |F x| ≤ Real.exp (-x) := fun x ↦ by
      dsimp [F]
      rw [abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2), abs_mul, abs_neg,
        abs_of_pos (Real.exp_pos (-x))]
      have hsc : |Real.sin x + Real.cos x| ≤ 2 := by
        linarith [abs_add_le (Real.sin x) (Real.cos x),
          Real.abs_sin_le_one x, Real.abs_cos_le_one x]
      nlinarith [Real.exp_pos (-x)]
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [Real.norm_eq_abs]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
      (Eventually.of_forall fun x ↦ abs_nonneg _) (Eventually.of_forall hnorm)
  have h2 : Tendsto (fun R : ℝ ↦ ∫ x in (0 : ℝ)..R, Real.exp (-x) * Real.sin x) atTop
      (𝓝 (1 / 2)) := by
    have hsub : Tendsto (fun R : ℝ ↦ F R - F 0) atTop (𝓝 (0 - F 0)) :=
      hF_atTop.sub tendsto_const_nhds
    have hF0 : 0 - F 0 = 1 / 2 := by
      dsimp [F]
      norm_num
    rw [hF0] at hsub
    refine hsub.congr fun R ↦ ?_
    symm
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hF_deriv x)
      (((Real.continuous_exp.comp continuous_neg).mul Real.continuous_sin).intervalIntegrable _ _)
  exact tendsto_nhds_unique h1 h2

/-- Intended-domain pullback equality witness at $(k, M, w) = (2, 1, 1)$ for
$f(x) = e^{-x}$. -/
theorem oouraMori_exp_sin_pullback_eq :
    (∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) * Real.sin x) =
      ∫ t : ℝ, oouraMoriSinPullback (fun x ↦ Real.exp (-x)) 2 1 1 t := by
  simpa using integral_oouraMori_sin_eq_of_two_le (f := fun x ↦ Real.exp (-x))
    (le_refl 2) zero_lt_one zero_lt_one

example :
    (∫ t : ℝ, oouraMoriSinPullback (fun x ↦ Real.exp (-x)) 2 1 1 t) = 1 / 2 :=
  oouraMori_exp_sin_pullback_eq.symm.trans integral_exp_neg_mul_sin_Ioi

end Papers.arxiv_1704_05752

end
