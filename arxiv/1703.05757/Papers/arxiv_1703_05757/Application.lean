module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Beih S. El-Desouky, Abdelfattah Mustafa,
   and Shamsan AL-Garash, "The Beta Flexible Weibull Distribution", arXiv:1703.05757 (v1),
   https://arxiv.org/abs/1703.05757. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import PaperLib.Statistics.Nonparametric.EmpiricalCdf
public import PaperLib.Statistics.Survival.KaplanMeier.Basic
public import TauCeti.Probability.Distributions.Weibull.Basic
public import Papers.arxiv_1703_05757.Distribution

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Probability.Density

/-!
# Empirical Application and Model Selection on Reactor Pump Failure Data

Formalization of Section 7 (`Application`, Table 1 `\label{1}`, Tables 2–3, observed covariance
matrix $I_0^{-1}$, and 95% asymptotic confidence intervals, lines 607–718) of `arXiv:1703.05757v1`:
1. The 23-observation secondary reactor pump failure dataset of Salman and Sangadji (1999)
   (`reactorPumpSample`), positivity, distinctness (`Function.Injective`), exact sum, and mean.
2. Competing lifetime models fitted in Table 2: Modified Weibull (`mwdCDF`, `mwdPDFReal`,
   `mwdMeasure`), Reduced Additive Weibull (`rawdCDF`, `rawdPDFReal`, `rawdMeasure`), and Extended
   Weibull (`ewdCDF`, `ewdPDFReal`, `ewdMeasure`), proved to be genuine probability measures on
   $\mathbb{R}$ alongside `bfwMeasure`, `fwMeasure`, and `TauCeti.Probability.weibullMeasure`.
3. Nonparametric empirical CDF (`bfwEmpiricalCDF`), right-continuous Kaplan–Meier survival estimator
   (`bfwKaplanMeier`) with the uncensored identity $\hat{S}_{\mathrm{KM}}(t) = 1 - F_n(t)$ on
   distinct observations, two-sample Kolmogorov–Smirnov distance (`bfwKSDistance`), and
   information criteria (`negTwoLogLik`, `aic`, `aicc`, `bic`, `hqic`).
4. Reported Table 2 and Table 3 parameter estimates, goodness-of-fit statistics, strict
   superiority of BFWD across all Table 3 likelihood and information criteria, the Table 2
   K–S comparison (noting that EWD's reported K–S `0.1057` is slightly smaller than BFWD's
   `0.1151`), positive-definite observed covariance matrix `table3CovMatrix` ($I_0^{-1}$), and
   verification of the reported 95% confidence interval upper endpoints.

## Main declarations

* Reactor pump dataset: `Papers.«arxiv-1703.05757».reactorPumpSample`,
  `Papers.«arxiv-1703.05757».reactorPumpSample_pos`,
  `Papers.«arxiv-1703.05757».reactorPumpSample_injective`,
  `Papers.«arxiv-1703.05757».reactorPumpSample_sum`,
  `Papers.«arxiv-1703.05757».reactorPumpSample_mean`.
* Competing lifetime distributions: `Papers.«arxiv-1703.05757».mwdMeasure`,
  `Papers.«arxiv-1703.05757».isProbabilityMeasure_mwdMeasure`,
  `Papers.«arxiv-1703.05757».cdf_mwdMeasure_eq`,
  `Papers.«arxiv-1703.05757».rawdMeasure`,
  `Papers.«arxiv-1703.05757».isProbabilityMeasure_rawdMeasure`,
  `Papers.«arxiv-1703.05757».cdf_rawdMeasure_eq`,
  `Papers.«arxiv-1703.05757».ewdMeasure`,
  `Papers.«arxiv-1703.05757».isProbabilityMeasure_ewdMeasure`,
  `Papers.«arxiv-1703.05757».cdf_ewdMeasure_eq`.
* Empirical CDF, Kaplan–Meier, K–S distance & information criteria:
  `Papers.«arxiv-1703.05757».bfwEmpiricalCDF`, `Papers.«arxiv-1703.05757».bfwKaplanMeier`,
  `Papers.«arxiv-1703.05757».bfwKaplanMeier_eq_one_sub_bfwEmpiricalCDF_of_injective`,
  `Papers.«arxiv-1703.05757».bfwKSDistance`, `Papers.«arxiv-1703.05757».negTwoLogLik`,
  `Papers.«arxiv-1703.05757».aic`, `Papers.«arxiv-1703.05757».aicc`,
  `Papers.«arxiv-1703.05757».bic`, `Papers.«arxiv-1703.05757».hqic`.
* Tables 2–3, covariance matrix & 95% CIs: `Papers.«arxiv-1703.05757».table2BFWDParams`,
  `Papers.«arxiv-1703.05757».isProbabilityMeasure_table2BFWD`,
  `Papers.«arxiv-1703.05757».table2BFWDKS_lt_competitors_except_ewd`,
  `Papers.«arxiv-1703.05757».table2EWDKS_lt_table2BFWDKS`,
  `Papers.«arxiv-1703.05757».table3BFWDLogLik_gt_competitors`,
  `Papers.«arxiv-1703.05757».table3BFWDAIC_lt_competitors`,
  `Papers.«arxiv-1703.05757».table3BFWDAICC_lt_competitors`,
  `Papers.«arxiv-1703.05757».table3BFWDBIC_lt_competitors`,
  `Papers.«arxiv-1703.05757».table3BFWDHQIC_lt_competitors`,
  `Papers.«arxiv-1703.05757».table3CovMatrix`,
  `Papers.«arxiv-1703.05757».table3CovMatrix_isSymm`,
  `Papers.«arxiv-1703.05757».table3CovMatrix_det_pos`,
  `Papers.«arxiv-1703.05757».table3CIUpper_approx`.

## Source correspondence

Cited from `BFWED.tex` (`arXiv:1703.05757v1`):
* Table 1 (`\label{1}`, lines 613–622): `reactorPumpSample`.
* Competing models (line 608): `mwdMeasure`, `rawdMeasure`, `ewdMeasure` alongside `bfwMeasure`,
  `fwMeasure`, and `TauCeti.Probability.weibullMeasure`.
* Empirical CDF, Kaplan–Meier, K–S distance, and information criteria (lines 608, 625, 646, 698,
  709): `bfwEmpiricalCDF`, `bfwKaplanMeier`, `bfwKSDistance`, `negTwoLogLik`, `aic`, `aicc`,
  `bic`, `hqic`.
* Tables 2 & 3, observed covariance matrix $I_0^{-1}$, and 95% confidence intervals (lines
  628–677): `table2*`, `table3*`, `table3CovMatrix`, `waldUpperEndpoint`, `table3CIUpper_approx`.
-/

public section

noncomputable section

namespace Papers.arxiv_1703_05757

open Filter Function Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix Nat Topology

section ApplicationHelpers

private lemma continuous_cdf_of_tendsto_nhdsGT_zero {F f : ℝ → ℝ}
    (hF0 : ∀ x ≤ 0, F x = 0) (hF_gt : Tendsto F (𝓝[>] 0) (𝓝 0))
    (hderiv : ∀ x > 0, HasDerivAt F (f x) x) : Continuous F := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · refine (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (0 : ℝ)) x).congr ?_
    filter_upwards [Iio_mem_nhds hx] with y hy using (hF0 y hy.le).symm
  · rw [continuousAt_iff_continuous_left'_right']
    unfold ContinuousWithinAt
    rw [hF0 0 le_rfl]
    refine ⟨?_, hF_gt⟩
    refine Tendsto.congr' ?_ (tendsto_const_nhds (x := (0 : ℝ)))
    filter_upwards [self_mem_nhdsWithin] with y (hy : y < 0) using (hF0 y hy.le).symm
  · exact (hderiv x hx).continuousAt

private lemma tendsto_rpow_nhdsGT_zero_of_pos {b : ℝ} (hb : 0 < b) :
    Tendsto (fun x : ℝ ↦ x ^ b) (𝓝[>] 0) (𝓝 0) := by
  have hc : ContinuousAt (fun x : ℝ ↦ x ^ b) 0 :=
    (Real.continuous_rpow_const hb.le).continuousAt
  rw [ContinuousAt, Real.zero_rpow hb.ne'] at hc
  exact hc.mono_left nhdsWithin_le_nhds

private lemma tendsto_one_sub_exp_neg_atTop {g : ℝ → ℝ} (hg : Tendsto g atTop atTop) :
    Tendsto (fun x ↦ 1 - Real.exp (-g x)) atTop (𝓝 1) := by
  simpa using
    tendsto_const_nhds.sub (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hg))

private lemma tendsto_one_sub_exp_neg_nhdsGT_zero {g : ℝ → ℝ} (hg : Tendsto g (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun x ↦ 1 - Real.exp (-g x)) (𝓝[>] 0) (𝓝 0) := by
  have hneg : Tendsto (fun x ↦ -g x) (𝓝[>] 0) (𝓝 0) := by simpa using hg.neg
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub ((Real.continuous_exp.tendsto 0).comp hneg)

end ApplicationHelpers

/-! ### Section 1: Secondary reactor pump failure dataset (Table 1, `\label{1}`) -/

/-- The 23 observations (in thousands of hours) of time between failures of secondary reactor
pumps from Salman and Sangadji (1999), Table 1 (`\label{1}`). -/
def reactorPumpSample : Fin 23 → ℝ :=
  ![2160 / 1000, 746 / 1000, 402 / 1000, 954 / 1000, 491 / 1000, 6560 / 1000, 4992 / 1000,
    347 / 1000, 150 / 1000, 358 / 1000, 101 / 1000, 1359 / 1000, 3465 / 1000, 1060 / 1000,
    614 / 1000, 1921 / 1000, 4082 / 1000, 199 / 1000, 605 / 1000, 273 / 1000, 70 / 1000,
    62 / 1000, 5320 / 1000]

/-- Definitional expansion of `reactorPumpSample`. -/
theorem reactorPumpSample_def :
    reactorPumpSample =
      ![2160 / 1000, 746 / 1000, 402 / 1000, 954 / 1000, 491 / 1000, 6560 / 1000, 4992 / 1000,
        347 / 1000, 150 / 1000, 358 / 1000, 101 / 1000, 1359 / 1000, 3465 / 1000, 1060 / 1000,
        614 / 1000, 1921 / 1000, 4082 / 1000, 199 / 1000, 605 / 1000, 273 / 1000, 70 / 1000,
        62 / 1000, 5320 / 1000] := by rfl

/-- Every failure time in `reactorPumpSample` is strictly positive. -/
theorem reactorPumpSample_pos (i : Fin 23) : 0 < reactorPumpSample i := by
  fin_cases i <;> norm_num [reactorPumpSample_def]

private def reactorPumpSampleMillis : Fin 23 → ℕ :=
  ![2160, 746, 402, 954, 491, 6560, 4992, 347, 150, 358, 101, 1359,
    3465, 1060, 614, 1921, 4082, 199, 605, 273, 70, 62, 5320]

private lemma reactorPumpSample_eq_millis (i : Fin 23) :
    reactorPumpSample i = (reactorPumpSampleMillis i : ℝ) / 1000 := by
  fin_cases i <;> norm_num [reactorPumpSample_def, reactorPumpSampleMillis]

/-- All 23 failure times in `reactorPumpSample` are pairwise distinct (no ties). -/
theorem reactorPumpSample_injective : Function.Injective reactorPumpSample := by
  have hinjN : Function.Injective reactorPumpSampleMillis := by decide
  intro i j hij
  apply hinjN
  apply Nat.cast_injective (R := ℝ)
  have hdiv : (reactorPumpSampleMillis i : ℝ) / 1000 = (reactorPumpSampleMillis j : ℝ) / 1000 := by
    rw [← reactorPumpSample_eq_millis i, ← reactorPumpSample_eq_millis j, hij]
  linarith

/-- Exact sum of the 23 reactor pump failure times (`36.291`). -/
theorem reactorPumpSample_sum : ∑ i : Fin 23, reactorPumpSample i = 36291 / 1000 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, reactorPumpSample_def]
  norm_num

/-- Exact sample mean of the 23 reactor pump failure times (`36.291 / 23`). -/
theorem reactorPumpSample_mean :
    (∑ i : Fin 23, reactorPumpSample i) / 23 = 36291 / 23000 := by
  rw [reactorPumpSample_sum]
  norm_num

/-! ### Section 2: Competing lifetime distributions (MWD, RAWD, EWD) -/

/-! #### 2A. Modified Weibull distribution (MWD, Lai et al. 2003) -/

/-- Cumulative distribution function of the three-parameter Modified Weibull distribution (MWD):
$F(x) = 1 - \exp(-a x^b e^{\lambda x})$ for $x > 0$ (`0` off support). -/
def mwdCDF (a b lam x : ℝ) : ℝ :=
  if 0 < a ∧ 0 < b ∧ 0 ≤ lam ∧ 0 < x then
    1 - Real.exp (-a * x ^ b * Real.exp (lam * x))
  else 0

/-- Definitional expansion of `mwdCDF`. -/
theorem mwdCDF_def (a b lam x : ℝ) :
    mwdCDF a b lam x =
      if 0 < a ∧ 0 < b ∧ 0 ≤ lam ∧ 0 < x then
        1 - Real.exp (-a * x ^ b * Real.exp (lam * x))
      else 0 := by rfl

@[simp, grind =] theorem mwdCDF_of_pos {a b lam x : ℝ} (ha : 0 < a) (hb : 0 < b) (hlam : 0 ≤ lam)
    (hx : 0 < x) : mwdCDF a b lam x = 1 - Real.exp (-a * x ^ b * Real.exp (lam * x)) := by
  simp [mwdCDF_def, ha, hb, hlam, hx]

@[simp, grind =] theorem mwdCDF_of_nonpos {a b lam x : ℝ} (hx : x ≤ 0) :
    mwdCDF a b lam x = 0 := by
  simp [mwdCDF_def, not_lt.mpr hx]

/-- Nonnegativity of `mwdCDF` across all parameters and arguments. -/
theorem mwdCDF_nonneg (a b lam x : ℝ) : 0 ≤ mwdCDF a b lam x := by
  rw [mwdCDF_def]
  split_ifs with h
  · rcases h with ⟨ha, _, _, hx⟩
    have hpos : 0 < a * x ^ b * Real.exp (lam * x) := by positivity
    have hle : Real.exp (-a * x ^ b * Real.exp (lam * x)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith)
    linarith
  · exact le_rfl

/-- Upper bound `mwdCDF a b lam x ≤ 1` across all parameters and arguments. -/
theorem mwdCDF_le_one (a b lam x : ℝ) : mwdCDF a b lam x ≤ 1 := by
  rw [mwdCDF_def]
  split_ifs with h
  · linarith [Real.exp_pos (-a * x ^ b * Real.exp (lam * x))]
  · exact zero_le_one

/-- Real-valued probability density function of the Modified Weibull distribution. -/
def mwdPDFReal (a b lam x : ℝ) : ℝ :=
  if 0 < a ∧ 0 < b ∧ 0 ≤ lam ∧ 0 < x then
    a * x ^ (b - 1) * (b + lam * x) * Real.exp (lam * x) *
      Real.exp (-a * x ^ b * Real.exp (lam * x))
  else 0

/-- Definitional expansion of `mwdPDFReal`. -/
theorem mwdPDFReal_def (a b lam x : ℝ) :
    mwdPDFReal a b lam x =
      if 0 < a ∧ 0 < b ∧ 0 ≤ lam ∧ 0 < x then
        a * x ^ (b - 1) * (b + lam * x) * Real.exp (lam * x) *
          Real.exp (-a * x ^ b * Real.exp (lam * x))
      else 0 := by rfl

@[simp, grind =] theorem mwdPDFReal_of_pos {a b lam x : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hlam : 0 ≤ lam) (hx : 0 < x) :
    mwdPDFReal a b lam x =
      a * x ^ (b - 1) * (b + lam * x) * Real.exp (lam * x) *
        Real.exp (-a * x ^ b * Real.exp (lam * x)) := by
  simp [mwdPDFReal_def, ha, hb, hlam, hx]

@[simp, grind =] theorem mwdPDFReal_of_nonpos {a b lam x : ℝ} (hx : x ≤ 0) :
    mwdPDFReal a b lam x = 0 := by
  simp [mwdPDFReal_def, not_lt.mpr hx]

/-- Strict positivity of `mwdPDFReal a b lam x` on $(0, \infty)$ for $a, b > 0$ and
$\lambda \ge 0$. -/
theorem mwdPDFReal_pos {a b lam x : ℝ} (ha : 0 < a) (hb : 0 < b) (hlam : 0 ≤ lam) (hx : 0 < x) :
    0 < mwdPDFReal a b lam x := by
  rw [mwdPDFReal_of_pos ha hb hlam hx]; positivity

/-- Nonnegativity of `mwdPDFReal` across all parameters and arguments. -/
theorem mwdPDFReal_nonneg (a b lam x : ℝ) : 0 ≤ mwdPDFReal a b lam x := by
  rw [mwdPDFReal_def]
  split_ifs with h
  · exact (mwdPDFReal_pos h.1 h.2.1 h.2.2.1 h.2.2.2).le.trans_eq
      (mwdPDFReal_of_pos h.1 h.2.1 h.2.2.1 h.2.2.2)
  · exact le_rfl

/-- Borel measurability of `mwdPDFReal a b lam`. -/
@[fun_prop] theorem measurable_mwdPDFReal (a b lam : ℝ) : Measurable (mwdPDFReal a b lam) := by
  rw [funext (mwdPDFReal_def a b lam)]
  exact Measurable.ite (by measurability) (by fun_prop) measurable_const

/-- Extended-nonnegative-real density of the Modified Weibull distribution. -/
def mwdPDF (a b lam x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (mwdPDFReal a b lam x)

/-- Definitional expansion of `mwdPDF`. -/
theorem mwdPDF_def (a b lam x : ℝ) :
    mwdPDF a b lam x = ENNReal.ofReal (mwdPDFReal a b lam x) := by rfl

@[simp, grind =] theorem mwdPDF_of_pos {a b lam x : ℝ} (ha : 0 < a) (hb : 0 < b) (hlam : 0 ≤ lam)
    (hx : 0 < x) :
    mwdPDF a b lam x = ENNReal.ofReal (a * x ^ (b - 1) * (b + lam * x) * Real.exp (lam * x) *
      Real.exp (-a * x ^ b * Real.exp (lam * x))) := by
  rw [mwdPDF_def, mwdPDFReal_of_pos ha hb hlam hx]

@[simp, grind =] theorem mwdPDF_of_nonpos {a b lam x : ℝ} (hx : x ≤ 0) :
    mwdPDF a b lam x = 0 := by
  rw [mwdPDF_def, mwdPDFReal_of_nonpos hx, ENNReal.ofReal_zero]

/-- Borel measurability of `mwdPDF a b lam`. -/
@[fun_prop] theorem measurable_mwdPDF (a b lam : ℝ) : Measurable (mwdPDF a b lam) :=
  (measurable_mwdPDFReal a b lam).ennreal_ofReal

/-- Probability measure of the Modified Weibull distribution on $\mathbb{R}$. -/
def mwdMeasure (a b lam : ℝ) : Measure ℝ := volume.withDensity (mwdPDF a b lam)

/-- Definitional expansion of `mwdMeasure`. -/
theorem mwdMeasure_def (a b lam : ℝ) :
    mwdMeasure a b lam = volume.withDensity (mwdPDF a b lam) := by rfl

/-- On $(0, \infty)$, `mwdCDF a b lam` has derivative `mwdPDFReal a b lam x`. -/
theorem hasDerivAt_mwdCDF {a b lam x : ℝ} (ha : 0 < a) (hb : 0 < b) (hlam : 0 ≤ lam) (hx : 0 < x) :
    HasDerivAt (mwdCDF a b lam) (mwdPDFReal a b lam x) x := by
  have hd_pow : HasDerivAt (fun y : ℝ ↦ y ^ b) (b * x ^ (b - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have hd_exp : HasDerivAt (fun y : ℝ ↦ Real.exp (lam * y)) (lam * Real.exp (lam * x)) x :=
    (((hasDerivAt_id x).const_mul lam).exp).congr_deriv (by simp; ring)
  have hd_prod : HasDerivAt (fun y : ℝ ↦ -a * y ^ b * Real.exp (lam * y))
      ((-a * (b * x ^ (b - 1))) * Real.exp (lam * x) +
        (-a * x ^ b) * (lam * Real.exp (lam * x))) x :=
    ((hd_pow.const_mul (-a)).mul hd_exp)
  have hd_cdf : HasDerivAt (fun y : ℝ ↦ 1 - Real.exp (-a * y ^ b * Real.exp (lam * y)))
      (mwdPDFReal a b lam x) x := by
    refine (hd_prod.exp.const_sub 1).congr_deriv ?_
    rw [mwdPDFReal_of_pos ha hb hlam hx]
    have hxpow : x ^ b = x ^ (b - 1) * x := by
      rw [← Real.rpow_add_one hx.ne', sub_add_cancel]
    rw [hxpow]
    ring
  refine hd_cdf.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hx] with y hy using mwdCDF_of_pos ha hb hlam hy

/-- Continuity of `mwdCDF a b lam` on $\mathbb{R}$ for $a, b > 0$ and $\lambda \ge 0$. -/
theorem continuous_mwdCDF {a b lam : ℝ} (ha : 0 < a) (hb : 0 < b) (hlam : 0 ≤ lam) :
    Continuous (mwdCDF a b lam) := by
  refine continuous_cdf_of_tendsto_nhdsGT_zero (fun _ hx ↦ mwdCDF_of_nonpos hx) ?_
    (fun _ hx ↦ hasDerivAt_mwdCDF ha hb hlam hx)
  have hg : Tendsto (fun x : ℝ ↦ a * x ^ b * Real.exp (lam * x)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ a * x ^ b) (𝓝[>] 0) (𝓝 (a * 0)) :=
      (tendsto_rpow_nhdsGT_zero_of_pos hb).const_mul a
    have h2 : Tendsto (fun x : ℝ ↦ Real.exp (lam * x)) (𝓝[>] 0) (𝓝 (Real.exp (lam * 0))) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousWithinAt
    simpa using h1.mul h2
  refine (tendsto_one_sub_exp_neg_nhdsGT_zero hg).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  have heq : -(a * x ^ b * Real.exp (lam * x)) = -a * x ^ b * Real.exp (lam * x) := by ring
  rw [mwdCDF_of_pos ha hb hlam hx, heq]

/-- As $x \to +\infty$, `mwdCDF a b lam x` tends to `1` for $a, b > 0$ and $\lambda \ge 0$. -/
theorem tendsto_mwdCDF_atTop {a b lam : ℝ} (ha : 0 < a) (hb : 0 < b) (hlam : 0 ≤ lam) :
    Tendsto (mwdCDF a b lam) atTop (𝓝 1) := by
  have hg : Tendsto (fun x : ℝ ↦ a * x ^ b * Real.exp (lam * x)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_
      (Filter.Tendsto.const_mul_atTop ha (tendsto_rpow_atTop hb))
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with x hx
    have h1 : 1 ≤ Real.exp (lam * x) := Real.one_le_exp (mul_nonneg hlam hx.le)
    nlinarith [mul_pos ha (Real.rpow_pos_of_pos hx b)]
  refine (tendsto_one_sub_exp_neg_atTop hg).congr' ?_
  filter_upwards [Ioi_mem_atTop (0 : ℝ)] with x hx
  have heq : -(a * x ^ b * Real.exp (lam * x)) = -a * x ^ b * Real.exp (lam * x) := by ring
  rw [mwdCDF_of_pos ha hb hlam hx, heq]

/-- Total Lebesgue lintegral of `mwdPDF a b lam` equals `1` for $a, b > 0$ and $\lambda \ge 0$. -/
theorem lintegral_mwdPDF_eq_one {a b lam : ℝ} (ha : 0 < a) (hb : 0 < b) (hlam : 0 ≤ lam) :
    ∫⁻ x, mwdPDF a b lam x = 1 :=
  lintegral_ofReal_eq_one_of_cdf_primitive (continuous_mwdCDF ha hb hlam) (mwdCDF_of_nonpos le_rfl)
    (tendsto_mwdCDF_atTop ha hb hlam) (mwdPDFReal_nonneg a b lam)
    (fun _ hx ↦ mwdPDFReal_of_nonpos hx) (fun _ hx ↦ hasDerivAt_mwdCDF ha hb hlam hx)

/-- For $a, b > 0$ and $\lambda \ge 0$, `mwdMeasure a b lam` is a probability measure on
$\mathbb{R}$. -/
theorem isProbabilityMeasure_mwdMeasure {a b lam : ℝ} (ha : 0 < a) (hb : 0 < b) (hlam : 0 ≤ lam) :
    IsProbabilityMeasure (mwdMeasure a b lam) := ⟨by
  rw [mwdMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_mwdPDF_eq_one ha hb hlam]⟩

/-- Closed-form CDF of `mwdMeasure a b lam` on $\mathbb{R}$ for $a, b > 0$ and $\lambda \ge 0$. -/
theorem cdf_mwdMeasure_eq {a b lam : ℝ} (ha : 0 < a) (hb : 0 < b) (hlam : 0 ≤ lam) (x : ℝ) :
    cdf (mwdMeasure a b lam) x = mwdCDF a b lam x :=
  cdf_withDensity_eq_of_cdf_primitive (continuous_mwdCDF ha hb hlam)
    (fun _ hx ↦ mwdCDF_of_nonpos hx) (tendsto_mwdCDF_atTop ha hb hlam)
    (mwdPDFReal_nonneg a b lam) (fun _ hx ↦ mwdPDFReal_of_nonpos hx)
    (fun _ hx ↦ hasDerivAt_mwdCDF ha hb hlam hx) x

/-! #### 2B. Reduced Additive Weibull distribution (RAWD) -/

/-- Cumulative distribution function of the three-parameter Reduced Additive Weibull distribution
(RAWD): $F(x) = 1 - \exp(-a x^b - d x^{1/b})$ for $x > 0$ (`0` off support). -/
def rawdCDF (a b d x : ℝ) : ℝ :=
  if 0 < a ∧ 0 < b ∧ 0 < d ∧ 0 < x then
    1 - Real.exp (-a * x ^ b - d * x ^ (1 / b))
  else 0

/-- Definitional expansion of `rawdCDF`. -/
theorem rawdCDF_def (a b d x : ℝ) :
    rawdCDF a b d x =
      if 0 < a ∧ 0 < b ∧ 0 < d ∧ 0 < x then
        1 - Real.exp (-a * x ^ b - d * x ^ (1 / b))
      else 0 := by rfl

@[simp, grind =] theorem rawdCDF_of_pos {a b d x : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d)
    (hx : 0 < x) : rawdCDF a b d x = 1 - Real.exp (-a * x ^ b - d * x ^ (1 / b)) := by
  simp [rawdCDF_def, ha, hb, hd, hx]

@[simp, grind =] theorem rawdCDF_of_nonpos {a b d x : ℝ} (hx : x ≤ 0) :
    rawdCDF a b d x = 0 := by
  simp [rawdCDF_def, not_lt.mpr hx]

/-- Nonnegativity of `rawdCDF` across all parameters and arguments. -/
theorem rawdCDF_nonneg (a b d x : ℝ) : 0 ≤ rawdCDF a b d x := by
  rw [rawdCDF_def]
  split_ifs with h
  · rcases h with ⟨ha, _, hd, hx⟩
    have hpos : 0 < a * x ^ b + d * x ^ (1 / b) := by positivity
    have hle : Real.exp (-a * x ^ b - d * x ^ (1 / b)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith)
    linarith
  · exact le_rfl

/-- Upper bound `rawdCDF a b d x ≤ 1` across all parameters and arguments. -/
theorem rawdCDF_le_one (a b d x : ℝ) : rawdCDF a b d x ≤ 1 := by
  rw [rawdCDF_def]
  split_ifs with h
  · linarith [Real.exp_pos (-a * x ^ b - d * x ^ (1 / b))]
  · exact zero_le_one

/-- Real-valued probability density function of the Reduced Additive Weibull distribution. -/
def rawdPDFReal (a b d x : ℝ) : ℝ :=
  if 0 < a ∧ 0 < b ∧ 0 < d ∧ 0 < x then
    (a * b * x ^ (b - 1) + (d / b) * x ^ (1 / b - 1)) *
      Real.exp (-a * x ^ b - d * x ^ (1 / b))
  else 0

/-- Definitional expansion of `rawdPDFReal`. -/
theorem rawdPDFReal_def (a b d x : ℝ) :
    rawdPDFReal a b d x =
      if 0 < a ∧ 0 < b ∧ 0 < d ∧ 0 < x then
        (a * b * x ^ (b - 1) + (d / b) * x ^ (1 / b - 1)) *
          Real.exp (-a * x ^ b - d * x ^ (1 / b))
      else 0 := by rfl

@[simp, grind =] theorem rawdPDFReal_of_pos {a b d x : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d)
    (hx : 0 < x) :
    rawdPDFReal a b d x =
      (a * b * x ^ (b - 1) + (d / b) * x ^ (1 / b - 1)) *
        Real.exp (-a * x ^ b - d * x ^ (1 / b)) := by
  simp [rawdPDFReal_def, ha, hb, hd, hx]

@[simp, grind =] theorem rawdPDFReal_of_nonpos {a b d x : ℝ} (hx : x ≤ 0) :
    rawdPDFReal a b d x = 0 := by
  simp [rawdPDFReal_def, not_lt.mpr hx]

/-- Strict positivity of `rawdPDFReal a b d x` on $(0, \infty)$ for $a, b, d > 0$. -/
theorem rawdPDFReal_pos {a b d x : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (hx : 0 < x) :
    0 < rawdPDFReal a b d x := by
  rw [rawdPDFReal_of_pos ha hb hd hx]; positivity

/-- Nonnegativity of `rawdPDFReal` across all parameters and arguments. -/
theorem rawdPDFReal_nonneg (a b d x : ℝ) : 0 ≤ rawdPDFReal a b d x := by
  rw [rawdPDFReal_def]
  split_ifs with h
  · exact (rawdPDFReal_pos h.1 h.2.1 h.2.2.1 h.2.2.2).le.trans_eq
      (rawdPDFReal_of_pos h.1 h.2.1 h.2.2.1 h.2.2.2)
  · exact le_rfl

/-- Borel measurability of `rawdPDFReal a b d`. -/
@[fun_prop] theorem measurable_rawdPDFReal (a b d : ℝ) : Measurable (rawdPDFReal a b d) := by
  rw [funext (rawdPDFReal_def a b d)]
  exact Measurable.ite (by measurability) (by fun_prop) measurable_const

/-- Extended-nonnegative-real density of the Reduced Additive Weibull distribution. -/
def rawdPDF (a b d x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (rawdPDFReal a b d x)

/-- Definitional expansion of `rawdPDF`. -/
theorem rawdPDF_def (a b d x : ℝ) :
    rawdPDF a b d x = ENNReal.ofReal (rawdPDFReal a b d x) := by rfl

@[simp, grind =] theorem rawdPDF_of_pos {a b d x : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d)
    (hx : 0 < x) :
    rawdPDF a b d x = ENNReal.ofReal ((a * b * x ^ (b - 1) + (d / b) * x ^ (1 / b - 1)) *
      Real.exp (-a * x ^ b - d * x ^ (1 / b))) := by
  rw [rawdPDF_def, rawdPDFReal_of_pos ha hb hd hx]

@[simp, grind =] theorem rawdPDF_of_nonpos {a b d x : ℝ} (hx : x ≤ 0) :
    rawdPDF a b d x = 0 := by
  rw [rawdPDF_def, rawdPDFReal_of_nonpos hx, ENNReal.ofReal_zero]

/-- Borel measurability of `rawdPDF a b d`. -/
@[fun_prop] theorem measurable_rawdPDF (a b d : ℝ) : Measurable (rawdPDF a b d) :=
  (measurable_rawdPDFReal a b d).ennreal_ofReal

/-- Probability measure of the Reduced Additive Weibull distribution on $\mathbb{R}$. -/
def rawdMeasure (a b d : ℝ) : Measure ℝ := volume.withDensity (rawdPDF a b d)

/-- Definitional expansion of `rawdMeasure`. -/
theorem rawdMeasure_def (a b d : ℝ) :
    rawdMeasure a b d = volume.withDensity (rawdPDF a b d) := by rfl

/-- On $(0, \infty)$, `rawdCDF a b d` has derivative `rawdPDFReal a b d x`. -/
theorem hasDerivAt_rawdCDF {a b d x : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (hx : 0 < x) :
    HasDerivAt (rawdCDF a b d) (rawdPDFReal a b d x) x := by
  have hd1 : HasDerivAt (fun y : ℝ ↦ y ^ b) (b * x ^ (b - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have hd2 : HasDerivAt (fun y : ℝ ↦ y ^ (1 / b)) ((1 / b) * x ^ (1 / b - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have hd_sum : HasDerivAt (fun y : ℝ ↦ -a * y ^ b - d * y ^ (1 / b))
      (-a * (b * x ^ (b - 1)) - d * ((1 / b) * x ^ (1 / b - 1))) x :=
    (hd1.const_mul (-a)).sub (hd2.const_mul d)
  have hd_cdf : HasDerivAt (fun y : ℝ ↦ 1 - Real.exp (-a * y ^ b - d * y ^ (1 / b)))
      (rawdPDFReal a b d x) x := by
    refine (hd_sum.exp.const_sub 1).congr_deriv ?_
    rw [rawdPDFReal_of_pos ha hb hd hx]
    ring
  refine hd_cdf.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hx] with y hy using rawdCDF_of_pos ha hb hd hy

/-- Continuity of `rawdCDF a b d` on $\mathbb{R}$ for $a, b, d > 0$. -/
theorem continuous_rawdCDF {a b d : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) :
    Continuous (rawdCDF a b d) := by
  refine continuous_cdf_of_tendsto_nhdsGT_zero (fun _ hx ↦ rawdCDF_of_nonpos hx) ?_
    (fun _ hx ↦ hasDerivAt_rawdCDF ha hb hd hx)
  have hg : Tendsto (fun x : ℝ ↦ a * x ^ b + d * x ^ (1 / b)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ a * x ^ b) (𝓝[>] 0) (𝓝 (a * 0)) :=
      (tendsto_rpow_nhdsGT_zero_of_pos hb).const_mul a
    have h2 : Tendsto (fun x : ℝ ↦ d * x ^ (1 / b)) (𝓝[>] 0) (𝓝 (d * 0)) :=
      (tendsto_rpow_nhdsGT_zero_of_pos (one_div_pos.mpr hb)).const_mul d
    simpa using h1.add h2
  refine (tendsto_one_sub_exp_neg_nhdsGT_zero hg).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  have heq : -(a * x ^ b + d * x ^ (1 / b)) = -a * x ^ b - d * x ^ (1 / b) := by ring
  rw [rawdCDF_of_pos ha hb hd hx, heq]

/-- As $x \to +\infty$, `rawdCDF a b d x` tends to `1` for $a, b, d > 0$. -/
theorem tendsto_rawdCDF_atTop {a b d : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) :
    Tendsto (rawdCDF a b d) atTop (𝓝 1) := by
  have hg : Tendsto (fun x : ℝ ↦ a * x ^ b + d * x ^ (1 / b)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_
      (Filter.Tendsto.const_mul_atTop ha (tendsto_rpow_atTop hb))
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with x hx
    linarith [mul_pos hd (Real.rpow_pos_of_pos hx (1 / b))]
  refine (tendsto_one_sub_exp_neg_atTop hg).congr' ?_
  filter_upwards [Ioi_mem_atTop (0 : ℝ)] with x hx
  have heq : -(a * x ^ b + d * x ^ (1 / b)) = -a * x ^ b - d * x ^ (1 / b) := by ring
  rw [rawdCDF_of_pos ha hb hd hx, heq]

/-- Total Lebesgue lintegral of `rawdPDF a b d` equals `1` for $a, b, d > 0$. -/
theorem lintegral_rawdPDF_eq_one {a b d : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) :
    ∫⁻ x, rawdPDF a b d x = 1 :=
  lintegral_ofReal_eq_one_of_cdf_primitive (continuous_rawdCDF ha hb hd) (rawdCDF_of_nonpos le_rfl)
    (tendsto_rawdCDF_atTop ha hb hd) (rawdPDFReal_nonneg a b d)
    (fun _ hx ↦ rawdPDFReal_of_nonpos hx) (fun _ hx ↦ hasDerivAt_rawdCDF ha hb hd hx)

/-- For $a, b, d > 0$, `rawdMeasure a b d` is a probability measure on $\mathbb{R}$. -/
theorem isProbabilityMeasure_rawdMeasure {a b d : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) :
    IsProbabilityMeasure (rawdMeasure a b d) := ⟨by
  rw [rawdMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_rawdPDF_eq_one ha hb hd]⟩

/-- Closed-form CDF of `rawdMeasure a b d` on $\mathbb{R}$ for $a, b, d > 0$. -/
theorem cdf_rawdMeasure_eq {a b d : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (x : ℝ) :
    cdf (rawdMeasure a b d) x = rawdCDF a b d x :=
  cdf_withDensity_eq_of_cdf_primitive (continuous_rawdCDF ha hb hd)
    (fun _ hx ↦ rawdCDF_of_nonpos hx) (tendsto_rawdCDF_atTop ha hb hd)
    (rawdPDFReal_nonneg a b d) (fun _ hx ↦ rawdPDFReal_of_nonpos hx)
    (fun _ hx ↦ hasDerivAt_rawdCDF ha hb hd hx) x

/-! #### 2C. Extended Weibull distribution (EWD) -/

/-- Cumulative distribution function of the three-parameter Extended Weibull distribution (EWD):
$F(x) = 1 - \exp(-a x^b e^{-c / x})$ for $x > 0$ (`0` off support). -/
def ewdCDF (a b c x : ℝ) : ℝ :=
  if 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < x then
    1 - Real.exp (-a * x ^ b * Real.exp (-c / x))
  else 0

/-- Definitional expansion of `ewdCDF`. -/
theorem ewdCDF_def (a b c x : ℝ) :
    ewdCDF a b c x =
      if 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < x then
        1 - Real.exp (-a * x ^ b * Real.exp (-c / x))
      else 0 := by rfl

@[simp, grind =] theorem ewdCDF_of_pos {a b c x : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hx : 0 < x) : ewdCDF a b c x = 1 - Real.exp (-a * x ^ b * Real.exp (-c / x)) := by
  simp [ewdCDF_def, ha, hb, hc, hx]

@[simp, grind =] theorem ewdCDF_of_nonpos {a b c x : ℝ} (hx : x ≤ 0) :
    ewdCDF a b c x = 0 := by
  simp [ewdCDF_def, not_lt.mpr hx]

/-- Nonnegativity of `ewdCDF` across all parameters and arguments. -/
theorem ewdCDF_nonneg (a b c x : ℝ) : 0 ≤ ewdCDF a b c x := by
  rw [ewdCDF_def]
  split_ifs with h
  · rcases h with ⟨ha, _, _, hx⟩
    have hpos : 0 < a * x ^ b * Real.exp (-c / x) := by positivity
    have hle : Real.exp (-a * x ^ b * Real.exp (-c / x)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith)
    linarith
  · exact le_rfl

/-- Upper bound `ewdCDF a b c x ≤ 1` across all parameters and arguments. -/
theorem ewdCDF_le_one (a b c x : ℝ) : ewdCDF a b c x ≤ 1 := by
  rw [ewdCDF_def]
  split_ifs with h
  · linarith [Real.exp_pos (-a * x ^ b * Real.exp (-c / x))]
  · exact zero_le_one

/-- Real-valued probability density function of the Extended Weibull distribution. -/
def ewdPDFReal (a b c x : ℝ) : ℝ :=
  if 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < x then
    a * x ^ (b - 1) * (b + c / x) * Real.exp (-c / x) *
      Real.exp (-a * x ^ b * Real.exp (-c / x))
  else 0

/-- Definitional expansion of `ewdPDFReal`. -/
theorem ewdPDFReal_def (a b c x : ℝ) :
    ewdPDFReal a b c x =
      if 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < x then
        a * x ^ (b - 1) * (b + c / x) * Real.exp (-c / x) *
          Real.exp (-a * x ^ b * Real.exp (-c / x))
      else 0 := by rfl

@[simp, grind =] theorem ewdPDFReal_of_pos {a b c x : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hx : 0 < x) :
    ewdPDFReal a b c x =
      a * x ^ (b - 1) * (b + c / x) * Real.exp (-c / x) *
        Real.exp (-a * x ^ b * Real.exp (-c / x)) := by
  simp [ewdPDFReal_def, ha, hb, hc, hx]

@[simp, grind =] theorem ewdPDFReal_of_nonpos {a b c x : ℝ} (hx : x ≤ 0) :
    ewdPDFReal a b c x = 0 := by
  simp [ewdPDFReal_def, not_lt.mpr hx]

/-- Strict positivity of `ewdPDFReal a b c x` on $(0, \infty)$ for $a, b, c > 0$. -/
theorem ewdPDFReal_pos {a b c x : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hx : 0 < x) :
    0 < ewdPDFReal a b c x := by
  rw [ewdPDFReal_of_pos ha hb hc hx]; positivity

/-- Nonnegativity of `ewdPDFReal` across all parameters and arguments. -/
theorem ewdPDFReal_nonneg (a b c x : ℝ) : 0 ≤ ewdPDFReal a b c x := by
  rw [ewdPDFReal_def]
  split_ifs with h
  · exact (ewdPDFReal_pos h.1 h.2.1 h.2.2.1 h.2.2.2).le.trans_eq
      (ewdPDFReal_of_pos h.1 h.2.1 h.2.2.1 h.2.2.2)
  · exact le_rfl

/-- Borel measurability of `ewdPDFReal a b c`. -/
@[fun_prop] theorem measurable_ewdPDFReal (a b c : ℝ) : Measurable (ewdPDFReal a b c) := by
  rw [funext (ewdPDFReal_def a b c)]
  exact Measurable.ite (by measurability) (by fun_prop) measurable_const

/-- Extended-nonnegative-real density of the Extended Weibull distribution. -/
def ewdPDF (a b c x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (ewdPDFReal a b c x)

/-- Definitional expansion of `ewdPDF`. -/
theorem ewdPDF_def (a b c x : ℝ) :
    ewdPDF a b c x = ENNReal.ofReal (ewdPDFReal a b c x) := by rfl

@[simp, grind =] theorem ewdPDF_of_pos {a b c x : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hx : 0 < x) :
    ewdPDF a b c x = ENNReal.ofReal (a * x ^ (b - 1) * (b + c / x) * Real.exp (-c / x) *
      Real.exp (-a * x ^ b * Real.exp (-c / x))) := by
  rw [ewdPDF_def, ewdPDFReal_of_pos ha hb hc hx]

@[simp, grind =] theorem ewdPDF_of_nonpos {a b c x : ℝ} (hx : x ≤ 0) :
    ewdPDF a b c x = 0 := by
  rw [ewdPDF_def, ewdPDFReal_of_nonpos hx, ENNReal.ofReal_zero]

/-- Borel measurability of `ewdPDF a b c`. -/
@[fun_prop] theorem measurable_ewdPDF (a b c : ℝ) : Measurable (ewdPDF a b c) :=
  (measurable_ewdPDFReal a b c).ennreal_ofReal

/-- Probability measure of the Extended Weibull distribution on $\mathbb{R}$. -/
def ewdMeasure (a b c : ℝ) : Measure ℝ := volume.withDensity (ewdPDF a b c)

/-- Definitional expansion of `ewdMeasure`. -/
theorem ewdMeasure_def (a b c : ℝ) :
    ewdMeasure a b c = volume.withDensity (ewdPDF a b c) := by rfl

/-- On $(0, \infty)$, `ewdCDF a b c` has derivative `ewdPDFReal a b c x`. -/
theorem hasDerivAt_ewdCDF {a b c x : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hx : 0 < x) :
    HasDerivAt (ewdCDF a b c) (ewdPDFReal a b c x) x := by
  have hd_pow : HasDerivAt (fun y : ℝ ↦ y ^ b) (b * x ^ (b - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have hd_div : HasDerivAt (fun y : ℝ ↦ -c / y) (c / x ^ 2) x := by
    have h1 : HasDerivAt (fun y : ℝ ↦ -c * y⁻¹) (c / x ^ 2) x := by
      refine ((hasDerivAt_inv hx.ne').const_mul (-c)).congr_deriv ?_
      field_simp [hx.ne']
    exact h1.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by ring)
  have hd_exp : HasDerivAt (fun y : ℝ ↦ Real.exp (-c / y)) ((c / x ^ 2) * Real.exp (-c / x)) x :=
    hd_div.exp.congr_deriv (by ring)
  have hd_prod : HasDerivAt (fun y : ℝ ↦ -a * y ^ b * Real.exp (-c / y))
      ((-a * (b * x ^ (b - 1))) * Real.exp (-c / x) +
        (-a * x ^ b) * ((c / x ^ 2) * Real.exp (-c / x))) x :=
    ((hd_pow.const_mul (-a)).mul hd_exp)
  have hd_cdf : HasDerivAt (fun y : ℝ ↦ 1 - Real.exp (-a * y ^ b * Real.exp (-c / y)))
      (ewdPDFReal a b c x) x := by
    refine (hd_prod.exp.const_sub 1).congr_deriv ?_
    rw [ewdPDFReal_of_pos ha hb hc hx]
    have hxpow : x ^ b = x ^ (b - 1) * x := by
      rw [← Real.rpow_add_one hx.ne', sub_add_cancel]
    rw [hxpow]
    field_simp [hx.ne']
    ring
  refine hd_cdf.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hx] with y hy using ewdCDF_of_pos ha hb hc hy

/-- Continuity of `ewdCDF a b c` on $\mathbb{R}$ for $a, b, c > 0$. -/
theorem continuous_ewdCDF {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    Continuous (ewdCDF a b c) := by
  refine continuous_cdf_of_tendsto_nhdsGT_zero (fun _ hx ↦ ewdCDF_of_nonpos hx) ?_
    (fun _ hx ↦ hasDerivAt_ewdCDF ha hb hc hx)
  have hg : Tendsto (fun x : ℝ ↦ a * x ^ b * Real.exp (-c / x)) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (tendsto_rpow_nhdsGT_zero_of_pos hb).const_mul a) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
      positivity
    · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
      have hle : Real.exp (-c / x) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) hx.le)
      nlinarith [mul_pos ha (Real.rpow_pos_of_pos hx b)]
  refine (tendsto_one_sub_exp_neg_nhdsGT_zero hg).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  have heq : -(a * x ^ b * Real.exp (-c / x)) = -a * x ^ b * Real.exp (-c / x) := by ring
  rw [ewdCDF_of_pos ha hb hc hx, heq]

/-- As $x \to +\infty$, `ewdCDF a b c x` tends to `1` for $a, b, c > 0$. -/
theorem tendsto_ewdCDF_atTop {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    Tendsto (ewdCDF a b c) atTop (𝓝 1) := by
  have hg : Tendsto (fun x : ℝ ↦ a * x ^ b * Real.exp (-c / x)) atTop atTop := by
    have h1 : Tendsto (fun x : ℝ ↦ a * x ^ b) atTop atTop :=
      Filter.Tendsto.const_mul_atTop ha (tendsto_rpow_atTop hb)
    have h2 : Tendsto (fun x : ℝ ↦ Real.exp (-c / x)) atTop (𝓝 (Real.exp 0)) :=
      (Real.continuous_exp.tendsto 0).comp (tendsto_const_nhds.div_atTop tendsto_id)
    rw [Real.exp_zero] at h2
    exact h1.atTop_mul_pos zero_lt_one h2
  refine (tendsto_one_sub_exp_neg_atTop hg).congr' ?_
  filter_upwards [Ioi_mem_atTop (0 : ℝ)] with x hx
  have heq : -(a * x ^ b * Real.exp (-c / x)) = -a * x ^ b * Real.exp (-c / x) := by ring
  rw [ewdCDF_of_pos ha hb hc hx, heq]

/-- Total Lebesgue lintegral of `ewdPDF a b c` equals `1` for $a, b, c > 0$. -/
theorem lintegral_ewdPDF_eq_one {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∫⁻ x, ewdPDF a b c x = 1 :=
  lintegral_ofReal_eq_one_of_cdf_primitive (continuous_ewdCDF ha hb hc) (ewdCDF_of_nonpos le_rfl)
    (tendsto_ewdCDF_atTop ha hb hc) (ewdPDFReal_nonneg a b c)
    (fun _ hx ↦ ewdPDFReal_of_nonpos hx) (fun _ hx ↦ hasDerivAt_ewdCDF ha hb hc hx)

/-- For $a, b, c > 0$, `ewdMeasure a b c` is a probability measure on $\mathbb{R}$. -/
theorem isProbabilityMeasure_ewdMeasure {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    IsProbabilityMeasure (ewdMeasure a b c) := ⟨by
  rw [ewdMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_ewdPDF_eq_one ha hb hc]⟩

/-- Closed-form CDF of `ewdMeasure a b c` on $\mathbb{R}$ for $a, b, c > 0$. -/
theorem cdf_ewdMeasure_eq {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (x : ℝ) :
    cdf (ewdMeasure a b c) x = ewdCDF a b c x :=
  cdf_withDensity_eq_of_cdf_primitive (continuous_ewdCDF ha hb hc)
    (fun _ hx ↦ ewdCDF_of_nonpos hx) (tendsto_ewdCDF_atTop ha hb hc)
    (ewdPDFReal_nonneg a b c) (fun _ hx ↦ ewdPDFReal_of_nonpos hx)
    (fun _ hx ↦ hasDerivAt_ewdCDF ha hb hc hx) x

/-! ### Section 3: Empirical CDF, Kaplan–Meier estimator, K–S distance & information criteria -/

/-- Empirical cumulative distribution function $F_n(t)$ of an $n$-point sample `x : Fin n → ℝ`. -/
def bfwEmpiricalCDF {n : ℕ} [NeZero n] (x : Fin n → ℝ) (t : ℝ) : ℝ :=
  ProbabilityTheory.empiricalCdfOfFintype x t

/-- Definitional expansion of `bfwEmpiricalCDF`. -/
theorem bfwEmpiricalCDF_def {n : ℕ} [NeZero n] (x : Fin n → ℝ) (t : ℝ) :
    bfwEmpiricalCDF x t = ProbabilityTheory.empiricalCdfOfFintype x t := by rfl

/-- Explicit finite-sum formula for `bfwEmpiricalCDF x t`. -/
theorem bfwEmpiricalCDF_apply {n : ℕ} [NeZero n] (x : Fin n → ℝ) (t : ℝ) :
    bfwEmpiricalCDF x t = (n : ℝ)⁻¹ * ∑ i : Fin n, (Set.Iic t).indicator (1 : ℝ → ℝ) (x i) := by
  rw [bfwEmpiricalCDF_def, empiricalCdfOfFintype_apply, Fintype.card_fin]

/-- Nonnegativity of `bfwEmpiricalCDF`. -/
theorem bfwEmpiricalCDF_nonneg {n : ℕ} [NeZero n] (x : Fin n → ℝ) (t : ℝ) :
    0 ≤ bfwEmpiricalCDF x t :=
  empiricalCdfOfFintype_nonneg x t

/-- Upper bound `bfwEmpiricalCDF x t ≤ 1`. -/
theorem bfwEmpiricalCDF_le_one {n : ℕ} [NeZero n] (x : Fin n → ℝ) (t : ℝ) :
    bfwEmpiricalCDF x t ≤ 1 :=
  empiricalCdfOfFintype_le_one x t

/-- Monotonicity of `bfwEmpiricalCDF x` in the evaluation threshold `t`. -/
theorem monotone_bfwEmpiricalCDF {n : ℕ} [NeZero n] (x : Fin n → ℝ) :
    Monotone (bfwEmpiricalCDF x) :=
  monotone_empiricalCdfOfFintype x

/-- Right-continuous Kaplan–Meier product-limit survival estimator $\hat{S}_{\mathrm{KM}}(t)$ for
complete (uncensored) failure times `x : Fin n → ℝ`. -/
def bfwKaplanMeier {n : ℕ} (x : Fin n → ℝ) (t : ℝ) : ℝ :=
  ProbabilityTheory.kaplanMeier x (fun _ ↦ true) t

/-- Definitional expansion of `bfwKaplanMeier`. -/
theorem bfwKaplanMeier_def {n : ℕ} (x : Fin n → ℝ) (t : ℝ) :
    bfwKaplanMeier x t = ProbabilityTheory.kaplanMeier x (fun _ ↦ true) t := by rfl

/-- Explicit product-limit formula for `bfwKaplanMeier x t`. -/
theorem bfwKaplanMeier_apply {n : ℕ} (x : Fin n → ℝ) (t : ℝ) :
    bfwKaplanMeier x t =
      ∏ u ∈ (eventTimeFinset x (fun _ ↦ true)).filter (· ≤ t),
        (1 - (eventCountAt x (fun _ ↦ true) u : ℝ) / (atRiskCount x u : ℝ)) := by
  rw [bfwKaplanMeier_def, kaplanMeier_def]

/-- Nonnegativity of `bfwKaplanMeier`. -/
theorem bfwKaplanMeier_nonneg {n : ℕ} (x : Fin n → ℝ) (t : ℝ) : 0 ≤ bfwKaplanMeier x t :=
  kaplanMeier_nonneg x (fun _ ↦ true) t

/-- Upper bound `bfwKaplanMeier x t ≤ 1`. -/
theorem bfwKaplanMeier_le_one {n : ℕ} (x : Fin n → ℝ) (t : ℝ) : bfwKaplanMeier x t ≤ 1 :=
  kaplanMeier_le_one x (fun _ ↦ true) t

/-- Antitonicity of `bfwKaplanMeier x` in the time threshold `t`. -/
theorem antitone_bfwKaplanMeier {n : ℕ} (x : Fin n → ℝ) : Antitone (bfwKaplanMeier x) :=
  antitone_kaplanMeier x (fun _ ↦ true)

private lemma eventCountAt_true_eq_one_of_injective {n : ℕ} {x : Fin n → ℝ}
    (hx : Function.Injective x) (i : Fin n) :
    eventCountAt x (fun _ ↦ true) (x i) = 1 := by
  rw [eventCountAt_def, Finset.card_eq_one]
  refine ⟨i, ?_⟩
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true, Finset.mem_singleton]
  exact hx.eq_iff

private lemma kaplanMeier_true_eq_one_sub_empiricalCdf_of_injective :
    ∀ {n : ℕ} [NeZero n] {x : Fin n → ℝ}, Function.Injective x → ∀ t : ℝ,
      kaplanMeier x (fun _ ↦ true) t = 1 - empiricalCdfOfFintype x t
  | 0, h0, _, _, _ => False.elim ((h0.ne : (0 : ℕ) ≠ 0) rfl)
  | 1, _, x, _, t => by
    by_cases htx : t < x 0
    · have hgt : ∀ i : Fin 1, true = true → t < x i := fun i _ ↦ by
        fin_cases i; exact htx
      rw [kaplanMeier_eq_one_of_forall_gt hgt, empiricalCdfOfFintype_apply, Fintype.card_fin]
      simp [Set.indicator_of_notMem (Set.notMem_Iic.mpr htx)]
    · push Not at htx
      have hset : (eventTimeFinset x (fun _ ↦ true)).filter (· ≤ t) = {x 0} := by
        ext u
        simp only [Finset.mem_filter, eventTimeFinset_true, Finset.mem_image, Finset.mem_univ,
          true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨i, rfl⟩, _⟩; fin_cases i; rfl
        · rintro rfl; exact ⟨⟨0, rfl⟩, htx⟩
      have hev : eventCountAt x (fun _ ↦ true) (x 0) = 1 :=
        eventCountAt_true_eq_one_of_injective (Function.injective_of_subsingleton x) 0
      have har : atRiskCount x (x 0) = 1 := by
        rw [atRiskCount_def, Finset.card_eq_one]
        refine ⟨0, ?_⟩
        ext i; fin_cases i; simp
      rw [kaplanMeier_def, hset, Finset.prod_singleton, hev, har,
        empiricalCdfOfFintype_apply, Fintype.card_fin]
      simp [Set.indicator_of_mem (Set.mem_Iic.mpr htx)]
  | k + 2, _, x, hx, t => by
    obtain ⟨i₀, _, hmin⟩ := Finset.exists_min_image Finset.univ x Finset.univ_nonempty
    set m : ℝ := x i₀
    by_cases htm : t < m
    · have hgt : ∀ i : Fin (k + 2), true = true → t < x i := fun i _ ↦
        htm.trans_le (hmin i (Finset.mem_univ i))
      rw [kaplanMeier_eq_one_of_forall_gt hgt, empiricalCdfOfFintype_apply, Fintype.card_fin]
      have hsum : ∑ i : Fin (k + 2), (Set.Iic t).indicator (1 : ℝ → ℝ) (x i) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [Set.indicator_of_notMem (Set.notMem_Iic.mpr (hgt i rfl))]
      rw [hsum, mul_zero, sub_zero]
    · push Not at htm
      let s : Finset (Fin (k + 2)) := Finset.univ.erase i₀
      have hs_card : s.card = k + 1 := by simp [s]
      let e : Fin (k + 1) ≃ {j : Fin (k + 2) // j ≠ i₀} :=
        (Finset.equivFinOfCardEq hs_card).symm.trans
          (Equiv.subtypeEquivRight fun j ↦ by simp [s])
      let x' : Fin (k + 1) → ℝ := fun r ↦ x (e r).1
      have hx' : Function.Injective x' := fun r₁ r₂ h ↦ e.injective (Subtype.ext (hx h))
      have hstrict : ∀ r : Fin (k + 1), m < x' r := fun r ↦
        lt_of_le_of_ne (hmin (e r).1 (Finset.mem_univ _)) (fun heq ↦ (e r).2 (hx heq.symm))
      have hset : (eventTimeFinset x (fun _ ↦ true)).filter (· ≤ t) =
          insert m ((eventTimeFinset x' (fun _ ↦ true)).filter (· ≤ t)) := by
        ext u
        simp only [Finset.mem_filter, eventTimeFinset_true, Finset.mem_image, Finset.mem_univ,
          true_and, Finset.mem_insert]
        constructor
        · rintro ⟨⟨j, rfl⟩, hut⟩
          by_cases hji : j = i₀
          · exact Or.inl (by simp [m, hji])
          · right
            refine ⟨⟨e.symm ⟨j, hji⟩, ?_⟩, hut⟩
            simp [x']
        · rintro (rfl | ⟨⟨r, rfl⟩, hrut⟩)
          · exact ⟨⟨i₀, rfl⟩, htm⟩
          · exact ⟨⟨(e r).1, rfl⟩, hrut⟩
      have hm_notMem : m ∉ (eventTimeFinset x' (fun _ ↦ true)).filter (· ≤ t) := by
        simp only [Finset.mem_filter, eventTimeFinset_true, Finset.mem_image, Finset.mem_univ,
          true_and, not_and]
        rintro ⟨r, hr⟩
        exact absurd hr (hstrict r).ne'
      have har_m : atRiskCount x m = k + 2 := by
        rw [atRiskCount_def]
        have huniv : Finset.univ.filter (fun j : Fin (k + 2) ↦ m ≤ x j) = Finset.univ := by
          ext j
          simp [m, hmin j (Finset.mem_univ j)]
        rw [huniv, Finset.card_univ, Fintype.card_fin]
      have hev_m : eventCountAt x (fun _ ↦ true) m = 1 :=
        eventCountAt_true_eq_one_of_injective hx i₀
      have hprod_eq : ∀ u ∈ (eventTimeFinset x' (fun _ ↦ true)).filter (· ≤ t),
          1 - (eventCountAt x (fun _ ↦ true) u : ℝ) / (atRiskCount x u : ℝ) =
          1 - (eventCountAt x' (fun _ ↦ true) u : ℝ) / (atRiskCount x' u : ℝ) := by
        intro u hu
        simp only [Finset.mem_filter, eventTimeFinset_true, Finset.mem_image, Finset.mem_univ,
          true_and] at hu
        obtain ⟨⟨r₀, rfl⟩, _⟩ := hu
        have hu_gt : m < x' r₀ := hstrict r₀
        have hev_u : eventCountAt x (fun _ ↦ true) (x' r₀) =
            eventCountAt x' (fun _ ↦ true) (x' r₀) := by
          rw [eventCountAt_true_eq_one_of_injective hx (e r₀).1,
            eventCountAt_true_eq_one_of_injective hx' r₀]
        have har_u : atRiskCount x (x' r₀) = atRiskCount x' (x' r₀) := by
          rw [atRiskCount_def, atRiskCount_def]
          symm
          refine Finset.card_bij (fun r _ ↦ (e r).1) ?_ ?_ ?_
          · intro r hr
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
            exact hr
          · intro r₁ _ r₂ _ h
            exact e.injective (Subtype.ext h)
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            have hne : j ≠ i₀ := fun hji ↦ not_lt_of_ge (by subst hji; exact hj) hu_gt
            refine ⟨e.symm ⟨j, hne⟩, ?_, ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and, x']
              simpa using hj
            · simp
        rw [hev_u, har_u]
      rw [kaplanMeier_def, hset, Finset.prod_insert hm_notMem, hev_m, har_m,
        Finset.prod_congr rfl hprod_eq, ← kaplanMeier_def,
        kaplanMeier_true_eq_one_sub_empiricalCdf_of_injective hx' t]
      have hsum_split :
          ∑ j : Fin (k + 2), (Set.Iic t).indicator (1 : ℝ → ℝ) (x j) =
            1 + ∑ r : Fin (k + 1), (Set.Iic t).indicator (1 : ℝ → ℝ) (x' r) := by
        have h1 : (∑ j : Fin (k + 2), (Set.Iic t).indicator (1 : ℝ → ℝ) (x j)) =
            (Set.Iic t).indicator (1 : ℝ → ℝ) (x i₀) +
              ∑ j ∈ Finset.univ.erase i₀, (Set.Iic t).indicator (1 : ℝ → ℝ) (x j) :=
          (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)).symm
        rw [h1, Set.indicator_of_mem (Set.mem_Iic.mpr htm), Pi.one_apply]
        congr 1
        symm
        refine Finset.sum_bij (fun r _ ↦ (e r).1) ?_ ?_ ?_ ?_
        · intro r _
          exact Finset.mem_erase.mpr ⟨(e r).2, Finset.mem_univ _⟩
        · intro r₁ _ r₂ _ h
          exact e.injective (Subtype.ext h)
        · intro j hj
          have hne : j ≠ i₀ := (Finset.mem_erase.mp hj).1
          exact ⟨e.symm ⟨j, hne⟩, Finset.mem_univ _, by simp⟩
        · intro _ _
          rfl
      rw [empiricalCdfOfFintype_apply, empiricalCdfOfFintype_apply, Fintype.card_fin,
        Fintype.card_fin, hsum_split]
      push_cast
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      have hk2 : (k : ℝ) + 1 + 1 ≠ 0 := by positivity
      field_simp [hk1, hk2]
      ring

/-- For complete (uncensored) data with no ties (`Function.Injective x`), the Kaplan–Meier
survival estimator equals $1 - F_n(t)$ at every threshold $t \in \mathbb{R}$. -/
theorem bfwKaplanMeier_eq_one_sub_bfwEmpiricalCDF_of_injective {n : ℕ} [NeZero n] {x : Fin n → ℝ}
    (hx : Function.Injective x) (t : ℝ) :
    bfwKaplanMeier x t = 1 - bfwEmpiricalCDF x t :=
  kaplanMeier_true_eq_one_sub_empiricalCdf_of_injective hx t

/-- Exact identity $\hat{S}_{\mathrm{KM}}(t) = 1 - F_{23}(t)$ on the secondary reactor pump
failure sample for all $t \in \mathbb{R}$. -/
theorem reactorPumpSample_kaplanMeier_eq_one_sub_empiricalCDF (t : ℝ) :
    bfwKaplanMeier reactorPumpSample t = 1 - bfwEmpiricalCDF reactorPumpSample t :=
  bfwKaplanMeier_eq_one_sub_bfwEmpiricalCDF_of_injective reactorPumpSample_injective t

/-- Two-sample Kolmogorov–Smirnov goodness-of-fit distance
$D_n = \sup_{t \in \mathbb{R}} |F_n(t) - F_{\mathrm{BFW}}(t; \alpha, \beta, p, q)|$. -/
def bfwKSDistance (α β p q : ℝ) {n : ℕ} [NeZero n] (x : Fin n → ℝ) : ℝ :=
  ProbabilityTheory.kolmogorovSmirnovDist
    (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) (bfwMeasure α β p q)

/-- Definitional expansion of `bfwKSDistance`. -/
theorem bfwKSDistance_def (α β p q : ℝ) {n : ℕ} [NeZero n] (x : Fin n → ℝ) :
    bfwKSDistance α β p q x =
      ProbabilityTheory.kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) (bfwMeasure α β p q) := by
  rfl

/-- Nonnegativity of `bfwKSDistance`. -/
theorem bfwKSDistance_nonneg (α β p q : ℝ) {n : ℕ} [NeZero n] (x : Fin n → ℝ) :
    0 ≤ bfwKSDistance α β p q x :=
  kolmogorovSmirnovDist_nonneg _ _

/-- Upper bound `bfwKSDistance α β p q x ≤ 1`. -/
theorem bfwKSDistance_le_one (α β p q : ℝ) {n : ℕ} [NeZero n] (x : Fin n → ℝ) :
    bfwKSDistance α β p q x ≤ 1 :=
  kolmogorovSmirnovDist_le_one _ _

/-- Pointwise bound $|F_n(t) - F_{\mathrm{BFW}}(t; \alpha, \beta, p, q)| \le D_n$ for
$\alpha, \beta, p, q > 0$. -/
theorem abs_bfwEmpiricalCDF_sub_bfwCDF_le_bfwKSDistance {α β p q : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hp : 0 < p) (hq : 0 < q) {n : ℕ} [NeZero n] (x : Fin n → ℝ) (t : ℝ) :
    |bfwEmpiricalCDF x t - bfwCDF α β p q t| ≤ bfwKSDistance α β p q x := by
  have hemp :
      bfwEmpiricalCDF x t =
        cdf (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) t := by
    rw [bfwEmpiricalCDF_def, empiricalCdfOfFintype_def]
  rw [hemp, ← cdf_bfwMeasure_eq hα hβ hp hq t, bfwKSDistance_def]
  exact abs_cdf_sub_le_kolmogorovSmirnovDist _ _ t

/-- Deviance statistic $-2 \mathcal{L}$ from log-likelihood $\mathcal{L}$. -/
def negTwoLogLik (logLik : ℝ) : ℝ := -2 * logLik

/-- Definitional expansion of `negTwoLogLik`. -/
theorem negTwoLogLik_def (logLik : ℝ) : negTwoLogLik logLik = -2 * logLik := by rfl

/-- Akaike information criterion $\mathrm{AIC} = -2 \mathcal{L} + 2 k$. -/
def aic (k : ℕ) (logLik : ℝ) : ℝ := -2 * logLik + 2 * (k : ℝ)

/-- Definitional expansion of `aic`. -/
theorem aic_def (k : ℕ) (logLik : ℝ) : aic k logLik = -2 * logLik + 2 * (k : ℝ) := by rfl

/-- Corrected Akaike information criterion
$\mathrm{AICC} = \mathrm{AIC} + \frac{2 k (k + 1)}{n - k - 1}$. -/
def aicc (k n : ℕ) (logLik : ℝ) : ℝ :=
  aic k logLik + 2 * (k : ℝ) * ((k : ℝ) + 1) / ((n : ℝ) - (k : ℝ) - 1)

/-- Definitional expansion of `aicc`. -/
theorem aicc_def (k n : ℕ) (logLik : ℝ) :
    aicc k n logLik = aic k logLik + 2 * (k : ℝ) * ((k : ℝ) + 1) / ((n : ℝ) - (k : ℝ) - 1) := by
  rfl

/-- Bayesian information criterion $\mathrm{BIC} = -2 \mathcal{L} + k \ln n$. -/
def bic (k n : ℕ) (logLik : ℝ) : ℝ := -2 * logLik + (k : ℝ) * Real.log (n : ℝ)

/-- Definitional expansion of `bic`. -/
theorem bic_def (k n : ℕ) (logLik : ℝ) :
    bic k n logLik = -2 * logLik + (k : ℝ) * Real.log (n : ℝ) := by rfl

/-- Hannan–Quinn information criterion $\mathrm{HQIC} = -2 \mathcal{L} + 2 k \ln(\ln n)$. -/
def hqic (k n : ℕ) (logLik : ℝ) : ℝ :=
  -2 * logLik + 2 * (k : ℝ) * Real.log (Real.log (n : ℝ))

/-- Definitional expansion of `hqic`. -/
theorem hqic_def (k n : ℕ) (logLik : ℝ) :
    hqic k n logLik = -2 * logLik + 2 * (k : ℝ) * Real.log (Real.log (n : ℝ)) := by rfl

/-- Finite-sample correction difference $\mathrm{AICC} - \mathrm{AIC}$. -/
theorem aicc_sub_aic (k n : ℕ) (logLik : ℝ) :
    aicc k n logLik - aic k logLik = 2 * (k : ℝ) * ((k : ℝ) + 1) / ((n : ℝ) - (k : ℝ) - 1) := by
  rw [aicc_def]; ring

/-- Difference $\mathrm{BIC} - \mathrm{AIC} = k (\ln n - 2)$. -/
theorem bic_sub_aic (k n : ℕ) (logLik : ℝ) :
    bic k n logLik - aic k logLik = (k : ℝ) * (Real.log (n : ℝ) - 2) := by
  rw [bic_def, aic_def]; ring

/-- Difference $\mathrm{HQIC} - \mathrm{AIC} = 2 k (\ln(\ln n) - 1)$. -/
theorem hqic_sub_aic (k n : ℕ) (logLik : ℝ) :
    hqic k n logLik - aic k logLik = 2 * (k : ℝ) * (Real.log (Real.log (n : ℝ)) - 1) := by
  rw [hqic_def, aic_def]; ring

/-- Higher log-likelihood strictly decreases $-2 \mathcal{L}$. -/
theorem negTwoLogLik_lt_of_lt {L₁ L₂ : ℝ} (hL : L₁ < L₂) :
    negTwoLogLik L₂ < negTwoLogLik L₁ := by
  rw [negTwoLogLik_def, negTwoLogLik_def]; linarith

/-- Higher log-likelihood strictly decreases $\mathrm{AIC}$ for fixed parameter count `k`. -/
theorem aic_lt_of_lt (k : ℕ) {L₁ L₂ : ℝ} (hL : L₁ < L₂) :
    aic k L₂ < aic k L₁ := by
  rw [aic_def, aic_def]; linarith

/-- Higher log-likelihood strictly decreases $\mathrm{AICC}$ for fixed `(k, n)`. -/
theorem aicc_lt_of_lt (k n : ℕ) {L₁ L₂ : ℝ} (hL : L₁ < L₂) :
    aicc k n L₂ < aicc k n L₁ := by
  rw [aicc_def, aicc_def]; linarith [aic_lt_of_lt k hL]

/-- Higher log-likelihood strictly decreases $\mathrm{BIC}$ for fixed `(k, n)`. -/
theorem bic_lt_of_lt (k n : ℕ) {L₁ L₂ : ℝ} (hL : L₁ < L₂) :
    bic k n L₂ < bic k n L₁ := by
  rw [bic_def, bic_def]; linarith

/-- Higher log-likelihood strictly decreases $\mathrm{HQIC}$ for fixed `(k, n)`. -/
theorem hqic_lt_of_lt (k n : ℕ) {L₁ L₂ : ℝ} (hL : L₁ < L₂) :
    hqic k n L₂ < hqic k n L₁ := by
  rw [hqic_def, hqic_def]; linarith

/-! ### Section 4: Fitted model comparison (Tables 2 & 3), $I_0^{-1}$, and 95% CIs -/

/-- Reported Table 2 MLEs $(\hat{\alpha}, \hat{\beta}) = (0.0207, 2.5875)$ for FWD. -/
def table2FWDParams : ℝ × ℝ := (207 / 10000, 25875 / 10000)

/-- Reported Table 2 MLEs $(0.8077, 13.9148)$ for WD. -/
def table2WDParams : ℝ × ℝ := (8077 / 10000, 139148 / 10000)

/-- Reported Table 2 MLEs $(0.1213, 0.7924, 0.0009)$ for MWD. -/
def table2MWDParams : ℝ × ℝ × ℝ := (1213 / 10000, 7924 / 10000, 9 / 10000)

/-- Reported Table 2 MLEs $(0.0070, 1.7292, 0.0452)$ for RAWD. -/
def table2RAWDParams : ℝ × ℝ × ℝ := (70 / 10000, 17292 / 10000, 452 / 10000)

/-- Reported Table 2 MLEs $(0.4189, 1.0212, 10.2778)$ for EWD. -/
def table2EWDParams : ℝ × ℝ × ℝ := (4189 / 10000, 10212 / 10000, 102778 / 10000)

/-- Reported Table 2 MLEs $(\hat{\alpha}, \hat{\beta}, \hat{p}, \hat{q}) =
(0.052, 0.024, 35.077, 20.328)$ for BFWD. -/
def table2BFWDParams : ℝ × ℝ × ℝ × ℝ := (52 / 1000, 24 / 1000, 35077 / 1000, 20328 / 1000)

/-- The Table 2 FWD MLE defines a genuine probability measure on $\mathbb{R}$. -/
theorem isProbabilityMeasure_table2FWD :
    IsProbabilityMeasure (fwMeasure table2FWDParams.1 table2FWDParams.2) :=
  isProbabilityMeasure_fwMeasure (by norm_num [table2FWDParams]) (by norm_num [table2FWDParams])

/-- The Table 2 WD MLE defines a genuine probability measure on $\mathbb{R}$. -/
theorem isProbabilityMeasure_table2WD :
    IsProbabilityMeasure (TauCeti.Probability.weibullMeasure table2WDParams.1 table2WDParams.2) :=
  TauCeti.Probability.isProbabilityMeasure_weibullMeasure
    (by norm_num [table2WDParams]) (by norm_num [table2WDParams])

/-- The Table 2 MWD MLE defines a genuine probability measure on $\mathbb{R}$. -/
theorem isProbabilityMeasure_table2MWD :
    IsProbabilityMeasure
      (mwdMeasure table2MWDParams.1 table2MWDParams.2.1 table2MWDParams.2.2) :=
  isProbabilityMeasure_mwdMeasure
    (by norm_num [table2MWDParams]) (by norm_num [table2MWDParams]) (by norm_num [table2MWDParams])

/-- The Table 2 RAWD MLE defines a genuine probability measure on $\mathbb{R}$. -/
theorem isProbabilityMeasure_table2RAWD :
    IsProbabilityMeasure
      (rawdMeasure table2RAWDParams.1 table2RAWDParams.2.1 table2RAWDParams.2.2) :=
  isProbabilityMeasure_rawdMeasure
    (by norm_num [table2RAWDParams]) (by norm_num [table2RAWDParams])
    (by norm_num [table2RAWDParams])

/-- The Table 2 EWD MLE defines a genuine probability measure on $\mathbb{R}$. -/
theorem isProbabilityMeasure_table2EWD :
    IsProbabilityMeasure
      (ewdMeasure table2EWDParams.1 table2EWDParams.2.1 table2EWDParams.2.2) :=
  isProbabilityMeasure_ewdMeasure
    (by norm_num [table2EWDParams]) (by norm_num [table2EWDParams]) (by norm_num [table2EWDParams])

/-- The Table 2 BFWD MLE defines a genuine probability measure on $\mathbb{R}$. -/
theorem isProbabilityMeasure_table2BFWD :
    IsProbabilityMeasure
      (bfwMeasure table2BFWDParams.1 table2BFWDParams.2.1
        table2BFWDParams.2.2.1 table2BFWDParams.2.2.2) :=
  isProbabilityMeasure_bfwMeasure
    (by norm_num [table2BFWDParams]) (by norm_num [table2BFWDParams])
    (by norm_num [table2BFWDParams]) (by norm_num [table2BFWDParams])

/-- Reported Table 2 K–S statistic `0.1342` for FWD. -/
def table2FWDKS : ℝ := 1342 / 10000

/-- Reported Table 2 K–S statistic `0.1173` for WD. -/
def table2WDKS : ℝ := 1173 / 10000

/-- Reported Table 2 K–S statistic `0.1188` for MWD. -/
def table2MWDKS : ℝ := 1188 / 10000

/-- Reported Table 2 K–S statistic `0.1619` for RAWD. -/
def table2RAWDKS : ℝ := 1619 / 10000

/-- Reported Table 2 K–S statistic `0.1057` for EWD. -/
def table2EWDKS : ℝ := 1057 / 10000

/-- Reported Table 2 K–S statistic `0.1151` for BFWD. -/
def table2BFWDKS : ℝ := 1151 / 10000

/-- In Table 2, BFWD's reported K–S statistic (`0.1151`) is strictly smaller than those of FWD,
WD, MWD, and RAWD. -/
theorem table2BFWDKS_lt_competitors_except_ewd :
    table2BFWDKS < table2FWDKS ∧ table2BFWDKS < table2WDKS ∧
      table2BFWDKS < table2MWDKS ∧ table2BFWDKS < table2RAWDKS := by
  norm_num [table2BFWDKS, table2FWDKS, table2WDKS, table2MWDKS, table2RAWDKS]

/-- In Table 2, EWD's reported K–S statistic (`0.1057`) is slightly smaller than BFWD's reported
K–S statistic (`0.1151`), whereas the prose summary at line 660 lists K–S among the criteria
minimized by BFWD. -/
theorem table2EWDKS_lt_table2BFWDKS : table2EWDKS < table2BFWDKS := by
  norm_num [table2EWDKS, table2BFWDKS]

/-- Reported log-likelihood $\mathcal{L}$ for FWD (`k = 2`). -/
def table3FWDLogLik : ℝ := -833424 / 10000
/-- Reported deviance $-2\mathcal{L}$ for FWD (`k = 2`). -/
def table3FWDNegTwoLogLik : ℝ := 1666848 / 10000
/-- Reported $\mathrm{AIC}$ for FWD (`k = 2`). -/
def table3FWDAIC : ℝ := 1706848 / 10000
/-- Reported $\mathrm{AICC}$ for FWD (`k = 2`). -/
def table3FWDAICC : ℝ := 1712848 / 10000
/-- Reported $\mathrm{BIC}$ for FWD (`k = 2`). -/
def table3FWDBIC : ℝ := 17295579 / 100000
/-- Reported $\mathrm{HQIC}$ for FWD (`k = 2`). -/
def table3FWDHQIC : ℝ := 1712559 / 10000

/-- Reported log-likelihood $\mathcal{L}$ for WD (`k = 2`). -/
def table3WDLogLik : ℝ := -854734 / 10000
/-- Reported deviance $-2\mathcal{L}$ for WD (`k = 2`). -/
def table3WDNegTwoLogLik : ℝ := 1709468 / 10000
/-- Reported $\mathrm{AIC}$ for WD (`k = 2`). -/
def table3WDAIC : ℝ := 1749468 / 10000
/-- Reported $\mathrm{AICC}$ for WD (`k = 2`). -/
def table3WDAICC : ℝ := 1755468 / 10000
/-- Reported $\mathrm{BIC}$ for WD (`k = 2`). -/
def table3WDBIC : ℝ := 17721779 / 100000
/-- Reported $\mathrm{HQIC}$ for WD (`k = 2`). -/
def table3WDHQIC : ℝ := 1755179 / 10000

/-- Reported log-likelihood $\mathcal{L}$ for MWD (`k = 3`). -/
def table3MWDLogLik : ℝ := -854677 / 10000
/-- Reported deviance $-2\mathcal{L}$ for MWD (`k = 3`). -/
def table3MWDNegTwoLogLik : ℝ := 1709354 / 10000
/-- Reported $\mathrm{AIC}$ for MWD (`k = 3`). -/
def table3MWDAIC : ℝ := 1769354 / 10000
/-- Reported $\mathrm{AICC}$ for MWD (`k = 3`). -/
def table3MWDAICC : ℝ := 1781986 / 10000
/-- Reported $\mathrm{BIC}$ for MWD (`k = 3`). -/
def table3MWDBIC : ℝ := 18034188 / 100000
/-- Reported $\mathrm{HQIC}$ for MWD (`k = 3`). -/
def table3MWDHQIC : ℝ := 1777921 / 10000

/-- Reported log-likelihood $\mathcal{L}$ for RAWD (`k = 3`). -/
def table3RAWDLogLik : ℝ := -860728 / 10000
/-- Reported deviance $-2\mathcal{L}$ for RAWD (`k = 3`). -/
def table3RAWDNegTwoLogLik : ℝ := 1721456 / 10000
/-- Reported $\mathrm{AIC}$ for RAWD (`k = 3`). -/
def table3RAWDAIC : ℝ := 1781456 / 10000
/-- Reported $\mathrm{AICC}$ for RAWD (`k = 3`). -/
def table3RAWDAICC : ℝ := 1794088 / 10000
/-- Reported $\mathrm{BIC}$ for RAWD (`k = 3`). -/
def table3RAWDBIC : ℝ := 18155208 / 100000
/-- Reported $\mathrm{HQIC}$ for RAWD (`k = 3`). -/
def table3RAWDHQIC : ℝ := 1790023 / 10000

/-- Reported log-likelihood $\mathcal{L}$ for EWD (`k = 3`). -/
def table3EWDLogLik : ℝ := -866343 / 10000
/-- Reported deviance $-2\mathcal{L}$ for EWD (`k = 3`). -/
def table3EWDNegTwoLogLik : ℝ := 1732686 / 10000
/-- Reported $\mathrm{AIC}$ for EWD (`k = 3`). -/
def table3EWDAIC : ℝ := 1792686 / 10000
/-- Reported $\mathrm{AICC}$ for EWD (`k = 3`). -/
def table3EWDAICC : ℝ := 1805318 / 10000
/-- Reported $\mathrm{BIC}$ for EWD (`k = 3`). -/
def table3EWDBIC : ℝ := 18267508 / 100000
/-- Reported $\mathrm{HQIC}$ for EWD (`k = 3`). -/
def table3EWDHQIC : ℝ := 1801253 / 10000

/-- Reported log-likelihood $\mathcal{L}$ for BFWD (`k = 4`). -/
def table3BFWDLogLik : ℝ := -30768 / 1000
/-- Reported deviance $-2\mathcal{L}$ for BFWD (`k = 4`). -/
def table3BFWDNegTwoLogLik : ℝ := 615360 / 10000
/-- Reported $\mathrm{AIC}$ for BFWD (`k = 4`). -/
def table3BFWDAIC : ℝ := 695360 / 10000
/-- Reported $\mathrm{AICC}$ for BFWD (`k = 4`). -/
def table3BFWDAICC : ℝ := 717582 / 10000
/-- Reported $\mathrm{BIC}$ for BFWD (`k = 4`). -/
def table3BFWDBIC : ℝ := 740780 / 10000
/-- Reported $\mathrm{HQIC}$ for BFWD (`k = 4`). -/
def table3BFWDHQIC : ℝ := 706783 / 10000

/-- Exact algebraic consistency of $-2\mathcal{L}$ across all six rows of Table 3. -/
theorem table3_negTwoLogLik_exact :
    negTwoLogLik table3FWDLogLik = table3FWDNegTwoLogLik ∧
      negTwoLogLik table3WDLogLik = table3WDNegTwoLogLik ∧
      negTwoLogLik table3MWDLogLik = table3MWDNegTwoLogLik ∧
      negTwoLogLik table3RAWDLogLik = table3RAWDNegTwoLogLik ∧
      negTwoLogLik table3EWDLogLik = table3EWDNegTwoLogLik ∧
      negTwoLogLik table3BFWDLogLik = table3BFWDNegTwoLogLik := by
  norm_num [negTwoLogLik_def, table3FWDLogLik, table3FWDNegTwoLogLik,
    table3WDLogLik, table3WDNegTwoLogLik, table3MWDLogLik, table3MWDNegTwoLogLik,
    table3RAWDLogLik, table3RAWDNegTwoLogLik, table3EWDLogLik, table3EWDNegTwoLogLik,
    table3BFWDLogLik, table3BFWDNegTwoLogLik]

/-- Exact algebraic consistency of $\mathrm{AIC}$ across all six rows of Table 3. -/
theorem table3_aic_exact :
    aic 2 table3FWDLogLik = table3FWDAIC ∧
      aic 2 table3WDLogLik = table3WDAIC ∧
      aic 3 table3MWDLogLik = table3MWDAIC ∧
      aic 3 table3RAWDLogLik = table3RAWDAIC ∧
      aic 3 table3EWDLogLik = table3EWDAIC ∧
      aic 4 table3BFWDLogLik = table3BFWDAIC := by
  norm_num [aic_def, table3FWDLogLik, table3FWDAIC, table3WDLogLik, table3WDAIC,
    table3MWDLogLik, table3MWDAIC, table3RAWDLogLik, table3RAWDAIC,
    table3EWDLogLik, table3EWDAIC, table3BFWDLogLik, table3BFWDAIC]

/-- Algebraic consistency of $\mathrm{AICC}$ across all six rows of Table 3 (exact for FWD/WD and
within $5 \times 10^{-5}$ rounding for MWD/RAWD/EWD/BFWD). -/
theorem table3_aicc_consistent :
    aicc 2 23 table3FWDLogLik = table3FWDAICC ∧
      aicc 2 23 table3WDLogLik = table3WDAICC ∧
      |aicc 3 23 table3MWDLogLik - table3MWDAICC| < 5 / 100000 ∧
      |aicc 3 23 table3RAWDLogLik - table3RAWDAICC| < 5 / 100000 ∧
      |aicc 3 23 table3EWDLogLik - table3EWDAICC| < 5 / 100000 ∧
      |aicc 4 23 table3BFWDLogLik - table3BFWDAICC| < 5 / 100000 := by
  norm_num [aicc_def, aic_def, table3FWDLogLik, table3FWDAICC, table3WDLogLik, table3WDAICC,
    table3MWDLogLik, table3MWDAICC, table3RAWDLogLik, table3RAWDAICC,
    table3EWDLogLik, table3EWDAICC, table3BFWDLogLik, table3BFWDAICC]

/-- BFWD achieves a strictly higher log-likelihood $\mathcal{L}$ than all five competitors in
Table 3. -/
theorem table3BFWDLogLik_gt_competitors :
    table3FWDLogLik < table3BFWDLogLik ∧ table3WDLogLik < table3BFWDLogLik ∧
      table3MWDLogLik < table3BFWDLogLik ∧ table3RAWDLogLik < table3BFWDLogLik ∧
      table3EWDLogLik < table3BFWDLogLik := by
  norm_num [table3BFWDLogLik, table3FWDLogLik, table3WDLogLik,
    table3MWDLogLik, table3RAWDLogLik, table3EWDLogLik]

/-- BFWD achieves a strictly lower $-2\mathcal{L}$ than all five competitors in Table 3. -/
theorem table3BFWDNegTwoLogLik_lt_competitors :
    table3BFWDNegTwoLogLik < table3FWDNegTwoLogLik ∧
      table3BFWDNegTwoLogLik < table3WDNegTwoLogLik ∧
      table3BFWDNegTwoLogLik < table3MWDNegTwoLogLik ∧
      table3BFWDNegTwoLogLik < table3RAWDNegTwoLogLik ∧
      table3BFWDNegTwoLogLik < table3EWDNegTwoLogLik := by
  norm_num [table3BFWDNegTwoLogLik, table3FWDNegTwoLogLik, table3WDNegTwoLogLik,
    table3MWDNegTwoLogLik, table3RAWDNegTwoLogLik, table3EWDNegTwoLogLik]

/-- BFWD achieves a strictly lower $\mathrm{AIC}$ than all five competitors in Table 3. -/
theorem table3BFWDAIC_lt_competitors :
    table3BFWDAIC < table3FWDAIC ∧ table3BFWDAIC < table3WDAIC ∧
      table3BFWDAIC < table3MWDAIC ∧ table3BFWDAIC < table3RAWDAIC ∧
      table3BFWDAIC < table3EWDAIC := by
  norm_num [table3BFWDAIC, table3FWDAIC, table3WDAIC,
    table3MWDAIC, table3RAWDAIC, table3EWDAIC]

/-- BFWD achieves a strictly lower $\mathrm{AICC}$ than all five competitors in Table 3. -/
theorem table3BFWDAICC_lt_competitors :
    table3BFWDAICC < table3FWDAICC ∧ table3BFWDAICC < table3WDAICC ∧
      table3BFWDAICC < table3MWDAICC ∧ table3BFWDAICC < table3RAWDAICC ∧
      table3BFWDAICC < table3EWDAICC := by
  norm_num [table3BFWDAICC, table3FWDAICC, table3WDAICC,
    table3MWDAICC, table3RAWDAICC, table3EWDAICC]

/-- BFWD achieves a strictly lower $\mathrm{BIC}$ than all five competitors in Table 3. -/
theorem table3BFWDBIC_lt_competitors :
    table3BFWDBIC < table3FWDBIC ∧ table3BFWDBIC < table3WDBIC ∧
      table3BFWDBIC < table3MWDBIC ∧ table3BFWDBIC < table3RAWDBIC ∧
      table3BFWDBIC < table3EWDBIC := by
  norm_num [table3BFWDBIC, table3FWDBIC, table3WDBIC,
    table3MWDBIC, table3RAWDBIC, table3EWDBIC]

/-- BFWD achieves a strictly lower $\mathrm{HQIC}$ than all five competitors in Table 3. -/
theorem table3BFWDHQIC_lt_competitors :
    table3BFWDHQIC < table3FWDHQIC ∧ table3BFWDHQIC < table3WDHQIC ∧
      table3BFWDHQIC < table3MWDHQIC ∧ table3BFWDHQIC < table3RAWDHQIC ∧
      table3BFWDHQIC < table3EWDHQIC := by
  norm_num [table3BFWDHQIC, table3FWDHQIC, table3WDHQIC,
    table3MWDHQIC, table3RAWDHQIC, table3EWDHQIC]

/-- Reported observed variance–covariance matrix $I_0^{-1}$ at the BFWD MLEs (lines 666–673). -/
def table3CovMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  !![2123 / 1000000, 9575 / 10000000, -2748 / 1000, -16 / 10;
     9575 / 10000000, 5558 / 10000000, -1415 / 1000, -81 / 100;
     -2748 / 1000, -1415 / 1000, 3912, 2256;
     -16 / 10, -81 / 100, 2256, 1304]

/-- Definitional expansion of `table3CovMatrix`. -/
theorem table3CovMatrix_def :
    table3CovMatrix =
      !![2123 / 1000000, 9575 / 10000000, -2748 / 1000, -16 / 10;
         9575 / 10000000, 5558 / 10000000, -1415 / 1000, -81 / 100;
         -2748 / 1000, -1415 / 1000, 3912, 2256;
         -16 / 10, -81 / 100, 2256, 1304] := by rfl

/-- Symmetry of the reported observed covariance matrix $I_0^{-1}$. -/
theorem table3CovMatrix_isSymm : table3CovMatrix.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [table3CovMatrix_def]

/-- Strict positivity of all four diagonal variance entries of `table3CovMatrix`. -/
theorem table3CovMatrix_diag_pos (i : Fin 4) : 0 < table3CovMatrix i i := by
  fin_cases i <;> norm_num [table3CovMatrix_def]

/-- Strict positivity of the determinant of `table3CovMatrix`. -/
theorem table3CovMatrix_det_pos : 0 < table3CovMatrix.det := by
  simp only [table3CovMatrix_def, Matrix.det_succ_row_zero, Fin.sum_univ_succ,
    Fin.sum_univ_zero, Matrix.det_fin_zero]
  norm_num [Matrix.submatrix_apply, Matrix.of_apply, Fin.succAbove]

/-- Invertibility (`IsUnit det`) of the reported observed covariance matrix `table3CovMatrix`. -/
theorem isUnit_table3CovMatrix_det : IsUnit table3CovMatrix.det :=
  table3CovMatrix_det_pos.ne'.isUnit

/-- Wald upper confidence bound $\hat{\theta} + z \sqrt{\widehat{\mathrm{Var}}(\hat{\theta})}$. -/
def waldUpperEndpoint (est var z : ℝ) : ℝ := est + z * Real.sqrt var

/-- Definitional expansion of `waldUpperEndpoint`. -/
theorem waldUpperEndpoint_def (est var z : ℝ) :
    waldUpperEndpoint est var z = est + z * Real.sqrt var := by rfl

/-- Vector of reported BFWD MLEs $(\hat{\alpha}, \hat{\beta}, \hat{p}, \hat{q})$. -/
def table3BFWDEstVec : Fin 4 → ℝ :=
  ![52 / 1000, 24 / 1000, 35077 / 1000, 20328 / 1000]

/-- Vector of reported 95% two-sided confidence interval upper endpoints
$(0.142, 0.07, 157.671, 91.105)$ from line 676. -/
def table3CIUpperReported : Fin 4 → ℝ :=
  ![142 / 1000, 7 / 100, 157671 / 1000, 91105 / 1000]

/-- Verification of the reported 95% confidence interval upper endpoints with $z_{0.025} = 1.96$:
each reported upper bound agrees with $\hat{\theta}_i + 1.96 \sqrt{(I_0^{-1})_{ii}}$ to within
$4 \times 10^{-3}$ (and within $5 \times 10^{-4}$ for $\alpha, \beta, q$). -/
theorem table3CIUpper_approx (i : Fin 4) :
    |waldUpperEndpoint (table3BFWDEstVec i) (table3CovMatrix i i) (196 / 100) -
      table3CIUpperReported i| < 4 / 1000 := by
  fin_cases i
  · dsimp [waldUpperEndpoint, table3BFWDEstVec, table3CovMatrix, table3CIUpperReported]
    have hlo : (46076 / 1000000 : ℝ) < Real.sqrt (2123 / 1000000) := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    have hhi : Real.sqrt (2123 / 1000000) < 46077 / 1000000 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    rw [abs_lt]
    constructor <;> linarith
  · dsimp [waldUpperEndpoint, table3BFWDEstVec, table3CovMatrix, table3CIUpperReported]
    have hlo : (23575 / 1000000 : ℝ) < Real.sqrt (5558 / 10000000) := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    have hhi : Real.sqrt (5558 / 10000000) < 23576 / 1000000 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    rw [abs_lt]
    constructor <;> linarith
  · dsimp [waldUpperEndpoint, table3BFWDEstVec, table3CovMatrix, table3CIUpperReported]
    have hlo : (6254595 / 100000 : ℝ) < Real.sqrt 3912 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    have hhi : Real.sqrt 3912 < 62546 / 1000 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    rw [abs_lt]
    constructor <;> linarith
  · dsimp [waldUpperEndpoint, table3BFWDEstVec, table3CovMatrix, table3CIUpperReported]
    have hlo : (361109 / 10000 : ℝ) < Real.sqrt 1304 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    have hhi : Real.sqrt 1304 < 36111 / 1000 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    rw [abs_lt]
    constructor <;> linarith

end Papers.arxiv_1703_05757
