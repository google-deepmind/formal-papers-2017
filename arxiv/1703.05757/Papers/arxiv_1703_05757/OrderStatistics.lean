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

public import Mathlib.MeasureTheory.Constructions.Pi
public import TauCeti.Data.Fin.Tuple.OrderStatistic
public import Papers.arxiv_1703_05757.Distribution

import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.OrderStatistic.Basic

/-!
# Order Statistics of the Beta Flexible Weibull Distribution

Formalization of Section 5 (Equations `(29)`–`(32)` and lines 433–469) of `arXiv:1703.05757v1`:
the $r$-th order statistic $X_{r:n}$ from an independent random sample $X_1, \dots, X_n$ drawn
from the four-parameter Beta Flexible Weibull (BFW) distribution (`bfwOrderStatPDFReal`,
`bfwOrderStatPDF`, `bfwOrderStatMeasure`), its exact pushforward representation under
`TauCeti.orderStatistic` on `Measure.pi`, its Beta Generalized CDF and density characterizations,
extremal first and last order statistics ($X_{1:n} = \min_i X_i$, $X_{n:n} = \max_i X_i$),
binomial and factorial expansions, and weighted-mixture closure formulas in terms of BFW densities
with shifted shape parameters.

## Main declarations

* Order statistic density, measure, and Beta Generalized bridge (`bfwOrderStatPDFReal`,
  `bfwOrderStatPDF`, `bfwOrderStatMeasure`):
  `Papers.«arxiv-1703.05757».bfwOrderStatPDFReal_pos`,
  `Papers.«arxiv-1703.05757».bfwOrderStatPDFReal_nonneg`,
  `Papers.«arxiv-1703.05757».measurable_bfwOrderStatPDFReal`,
  `Papers.«arxiv-1703.05757».measurable_bfwOrderStatPDF`,
  `Papers.«arxiv-1703.05757».bfwOrderStatPDFReal_eq_betaGenPDF`,
  `Papers.«arxiv-1703.05757».hasDerivAt_betaGenCDF_bfwCDF`,
  `Papers.«arxiv-1703.05757».integral_bfwOrderStatPDFReal_Ioi`,
  `Papers.«arxiv-1703.05757».lintegral_bfwOrderStatPDF_eq_one`,
  `Papers.«arxiv-1703.05757».isProbabilityMeasure_bfwOrderStatMeasure`,
  `Papers.«arxiv-1703.05757».isProbabilityMeasure_bfwOrderStatMeasure_iff`,
  `Papers.«arxiv-1703.05757».cdf_bfwOrderStatMeasure_eq`,
  `Papers.«arxiv-1703.05757».ae_pos_bfwOrderStatMeasure`,
  `Papers.«arxiv-1703.05757».integrable_bfwOrderStatMeasure_iff`,
  `Papers.«arxiv-1703.05757».integral_bfwOrderStatMeasure_eq`,
  `Papers.«arxiv-1703.05757».hasPDF_bfwOrderStatMeasure`.
* Sample order statistics on `Measure.pi` and extremal cases:
  `Papers.«arxiv-1703.05757».bfwOrderStat_one_eq_inf'`,
  `Papers.«arxiv-1703.05757».bfwOrderStat_last_eq_sup'`,
  `Papers.«arxiv-1703.05757».bfwOrderStatPDFReal_one`,
  `Papers.«arxiv-1703.05757».bfwOrderStatPDFReal_last`,
  `Papers.«arxiv-1703.05757».map_orderStatistic_pi_bfwMeasure`,
  `Papers.«arxiv-1703.05757».hasLaw_orderStatistic_iid_bfwMeasure`.
* Binomial, factorial, and BFW-mixture expansions:
  `Papers.«arxiv-1703.05757».one_sub_bfwCDF_pow_eq_sum`,
  `Papers.«arxiv-1703.05757».bfwOrderStatPDFReal_eq_sum_choose`,
  `Papers.«arxiv-1703.05757».bfwOrderStatPDFReal_eq_sum_factorial`,
  `Papers.«arxiv-1703.05757».bfwOrderStatPDFReal_q_one_eq_sum_bfwPDFReal`,
  `Papers.«arxiv-1703.05757».bfwOrderStatPDFReal_one_one_eq_sum_bfwPDFReal`,
  `Papers.«arxiv-1703.05757».bfwOrderStatPDFReal_p_one_eq_sum_bfwPDFReal`,
  `Papers.«arxiv-1703.05757».bfwOrderStatPDFReal_p_one_eq_single_sum_bfwPDFReal`,
  `Papers.«arxiv-1703.05757».bfwOrderStatPDFReal_nat_eq_sum_bfwPDFReal`.

## Source correspondence

Cited from `BFWED.tex` (`arXiv:1703.05757v1`):
* `\label{29}` and line 441 (order statistic PDF, CDF, i.i.d. sample representation, and first/last
  order statistics, Section 5, lines 434–442): `bfwOrderStatPDFReal`, `bfwOrderStatPDF`,
  `bfwOrderStatMeasure`, `bfwOrderStatPDFReal_eq_betaGenPDF`, `hasDerivAt_betaGenCDF_bfwCDF`,
  `isProbabilityMeasure_bfwOrderStatMeasure`, `cdf_bfwOrderStatMeasure_eq`,
  `bfwOrderStat_one_eq_inf'`, `bfwOrderStat_last_eq_sup'`, `bfwOrderStatPDFReal_one`,
  `bfwOrderStatPDFReal_last`, `map_orderStatistic_pi_bfwMeasure`,
  `hasLaw_orderStatistic_iid_bfwMeasure`.
* `\label{30}`–`\label{32}` and line 468 (binomial expansion, factorial expansion, and weighted
  mixture of BFW densities with shifted shape parameters, Section 5, lines 443–469):
  `one_sub_bfwCDF_pow_eq_sum`, `bfwOrderStatPDFReal_eq_sum_choose`,
  `bfwOrderStatPDFReal_eq_sum_factorial`, `bfwOrderStatPDFReal_q_one_eq_sum_bfwPDFReal`,
  `bfwOrderStatPDFReal_one_one_eq_sum_bfwPDFReal`, `bfwOrderStatPDFReal_p_one_eq_sum_bfwPDFReal`,
  `bfwOrderStatPDFReal_p_one_eq_single_sum_bfwPDFReal`,
  `bfwOrderStatPDFReal_nat_eq_sum_bfwPDFReal`.
-/

public section

noncomputable section

namespace Papers.arxiv_1703_05757

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Nat Topology

/-! ### Order statistic PDF, CDF, and measure (`\label{29}`) -/

/-- Real-valued probability density function $f_{r:n}(x; \alpha, \beta, p, q)$ of the $r$-th order
statistic ($1 \le r \le n$) from an independent sample of size $n$ drawn from the four-parameter
Beta Flexible Weibull distribution (`0` outside valid parameters or on $(-\infty, 0]$). -/
def bfwOrderStatPDFReal (α β p q : ℝ) (n r : ℕ) (x : ℝ) : ℝ :=
  if 0 < α ∧ 0 < β ∧ 0 < p ∧ 0 < q ∧ 1 ≤ r ∧ r ≤ n ∧ 0 < x then
    (1 / ProbabilityTheory.beta r (n - r + 1)) * (bfwCDF α β p q x) ^ (r - 1) *
      (1 - bfwCDF α β p q x) ^ (n - r) * bfwPDFReal α β p q x
  else 0

/-- Definitional expansion of `bfwOrderStatPDFReal`. -/
theorem bfwOrderStatPDFReal_def (α β p q : ℝ) (n r : ℕ) (x : ℝ) :
    bfwOrderStatPDFReal α β p q n r x =
      if 0 < α ∧ 0 < β ∧ 0 < p ∧ 0 < q ∧ 1 ≤ r ∧ r ≤ n ∧ 0 < x then
        (1 / ProbabilityTheory.beta r (n - r + 1)) * (bfwCDF α β p q x) ^ (r - 1) *
          (1 - bfwCDF α β p q x) ^ (n - r) * bfwPDFReal α β p q x
      else 0 := by rfl

@[simp, grind =]
theorem bfwOrderStatPDFReal_of_pos {α β p q : ℝ} {n r : ℕ} {x : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) (hq : 0 < q) (hr : 1 ≤ r) (hrn : r ≤ n) (hx : 0 < x) :
    bfwOrderStatPDFReal α β p q n r x =
      (1 / ProbabilityTheory.beta r (n - r + 1)) * (bfwCDF α β p q x) ^ (r - 1) *
        (1 - bfwCDF α β p q x) ^ (n - r) * bfwPDFReal α β p q x := by
  simp [bfwOrderStatPDFReal_def, hα, hβ, hp, hq, hr, hrn, hx]

@[simp, grind =]
theorem bfwOrderStatPDFReal_of_nonpos {α β p q : ℝ} {n r : ℕ} {x : ℝ} (hx : x ≤ 0) :
    bfwOrderStatPDFReal α β p q n r x = 0 := by
  simp [bfwOrderStatPDFReal_def, not_lt.mpr hx]

private lemma bfwOrderStatPDFReal_of_not_valid {α β p q : ℝ} {n r : ℕ}
    (h : ¬(0 < α ∧ 0 < β ∧ 0 < p ∧ 0 < q ∧ 1 ≤ r ∧ r ≤ n)) (x : ℝ) :
    bfwOrderStatPDFReal α β p q n r x = 0 := by
  rw [bfwOrderStatPDFReal_def, ite_eq_right_iff]
  exact fun hx ↦ (h ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2.1, hx.2.2.2.2.2.1⟩).elim

private lemma beta_pos_of_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < ProbabilityTheory.beta a b := by
  rw [ProbabilityTheory.beta]
  exact div_pos (mul_pos (Real.Gamma_pos_of_pos ha) (Real.Gamma_pos_of_pos hb))
    (Real.Gamma_pos_of_pos (add_pos ha hb))

private lemma nat_sub_add_one_cast {n r : ℕ} (hrn : r ≤ n) :
    ((n - r + 1 : ℕ) : ℝ) = (n : ℝ) - (r : ℝ) + 1 := by
  rw [Nat.cast_add, Nat.cast_sub hrn, Nat.cast_one]

private lemma beta_nat_orderStat_eq {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) :
    ProbabilityTheory.beta (r : ℝ) ((n : ℝ) - (r : ℝ) + 1) =
      ((r - 1).factorial : ℝ) * ((n - r).factorial : ℝ) / (n.factorial : ℝ) := by
  rw [ProbabilityTheory.beta]
  have hr1 : (r : ℝ) = ((r - 1 : ℕ) : ℝ) + 1 := by
    rw [Nat.cast_sub hr, Nat.cast_one, sub_add_cancel]
  have hnr1 : (n : ℝ) - (r : ℝ) + 1 = ((n - r : ℕ) : ℝ) + 1 := by
    rw [Nat.cast_sub hrn]
  have hsum : (r : ℝ) + ((n : ℝ) - (r : ℝ) + 1) = (n : ℝ) + 1 := by ring
  rw [hsum, hnr1, hr1, Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial,
    Real.Gamma_nat_eq_factorial]

private lemma one_div_beta_nat_orderStat_eq {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) :
    1 / ProbabilityTheory.beta (r : ℝ) ((n : ℝ) - (r : ℝ) + 1) =
      (n.factorial : ℝ) / (((r - 1).factorial : ℝ) * ((n - r).factorial : ℝ)) := by
  rw [beta_nat_orderStat_eq hr hrn, one_div_div]

/-- Strict positivity of `bfwOrderStatPDFReal α β p q n r x` on $(0, \infty)$ for valid parameters
$\alpha, \beta, p, q > 0$ and $1 \le r \le n$. -/
theorem bfwOrderStatPDFReal_pos {α β p q : ℝ} {n r : ℕ} {x : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) (hq : 0 < q) (hr : 1 ≤ r) (hrn : r ≤ n) (hx : 0 < x) :
    0 < bfwOrderStatPDFReal α β p q n r x := by
  rw [bfwOrderStatPDFReal_of_pos hα hβ hp hq hr hrn hx]
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hnr_pos : (0 : ℝ) < (n : ℝ) - (r : ℝ) + 1 := by
    rw [← nat_sub_add_one_cast hrn]; exact Nat.cast_pos.mpr (by omega)
  have hb := one_div_pos.mpr (beta_pos_of_pos hr_pos hnr_pos)
  have hF := bfwCDF_mem_Ioo hα hβ hp hq hx
  have hFpow : 0 < (bfwCDF α β p q x) ^ (r - 1) := pow_pos hF.1 _
  have h1Fpow : 0 < (1 - bfwCDF α β p q x) ^ (n - r) := pow_pos (sub_pos.mpr hF.2) _
  have hf := bfwPDFReal_pos hα hβ hp hq hx
  exact mul_pos (mul_pos (mul_pos hb hFpow) h1Fpow) hf

/-- Nonnegativity of `bfwOrderStatPDFReal` for all parameters and arguments. -/
theorem bfwOrderStatPDFReal_nonneg (α β p q : ℝ) (n r : ℕ) (x : ℝ) :
    0 ≤ bfwOrderStatPDFReal α β p q n r x := by
  rw [bfwOrderStatPDFReal_def]; split_ifs with h
  · rcases h with ⟨hα, hβ, hp, hq, hr, hrn, hx⟩
    exact (bfwOrderStatPDFReal_pos hα hβ hp hq hr hrn hx).le.trans_eq
      (bfwOrderStatPDFReal_of_pos hα hβ hp hq hr hrn hx)
  · exact le_rfl

/-- Borel measurability of `bfwOrderStatPDFReal α β p q n r`. -/
@[fun_prop]
theorem measurable_bfwOrderStatPDFReal (α β p q : ℝ) (n r : ℕ) :
    Measurable (bfwOrderStatPDFReal α β p q n r) := by
  rw [funext (bfwOrderStatPDFReal_def α β p q n r)]
  have hcont := continuous_bfwCDF α β p q
  exact Measurable.ite (by measurability)
    ((((measurable_const.mul (hcont.measurable.pow_const _)).mul
      ((measurable_const.sub hcont.measurable).pow_const _)).mul
      (measurable_bfwPDFReal α β p q)))
    measurable_const

/-- Extended-nonnegative-real probability density of the $r$-th BFW order statistic. -/
def bfwOrderStatPDF (α β p q : ℝ) (n r : ℕ) (x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (bfwOrderStatPDFReal α β p q n r x)

/-- Definitional expansion of `bfwOrderStatPDF`. -/
theorem bfwOrderStatPDF_def (α β p q : ℝ) (n r : ℕ) (x : ℝ) :
    bfwOrderStatPDF α β p q n r x = ENNReal.ofReal (bfwOrderStatPDFReal α β p q n r x) := by rfl

@[simp, grind =]
theorem bfwOrderStatPDF_of_nonpos {α β p q : ℝ} {n r : ℕ} {x : ℝ} (hx : x ≤ 0) :
    bfwOrderStatPDF α β p q n r x = 0 := by
  rw [bfwOrderStatPDF_def, bfwOrderStatPDFReal_of_nonpos hx, ENNReal.ofReal_zero]

@[simp, grind =]
theorem toReal_bfwOrderStatPDF (α β p q : ℝ) (n r : ℕ) (x : ℝ) :
    (bfwOrderStatPDF α β p q n r x).toReal = bfwOrderStatPDFReal α β p q n r x :=
  ENNReal.toReal_ofReal (bfwOrderStatPDFReal_nonneg α β p q n r x)

/-- Borel measurability of `bfwOrderStatPDF α β p q n r`. -/
@[fun_prop]
theorem measurable_bfwOrderStatPDF (α β p q : ℝ) (n r : ℕ) :
    Measurable (bfwOrderStatPDF α β p q n r) :=
  (measurable_bfwOrderStatPDFReal α β p q n r).ennreal_ofReal

/-- Probability measure of the $r$-th order statistic from an i.i.d. BFW sample of size $n$. -/
def bfwOrderStatMeasure (α β p q : ℝ) (n r : ℕ) : Measure ℝ :=
  volume.withDensity (bfwOrderStatPDF α β p q n r)

/-- Definitional expansion of `bfwOrderStatMeasure`. -/
theorem bfwOrderStatMeasure_def (α β p q : ℝ) (n r : ℕ) :
    bfwOrderStatMeasure α β p q n r = volume.withDensity (bfwOrderStatPDF α β p q n r) := by rfl

@[simp]
theorem bfwOrderStatMeasure_of_not_valid {α β p q : ℝ} {n r : ℕ}
    (h : ¬(0 < α ∧ 0 < β ∧ 0 < p ∧ 0 < q ∧ 1 ≤ r ∧ r ≤ n)) :
    bfwOrderStatMeasure α β p q n r = 0 := by
  have hpdf : bfwOrderStatPDF α β p q n r = 0 := by
    ext x
    rw [bfwOrderStatPDF_def, bfwOrderStatPDFReal_of_not_valid h, ENNReal.ofReal_zero, Pi.zero_apply]
  rw [bfwOrderStatMeasure_def, hpdf, withDensity_zero]

/-- For $\alpha, \beta, p, q > 0$ and $1 \le r \le n$, `bfwOrderStatPDFReal` agrees across the
entire real line with the Beta Generalized density `betaGenPDF` applied to the baseline pair
`(bfwCDF α β p q, bfwPDFReal α β p q)` at shape parameters `(r, n - r + 1)`. -/
theorem bfwOrderStatPDFReal_eq_betaGenPDF {α β p q : ℝ} {n r : ℕ}
    (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) (hq : 0 < q) (hr : 1 ≤ r) (hrn : r ≤ n) (x : ℝ) :
    bfwOrderStatPDFReal α β p q n r x =
      betaGenPDF (bfwCDF α β p q) (bfwPDFReal α β p q) r (n - r + 1) x := by
  rcases le_or_gt x 0 with hx | hx
  · rw [bfwOrderStatPDFReal_of_nonpos hx, betaGenPDF_of_f_eq_zero (bfwPDFReal_of_nonpos hx)]
  · rw [bfwOrderStatPDFReal_of_pos hα hβ hp hq hr hrn hx, betaGenPDF_def]
    have hF := bfwCDF_mem_Ioo hα hβ hp hq hx
    have h1F : 0 ≤ 1 - bfwCDF α β p q x := (sub_pos.mpr hF.2).le
    have hr1 : (r : ℝ) - 1 = ((r - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub hr, Nat.cast_one]
    have hnr : (n : ℝ) - (r : ℝ) + 1 - 1 = ((n - r : ℕ) : ℝ) := by
      rw [Nat.cast_sub hrn]; ring
    rw [hr1, hnr, Real.rpow_natCast, Real.rpow_natCast]
    ring

/-- On $(0, \infty)$, the Beta Generalized CDF `betaGenCDF (bfwCDF α β p q) r (n - r + 1)` has
derivative `bfwOrderStatPDFReal α β p q n r x` for $\alpha, \beta, p, q > 0$ and $1 \le r \le n$. -/
theorem hasDerivAt_betaGenCDF_bfwCDF {α β p q : ℝ} {n r : ℕ} {x : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) (hq : 0 < q) (hr : 1 ≤ r) (hrn : r ≤ n) (hx : 0 < x) :
    HasDerivAt (betaGenCDF (bfwCDF α β p q) r (n - r + 1))
      (bfwOrderStatPDFReal α β p q n r x) x := by
  rw [bfwOrderStatPDFReal_eq_betaGenPDF hα hβ hp hq hr hrn x]
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hnr_pos : (0 : ℝ) < (n : ℝ) - (r : ℝ) + 1 := by
    rw [← nat_sub_add_one_cast hrn]; exact Nat.cast_pos.mpr (by omega)
  exact hasDerivAt_betaGenCDF hr_pos hnr_pos (bfwCDF_mem_Ioo hα hβ hp hq hx)
    (hasDerivAt_bfwCDF hα hβ hp hq hx)

private lemma continuous_betaGenCDF_bfwCDF {α β p q : ℝ} {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) :
    Continuous (betaGenCDF (bfwCDF α β p q) r (n - r + 1)) := by
  rw [funext (betaGenCDF_def (bfwCDF α β p q) r (n - r + 1))]
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hnr_pos : (0 : ℝ) < (n : ℝ) - (r : ℝ) + 1 := by
    rw [← nat_sub_add_one_cast hrn]; exact Nat.cast_pos.mpr (by omega)
  exact (TauCeti.continuous_regularizedIncompleteBeta hr_pos.ne'
    ((n : ℝ) - (r : ℝ) + 1)).comp (continuous_bfwCDF α β p q)

private lemma betaGenCDF_bfwCDF_of_nonpos {α β p q : ℝ} {n r : ℕ} (hr : 1 ≤ r) {x : ℝ}
    (hx : x ≤ 0) : betaGenCDF (bfwCDF α β p q) r (n - r + 1) x = 0 := by
  have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact betaGenCDF_of_nonpos hr_ne (by rw [bfwCDF_of_nonpos hx])

private lemma tendsto_betaGenCDF_bfwCDF_atTop {α β p q : ℝ} {n r : ℕ}
    (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) (hq : 0 < q) (hr : 1 ≤ r) (hrn : r ≤ n) :
    Tendsto (betaGenCDF (bfwCDF α β p q) r (n - r + 1)) atTop (𝓝 1) := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hnr_pos : (0 : ℝ) < (n : ℝ) - (r : ℝ) + 1 := by
    rw [← nat_sub_add_one_cast hrn]; exact Nat.cast_pos.mpr (by omega)
  have h1 : TauCeti.regularizedIncompleteBeta (r : ℝ) ((n : ℝ) - (r : ℝ) + 1) 1 = 1 :=
    TauCeti.regularizedIncompleteBeta_eq_one_of_one_le hr_pos.le hnr_pos le_rfl
  rw [funext (betaGenCDF_def (bfwCDF α β p q) r (n - r + 1))]
  simpa only [Function.comp_def, h1] using
    ((TauCeti.continuous_regularizedIncompleteBeta hr_pos.ne'
      ((n : ℝ) - (r : ℝ) + 1)).tendsto 1).comp (tendsto_bfwCDF_atTop hα hβ hp hq)

/-- For $\alpha, \beta, p, q > 0$ and $1 \le r \le n$, `bfwOrderStatPDFReal` integrates to `1` over
$(0, \infty)$. -/
theorem integral_bfwOrderStatPDFReal_Ioi {α β p q : ℝ} {n r : ℕ}
    (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) (hq : 0 < q) (hr : 1 ≤ r) (hrn : r ≤ n) :
    ∫ x in Ioi 0, bfwOrderStatPDFReal α β p q n r x = 1 := by
  simpa [betaGenCDF_bfwCDF_of_nonpos hr le_rfl] using
    integral_Ioi_of_cdf_primitive le_rfl (continuous_betaGenCDF_bfwCDF hr hrn)
      (tendsto_betaGenCDF_bfwCDF_atTop hα hβ hp hq hr hrn)
      (bfwOrderStatPDFReal_nonneg α β p q n r)
      (fun _ hx ↦ hasDerivAt_betaGenCDF_bfwCDF hα hβ hp hq hr hrn hx)

/-- Total Lebesgue lintegral of `bfwOrderStatPDF α β p q n r` equals `1` for valid parameters. -/
theorem lintegral_bfwOrderStatPDF_eq_one {α β p q : ℝ} {n r : ℕ}
    (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) (hq : 0 < q) (hr : 1 ≤ r) (hrn : r ≤ n) :
    ∫⁻ x, bfwOrderStatPDF α β p q n r x = 1 :=
  lintegral_ofReal_eq_one_of_cdf_primitive (continuous_betaGenCDF_bfwCDF hr hrn)
    (betaGenCDF_bfwCDF_of_nonpos hr le_rfl)
    (tendsto_betaGenCDF_bfwCDF_atTop hα hβ hp hq hr hrn)
    (bfwOrderStatPDFReal_nonneg α β p q n r)
    (fun _ hx ↦ bfwOrderStatPDFReal_of_nonpos hx)
    (fun _ hx ↦ hasDerivAt_betaGenCDF_bfwCDF hα hβ hp hq hr hrn hx)

/-- For $\alpha, \beta, p, q > 0$ and $1 \le r \le n$, `bfwOrderStatMeasure α β p q n r` is a
probability measure on $\mathbb{R}$. -/
theorem isProbabilityMeasure_bfwOrderStatMeasure {α β p q : ℝ} {n r : ℕ}
    (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) (hq : 0 < q) (hr : 1 ≤ r) (hrn : r ≤ n) :
    IsProbabilityMeasure (bfwOrderStatMeasure α β p q n r) := ⟨by
  rw [bfwOrderStatMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_bfwOrderStatPDF_eq_one hα hβ hp hq hr hrn]⟩

/-- `bfwOrderStatMeasure α β p q n r` is a probability measure if and only if
$\alpha, \beta, p, q > 0$ and $1 \le r \le n$. -/
@[simp]
theorem isProbabilityMeasure_bfwOrderStatMeasure_iff {α β p q : ℝ} {n r : ℕ} :
    IsProbabilityMeasure (bfwOrderStatMeasure α β p q n r) ↔
      0 < α ∧ 0 < β ∧ 0 < p ∧ 0 < q ∧ 1 ≤ r ∧ r ≤ n := by
  refine ⟨fun hp_meas ↦ ?_,
    fun ⟨hα, hβ, hp, hq, hr, hrn⟩ ↦ isProbabilityMeasure_bfwOrderStatMeasure hα hβ hp hq hr hrn⟩
  by_contra h
  rw [bfwOrderStatMeasure_of_not_valid h] at hp_meas
  exact zero_ne_one (@IsProbabilityMeasure.measure_univ ℝ _ (0 : Measure ℝ) hp_meas)

/-- Closed-form CDF of `bfwOrderStatMeasure α β p q n r` across $\mathbb{R}$ for
$\alpha, \beta, p, q > 0$ and $1 \le r \le n$. -/
theorem cdf_bfwOrderStatMeasure_eq {α β p q : ℝ} {n r : ℕ}
    (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) (hq : 0 < q) (hr : 1 ≤ r) (hrn : r ≤ n) (x : ℝ) :
    cdf (bfwOrderStatMeasure α β p q n r) x = betaGenCDF (bfwCDF α β p q) r (n - r + 1) x :=
  cdf_withDensity_eq_of_cdf_primitive (continuous_betaGenCDF_bfwCDF hr hrn)
    (fun _ hx ↦ betaGenCDF_bfwCDF_of_nonpos hr hx)
    (tendsto_betaGenCDF_bfwCDF_atTop hα hβ hp hq hr hrn)
    (bfwOrderStatPDFReal_nonneg α β p q n r)
    (fun _ hx ↦ bfwOrderStatPDFReal_of_nonpos hx)
    (fun _ hx ↦ hasDerivAt_betaGenCDF_bfwCDF hα hβ hp hq hr hrn hx) x

/-- `bfwOrderStatMeasure α β p q n r` is concentrated on $(0, \infty)$ for all parameters. -/
theorem ae_pos_bfwOrderStatMeasure (α β p q : ℝ) (n r : ℕ) :
    ∀ᵐ x ∂bfwOrderStatMeasure α β p q n r, 0 < x :=
  ae_pos_withDensity_of_nonpos fun _ hx ↦ bfwOrderStatPDFReal_of_nonpos hx

/-- Integrability against `bfwOrderStatMeasure` reduces to Lebesgue integrability on
$(0, \infty)$. -/
theorem integrable_bfwOrderStatMeasure_iff (α β p q : ℝ) (n r : ℕ) {g : ℝ → ℝ} :
    Integrable g (bfwOrderStatMeasure α β p q n r) ↔
      IntegrableOn (fun x ↦ g x * bfwOrderStatPDFReal α β p q n r x) (Ioi 0) :=
  integrable_withDensity_iff_integrableOn_Ioi (measurable_bfwOrderStatPDFReal α β p q n r)
    (bfwOrderStatPDFReal_nonneg α β p q n r) (fun _ hx ↦ bfwOrderStatPDFReal_of_nonpos hx)

/-- Integration against `bfwOrderStatMeasure` transfers to Lebesgue integration on $(0, \infty)$. -/
theorem integral_bfwOrderStatMeasure_eq (α β p q : ℝ) (n r : ℕ) (g : ℝ → ℝ) :
    ∫ x, g x ∂bfwOrderStatMeasure α β p q n r =
      ∫ x in Ioi 0, g x * bfwOrderStatPDFReal α β p q n r x :=
  integral_withDensity_eq_setIntegral_Ioi (measurable_bfwOrderStatPDFReal α β p q n r)
    (bfwOrderStatPDFReal_nonneg α β p q n r) (fun _ hx ↦ bfwOrderStatPDFReal_of_nonpos hx)

/-- A random variable with law `bfwOrderStatMeasure α β p q n r` has a Lebesgue density. -/
theorem hasPDF_bfwOrderStatMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    {α β p q : ℝ} {n r : ℕ} (hX : HasLaw X (bfwOrderStatMeasure α β p q n r) P) :
    HasPDF X P volume :=
  TauCeti.Probability.hasPDF_of_hasLaw_withDensity
    (measurable_bfwOrderStatPDF α β p q n r).aemeasurable hX

/-! ### Connection to i.i.d. sample `Measure.pi` and `TauCeti.orderStatistic` (line 441) -/

/-- The first order statistic $X_{1:n}$ (`0 : Fin n` in 0-indexed `TauCeti.orderStatistic`) equals
the sample minimum $\min(X_1, \dots, X_n)$. -/
theorem bfwOrderStat_one_eq_inf' {n : ℕ} [NeZero n] (x : Fin n → ℝ) :
    TauCeti.orderStatistic (0 : Fin n) x = Finset.univ.inf' Finset.univ_nonempty x :=
  TauCeti.orderStatistic_zero x

/-- The last order statistic $X_{n+1:n+1}$ (`Fin.last n` in 0-indexed `TauCeti.orderStatistic`)
equals the sample maximum $\max(X_1, \dots, X_{n+1})$. -/
theorem bfwOrderStat_last_eq_sup' {n : ℕ} (x : Fin (n + 1) → ℝ) :
    TauCeti.orderStatistic (Fin.last n) x = Finset.univ.sup' Finset.univ_nonempty x :=
  TauCeti.orderStatistic_last x

/-- Closed-form density $f_{1:n}(x) = n (1 - F_{BFW}(x))^{n-1} f_{BFW}(x)$ of the first order
statistic $X_{1:n}$ ($r = 1$, $n \ge 1$) on $(0, \infty)$. -/
theorem bfwOrderStatPDFReal_one {α β p q : ℝ} {n : ℕ} {x : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) (hq : 0 < q) (hn : 1 ≤ n) (hx : 0 < x) :
    bfwOrderStatPDFReal α β p q n 1 x =
      (n : ℝ) * (1 - bfwCDF α β p q x) ^ (n - 1) * bfwPDFReal α β p q x := by
  rw [bfwOrderStatPDFReal_of_pos hα hβ hp hq (le_rfl : 1 ≤ 1) hn hx,
    one_div_beta_nat_orderStat_eq (le_rfl : 1 ≤ 1) hn]
  have hfac : (n.factorial : ℝ) / (((1 - 1).factorial : ℝ) * ((n - 1).factorial : ℝ)) = n := by
    have hn1 : n = (n - 1) + 1 := by omega
    have hfn : (n.factorial : ℝ) = (n : ℝ) * ((n - 1).factorial : ℝ) := by
      conv_lhs => rw [hn1, Nat.factorial_succ]
      rw [Nat.cast_mul, ← hn1]
    have hf_ne : ((n - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, one_mul, hfn, mul_div_cancel_right₀ _ hf_ne]
  rw [hfac, Nat.sub_self, pow_zero, mul_one]

/-- Closed-form density $f_{n:n}(x) = n F_{BFW}(x)^{n-1} f_{BFW}(x)$ of the last order statistic
$X_{n:n}$ ($r = n \ge 1$) on $(0, \infty)$. -/
theorem bfwOrderStatPDFReal_last {α β p q : ℝ} {n : ℕ} {x : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) (hq : 0 < q) (hn : 1 ≤ n) (hx : 0 < x) :
    bfwOrderStatPDFReal α β p q n n x =
      (n : ℝ) * (bfwCDF α β p q x) ^ (n - 1) * bfwPDFReal α β p q x := by
  rw [bfwOrderStatPDFReal_of_pos hα hβ hp hq hn le_rfl hx,
    one_div_beta_nat_orderStat_eq hn le_rfl]
  have hfac : (n.factorial : ℝ) / (((n - 1).factorial : ℝ) * ((n - n).factorial : ℝ)) = n := by
    have hn1 : n = (n - 1) + 1 := by omega
    have hfn : (n.factorial : ℝ) = (n : ℝ) * ((n - 1).factorial : ℝ) := by
      conv_lhs => rw [hn1, Nat.factorial_succ]
      rw [Nat.cast_mul, ← hn1]
    have hf_ne : ((n - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, mul_one, hfn, mul_div_cancel_right₀ _ hf_ne]
  rw [hfac, Nat.sub_self, pow_zero, mul_one]

/-- Pushing the $n$-fold product measure `Measure.pi (fun _ : Fin n ↦ bfwMeasure α β p q)` forward
along `TauCeti.orderStatistic k` yields `bfwOrderStatMeasure α β p q n (k.1 + 1)` for all
$\alpha, \beta, p, q > 0$ and `k : Fin n`. -/
theorem map_orderStatistic_pi_bfwMeasure {α β p q : ℝ} {n : ℕ}
    (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) (hq : 0 < q) (k : Fin n) :
    (Measure.pi (fun _ : Fin n ↦ bfwMeasure α β p q)).map (TauCeti.orderStatistic k) =
      bfwOrderStatMeasure α β p q n (k.1 + 1) := by
  let _ : IsProbabilityMeasure (bfwMeasure α β p q) := isProbabilityMeasure_bfwMeasure hα hβ hp hq
  have hk1 : 1 ≤ k.1 + 1 := Nat.le_add_left 1 k.1
  have hkn : k.1 + 1 ≤ n := k.isLt
  let _ : IsProbabilityMeasure (bfwOrderStatMeasure α β p q n (k.1 + 1)) :=
    isProbabilityMeasure_bfwOrderStatMeasure hα hβ hp hq hk1 hkn
  let _ : IsProbabilityMeasure
      ((Measure.pi (fun _ : Fin n ↦ bfwMeasure α β p q)).map (TauCeti.orderStatistic k)) :=
    (Measure.isProbabilityMeasure_map_iff
      (TauCeti.measurable_orderStatistic k).aemeasurable).mpr inferInstance
  rw [← Measure.cdf_eq_iff, StieltjesFunction.ext_iff]
  intro t
  rw [TauCeti.Probability.cdf_map_orderStatistic_pi_eq_regularizedIncompleteBeta k t,
    cdf_bfwMeasure_eq hα hβ hp hq t,
    cdf_bfwOrderStatMeasure_eq hα hβ hp hq hk1 hkn t, betaGenCDF_def]
  congr 1
  · push_cast; rfl
  · push_cast; ring

/-- Law of the $(k+1)$-th order statistic $X_{k+1:n}$ of an independent BFW sample $X_1, \dots, X_n$
on an arbitrary probability space. -/
theorem hasLaw_orderStatistic_iid_bfwMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {X : Fin n → Ω → ℝ} {α β p q : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) (hq : 0 < q)
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) (bfwMeasure α β p q) P) (k : Fin n) :
    HasLaw (fun ω ↦ TauCeti.orderStatistic k (fun i ↦ X i ω))
      (bfwOrderStatMeasure α β p q n (k.1 + 1)) P := by
  let _ : IsProbabilityMeasure (bfwMeasure α β p q) := isProbabilityMeasure_bfwMeasure hα hβ hp hq
  rw [← map_orderStatistic_pi_bfwMeasure hα hβ hp hq k]
  exact (hasLaw_map (TauCeti.measurable_orderStatistic k).aemeasurable).comp
    (hindep.hasLaw_pi hlaw)

/-! ### Binomial, factorial, and BFW-mixture expansions (`\label{30}`–`\label{32}`) -/

/-- Binomial expansion of $(1 - F_{BFW}(x))^{n-r}$ (`\label{30}`). -/
theorem one_sub_bfwCDF_pow_eq_sum (α β p q : ℝ) (n r : ℕ) (x : ℝ) :
    (1 - bfwCDF α β p q x) ^ (n - r) =
      ∑ i ∈ Finset.range (n - r + 1),
        ((n - r).choose i : ℝ) * (-1 : ℝ) ^ i * (bfwCDF α β p q x) ^ i := by
  have h := add_pow (-bfwCDF α β p q x) (1 : ℝ) (n - r)
  rw [show -bfwCDF α β p q x + 1 = 1 - bfwCDF α β p q x by ring] at h
  rw [h]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow]
  ring

/-- Binomial-sum expansion of `bfwOrderStatPDFReal` (`\label{31}`). -/
theorem bfwOrderStatPDFReal_eq_sum_choose {α β p q : ℝ} {n r : ℕ} {x : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) (hq : 0 < q) (hr : 1 ≤ r) (hrn : r ≤ n) (hx : 0 < x) :
    bfwOrderStatPDFReal α β p q n r x =
      (1 / ProbabilityTheory.beta r (n - r + 1)) * bfwPDFReal α β p q x *
        ∑ i ∈ Finset.range (n - r + 1),
          ((n - r).choose i : ℝ) * (-1 : ℝ) ^ i * (bfwCDF α β p q x) ^ (i + r - 1) := by
  rw [bfwOrderStatPDFReal_of_pos hα hβ hp hq hr hrn hx, one_sub_bfwCDF_pow_eq_sum]
  rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hexp : i + (r - 1) = i + r - 1 := by omega
  have hpow : (bfwCDF α β p q x) ^ (r - 1) * (bfwCDF α β p q x) ^ i =
      (bfwCDF α β p q x) ^ (i + r - 1) := by
    rw [mul_comm, ← pow_add, hexp]
  linear_combination (1 / ProbabilityTheory.beta r (n - r + 1)) * bfwPDFReal α β p q x *
    ((n - r).choose i : ℝ) * (-1 : ℝ) ^ i * hpow

/-- Factorial-sum expansion of `bfwOrderStatPDFReal` (`\label{32}`). -/
theorem bfwOrderStatPDFReal_eq_sum_factorial {α β p q : ℝ} {n r : ℕ} {x : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) (hq : 0 < q) (hr : 1 ≤ r) (hrn : r ≤ n) (hx : 0 < x) :
    bfwOrderStatPDFReal α β p q n r x =
      ∑ i ∈ Finset.range (n - r + 1),
        ((-1 : ℝ) ^ i * (n.factorial : ℝ) /
          ((i.factorial : ℝ) * ((r - 1).factorial : ℝ) * ((n - r - i).factorial : ℝ))) *
          (bfwCDF α β p q x) ^ (i + r - 1) * bfwPDFReal α β p q x := by
  rw [bfwOrderStatPDFReal_eq_sum_choose hα hβ hp hq hr hrn hx,
    one_div_beta_nat_orderStat_eq hr hrn, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_le : i ≤ n - r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hchoose : ((n - r).choose i : ℝ) =
      ((n - r).factorial : ℝ) / ((i.factorial : ℝ) * ((n - r - i).factorial : ℝ)) := by
    rw [Nat.choose_eq_factorial_div_factorial hi_le,
      Nat.cast_div (Nat.factorial_mul_factorial_dvd_factorial hi_le) (by positivity), Nat.cast_mul]
  have hfnr : ((n - r).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfi : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfr1 : ((r - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfnri : ((n - r - i).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [hchoose]
  field_simp [hfnr, hfi, hfr1, hfnri]

/-- When $q = 1$, $f_{r:n}(x; \alpha, \beta, p, 1)$ is an exact finite linear combination of BFW
densities $f_{BFW}(x; \alpha, \beta, (i + r)\,p, 1)$ with shifted first shape parameter (Section 5,
line 468). -/
theorem bfwOrderStatPDFReal_q_one_eq_sum_bfwPDFReal {α β p : ℝ} {n r : ℕ} {x : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) (hr : 1 ≤ r) (hrn : r ≤ n) (hx : 0 < x) :
    bfwOrderStatPDFReal α β p 1 n r x =
      ∑ i ∈ Finset.range (n - r + 1),
        ((-1 : ℝ) ^ i * (n.factorial : ℝ) /
          ((i.factorial : ℝ) * ((r - 1).factorial : ℝ) *
            ((n - r - i).factorial : ℝ) * ((i + r : ℕ) : ℝ))) *
          bfwPDFReal α β (((i + r : ℕ) : ℝ) * p) 1 x := by
  rw [bfwOrderStatPDFReal_eq_sum_factorial hα hβ hp one_pos hr hrn hx]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hir_pos : 0 < i + r := by omega
  have hir_real_pos : (0 : ℝ) < (i + r : ℕ) := Nat.cast_pos.mpr hir_pos
  have hirp_pos : 0 < ((i + r : ℕ) : ℝ) * p := mul_pos hir_real_pos hp
  have hF0 : 0 ≤ fwCDF α β x := fwCDF_nonneg α β x
  have hF1 : fwCDF α β x ≤ 1 := fwCDF_le_one α β x
  have hF_pos : 0 < fwCDF α β x := (fwCDF_mem_Ioo hα hβ hx).1
  have hcdf : bfwCDF α β p 1 x = (fwCDF α β x) ^ p := by
    rw [bfwCDF_of_pos hα hβ hp one_pos hx,
      TauCeti.regularizedIncompleteBeta_one_right hp hF0 hF1]
  have hpow : ((fwCDF α β x) ^ p) ^ (i + r - 1) * (fwCDF α β x) ^ (p - 1) =
      (fwCDF α β x) ^ (((i + r : ℕ) : ℝ) * p - 1) := by
    rw [← Real.rpow_natCast ((fwCDF α β x) ^ p), ← Real.rpow_mul hF0, ← Real.rpow_add hF_pos]
    congr 1
    have hsub : ((i + r - 1 : ℕ) : ℝ) = ((i + r : ℕ) : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ i + r), Nat.cast_one]
    rw [hsub]; ring
  rw [hcdf, bfwPDFReal_of_pos hα hβ hp one_pos hx,
    bfwPDFReal_of_pos hα hβ hirp_pos one_pos hx]
  have hfw_eq : 1 - Real.exp (-Real.exp (fwExponent α β x)) = fwCDF α β x :=
    (fwCDF_of_pos hα hβ hx).symm
  rw [hfw_eq]
  have hG1 : Real.Gamma 1 = 1 := Real.Gamma_one
  have hGp_ne : Real.Gamma p ≠ 0 := (Real.Gamma_pos_of_pos hp).ne'
  have hGirp_ne : Real.Gamma (((i + r : ℕ) : ℝ) * p) ≠ 0 := (Real.Gamma_pos_of_pos hirp_pos).ne'
  have hGp1 : Real.Gamma (p + 1) / (Real.Gamma p * Real.Gamma 1) = p := by
    rw [Real.Gamma_add_one hp.ne', hG1, mul_one, mul_div_cancel_right₀ _ hGp_ne]
  have hGirp1 : Real.Gamma (((i + r : ℕ) : ℝ) * p + 1) /
      (Real.Gamma (((i + r : ℕ) : ℝ) * p) * Real.Gamma 1) = ((i + r : ℕ) : ℝ) * p := by
    rw [Real.Gamma_add_one hirp_pos.ne', hG1, mul_one, mul_div_cancel_right₀ _ hGirp_ne]
  rw [hGp1, hGirp1]
  have hir_ne : ((i + r : ℕ) : ℝ) ≠ 0 := hir_real_pos.ne'
  have hfi : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfr1 : ((r - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfnri : ((n - r - i).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hcoef : ((-1 : ℝ) ^ i * (n.factorial : ℝ) /
      ((i.factorial : ℝ) * ((r - 1).factorial : ℝ) * ((n - r - i).factorial : ℝ))) * p =
      ((-1 : ℝ) ^ i * (n.factorial : ℝ) /
        ((i.factorial : ℝ) * ((r - 1).factorial : ℝ) *
          ((n - r - i).factorial : ℝ) * ((i + r : ℕ) : ℝ))) * (((i + r : ℕ) : ℝ) * p) := by
    field_simp [hir_ne, hfi, hfr1, hfnri]
  linear_combination
    (α + β / x ^ 2) * Real.exp (fwExponent α β x) * Real.exp (-1 * Real.exp (fwExponent α β x)) *
      (hcoef * (fwCDF α β x) ^ (((i + r : ℕ) : ℝ) * p - 1) +
        ((-1 : ℝ) ^ i * (n.factorial : ℝ) /
          ((i.factorial : ℝ) * ((r - 1).factorial : ℝ) * ((n - r - i).factorial : ℝ))) * p * hpow)

/-- Specialization of `bfwOrderStatPDFReal_q_one_eq_sum_bfwPDFReal` to the baseline Flexible
Weibull case $p = q = 1$: the $r$-th order statistic density of an i.i.d. FW sample is a weighted
sum of $\mathrm{BFW}(\alpha, \beta, i + r, 1)$ densities. -/
theorem bfwOrderStatPDFReal_one_one_eq_sum_bfwPDFReal {α β : ℝ} {n r : ℕ} {x : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hr : 1 ≤ r) (hrn : r ≤ n) (hx : 0 < x) :
    bfwOrderStatPDFReal α β 1 1 n r x =
      ∑ i ∈ Finset.range (n - r + 1),
        ((-1 : ℝ) ^ i * (n.factorial : ℝ) /
          ((i.factorial : ℝ) * ((r - 1).factorial : ℝ) *
            ((n - r - i).factorial : ℝ) * ((i + r : ℕ) : ℝ))) *
          bfwPDFReal α β (i + r : ℕ) 1 x := by
  simpa only [mul_one] using
    bfwOrderStatPDFReal_q_one_eq_sum_bfwPDFReal hα hβ one_pos hr hrn hx

/-- When $p = 1$, $f_{r:n}(x; \alpha, \beta, 1, q)$ expands as a finite linear combination of BFW
densities $f_{BFW}(x; \alpha, \beta, 1, (j + 1)\,q)$ with shifted second shape parameter (Section 5,
line 468). -/
theorem bfwOrderStatPDFReal_p_one_eq_sum_bfwPDFReal {α β q : ℝ} {n r : ℕ} {x : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hq : 0 < q) (hr : 1 ≤ r) (hrn : r ≤ n) (hx : 0 < x) :
    bfwOrderStatPDFReal α β 1 q n r x =
      ∑ i ∈ Finset.range (n - r + 1),
        ((-1 : ℝ) ^ i * (n.factorial : ℝ) /
          ((i.factorial : ℝ) * ((r - 1).factorial : ℝ) * ((n - r - i).factorial : ℝ))) *
          ∑ j ∈ Finset.range (i + r),
            (((i + r - 1).choose j : ℝ) * (-1 : ℝ) ^ j / ((j + 1 : ℕ) : ℝ)) *
              bfwPDFReal α β 1 (((j + 1 : ℕ) : ℝ) * q) x := by
  rw [bfwOrderStatPDFReal_eq_sum_factorial hα hβ one_pos hq hr hrn hx]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hir1 : i + r - 1 + 1 = i + r := by omega
  have hF0 : 0 ≤ fwCDF α β x := fwCDF_nonneg α β x
  have hF1 : fwCDF α β x ≤ 1 := fwCDF_le_one α β x
  have h1mF : 1 - fwCDF α β x = Real.exp (-Real.exp (fwExponent α β x)) := by
    rw [fwCDF_of_pos hα hβ hx]; ring
  have hcdf : bfwCDF α β 1 q x = 1 - Real.exp (-q * Real.exp (fwExponent α β x)) := by
    rw [bfwCDF_of_pos hα hβ one_pos hq hx,
      TauCeti.regularizedIncompleteBeta_one_left hq hF0 hF1, h1mF, ← Real.exp_mul]
    congr 2; ring
  set u := Real.exp (-q * Real.exp (fwExponent α β x))
  have hbinom : (1 - u) ^ (i + r - 1) =
      ∑ j ∈ Finset.range (i + r), ((i + r - 1).choose j : ℝ) * (-1 : ℝ) ^ j * u ^ j := by
    have hb := add_pow (-u) (1 : ℝ) (i + r - 1)
    rw [show -u + 1 = 1 - u by ring, hir1] at hb
    rw [hb]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow]; ring
  rw [hcdf, hbinom, bfwPDFReal_of_pos hα hβ one_pos hq hx]
  simp only [sub_self, Real.rpow_zero, mul_one]
  have hGq_ne : Real.Gamma q ≠ 0 := (Real.Gamma_pos_of_pos hq).ne'
  have hG1q : Real.Gamma (1 + q) / (Real.Gamma 1 * Real.Gamma q) = q := by
    rw [add_comm, Real.Gamma_add_one hq.ne', Real.Gamma_one, one_mul,
      mul_div_cancel_right₀ _ hGq_ne]
  rw [hG1q, mul_assoc, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj1_pos : (0 : ℝ) < (j + 1 : ℕ) := by positivity
  have hjq_pos : 0 < ((j + 1 : ℕ) : ℝ) * q := mul_pos hj1_pos hq
  rw [bfwPDFReal_of_pos hα hβ one_pos hjq_pos hx]
  simp only [sub_self, Real.rpow_zero, mul_one]
  have hGjq_ne : Real.Gamma (((j + 1 : ℕ) : ℝ) * q) ≠ 0 := (Real.Gamma_pos_of_pos hjq_pos).ne'
  have hG1jq : Real.Gamma (1 + ((j + 1 : ℕ) : ℝ) * q) /
      (Real.Gamma 1 * Real.Gamma (((j + 1 : ℕ) : ℝ) * q)) = ((j + 1 : ℕ) : ℝ) * q := by
    rw [add_comm, Real.Gamma_add_one hjq_pos.ne', Real.Gamma_one, one_mul,
      mul_div_cancel_right₀ _ hGjq_ne]
  rw [hG1jq]
  have hupow : u ^ j * u = Real.exp (-(((j + 1 : ℕ) : ℝ) * q) * Real.exp (fwExponent α β x)) := by
    dsimp only [u]
    rw [← pow_succ, ← Real.exp_nat_mul]
    congr 1; push_cast; ring
  have hj1_ne : ((j + 1 : ℕ) : ℝ) ≠ 0 := hj1_pos.ne'
  calc (((i + r - 1).choose j : ℝ) * (-1 : ℝ) ^ j * u ^ j) *
          (q * (α + β / x ^ 2) * Real.exp (fwExponent α β x) * u)
      = (((i + r - 1).choose j : ℝ) * (-1 : ℝ) ^ j / ((j + 1 : ℕ) : ℝ)) *
          ((((j + 1 : ℕ) : ℝ) * q) * (α + β / x ^ 2) * Real.exp (fwExponent α β x) *
            (u ^ j * u)) := by
        field_simp [hj1_ne]
    _ = _ := by rw [hupow]

/-- Single-sum expansion of $f_{r:n}(x; \alpha, \beta, 1, q)$ in terms of shifted-second-shape BFW
densities $f_{BFW}(x; \alpha, \beta, 1, (n - r + k + 1)\,q)$, obtained from `\label{29}` by
expanding $F_{BFW}(x; \alpha, \beta, 1, q)^{r-1} = (1 - e^{-q e^{\alpha x - \beta/x}})^{r-1}$. -/
theorem bfwOrderStatPDFReal_p_one_eq_single_sum_bfwPDFReal {α β q : ℝ} {n r : ℕ} {x : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hq : 0 < q) (hr : 1 ≤ r) (hrn : r ≤ n) (hx : 0 < x) :
    bfwOrderStatPDFReal α β 1 q n r x =
      ∑ k ∈ Finset.range r,
        ((-1 : ℝ) ^ k * (n.factorial : ℝ) /
          ((k.factorial : ℝ) * ((r - 1 - k).factorial : ℝ) *
            ((n - r).factorial : ℝ) * ((n - r + k + 1 : ℕ) : ℝ))) *
          bfwPDFReal α β 1 (((n - r + k + 1 : ℕ) : ℝ) * q) x := by
  rw [bfwOrderStatPDFReal_of_pos hα hβ one_pos hq hr hrn hx,
    one_div_beta_nat_orderStat_eq hr hrn]
  have hF0 : 0 ≤ fwCDF α β x := fwCDF_nonneg α β x
  have hF1 : fwCDF α β x ≤ 1 := fwCDF_le_one α β x
  have h1mF : 1 - fwCDF α β x = Real.exp (-Real.exp (fwExponent α β x)) := by
    rw [fwCDF_of_pos hα hβ hx]; ring
  have hcdf : bfwCDF α β 1 q x = 1 - Real.exp (-q * Real.exp (fwExponent α β x)) := by
    rw [bfwCDF_of_pos hα hβ one_pos hq hx,
      TauCeti.regularizedIncompleteBeta_one_left hq hF0 hF1, h1mF, ← Real.exp_mul]
    congr 2; ring
  set u := Real.exp (-q * Real.exp (fwExponent α β x))
  have hr1 : r - 1 + 1 = r := by omega
  have hbinom : (1 - u) ^ (r - 1) =
      ∑ k ∈ Finset.range r, ((r - 1).choose k : ℝ) * (-1 : ℝ) ^ k * u ^ k := by
    have hb := add_pow (-u) (1 : ℝ) (r - 1)
    rw [show -u + 1 = 1 - u by ring, hr1] at hb
    rw [hb]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow]; ring
  have h1mu : 1 - (1 - u) = u := by ring
  rw [hcdf, h1mu, hbinom, bfwPDFReal_of_pos hα hβ one_pos hq hx]
  simp only [sub_self, Real.rpow_zero, mul_one]
  have hGq_ne : Real.Gamma q ≠ 0 := (Real.Gamma_pos_of_pos hq).ne'
  have hG1q : Real.Gamma (1 + q) / (Real.Gamma 1 * Real.Gamma q) = q := by
    rw [add_comm, Real.Gamma_add_one hq.ne', Real.Gamma_one, one_mul,
      mul_div_cancel_right₀ _ hGq_ne]
  rw [hG1q, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_lt : k < r := Finset.mem_range.mp hk
  have hk_le : k ≤ r - 1 := by omega
  have hchoose : ((r - 1).choose k : ℝ) =
      ((r - 1).factorial : ℝ) / ((k.factorial : ℝ) * ((r - 1 - k).factorial : ℝ)) := by
    rw [Nat.choose_eq_factorial_div_factorial hk_le,
      Nat.cast_div (Nat.factorial_mul_factorial_dvd_factorial hk_le) (by positivity), Nat.cast_mul]
  have hm_pos : (0 : ℝ) < (n - r + k + 1 : ℕ) := by positivity
  have hmq_pos : 0 < ((n - r + k + 1 : ℕ) : ℝ) * q := mul_pos hm_pos hq
  rw [bfwPDFReal_of_pos hα hβ one_pos hmq_pos hx]
  simp only [sub_self, Real.rpow_zero, mul_one]
  have hGmq_ne : Real.Gamma (((n - r + k + 1 : ℕ) : ℝ) * q) ≠ 0 :=
    (Real.Gamma_pos_of_pos hmq_pos).ne'
  have hG1mq : Real.Gamma (1 + ((n - r + k + 1 : ℕ) : ℝ) * q) /
      (Real.Gamma 1 * Real.Gamma (((n - r + k + 1 : ℕ) : ℝ) * q)) =
      ((n - r + k + 1 : ℕ) : ℝ) * q := by
    rw [add_comm, Real.Gamma_add_one hmq_pos.ne', Real.Gamma_one, one_mul,
      mul_div_cancel_right₀ _ hGmq_ne]
  rw [hG1mq, hchoose]
  have hupow : u ^ k * u ^ (n - r) * u =
      Real.exp (-(((n - r + k + 1 : ℕ) : ℝ) * q) * Real.exp (fwExponent α β x)) := by
    dsimp only [u]
    rw [← pow_add, ← pow_succ, ← Real.exp_nat_mul]
    congr 1; push_cast; ring
  have hfr1 : ((r - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfnr : ((n - r).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfrk : ((r - 1 - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hm_ne : ((n - r + k + 1 : ℕ) : ℝ) ≠ 0 := hm_pos.ne'
  calc ((n.factorial : ℝ) / (((r - 1).factorial : ℝ) * ((n - r).factorial : ℝ))) *
          ((((r - 1).factorial : ℝ) / ((k.factorial : ℝ) * ((r - 1 - k).factorial : ℝ))) *
            (-1 : ℝ) ^ k * u ^ k) * u ^ (n - r) *
          (q * (α + β / x ^ 2) * Real.exp (fwExponent α β x) * u)
      = ((-1 : ℝ) ^ k * (n.factorial : ℝ) /
          ((k.factorial : ℝ) * ((r - 1 - k).factorial : ℝ) *
            ((n - r).factorial : ℝ) * ((n - r + k + 1 : ℕ) : ℝ))) *
          ((((n - r + k + 1 : ℕ) : ℝ) * q) * (α + β / x ^ 2) * Real.exp (fwExponent α β x) *
            (u ^ k * u ^ (n - r) * u)) := by
        field_simp [hfr1, hfnr, hfk, hfrk, hm_ne]
    _ = _ := by rw [hupow]

/-- General finite weighted-mixture representation of $f_{r:n}(x; \alpha, \beta, p, q)$ for
arbitrary real $\alpha, \beta, p, x > 0$ and positive integer second shape $q \ge 1$ (Section 5,
line 468): substituting the finite-sum representation of $F_{BFW}$ (`\label{14}`) and $f_{BFW}$
(`\label{15}`) into `\label{32}` expresses $f_{r:n}$ as a finite linear combination of BFW densities
$f_{BFW}\bigl(x; \alpha, \beta, (i + r)\,p + \sum_t j_t, q\bigr)$ with shifted first shape
parameter. -/
theorem bfwOrderStatPDFReal_nat_eq_sum_bfwPDFReal {α β p : ℝ} {q n r : ℕ} {x : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) (hq : 1 ≤ q) (hr : 1 ≤ r) (hrn : r ≤ n) (hx : 0 < x) :
    bfwOrderStatPDFReal α β p q n r x =
      ∑ i ∈ Finset.range (n - r + 1),
        ((-1 : ℝ) ^ i * (n.factorial : ℝ) /
          ((i.factorial : ℝ) * ((r - 1).factorial : ℝ) * ((n - r - i).factorial : ℝ))) *
          ∑ j : Fin (i + r - 1) → Fin q,
            ((Real.Gamma (p + q) / Real.Gamma p) ^ (i + r - 1) *
              (∏ t : Fin (i + r - 1),
                (-1 : ℝ) ^ (j t : ℕ) /
                  (((j t : ℕ).factorial : ℝ) * (p + (j t : ℕ)) *
                    Real.Gamma ((q : ℝ) - (j t : ℕ)))) *
              (Real.Gamma ((((i + r : ℕ) : ℝ) * p + ∑ t : Fin (i + r - 1), ((j t : ℕ) : ℝ))) /
                Real.Gamma p) *
              (Real.Gamma (p + q) /
                Real.Gamma ((((i + r : ℕ) : ℝ) * p + ∑ t : Fin (i + r - 1), ((j t : ℕ) : ℝ)) +
                  q))) *
              bfwPDFReal α β
                (((i + r : ℕ) : ℝ) * p + ∑ t : Fin (i + r - 1), ((j t : ℕ) : ℝ)) q x := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  rw [bfwOrderStatPDFReal_eq_sum_factorial hα hβ hp hq_pos hr hrn hx]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_assoc, bfwCDF_nat_eq_sum hα hβ hp hq hx, mul_pow]
  have hsum_fin : (∑ k ∈ Finset.range q, betaGenSeriesTerm (fwCDF α β x) p q k) =
      ∑ k : Fin q, betaGenSeriesTerm (fwCDF α β x) p q (k : ℕ) :=
    (Fin.sum_univ_eq_sum_range (fun k ↦ betaGenSeriesTerm (fwCDF α β x) p q k) q).symm
  rw [hsum_fin, Fintype.sum_pow, Finset.mul_sum, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  set S : ℝ := ∑ t : Fin (i + r - 1), ((j t : ℕ) : ℝ)
  set P_new : ℝ := ((i + r : ℕ) : ℝ) * p + S
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hir_pos : (0 : ℝ) < (i + r : ℕ) := Nat.cast_pos.mpr (by omega)
  have hP_pos : 0 < P_new := add_pos_of_pos_of_nonneg (mul_pos hir_pos hp) hS_nn
  have hF_pos : 0 < fwCDF α β x := (fwCDF_mem_Ioo hα hβ hx).1
  have hprod_term : (∏ t : Fin (i + r - 1), betaGenSeriesTerm (fwCDF α β x) p q (j t : ℕ)) =
      (∏ t : Fin (i + r - 1),
        (-1 : ℝ) ^ (j t : ℕ) /
          (((j t : ℕ).factorial : ℝ) * (p + (j t : ℕ)) * Real.Gamma ((q : ℝ) - (j t : ℕ)))) *
        (fwCDF α β x) ^ (((i + r - 1 : ℕ) : ℝ) * p + S) := by
    have hsplit : (∏ t : Fin (i + r - 1), betaGenSeriesTerm (fwCDF α β x) p q (j t : ℕ)) =
        (∏ t : Fin (i + r - 1),
          (-1 : ℝ) ^ (j t : ℕ) /
            (((j t : ℕ).factorial : ℝ) * (p + (j t : ℕ)) * Real.Gamma ((q : ℝ) - (j t : ℕ)))) *
          ∏ t : Fin (i + r - 1), (fwCDF α β x) ^ (p + ((j t : ℕ) : ℝ)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun t _ ↦ ?_
      rw [betaGenSeriesTerm_def]; ring
    rw [hsplit]
    congr 1
    have hrpow_sum : (∏ t : Fin (i + r - 1), (fwCDF α β x) ^ (p + ((j t : ℕ) : ℝ))) =
        (fwCDF α β x) ^ (∑ t : Fin (i + r - 1), (p + ((j t : ℕ) : ℝ))) :=
      (Real.rpow_sum_of_pos hF_pos _ Finset.univ).symm
    rw [hrpow_sum]
    congr 1
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hprod_term, bfwPDFReal_of_pos hα hβ hp hq_pos hx, bfwPDFReal_of_pos hα hβ hP_pos hq_pos hx]
  have hfw_eq : 1 - Real.exp (-Real.exp (fwExponent α β x)) = fwCDF α β x :=
    (fwCDF_of_pos hα hβ hx).symm
  rw [hfw_eq]
  have hrpow_combine : (fwCDF α β x) ^ (((i + r - 1 : ℕ) : ℝ) * p + S) * (fwCDF α β x) ^ (p - 1) =
      (fwCDF α β x) ^ (P_new - 1) := by
    rw [← Real.rpow_add hF_pos]
    congr 1
    have hsub : ((i + r - 1 : ℕ) : ℝ) = ((i + r : ℕ) : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ i + r), Nat.cast_one]
    dsimp only [P_new]; rw [hsub]; ring
  have hGp_ne : Real.Gamma p ≠ 0 := (Real.Gamma_pos_of_pos hp).ne'
  have hGq_ne : Real.Gamma (q : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos hq_pos).ne'
  have hGP_ne : Real.Gamma P_new ≠ 0 := (Real.Gamma_pos_of_pos hP_pos).ne'
  have hGPq_ne : Real.Gamma (P_new + (q : ℝ)) ≠ 0 :=
    (Real.Gamma_pos_of_pos (add_pos hP_pos hq_pos)).ne'
  have hG_cancel : Real.Gamma (p + (q : ℝ)) / (Real.Gamma p * Real.Gamma (q : ℝ)) =
      (Real.Gamma P_new / Real.Gamma p) *
        (Real.Gamma (p + (q : ℝ)) / Real.Gamma (P_new + (q : ℝ))) *
        (Real.Gamma (P_new + (q : ℝ)) / (Real.Gamma P_new * Real.Gamma (q : ℝ))) := by
    field_simp [hGp_ne, hGq_ne, hGP_ne, hGPq_ne]
  rw [hG_cancel]
  set C1 := (Real.Gamma (p + (q : ℝ)) / Real.Gamma p) ^ (i + r - 1)
  set C2 := ∏ t : Fin (i + r - 1),
    (-1 : ℝ) ^ (j t : ℕ) /
      (((j t : ℕ).factorial : ℝ) * (p + (j t : ℕ)) * Real.Gamma ((q : ℝ) - (j t : ℕ)))
  set C3 := (Real.Gamma P_new / Real.Gamma p) *
    (Real.Gamma (p + (q : ℝ)) / Real.Gamma (P_new + (q : ℝ)))
  set C4 := Real.Gamma (P_new + (q : ℝ)) / (Real.Gamma P_new * Real.Gamma (q : ℝ))
  set A := (α + β / x ^ 2) * Real.exp (fwExponent α β x) *
    Real.exp (-(q : ℝ) * Real.exp (fwExponent α β x))
  calc C1 * (C2 * (fwCDF α β x) ^ (((i + r - 1 : ℕ) : ℝ) * p + S)) *
          (C3 * C4 * (α + β / x ^ 2) * Real.exp (fwExponent α β x) *
            Real.exp (-(q : ℝ) * Real.exp (fwExponent α β x)) * (fwCDF α β x) ^ (p - 1))
      = (C1 * C2 * C3) * (C4 * A *
          ((fwCDF α β x) ^ (((i + r - 1 : ℕ) : ℝ) * p + S) * (fwCDF α β x) ^ (p - 1))) := by
        dsimp only [A]; ring
    _ = (C1 * C2 * C3) * (C4 * A * (fwCDF α β x) ^ (P_new - 1)) := by rw [hrpow_combine]
    _ = _ := by dsimp only [C1, C2, C3, C4, A, P_new, S]; ring

end Papers.arxiv_1703_05757
