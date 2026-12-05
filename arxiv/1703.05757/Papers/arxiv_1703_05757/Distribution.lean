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

public import PaperLib.Statistics.Survival.Defs
public import Papers.arxiv_1703_05757.BetaGeneralized
public import Papers.arxiv_1703_05757.FlexibleWeibull

import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Beta.Cdf

/-!
# The Four-Parameter Beta Flexible Weibull (BFW) Distribution and Reliability

Formalization of Section 2 (Equations `(14)`–`(19)`) of `arXiv:1703.05757v1`: the four-parameter
Beta Flexible Weibull (BFW) distribution (`bfwCDF`, `bfwPDFReal`, `bfwPDF`, `bfwMeasure`), its
quantile pushforward from `ProbabilityTheory.betaMeasure`, series and finite-sum representations,
and reliability functions (`bfwSurvival`, `bfwHazard`, `bfwReversedHazard`, `bfwCumHazard`).

## Main declarations

* Beta Flexible Weibull distribution and reliability (`bfwCDF`, `bfwPDFReal`, `bfwPDF`,
  `bfwMeasure`, `bfwSurvival`, `bfwHazard`, `bfwReversedHazard`, `bfwCumHazard`):
  `Papers.«arxiv-1703.05757».bfwCDF_eq_betaGenCDF`,
  `Papers.«arxiv-1703.05757».bfwPDFReal_eq_betaGenPDF`,
  `Papers.«arxiv-1703.05757».bfwCDF_one_one`,
  `Papers.«arxiv-1703.05757».bfwPDFReal_one_one`,
  `Papers.«arxiv-1703.05757».bfwMeasure_one_one`,
  `Papers.«arxiv-1703.05757».hasDerivAt_bfwCDF`,
  `Papers.«arxiv-1703.05757».bfwCDF_mem_Ioo`,
  `Papers.«arxiv-1703.05757».strictMonoOn_bfwCDF`,
  `Papers.«arxiv-1703.05757».continuous_bfwCDF`,
  `Papers.«arxiv-1703.05757».tendsto_bfwCDF_atTop`,
  `Papers.«arxiv-1703.05757».integral_bfwPDFReal_Ioi`,
  `Papers.«arxiv-1703.05757».lintegral_bfwPDF_eq_one`,
  `Papers.«arxiv-1703.05757».isProbabilityMeasure_bfwMeasure`,
  `Papers.«arxiv-1703.05757».isProbabilityMeasure_bfwMeasure_iff`,
  `Papers.«arxiv-1703.05757».cdf_bfwMeasure_eq`,
  `Papers.«arxiv-1703.05757».ae_pos_bfwMeasure`,
  `Papers.«arxiv-1703.05757».integrable_bfwMeasure_iff`,
  `Papers.«arxiv-1703.05757».integral_bfwMeasure_eq`,
  `Papers.«arxiv-1703.05757».hasPDF_bfwMeasure`,
  `Papers.«arxiv-1703.05757».map_fwQuantile_betaMeasure`,
  `Papers.«arxiv-1703.05757».hasSum_bfwCDF_series`,
  `Papers.«arxiv-1703.05757».bfwCDF_nat_eq_sum`,
  `Papers.«arxiv-1703.05757».bfwCDF_ne_truncated_series`,
  `Papers.«arxiv-1703.05757».bfwSurvival_eq_survivalFun`,
  `Papers.«arxiv-1703.05757».bfwSurvival_pos`,
  `Papers.«arxiv-1703.05757».bfwSurvival_nat_eq_one_sub_sum`,
  `Papers.«arxiv-1703.05757».bfwHazard_pos`,
  `Papers.«arxiv-1703.05757».bfwReversedHazard_pos`,
  `Papers.«arxiv-1703.05757».hasDerivAt_log_bfwCDF`,
  `Papers.«arxiv-1703.05757».bfwCumHazard_eq_neg_log_bfwSurvival`,
  `Papers.«arxiv-1703.05757».bfwCumHazard_eq_cumHazardFun`,
  `Papers.«arxiv-1703.05757».hasDerivAt_bfwCumHazard`.

## Source correspondence

Cited from `BFWED.tex` (`arXiv:1703.05757v1`):
* `\label{14}`–`\label{19}` (BFW CDF, PDF, survival, hazard, reversed hazard, cumulative hazard,
  Section 2, lines 167–200): `bfwCDF`, `bfwPDFReal`, `bfwPDF`, `bfwMeasure`, `cdf_bfwMeasure_eq`,
  `map_fwQuantile_betaMeasure`, `hasSum_bfwCDF_series`, `bfwCDF_nat_eq_sum`, `bfwSurvival`,
  `bfwHazard`, `bfwReversedHazard`, `bfwCumHazard`.
-/

public section

noncomputable section

namespace Papers.arxiv_1703_05757

open Filter Function MeasureTheory Polynomial ProbabilityTheory Set
open scoped ENNReal Nat Topology

/-- Cumulative distribution function of the four-parameter Beta Flexible Weibull distribution. -/
def bfwCDF (α β p q x : ℝ) : ℝ :=
  if 0 < α ∧ 0 < β ∧ 0 < p ∧ 0 < q ∧ 0 < x then
    TauCeti.regularizedIncompleteBeta p q (fwCDF α β x)
  else 0

/-- Definitional expansion of `bfwCDF`. -/
theorem bfwCDF_def (α β p q x : ℝ) :
    bfwCDF α β p q x =
      if 0 < α ∧ 0 < β ∧ 0 < p ∧ 0 < q ∧ 0 < x then
        TauCeti.regularizedIncompleteBeta p q (fwCDF α β x)
      else 0 := by rfl

@[simp, grind =] theorem bfwCDF_of_pos {α β p q x : ℝ} (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p)
    (hq : 0 < q) (hx : 0 < x) :
    bfwCDF α β p q x = TauCeti.regularizedIncompleteBeta p q (fwCDF α β x) := by
  simp [bfwCDF_def, hα, hβ, hp, hq, hx]

@[simp, grind =] theorem bfwCDF_of_nonpos {α β p q x : ℝ} (hx : x ≤ 0) : bfwCDF α β p q x = 0 := by
  simp [bfwCDF_def, not_lt.mpr hx]

private lemma bfwCDF_of_not_valid {α β p q : ℝ} (h : ¬(0 < α ∧ 0 < β ∧ 0 < p ∧ 0 < q)) (x : ℝ) :
    bfwCDF α β p q x = 0 := by
  rw [bfwCDF_def, ite_eq_right_iff]; exact fun hx ↦ (h ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1⟩).elim

/-- Real-valued probability density function of the four-parameter BFW distribution. -/
def bfwPDFReal (α β p q x : ℝ) : ℝ :=
  if 0 < α ∧ 0 < β ∧ 0 < p ∧ 0 < q ∧ 0 < x then
    (Real.Gamma (p + q) / (Real.Gamma p * Real.Gamma q)) *
      (α + β / x ^ 2) * Real.exp (fwExponent α β x) *
      Real.exp (-q * Real.exp (fwExponent α β x)) *
      (1 - Real.exp (-Real.exp (fwExponent α β x))) ^ (p - 1)
  else 0

/-- Definitional expansion of `bfwPDFReal`. -/
theorem bfwPDFReal_def (α β p q x : ℝ) :
    bfwPDFReal α β p q x =
      if 0 < α ∧ 0 < β ∧ 0 < p ∧ 0 < q ∧ 0 < x then
        (Real.Gamma (p + q) / (Real.Gamma p * Real.Gamma q)) *
          (α + β / x ^ 2) * Real.exp (fwExponent α β x) *
          Real.exp (-q * Real.exp (fwExponent α β x)) *
          (1 - Real.exp (-Real.exp (fwExponent α β x))) ^ (p - 1)
      else 0 := by rfl

@[simp, grind =] theorem bfwPDFReal_of_pos {α β p q x : ℝ} (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p)
    (hq : 0 < q) (hx : 0 < x) :
    bfwPDFReal α β p q x =
      (Real.Gamma (p + q) / (Real.Gamma p * Real.Gamma q)) *
        (α + β / x ^ 2) * Real.exp (fwExponent α β x) *
        Real.exp (-q * Real.exp (fwExponent α β x)) *
        (1 - Real.exp (-Real.exp (fwExponent α β x))) ^ (p - 1) := by
  simp [bfwPDFReal_def, hα, hβ, hp, hq, hx]

@[simp, grind =] theorem bfwPDFReal_of_nonpos {α β p q x : ℝ} (hx : x ≤ 0) :
    bfwPDFReal α β p q x = 0 := by simp [bfwPDFReal_def, not_lt.mpr hx]

private lemma bfwPDFReal_of_not_valid {α β p q : ℝ} (h : ¬(0 < α ∧ 0 < β ∧ 0 < p ∧ 0 < q))
    (x : ℝ) : bfwPDFReal α β p q x = 0 := by
  rw [bfwPDFReal_def, ite_eq_right_iff]
  exact fun hx ↦ (h ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1⟩).elim

/-- Strict positivity of `bfwPDFReal α β p q x` on $(0, \infty)$ for $\alpha, \beta, p, q > 0$. -/
theorem bfwPDFReal_pos {α β p q x : ℝ} (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) (hq : 0 < q)
    (hx : 0 < x) : 0 < bfwPDFReal α β p q x := by
  rw [bfwPDFReal_of_pos hα hβ hp hq hx]
  have hGp := Real.Gamma_pos_of_pos hp
  have hGq := Real.Gamma_pos_of_pos hq
  have hGpq := Real.Gamma_pos_of_pos (add_pos hp hq)
  have hbase : 0 < 1 - Real.exp (-Real.exp (fwExponent α β x)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (Real.exp_pos _)))
  positivity

/-- Nonnegativity of `bfwPDFReal` for all real parameters and arguments. -/
theorem bfwPDFReal_nonneg (α β p q x : ℝ) : 0 ≤ bfwPDFReal α β p q x := by
  rw [bfwPDFReal_def]; split_ifs with h
  · exact (bfwPDFReal_pos h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2).le.trans_eq
      (bfwPDFReal_of_pos h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2)
  · exact le_rfl

/-- Borel measurability of `bfwPDFReal α β p q`. -/
@[fun_prop] theorem measurable_bfwPDFReal (α β p q : ℝ) : Measurable (bfwPDFReal α β p q) := by
  rw [funext (bfwPDFReal_def α β p q)]
  exact Measurable.ite (by measurability) (by fun_prop) measurable_const

/-- Continuity of `bfwPDFReal α β p q` on $(0, \infty)$. -/
theorem continuousOn_bfwPDFReal (α β p q : ℝ) : ContinuousOn (bfwPDFReal α β p q) (Ioi 0) := by
  by_cases h : 0 < α ∧ 0 < β ∧ 0 < p ∧ 0 < q
  · rcases h with ⟨hα, hβ, hp, hq⟩
    refine ContinuousOn.congr ?_ (fun x hx ↦ bfwPDFReal_of_pos hα hβ hp hq hx)
    intro x (hx : 0 < x)
    have hexp : ContinuousAt (fwExponent α β) x := (hasDerivAt_fwExponent hx.ne').continuousAt
    have he1 : ContinuousAt (fun y ↦ Real.exp (fwExponent α β y)) x :=
      Real.continuous_exp.continuousAt.comp hexp
    have he2 : ContinuousAt (fun y ↦ Real.exp (-q * Real.exp (fwExponent α β y))) x :=
      Real.continuous_exp.continuousAt.comp (continuousAt_const.mul he1)
    have h1m : 1 - Real.exp (-Real.exp (fwExponent α β x)) ≠ 0 :=
      (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (Real.exp_pos _)))).ne'
    have hbase : ContinuousAt
        (fun y ↦ (1 - Real.exp (-Real.exp (fwExponent α β y))) ^ (p - 1)) x :=
      (continuousAt_const.sub (Real.continuous_exp.continuousAt.comp he1.neg)).rpow_const
        (Or.inl h1m)
    have hdiv : ContinuousAt (fun y : ℝ ↦ α + β / y ^ 2) x :=
      continuousAt_const.add
        (continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 hx.ne'))
    exact ((((continuousAt_const.mul hdiv).mul he1).mul he2).mul hbase).continuousWithinAt
  · rw [funext (bfwPDFReal_of_not_valid h)]; exact continuousOn_const

/-- Extended-nonnegative-real density of the Beta Flexible Weibull distribution. -/
def bfwPDF (α β p q x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (bfwPDFReal α β p q x)

/-- Definitional expansion of `bfwPDF`. -/
theorem bfwPDF_def (α β p q x : ℝ) :
    bfwPDF α β p q x = ENNReal.ofReal (bfwPDFReal α β p q x) := by rfl

@[simp, grind =] theorem bfwPDF_of_pos {α β p q x : ℝ} (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p)
    (hq : 0 < q) (hx : 0 < x) :
    bfwPDF α β p q x = ENNReal.ofReal ((Real.Gamma (p + q) / (Real.Gamma p * Real.Gamma q)) *
      (α + β / x ^ 2) * Real.exp (fwExponent α β x) * Real.exp (-q * Real.exp (fwExponent α β x)) *
      (1 - Real.exp (-Real.exp (fwExponent α β x))) ^ (p - 1)) := by
  rw [bfwPDF_def, bfwPDFReal_of_pos hα hβ hp hq hx]

@[simp, grind =] theorem bfwPDF_of_nonpos {α β p q x : ℝ} (hx : x ≤ 0) : bfwPDF α β p q x = 0 := by
  rw [bfwPDF_def, bfwPDFReal_of_nonpos hx, ENNReal.ofReal_zero]

@[simp, grind =] theorem toReal_bfwPDF (α β p q x : ℝ) :
    (bfwPDF α β p q x).toReal = bfwPDFReal α β p q x :=
  ENNReal.toReal_ofReal (bfwPDFReal_nonneg α β p q x)

/-- Borel measurability of `bfwPDF α β p q`. -/
@[fun_prop] theorem measurable_bfwPDF (α β p q : ℝ) : Measurable (bfwPDF α β p q) :=
  (measurable_bfwPDFReal α β p q).ennreal_ofReal

/-- Probability measure of the four-parameter Beta Flexible Weibull distribution on $\mathbb{R}$. -/
def bfwMeasure (α β p q : ℝ) : Measure ℝ := volume.withDensity (bfwPDF α β p q)

/-- Definitional expansion of `bfwMeasure`. -/
theorem bfwMeasure_def (α β p q : ℝ) :
    bfwMeasure α β p q = volume.withDensity (bfwPDF α β p q) := by rfl

@[simp] theorem bfwMeasure_of_not_valid {α β p q : ℝ} (h : ¬(0 < α ∧ 0 < β ∧ 0 < p ∧ 0 < q)) :
    bfwMeasure α β p q = 0 := by
  have hpdf : bfwPDF α β p q = 0 := by
    ext x; rw [bfwPDF_def, bfwPDFReal_of_not_valid h, ENNReal.ofReal_zero, Pi.zero_apply]
  rw [bfwMeasure_def, hpdf, withDensity_zero]

/-- For $\alpha, \beta, p, q > 0$, `bfwCDF` equals `betaGenCDF (fwCDF α β) p q` on $\mathbb{R}$. -/
theorem bfwCDF_eq_betaGenCDF {α β p q : ℝ} (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) (hq : 0 < q)
    (x : ℝ) : bfwCDF α β p q x = betaGenCDF (fwCDF α β) p q x := by
  rcases le_or_gt x 0 with hx | hx
  · rw [bfwCDF_of_nonpos hx, betaGenCDF_def, fwCDF_of_nonpos hx,
      TauCeti.regularizedIncompleteBeta_eq_zero_of_nonpos hp.ne' q le_rfl]
  · rw [bfwCDF_of_pos hα hβ hp hq hx, betaGenCDF_def]

/-- For $\alpha, \beta, p, q > 0$, `bfwPDFReal` agrees with `betaGenPDF` on all of $\mathbb{R}$. -/
theorem bfwPDFReal_eq_betaGenPDF {α β p q : ℝ} (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) (hq : 0 < q)
    (x : ℝ) : bfwPDFReal α β p q x = betaGenPDF (fwCDF α β) (fwPDFReal α β) p q x := by
  rcases le_or_gt x 0 with hx | hx
  · rw [bfwPDFReal_of_nonpos hx, betaGenPDF_of_f_eq_zero (fwPDFReal_of_nonpos hx)]
  · rw [bfwPDFReal_of_pos hα hβ hp hq hx, betaGenPDF_def, fwPDFReal_of_pos hα hβ hx,
      fwCDF_of_pos hα hβ hx, ProbabilityTheory.beta]
    have h1m : 1 - (1 - Real.exp (-Real.exp (fwExponent α β x))) =
        Real.exp (-Real.exp (fwExponent α β x)) := by ring
    rw [h1m, ← Real.exp_mul]
    have hexp_prod : Real.exp (-Real.exp (fwExponent α β x)) *
        Real.exp (-Real.exp (fwExponent α β x) * (q - 1)) =
        Real.exp (-q * Real.exp (fwExponent α β x)) := by rw [← Real.exp_add]; congr 1; ring
    have hGp := (Real.Gamma_pos_of_pos hp).ne'
    have hGq := (Real.Gamma_pos_of_pos hq).ne'
    have hGpq := (Real.Gamma_pos_of_pos (add_pos hp hq)).ne'
    have hdiv : ((α + β / x ^ 2) * Real.exp (fwExponent α β x) *
        Real.exp (-Real.exp (fwExponent α β x))) /
        (Real.Gamma p * Real.Gamma q / Real.Gamma (p + q)) =
        (Real.Gamma (p + q) / (Real.Gamma p * Real.Gamma q)) *
          (α + β / x ^ 2) * Real.exp (fwExponent α β x) *
          Real.exp (-Real.exp (fwExponent α β x)) := by field_simp [hGp, hGq, hGpq]
    rw [hdiv]
    linear_combination (Real.Gamma (p + q) / (Real.Gamma p * Real.Gamma q)) *
      (α + β / x ^ 2) * Real.exp (fwExponent α β x) *
      (1 - Real.exp (-Real.exp (fwExponent α β x))) ^ (p - 1) * hexp_prod.symm

@[simp] theorem bfwCDF_one_one (α β x : ℝ) : bfwCDF α β 1 1 x = fwCDF α β x := by
  by_cases h : 0 < α ∧ 0 < β ∧ 0 < x
  · rw [bfwCDF_of_pos h.1 h.2.1 one_pos one_pos h.2.2,
      TauCeti.regularizedIncompleteBeta_one_right one_pos (fwCDF_nonneg α β x) (fwCDF_le_one α β x),
      Real.rpow_one]
  · rw [bfwCDF_def, fwCDF_def]; split_ifs <;> simp_all

@[simp] theorem bfwPDFReal_one_one (α β x : ℝ) : bfwPDFReal α β 1 1 x = fwPDFReal α β x := by
  by_cases h : 0 < α ∧ 0 < β ∧ 0 < x
  · rw [bfwPDFReal_of_pos h.1 h.2.1 one_pos one_pos h.2.2, fwPDFReal_of_pos h.1 h.2.1 h.2.2]
    have hG2 : Real.Gamma (1 + 1 : ℝ) = 1 := by
      rw [Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
    rw [hG2, Real.Gamma_one]; norm_num
  · rw [bfwPDFReal_def, fwPDFReal_def]; split_ifs <;> simp_all

@[simp] theorem bfwPDF_one_one (α β x : ℝ) : bfwPDF α β 1 1 x = fwPDF α β x := by
  rw [bfwPDF_def, fwPDF_def, bfwPDFReal_one_one]

@[simp] theorem bfwMeasure_one_one (α β : ℝ) : bfwMeasure α β 1 1 = fwMeasure α β := by
  rw [bfwMeasure_def, fwMeasure_def, funext (bfwPDF_one_one α β)]

/-- On $(0, \infty)$, `bfwCDF α β p q` has derivative `bfwPDFReal α β p q x` for
$\alpha, \beta, p, q > 0$. -/
theorem hasDerivAt_bfwCDF {α β p q x : ℝ} (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) (hq : 0 < q)
    (hx : 0 < x) : HasDerivAt (bfwCDF α β p q) (bfwPDFReal α β p q x) x := by
  rw [funext (bfwCDF_eq_betaGenCDF hα hβ hp hq), bfwPDFReal_eq_betaGenPDF hα hβ hp hq x]
  exact hasDerivAt_betaGenCDF hp hq (fwCDF_mem_Ioo hα hβ hx) (hasDerivAt_fwCDF hα hβ hx)

/-- For $\alpha, \beta, p, q, x > 0$, `bfwCDF α β p q x` lies strictly in $(0, 1)$. -/
theorem bfwCDF_mem_Ioo {α β p q x : ℝ} (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) (hq : 0 < q)
    (hx : 0 < x) : bfwCDF α β p q x ∈ Ioo 0 1 := by
  rw [bfwCDF_of_pos hα hβ hp hq hx]
  have hf := fwCDF_mem_Ioo hα hβ hx
  exact ⟨(TauCeti.regularizedIncompleteBeta_pos_iff hp hq).mpr hf.1,
    (TauCeti.regularizedIncompleteBeta_lt_one_iff hp hq).mpr hf.2⟩

/-- Strict monotonicity of `bfwCDF α β p q` on $(0, \infty)$ for $\alpha, \beta, p, q > 0$. -/
theorem strictMonoOn_bfwCDF {α β p q : ℝ} (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) (hq : 0 < q) :
    StrictMonoOn (bfwCDF α β p q) (Ioi 0) := by
  intro x hx y hy hxy
  rw [bfwCDF_of_pos hα hβ hp hq hx, bfwCDF_of_pos hα hβ hp hq hy]
  exact TauCeti.strictMonoOn_regularizedIncompleteBeta hp hq
    ⟨fwCDF_nonneg α β x, fwCDF_le_one α β x⟩ ⟨fwCDF_nonneg α β y, fwCDF_le_one α β y⟩
    (strictMonoOn_fwCDF hα hβ hx hy hxy)

/-- Continuity of `bfwCDF α β p q` on all of $\mathbb{R}$ for every choice of parameters. -/
theorem continuous_bfwCDF (α β p q : ℝ) : Continuous (bfwCDF α β p q) := by
  by_cases h : 0 < α ∧ 0 < β ∧ 0 < p ∧ 0 < q
  · rcases h with ⟨hα, hβ, hp, hq⟩
    rw [funext (bfwCDF_eq_betaGenCDF hα hβ hp hq), funext (betaGenCDF_def (fwCDF α β) p q)]
    exact (TauCeti.continuous_regularizedIncompleteBeta hp.ne' q).comp (continuous_fwCDF α β)
  · rw [funext (bfwCDF_of_not_valid h)]; exact continuous_const

/-- As $x \to +\infty$, `bfwCDF α β p q x` tends to `1` for $\alpha, \beta, p, q > 0$. -/
theorem tendsto_bfwCDF_atTop {α β p q : ℝ} (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) (hq : 0 < q) :
    Tendsto (bfwCDF α β p q) atTop (𝓝 1) := by
  rw [funext (bfwCDF_eq_betaGenCDF hα hβ hp hq), funext (betaGenCDF_def (fwCDF α β) p q),
    ← TauCeti.regularizedIncompleteBeta_eq_one_of_one_le hp.le hq le_rfl]
  exact ((TauCeti.continuous_regularizedIncompleteBeta hp.ne' q).tendsto 1).comp
    (tendsto_fwCDF_atTop hα hβ)

/-- For $\alpha, \beta, p, q > 0$, `bfwPDFReal α β p q` integrates to `1` over $(0, \infty)$. -/
theorem integral_bfwPDFReal_Ioi {α β p q : ℝ} (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) (hq : 0 < q) :
    ∫ x in Ioi 0, bfwPDFReal α β p q x = 1 := by
  simpa [bfwCDF_of_nonpos le_rfl] using
    integral_Ioi_of_cdf_primitive le_rfl (continuous_bfwCDF α β p q)
      (tendsto_bfwCDF_atTop hα hβ hp hq) (bfwPDFReal_nonneg α β p q)
      (fun _ hx ↦ hasDerivAt_bfwCDF hα hβ hp hq hx)

/-- Total Lebesgue lintegral of `bfwPDF α β p q` equals `1` for $\alpha, \beta, p, q > 0$. -/
theorem lintegral_bfwPDF_eq_one {α β p q : ℝ} (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) (hq : 0 < q) :
    ∫⁻ x, bfwPDF α β p q x = 1 :=
  lintegral_ofReal_eq_one_of_cdf_primitive (continuous_bfwCDF α β p q) (bfwCDF_of_nonpos le_rfl)
    (tendsto_bfwCDF_atTop hα hβ hp hq) (bfwPDFReal_nonneg α β p q)
    (fun _ hx ↦ bfwPDFReal_of_nonpos hx) (fun _ hx ↦ hasDerivAt_bfwCDF hα hβ hp hq hx)

/-- For $\alpha, \beta, p, q > 0$, `bfwMeasure α β p q` is a probability measure on $\mathbb{R}$. -/
theorem isProbabilityMeasure_bfwMeasure {α β p q : ℝ} (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p)
    (hq : 0 < q) : IsProbabilityMeasure (bfwMeasure α β p q) := ⟨by
  rw [bfwMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_bfwPDF_eq_one hα hβ hp hq]⟩

/-- `bfwMeasure α β p q` is a probability measure if and only if $\alpha, \beta, p, q > 0$. -/
@[simp]
theorem isProbabilityMeasure_bfwMeasure_iff {α β p q : ℝ} :
    IsProbabilityMeasure (bfwMeasure α β p q) ↔ 0 < α ∧ 0 < β ∧ 0 < p ∧ 0 < q := by
  refine ⟨fun hp_meas ↦ ?_, fun ⟨hα, hβ, hp, hq⟩ ↦ isProbabilityMeasure_bfwMeasure hα hβ hp hq⟩
  by_contra h
  rw [bfwMeasure_of_not_valid h] at hp_meas
  exact zero_ne_one (@IsProbabilityMeasure.measure_univ ℝ _ (0 : Measure ℝ) hp_meas)

/-- Closed-form CDF of `bfwMeasure α β p q` across the entire real line for
$\alpha, \beta, p, q > 0$. -/
theorem cdf_bfwMeasure_eq {α β p q : ℝ} (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) (hq : 0 < q)
    (x : ℝ) : cdf (bfwMeasure α β p q) x = bfwCDF α β p q x :=
  cdf_withDensity_eq_of_cdf_primitive (continuous_bfwCDF α β p q)
    (fun _ hx ↦ bfwCDF_of_nonpos hx) (tendsto_bfwCDF_atTop hα hβ hp hq)
    (bfwPDFReal_nonneg α β p q) (fun _ hx ↦ bfwPDFReal_of_nonpos hx)
    (fun _ hx ↦ hasDerivAt_bfwCDF hα hβ hp hq hx) x

@[simp]
theorem bfwMeasure_Iic_zero (α β p q : ℝ) : bfwMeasure α β p q (Iic 0) = 0 :=
  withDensity_Iic_zero_of_nonpos fun _ hx ↦ bfwPDFReal_of_nonpos hx

private lemma bfwMeasure_Iio_zero (α β p q : ℝ) : bfwMeasure α β p q (Iio 0) = 0 :=
  measure_mono_null Iio_subset_Iic_self (bfwMeasure_Iic_zero α β p q)

/-- `bfwMeasure α β p q` is concentrated on $(0, \infty)$ for all parameters. -/
theorem ae_pos_bfwMeasure (α β p q : ℝ) : ∀ᵐ x ∂bfwMeasure α β p q, 0 < x :=
  ae_pos_withDensity_of_nonpos fun _ hx ↦ bfwPDFReal_of_nonpos hx

/-- Integrability against `bfwMeasure α β p q` transfers to Lebesgue integrability on
$(0, \infty)$. -/
theorem integrable_bfwMeasure_iff (α β p q : ℝ) {g : ℝ → ℝ} :
    Integrable g (bfwMeasure α β p q) ↔ IntegrableOn (fun x ↦ g x * bfwPDFReal α β p q x) (Ioi 0) :=
  integrable_withDensity_iff_integrableOn_Ioi (measurable_bfwPDFReal α β p q)
    (bfwPDFReal_nonneg α β p q) (fun _ hx ↦ bfwPDFReal_of_nonpos hx)

/-- Integration against `bfwMeasure α β p q` transfers to Lebesgue integration on $(0, \infty)$. -/
theorem integral_bfwMeasure_eq (α β p q : ℝ) (g : ℝ → ℝ) :
    ∫ x, g x ∂bfwMeasure α β p q = ∫ x in Ioi 0, g x * bfwPDFReal α β p q x :=
  integral_withDensity_eq_setIntegral_Ioi (measurable_bfwPDFReal α β p q)
    (bfwPDFReal_nonneg α β p q) (fun _ hx ↦ bfwPDFReal_of_nonpos hx)

/-- A random variable with law `bfwMeasure α β p q` has a Lebesgue probability density. -/
theorem hasPDF_bfwMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    {α β p q : ℝ} (hX : HasLaw X (bfwMeasure α β p q) P) : HasPDF X P volume :=
  TauCeti.Probability.hasPDF_of_hasLaw_withDensity (measurable_bfwPDF α β p q).aemeasurable hX

/-- Pushing `betaMeasure p q` forward along `fwQuantile α β` yields `bfwMeasure α β p q` for
$\alpha, \beta, p, q > 0$. -/
theorem map_fwQuantile_betaMeasure {α β p q : ℝ} (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p)
    (hq : 0 < q) : (betaMeasure p q).map (fwQuantile α β) = bfwMeasure α β p q := by
  let _ : IsProbabilityMeasure (betaMeasure p q) := isProbabilityMeasureBeta hp hq
  let _ : IsProbabilityMeasure (bfwMeasure α β p q) := isProbabilityMeasure_bfwMeasure hα hβ hp hq
  have hm : AEMeasurable (fwQuantile α β) (betaMeasure p q) :=
    (measurable_fwQuantile α β).aemeasurable
  rw [← Measure.cdf_eq_iff, StieltjesFunction.ext_iff]
  intro x
  rw [Measure.cdf_map _ _ hm, cdf_bfwMeasure_eq hα hβ hp hq]
  have hae := TauCeti.Probability.ae_mem_Ioo_betaMeasure p q
  rcases le_or_gt x 0 with hx | hx
  · rw [bfwCDF_of_nonpos hx, measureReal_def]
    have hnull : betaMeasure p q (fwQuantile α β ⁻¹' Iic x) = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hae] with u hu hmem
      exact not_lt_of_ge (hmem.trans hx) (fwQuantile_pos hα hβ hu)
    rw [hnull, ENNReal.toReal_zero]
  · rw [bfwCDF_of_pos hα hβ hp hq hx, ← TauCeti.Probability.measureReal_Iic_betaMeasure hp hq]
    refine measureReal_congr ?_
    filter_upwards [hae] with u hu
    simp only [mem_preimage, mem_Iic]
    refine ⟨fun hle ↦ ?_, fun hle ↦ ?_⟩
    · have hm_cdf := (strictMonoOn_fwCDF hα hβ).monotoneOn (fwQuantile_pos hα hβ hu) hx hle
      rwa [fwCDF_fwQuantile hα hβ hu] at hm_cdf
    · have hm_q := (strictMonoOn_fwQuantile hα hβ).monotoneOn hu (fwCDF_mem_Ioo hα hβ hx) hle
      rwa [fwQuantile_fwCDF hα hβ hx] at hm_q

/-- Convergent infinite-series representation of `bfwCDF α β p q x` for arbitrary real
$\alpha, \beta, p, q, x > 0$. -/
theorem hasSum_bfwCDF_series {α β p q x : ℝ} (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) (hq : 0 < q)
    (hx : 0 < x) :
    HasSum (fun i ↦ (Real.Gamma (p + q) / Real.Gamma p) * betaGenSeriesTerm (fwCDF α β x) p q i)
      (bfwCDF α β p q x) := by
  rw [bfwCDF_of_pos hα hβ hp hq hx]
  have hf := fwCDF_mem_Ioo hα hβ hx
  exact hasSum_regularizedIncompleteBeta_series hp hq ⟨hf.1.le, hf.2⟩

/-- Exact finite-sum representation of `bfwCDF α β p q x` for positive integer shape $q \ge 1$ and
$\alpha, \beta, p, x > 0$. -/
theorem bfwCDF_nat_eq_sum {α β p x : ℝ} {q : ℕ} (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p)
    (hq : 1 ≤ q) (hx : 0 < x) :
    bfwCDF α β p q x = (Real.Gamma (p + q) / Real.Gamma p) *
      ∑ i ∈ Finset.range q, betaGenSeriesTerm (fwCDF α β x) p q i := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  rw [bfwCDF_of_pos hα hβ hp hq_pos hx]
  exact regularizedIncompleteBeta_nat_eq_sum hp hq ⟨fwCDF_nonneg α β x, fwCDF_le_one α β x⟩

/-- Statement-discrepancy witness for `bfwCDF` at $\alpha = 1, \beta = 1, p = 1, q = 3/2, x = 1$. -/
theorem bfwCDF_ne_truncated_series :
    bfwCDF 1 1 1 (3 / 2) 1 ≠ (Real.Gamma (1 + 3 / 2) / Real.Gamma 1) *
      ∑ i ∈ Finset.range ⌊(3 / 2 : ℝ)⌋₊, betaGenSeriesTerm (fwCDF 1 1 1) 1 (3 / 2) i := by
  have hfw : fwCDF 1 1 1 = 1 - Real.exp (-1) := by
    rw [fwCDF_of_pos one_pos one_pos one_pos, fwExponent_def]; norm_num
  rw [bfwCDF_of_pos one_pos one_pos one_pos (by norm_num) one_pos,
    TauCeti.regularizedIncompleteBeta_one_left (by norm_num) (fwCDF_nonneg 1 1 1)
      (fwCDF_le_one 1 1 1),
    show ⌊(3 / 2 : ℝ)⌋₊ = 1 by rw [Nat.floor_eq_iff (by norm_num)]; norm_num,
    Finset.sum_range_one, betaGenSeriesTerm_def, hfw]
  have hG : Real.Gamma (3 / 2 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hG5 : Real.Gamma (1 + (3 / 2 : ℝ)) = (3 / 2 : ℝ) * Real.Gamma (3 / 2) := by
    rw [add_comm, Real.Gamma_add_one (by norm_num : (3 / 2 : ℝ) ≠ 0)]
  rw [hG5, Real.Gamma_one]
  simp only [sub_sub_cancel, pow_zero, Nat.cast_zero, add_zero, Real.rpow_one, Nat.factorial_zero,
    Nat.cast_one, mul_one, one_mul, sub_zero, div_one]
  set t := Real.exp (-1 / 2)
  have ht_pos : 0 < t := Real.exp_pos _
  have ht_ne : t ≠ 1 := (Real.exp_lt_one_iff.mpr (by norm_num : (-1 / 2 : ℝ) < 0)).ne
  have ht2 : Real.exp (-1) = t ^ 2 := by dsimp [t]; rw [← Real.exp_nat_mul]; norm_num
  have ht3 : Real.exp (-1) ^ (3 / 2 : ℝ) = t ^ 3 := by
    rw [← Real.exp_mul]; dsimp [t]; rw [← Real.exp_nat_mul]; norm_num
  rw [ht3, ht2]
  have hrhs : (3 / 2 : ℝ) * Real.Gamma (3 / 2) * ((1 - t ^ 2) / Real.Gamma (3 / 2)) =
      (3 / 2) * (1 - t ^ 2) := by field_simp [hG]
  rw [hrhs]
  intro heq
  have hfac : -(1 / 2 : ℝ) * (t - 1) ^ 2 * (2 * t + 1) = 0 := by linear_combination heq
  have hpos : 0 < (t - 1) ^ 2 * (2 * t + 1) :=
    mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr ht_ne)) (by positivity)
  linarith

/-- Reliability (survival) function $S_{BFW}(x) = 1 - F_{BFW}(x)$ of the BFW distribution. -/
def bfwSurvival (α β p q x : ℝ) : ℝ := 1 - bfwCDF α β p q x

/-- Definitional expansion of `bfwSurvival`. -/
theorem bfwSurvival_def (α β p q x : ℝ) : bfwSurvival α β p q x = 1 - bfwCDF α β p q x := by rfl

@[simp, grind =] theorem bfwSurvival_of_nonpos {α β p q x : ℝ} (hx : x ≤ 0) :
    bfwSurvival α β p q x = 1 := by rw [bfwSurvival_def, bfwCDF_of_nonpos hx, sub_zero]

/-- Evaluation of `bfwSurvival` on $(0, \infty)$ for $\alpha, \beta, p, q > 0$. -/
@[simp, grind =] theorem bfwSurvival_of_pos {α β p q x : ℝ} (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p)
    (hq : 0 < q) (hx : 0 < x) :
    bfwSurvival α β p q x = 1 - TauCeti.regularizedIncompleteBeta p q (fwCDF α β x) := by
  rw [bfwSurvival_def, bfwCDF_of_pos hα hβ hp hq hx]

/-- For $\alpha, \beta, p, q > 0$, `bfwSurvival` agrees on $\mathbb{R}$ with `survivalFun`. -/
theorem bfwSurvival_eq_survivalFun {α β p q : ℝ} (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p)
    (hq : 0 < q) (x : ℝ) : bfwSurvival α β p q x = survivalFun (bfwMeasure α β p q) x := by
  rw [bfwSurvival_def, survivalFun_def, cdf_bfwMeasure_eq hα hβ hp hq]

/-- For $\alpha, \beta, p, q > 0$, `bfwSurvival α β p q x` is strictly positive on $\mathbb{R}$. -/
theorem bfwSurvival_pos {α β p q : ℝ} (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) (hq : 0 < q)
    (x : ℝ) : 0 < bfwSurvival α β p q x := by
  rcases le_or_gt x 0 with hx | hx
  · rw [bfwSurvival_of_nonpos hx]; exact one_pos
  · rw [bfwSurvival_def]; exact sub_pos.mpr (bfwCDF_mem_Ioo hα hβ hp hq hx).2

/-- Finite-sum formula for `bfwSurvival` when $q \ge 1$ is an integer and $\alpha,\beta,p,x > 0$. -/
theorem bfwSurvival_nat_eq_one_sub_sum {α β p x : ℝ} {q : ℕ} (hα : 0 < α) (hβ : 0 < β)
    (hp : 0 < p) (hq : 1 ≤ q) (hx : 0 < x) :
    bfwSurvival α β p q x = 1 - (Real.Gamma (p + q) / Real.Gamma p) *
      ∑ i ∈ Finset.range q, betaGenSeriesTerm (fwCDF α β x) p q i := by
  rw [bfwSurvival_def, bfwCDF_nat_eq_sum hα hβ hp hq hx]

/-- Failure rate (hazard) function $h_{BFW}(x) = f_{BFW}(x) / S_{BFW}(x)$ of the BFW law. -/
def bfwHazard (α β p q x : ℝ) : ℝ := bfwPDFReal α β p q x / bfwSurvival α β p q x

/-- Definitional expansion of `bfwHazard`. -/
theorem bfwHazard_def (α β p q x : ℝ) :
    bfwHazard α β p q x = bfwPDFReal α β p q x / bfwSurvival α β p q x := by rfl

@[simp, grind =] theorem bfwHazard_of_nonpos {α β p q x : ℝ} (hx : x ≤ 0) :
    bfwHazard α β p q x = 0 := by rw [bfwHazard_def, bfwPDFReal_of_nonpos hx, zero_div]

/-- Strict positivity of `bfwHazard α β p q x` on $(0, \infty)$ for $\alpha, \beta, p, q > 0$. -/
theorem bfwHazard_pos {α β p q x : ℝ} (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) (hq : 0 < q)
    (hx : 0 < x) : 0 < bfwHazard α β p q x :=
  (bfwHazard_def α β p q x).symm ▸ div_pos (bfwPDFReal_pos hα hβ hp hq hx)
    (bfwSurvival_pos hα hβ hp hq x)

/-- Reversed failure rate $r_{BFW}(x) = f_{BFW}(x) / F_{BFW}(x)$ of the BFW distribution. -/
def bfwReversedHazard (α β p q x : ℝ) : ℝ := bfwPDFReal α β p q x / bfwCDF α β p q x

/-- Definitional expansion of `bfwReversedHazard`. -/
theorem bfwReversedHazard_def (α β p q x : ℝ) :
    bfwReversedHazard α β p q x = bfwPDFReal α β p q x / bfwCDF α β p q x := by rfl

@[simp, grind =] theorem bfwReversedHazard_of_nonpos {α β p q x : ℝ} (hx : x ≤ 0) :
    bfwReversedHazard α β p q x = 0 := by
  rw [bfwReversedHazard_def, bfwPDFReal_of_nonpos hx, zero_div]

/-- Strict positivity of `bfwReversedHazard` on $(0, \infty)$ for $\alpha, \beta, p, q > 0$. -/
theorem bfwReversedHazard_pos {α β p q x : ℝ} (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) (hq : 0 < q)
    (hx : 0 < x) : 0 < bfwReversedHazard α β p q x :=
  (bfwReversedHazard_def α β p q x).symm ▸ div_pos (bfwPDFReal_pos hα hβ hp hq hx)
    (bfwCDF_mem_Ioo hα hβ hp hq hx).1

/-- On $(0, \infty)$, `bfwReversedHazard` is the logarithmic derivative of `bfwCDF`. -/
theorem hasDerivAt_log_bfwCDF {α β p q x : ℝ} (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) (hq : 0 < q)
    (hx : 0 < x) :
    HasDerivAt (fun t ↦ Real.log (bfwCDF α β p q t)) (bfwReversedHazard α β p q x) x := by
  rw [bfwReversedHazard_def]
  exact (hasDerivAt_bfwCDF hα hβ hp hq hx).log (bfwCDF_mem_Ioo hα hβ hp hq hx).1.ne'

/-- Cumulative failure rate $H_{BFW}(x) = \int_0^x h_{BFW}(t)\,\mathrm{d}t$ on $(0, \infty)$. -/
def bfwCumHazard (α β p q x : ℝ) : ℝ :=
  if 0 < x then ∫ t in (0 : ℝ)..x, bfwHazard α β p q t else 0

/-- Definitional expansion of `bfwCumHazard`. -/
theorem bfwCumHazard_def (α β p q x : ℝ) :
    bfwCumHazard α β p q x = if 0 < x then ∫ t in (0 : ℝ)..x, bfwHazard α β p q t else 0 := by rfl

@[simp, grind =] theorem bfwCumHazard_of_pos {α β p q x : ℝ} (hx : 0 < x) :
    bfwCumHazard α β p q x = ∫ t in (0 : ℝ)..x, bfwHazard α β p q t := by
  simp [bfwCumHazard_def, hx]

@[simp, grind =] theorem bfwCumHazard_of_nonpos {α β p q x : ℝ} (hx : x ≤ 0) :
    bfwCumHazard α β p q x = 0 := by simp [bfwCumHazard_def, not_lt.mpr hx]

/-- For $\alpha, \beta, p, q > 0$, `bfwCumHazard` agrees on $\mathbb{R}$ with `cumHazardFun`. -/
theorem bfwCumHazard_eq_cumHazardFun {α β p q : ℝ} (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p)
    (hq : 0 < q) (x : ℝ) : bfwCumHazard α β p q x = cumHazardFun (bfwMeasure α β p q) x := by
  let _ : IsProbabilityMeasure (bfwMeasure α β p q) := isProbabilityMeasure_bfwMeasure hα hβ hp hq
  rcases le_or_gt x 0 with hx | hx
  · rw [bfwCumHazard_of_nonpos hx, cumHazardFun_def, ← bfwSurvival_eq_survivalFun hα hβ hp hq,
      bfwSurvival_of_nonpos hx, Real.log_one, neg_zero]
  · have hSx : 0 < survivalFun (bfwMeasure α β p q) x := by
      rw [← bfwSurvival_eq_survivalFun hα hβ hp hq]; exact bfwSurvival_pos hα hβ hp hq x
    rw [bfwCumHazard_of_pos hx, cumHazardFun_eq_integral_of_eq_withDensity (bfwMeasure_def α β p q)
      (measurable_bfwPDFReal α β p q).aemeasurable (ae_of_all _ (bfwPDFReal_nonneg α β p q))
      (bfwMeasure_Iio_zero α β p q) hSx]
    exact intervalIntegral.integral_congr fun t _ ↦ by
      rw [bfwHazard_def, bfwSurvival_eq_survivalFun hα hβ hp hq]

/-- Closed-form logarithmic identity `bfwCumHazard α β p q x = -Real.log (bfwSurvival α β p q x)`
across the entire real line for $\alpha, \beta, p, q > 0$. -/
theorem bfwCumHazard_eq_neg_log_bfwSurvival {α β p q : ℝ} (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p)
    (hq : 0 < q) (x : ℝ) : bfwCumHazard α β p q x = -Real.log (bfwSurvival α β p q x) := by
  rw [bfwCumHazard_eq_cumHazardFun hα hβ hp hq, cumHazardFun_def,
    bfwSurvival_eq_survivalFun hα hβ hp hq]

/-- On $(0, \infty)$, `bfwCumHazard α β p q` has derivative `bfwHazard α β p q x` for
$\alpha, \beta, p, q > 0$. -/
theorem hasDerivAt_bfwCumHazard {α β p q x : ℝ} (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) (hq : 0 < q)
    (hx : 0 < x) : HasDerivAt (bfwCumHazard α β p q) (bfwHazard α β p q x) x := by
  let _ : IsProbabilityMeasure (bfwMeasure α β p q) := isProbabilityMeasure_bfwMeasure hα hβ hp hq
  rw [funext (bfwCumHazard_eq_cumHazardFun hα hβ hp hq), bfwHazard_def,
    bfwSurvival_eq_survivalFun hα hβ hp hq]
  have hd : HasDerivAt (cdf (bfwMeasure α β p q)) (bfwPDFReal α β p q x) x := by
    rw [funext (cdf_bfwMeasure_eq hα hβ hp hq)]; exact hasDerivAt_bfwCDF hα hβ hp hq hx
  have hSx : 0 < survivalFun (bfwMeasure α β p q) x := by
    rw [← bfwSurvival_eq_survivalFun hα hβ hp hq]; exact bfwSurvival_pos hα hβ hp hq x
  exact hasDerivAt_cumHazardFun hd hSx

end Papers.arxiv_1703_05757
