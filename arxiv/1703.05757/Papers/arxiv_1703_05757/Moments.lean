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

public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_1703_05757.Distribution

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Moments, Skewness, Kurtosis, and Moment Generating Function of the BFW Distribution

Formalization of Sections 3.2 and 4 (lines 260–426, Equations `(26)`–`(28a)`) of
`arXiv:1703.05757v1`: all-order raw moments (`bfwRawMoment`), mean (`bfwMean`), variance
(`bfwVariance`), skewness (`bfwSkewness`), kurtosis (`bfwKurtosis` and the compiled formula
`bfwPaperKurtosis`), moment generating function (`bfwMGF`), bridges to `ProbabilityTheory.moment`,
`ProbabilityTheory.variance`, `ProbabilityTheory.centralMoment`, and `ProbabilityTheory.mgf`,
the $z = e^{\alpha x - \beta / x}$ change of variables and convergent single-series moment
expansion (`hasSum_bfwRawMoment_series`), the convergent MGF power series
(`hasSum_bfwMGF_powerSeries`), and formal disproofs of the compiled triple-series moment claim
and compiled kurtosis typo.

## Main declarations

* Raw moments, central-moment summaries, and MGF (`bfwRawMoment`, `bfwMean`, `bfwVariance`,
  `bfwSkewness`, `bfwKurtosis`, `bfwPaperKurtosis`, `bfwMGF`):
  `Papers.«arxiv-1703.05757».integrableOn_rpow_mul_bfwPDFReal`,
  `Papers.«arxiv-1703.05757».integrableOn_exp_mul_bfwPDFReal`,
  `Papers.«arxiv-1703.05757».bfwRawMoment_zero`,
  `Papers.«arxiv-1703.05757».bfwRawMoment_pos`,
  `Papers.«arxiv-1703.05757».bfwMean_pos`,
  `Papers.«arxiv-1703.05757».bfwVariance_pos`,
  `Papers.«arxiv-1703.05757».bfwRawMoment_nat_eq_moment`,
  `Papers.«arxiv-1703.05757».bfwMean_eq_integral`,
  `Papers.«arxiv-1703.05757».bfwVariance_eq_variance`,
  `Papers.«arxiv-1703.05757».bfwSkewness_eq_centralMoment`,
  `Papers.«arxiv-1703.05757».bfwKurtosis_eq_centralMoment`,
  `Papers.«arxiv-1703.05757».bfwMGF_eq_mgf`.
* Convergent single-series moment representation and MGF power series (`bfwMomentSeriesTerm`):
  `Papers.«arxiv-1703.05757».bfwRawMoment_eq_z_integral`,
  `Papers.«arxiv-1703.05757».hasSum_bfwRawMoment_series`,
  `Papers.«arxiv-1703.05757».hasSum_bfwMGF_powerSeries`.
* Source-discrepancy witnesses (`fisherKilicmanNegGamma`, `bfwPaperMomentTripleTerm`):
  `Papers.«arxiv-1703.05757».not_integrableOn_neg_gamma_kernel`,
  `Papers.«arxiv-1703.05757».not_integrableOn_paper_double_expansion_integrand`,
  `Papers.«arxiv-1703.05757».not_integrableOn_paper_triple_expansion_integrand`,
  `Papers.«arxiv-1703.05757».bfwRawMoment_ne_paper_triple_series`,
  `Papers.«arxiv-1703.05757».fisherKilicmanNegGamma_ne_gamma`,
  `Papers.«arxiv-1703.05757».bfwKurtosis_ne_bfwPaperKurtosis`.

## Source correspondence

Cited from `BFWED.tex` (`arXiv:1703.05757v1`):
* `\label{27}`, lines 355, 365 (raw moment integral, skewness, kurtosis, Section 3.2):
  `bfwRawMoment`, `bfwMean`, `bfwVariance`, `bfwSkewness`, `bfwKurtosis`, `bfwPaperKurtosis`,
  `bfwRawMoment_nat_eq_moment`, `bfwVariance_eq_variance`, `bfwSkewness_eq_centralMoment`,
  `bfwKurtosis_eq_centralMoment`.
* Lines 292–305 (valid first binomial step and $z = e^{\alpha x - \beta / x}$ substitution,
  Section 3.2): `bfwMomentSeriesTerm`, `bfwRawMoment_eq_z_integral`,
  `hasSum_bfwRawMoment_series`.
* `\label{28}`–`\label{28a}` (MGF integral and convergent power series in raw moments, Section 4,
  lines 398–410): `bfwMGF`, `bfwMGF_eq_mgf`, `hasSum_bfwMGF_powerSeries`.
-/

public section

noncomputable section

namespace Papers.arxiv_1703_05757

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Nat Topology

/-! ### Raw moments, mean, variance, skewness, kurtosis, and MGF definitions -/

/-- The $r$-th raw moment $\mu_r' = \int_0^\infty x^r f_{BFW}(x)\,\mathrm{d}x$ (`\label{27}`). -/
def bfwRawMoment (α β p q r : ℝ) : ℝ := ∫ x in Ioi 0, x ^ r * bfwPDFReal α β p q x

/-- Definitional expansion of `bfwRawMoment`. -/
theorem bfwRawMoment_def (α β p q r : ℝ) :
    bfwRawMoment α β p q r = ∫ x in Ioi 0, x ^ r * bfwPDFReal α β p q x := by rfl

/-- Mean $\mu = \mu_1'$ of the Beta Flexible Weibull distribution. -/
def bfwMean (α β p q : ℝ) : ℝ := bfwRawMoment α β p q 1

/-- Definitional expansion of `bfwMean`. -/
theorem bfwMean_def (α β p q : ℝ) : bfwMean α β p q = bfwRawMoment α β p q 1 := by rfl

/-- Variance $\sigma^2 = \mu_2' - \mu^2$ of the Beta Flexible Weibull distribution. -/
def bfwVariance (α β p q : ℝ) : ℝ := bfwRawMoment α β p q 2 - (bfwMean α β p q) ^ 2

/-- Definitional expansion of `bfwVariance`. -/
theorem bfwVariance_def (α β p q : ℝ) :
    bfwVariance α β p q = bfwRawMoment α β p q 2 - (bfwMean α β p q) ^ 2 := by rfl

/-- Skewness $(E(X^3) - 3\mu E(X^2) + 2\mu^3) / \sigma^3$ of the BFW distribution (line 355). -/
def bfwSkewness (α β p q : ℝ) : ℝ :=
  (bfwRawMoment α β p q 3 - 3 * bfwMean α β p q * bfwRawMoment α β p q 2 +
    2 * (bfwMean α β p q) ^ 3) / (bfwVariance α β p q) ^ (3 / 2 : ℝ)

/-- Definitional expansion of `bfwSkewness`. -/
theorem bfwSkewness_def (α β p q : ℝ) :
    bfwSkewness α β p q =
      (bfwRawMoment α β p q 3 - 3 * bfwMean α β p q * bfwRawMoment α β p q 2 +
        2 * (bfwMean α β p q) ^ 3) / (bfwVariance α β p q) ^ (3 / 2 : ℝ) := by rfl

/-- Standardized fourth central moment (kurtosis)
$(E(X^4) - 4\mu E(X^3) + 6\mu^2 E(X^2) - 3\mu^4) / \sigma^4$ of the BFW distribution. -/
def bfwKurtosis (α β p q : ℝ) : ℝ :=
  (bfwRawMoment α β p q 4 - 4 * bfwMean α β p q * bfwRawMoment α β p q 3 +
    6 * (bfwMean α β p q) ^ 2 * bfwRawMoment α β p q 2 -
    3 * (bfwMean α β p q) ^ 4) / (bfwVariance α β p q) ^ 2

/-- Definitional expansion of `bfwKurtosis`. -/
theorem bfwKurtosis_def (α β p q : ℝ) :
    bfwKurtosis α β p q =
      (bfwRawMoment α β p q 4 - 4 * bfwMean α β p q * bfwRawMoment α β p q 3 +
        6 * (bfwMean α β p q) ^ 2 * bfwRawMoment α β p q 2 -
        3 * (bfwMean α β p q) ^ 4) / (bfwVariance α β p q) ^ 2 := by rfl

/-- Compiled kurtosis formula $(E(X^4) - 4\mu E(X^2) + 6\mu^2 E(X^2) - 3\mu^4) / \sigma^4$ as
printed in Section 3.2 (line 365, with $-4\mu E(X^2)$ in place of $-4\mu E(X^3)$). -/
def bfwPaperKurtosis (α β p q : ℝ) : ℝ :=
  (bfwRawMoment α β p q 4 - 4 * bfwMean α β p q * bfwRawMoment α β p q 2 +
    6 * (bfwMean α β p q) ^ 2 * bfwRawMoment α β p q 2 -
    3 * (bfwMean α β p q) ^ 4) / (bfwVariance α β p q) ^ 2

/-- Definitional expansion of `bfwPaperKurtosis`. -/
theorem bfwPaperKurtosis_def (α β p q : ℝ) :
    bfwPaperKurtosis α β p q =
      (bfwRawMoment α β p q 4 - 4 * bfwMean α β p q * bfwRawMoment α β p q 2 +
        6 * (bfwMean α β p q) ^ 2 * bfwRawMoment α β p q 2 -
        3 * (bfwMean α β p q) ^ 4) / (bfwVariance α β p q) ^ 2 := by rfl

/-- Moment generating function $M_X(t) = \int_0^\infty e^{tx} f_{BFW}(x)\,\mathrm{d}x$
(`\label{28}`). -/
def bfwMGF (α β p q t : ℝ) : ℝ := ∫ x in Ioi 0, Real.exp (t * x) * bfwPDFReal α β p q x

/-- Definitional expansion of `bfwMGF`. -/
theorem bfwMGF_def (α β p q t : ℝ) :
    bfwMGF α β p q t = ∫ x in Ioi 0, Real.exp (t * x) * bfwPDFReal α β p q x := by rfl

/-! ### Integrability of all real-order moments and the all-$t$ MGF -/

private lemma tendsto_rpow_mul_bfwPDFReal_nhdsGT_zero {α β p q : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hp : 0 < p) (hq : 0 < q) (r : ℝ) :
    Tendsto (fun x ↦ x ^ r * bfwPDFReal α β p q x) (𝓝[>] 0) (𝓝 0) := by
  have hinv : Tendsto (fun x : ℝ ↦ x⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
  have hexp_lim : ∀ k : ℝ,
      Tendsto (fun x : ℝ ↦ x ^ k * Real.exp (-(p * β) * x⁻¹)) (𝓝[>] 0) (𝓝 0) := by
    intro k
    have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (-k) (p * β) (by positivity)).comp hinv
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    dsimp only [Function.comp_def]
    rw [Real.inv_rpow hx.le, Real.rpow_neg hx.le, inv_inv]
  let C := (Real.Gamma (p + q) / (Real.Gamma p * Real.Gamma q)) *
    Real.exp (p * α + |p - 1| * Real.exp α)
  let upper : ℝ → ℝ := fun x ↦
    C * (α * (x ^ r * Real.exp (-(p * β) * x⁻¹)) +
      β * (x ^ (r - 2) * Real.exp (-(p * β) * x⁻¹)))
  have hup_lim : Tendsto upper (𝓝[>] 0) (𝓝 0) := by
    have h1 := (hexp_lim r).const_mul α
    have h2 := (hexp_lim (r - 2)).const_mul β
    simpa [upper] using (h1.add h2).const_mul C
  refine squeeze_zero' ?_ ?_ hup_lim
  · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    exact mul_nonneg (Real.rpow_nonneg hx.le r) (bfwPDFReal_nonneg α β p q x)
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x ⟨hx0, hx1⟩
    rw [bfwPDFReal_of_pos hα hβ hp hq hx0]
    set z := Real.exp (fwExponent α β x)
    have hz : 0 < z := Real.exp_pos _
    have hz_le : z ≤ Real.exp α := by
      dsimp only [z]
      rw [Real.exp_le_exp, fwExponent_def]
      have hx_le : α * x ≤ α := by nlinarith
      linarith [div_pos hβ hx0]
    have h1mz : 0 < 1 - Real.exp (-z) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hz))
    have h1mz_le : 1 - Real.exp (-z) ≤ z := by linarith [Real.add_one_le_exp (-z)]
    have hexp_qz_le : Real.exp (-q * z) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [mul_pos hq hz])
    have hbase_bound :
        z * Real.exp (-q * z) * (1 - Real.exp (-z)) ^ (p - 1) ≤
          z ^ p * Real.exp (|p - 1| * Real.exp α) := by
      have hz_p : z * z ^ (p - 1) = z ^ p := by
        rw [← Real.rpow_one_add' hz.le (by linarith)]; congr 1; ring
      rcases le_or_gt 1 p with hp1 | hp1
      · have hpow : (1 - Real.exp (-z)) ^ (p - 1) ≤ z ^ (p - 1) :=
          Real.rpow_le_rpow h1mz.le h1mz_le (by linarith)
        have h1_le_exp : (1 : ℝ) ≤ Real.exp (|p - 1| * Real.exp α) :=
          Real.one_le_exp (by positivity)
        calc z * Real.exp (-q * z) * (1 - Real.exp (-z)) ^ (p - 1)
            ≤ z * 1 * z ^ (p - 1) := by gcongr
          _ = z ^ p * 1 := by rw [mul_one, mul_one, hz_p]
          _ ≤ z ^ p * Real.exp (|p - 1| * Real.exp α) := by gcongr
      · have hexp_z_le : z * Real.exp (-z) ≤ 1 - Real.exp (-z) := by
          have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp z) (Real.exp_nonneg (-z))
          have hmul : Real.exp z * Real.exp (-z) = 1 := by rw [← Real.exp_add]; simp
          linarith
        have hpow : (1 - Real.exp (-z)) ^ (p - 1) ≤ (z * Real.exp (-z)) ^ (p - 1) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hexp_z_le (by linarith)
        have hmul_rpow : (z * Real.exp (-z)) ^ (p - 1) =
            z ^ (p - 1) * (Real.exp (-z)) ^ (p - 1) :=
          Real.mul_rpow hz.le (Real.exp_nonneg _)
        have hexp_rpow : Real.exp (-q * z) * (Real.exp (-z)) ^ (p - 1) ≤
            Real.exp (|p - 1| * Real.exp α) := by
          rw [← Real.exp_mul, ← Real.exp_add, Real.exp_le_exp,
            abs_of_neg (by linarith : p - 1 < 0)]
          have h1p : 0 ≤ 1 - p := by linarith
          have hz_mul : (1 - p) * z ≤ (1 - p) * Real.exp α :=
            mul_le_mul_of_nonneg_left hz_le h1p
          linarith [mul_pos hq hz]
        calc z * Real.exp (-q * z) * (1 - Real.exp (-z)) ^ (p - 1)
            ≤ z * Real.exp (-q * z) * (z * Real.exp (-z)) ^ (p - 1) := by gcongr
          _ = (z * z ^ (p - 1)) * (Real.exp (-q * z) * (Real.exp (-z)) ^ (p - 1)) := by
              rw [hmul_rpow]; ring
          _ ≤ z ^ p * Real.exp (|p - 1| * Real.exp α) := by rw [hz_p]; gcongr
    have hzp_bound : z ^ p * Real.exp (|p - 1| * Real.exp α) ≤
        Real.exp (p * α + |p - 1| * Real.exp α) * Real.exp (-(p * β) * x⁻¹) := by
      dsimp only [z]
      rw [← Real.exp_mul, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp,
        fwExponent_def, div_eq_mul_inv]
      have hx_le : α * x * p ≤ p * α := by
        calc α * x * p = (p * α) * x := by ring
          _ ≤ (p * α) * 1 := mul_le_mul_of_nonneg_left hx1.le (by positivity)
          _ = p * α := mul_one _
      linarith
    have hGp := Real.Gamma_pos_of_pos hp
    have hGq := Real.Gamma_pos_of_pos hq
    have hGpq := Real.Gamma_pos_of_pos (add_pos hp hq)
    have hxr_sub : x ^ r * (β / x ^ 2) = β * x ^ (r - 2) := by
      have hx2 : x ^ r * (x ^ (2 : ℕ))⁻¹ = x ^ (r - 2) := by
        rw [← Real.rpow_natCast x 2, ← Real.rpow_neg hx0.le, ← Real.rpow_add hx0,
          sub_eq_add_neg]
        norm_cast
      rw [div_eq_mul_inv, ← mul_assoc, mul_comm (x ^ r) β, mul_assoc, hx2]
    calc x ^ r * ((Real.Gamma (p + q) / (Real.Gamma p * Real.Gamma q)) *
          (α + β / x ^ 2) * z * Real.exp (-q * z) * (1 - Real.exp (-z)) ^ (p - 1))
        = (Real.Gamma (p + q) / (Real.Gamma p * Real.Gamma q) *
            (x ^ r * (α + β / x ^ 2))) *
            (z * Real.exp (-q * z) * (1 - Real.exp (-z)) ^ (p - 1)) := by ring
      _ ≤ (Real.Gamma (p + q) / (Real.Gamma p * Real.Gamma q) *
            (x ^ r * (α + β / x ^ 2))) *
            (Real.exp (p * α + |p - 1| * Real.exp α) * Real.exp (-(p * β) * x⁻¹)) :=
          mul_le_mul_of_nonneg_left (hbase_bound.trans hzp_bound) (by positivity)
      _ = upper x := by
          dsimp only [upper, C]
          rw [mul_add, hxr_sub]
          ring

private lemma integrableOn_Ioc_of_continuousOn_tendsto_zero {f : ℝ → ℝ} {b : ℝ} (_hb : 0 < b)
    (hcont : ContinuousOn f (Ioc 0 b)) (h0 : Tendsto f (𝓝[>] 0) (𝓝 0)) :
    IntegrableOn f (Ioc 0 b) := by
  let g : ℝ → ℝ := fun x ↦ if 0 < x then f x else 0
  have hg_cont : ContinuousOn g (Icc 0 b) := by
    intro x hx
    rcases hx.1.eq_or_lt with rfl | hx0
    · rw [ContinuousWithinAt, show g 0 = 0 by simp [g]]
      have hgt : Tendsto g (𝓝[>] 0) (𝓝 0) :=
        h0.congr' (by filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y); simp [g, hy])
      rw [Metric.tendsto_nhdsWithin_nhds] at hgt ⊢
      intro ε hε
      obtain ⟨δ, hδ, hball⟩ := hgt ε hε
      refine ⟨δ, hδ, fun y hy hdist ↦ ?_⟩
      rcases hy.1.eq_or_lt with rfl | hy0
      · simpa [g] using hε
      · exact hball hy0 hdist
    · rw [ContinuousWithinAt, show g x = f x by simp [g, hx0], Metric.tendsto_nhdsWithin_nhds]
      have h1 : Tendsto f (𝓝[Ioc 0 b] x) (𝓝 (f x)) := hcont x ⟨hx0, hx.2⟩
      rw [Metric.tendsto_nhdsWithin_nhds] at h1
      intro ε hε
      obtain ⟨δ, hδ, hball⟩ := h1 ε hε
      refine ⟨min δ x, lt_min hδ hx0, fun y hy hdist ↦ ?_⟩
      have hy0 : 0 < y := by
        rw [Real.dist_eq] at hdist
        linarith [(abs_lt.mp (hdist.trans_le (min_le_right δ x))).1]
      simpa [g, hy0] using hball ⟨hy0, hy.2⟩ (hdist.trans_le (min_le_left δ x))
  exact (hg_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun
    (fun x hx ↦ by simp [g, hx.1]) measurableSet_Ioc

private lemma integrableOn_tail_mul_bfwPDFReal {α β p q : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hp : 0 < p) (hq : 0 < q) {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Ioi 0))
    {A : ℝ} (_hA : 0 ≤ A) (hg_bound : ∀ x > 1, |g x| ≤ Real.exp (A * x)) :
    IntegrableOn (fun x ↦ g x * bfwPDFReal α β p q x) (Ioi 1) := by
  have hexp_super : Tendsto (fun x : ℝ ↦
      Real.exp ((A + 2 + α) * x - q * Real.exp (fwExponent α β x))) atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    have h1 : Tendsto (fun x : ℝ ↦ fwExponent α β x) atTop atTop := tendsto_fwExponent_atTop hα
    have hdiv : Tendsto (fun u : ℝ ↦ u * ((A + 2 + α) / α - q * (Real.exp u / u)))
        atTop atBot := by
      refine Tendsto.atTop_mul_atBot₀ tendsto_id ?_
      have hexpu : Tendsto (fun u : ℝ ↦ -(q * (Real.exp u / u))) atTop atBot := by
        have h := Real.tendsto_exp_div_pow_atTop 1
        simp only [pow_one] at h
        exact tendsto_neg_atTop_atBot.comp (Filter.Tendsto.const_mul_atTop hq h)
      have hc : Tendsto (fun _ : ℝ ↦ (A + 2 + α) / α) atTop (𝓝 ((A + 2 + α) / α)) :=
        tendsto_const_nhds
      refine (hc.add_atBot hexpu).congr fun u ↦ ?_
      ring
    have hmain : Tendsto (fun x : ℝ ↦ (A + 2 + α) / α * fwExponent α β x -
        q * Real.exp (fwExponent α β x)) atTop atBot := by
      refine (hdiv.comp h1).congr' ?_
      filter_upwards [h1.eventually_gt_atTop 0] with x (hu : 0 < fwExponent α β x)
      dsimp only [Function.comp_def]
      field_simp [hu.ne']
    have hrem : Tendsto (fun x : ℝ ↦ (A + 2 + α) / α * (β / x)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.div_atTop tendsto_id).const_mul ((A + 2 + α) / α)
    refine (hmain.atBot_add hrem).congr' ?_
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with x (hx0 : 0 < x)
    rw [fwExponent_def]
    have hα0 : α ≠ 0 := hα.ne'
    have hx_ne : x ≠ 0 := hx0.ne'
    field_simp [hα0, hx_ne]
    ring
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hexp_super 1 zero_lt_one
  let B := max 1 M
  have hB1 : 1 ≤ B := le_max_left 1 M
  have hBM : M ≤ B := le_max_right 1 M
  have hmeas : ContinuousOn (fun x ↦ g x * bfwPDFReal α β p q x) (Ioi 0) :=
    hg_cont.mul (continuousOn_bfwPDFReal α β p q)
  have hsub_mid : Icc 1 B ⊆ Ioi (0 : ℝ) := fun x hx ↦ zero_lt_one.trans_le hx.1
  have hmid : IntegrableOn (fun x ↦ g x * bfwPDFReal α β p q x) (Icc 1 B) :=
    (hmeas.mono hsub_mid).integrableOn_Icc
  let K := (Real.Gamma (p + q) / (Real.Gamma p * Real.Gamma q)) * (α + β) *
    (1 - Real.exp (-Real.exp (fwExponent α β 1))) ^ min (p - 1) 0
  have hsub_tail : Ioi B ⊆ Ioi (0 : ℝ) := fun x (hx : B < x) ↦ (zero_lt_one.trans_le hB1).trans hx
  have htail : IntegrableOn (fun x ↦ g x * bfwPDFReal α β p q x) (Ioi B) := by
    refine ((integrableOn_exp_neg_Ioi B).const_mul K).mono'
      ((hmeas.mono hsub_tail).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : B < x)
    have hx1 : 1 < x := hB1.trans_lt hx
    have hx0 : 0 < x := zero_lt_one.trans hx1
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (bfwPDFReal_nonneg α β p q x),
      bfwPDFReal_of_pos hα hβ hp hq hx0]
    have hderiv_le : α + β / x ^ 2 ≤ α + β := by
      have hx2 : 1 ≤ x ^ 2 := by nlinarith
      exact add_le_add_right (div_le_self hβ.le hx2) α
    have hu_mono : fwExponent α β 1 ≤ fwExponent α β x :=
      (strictMonoOn_fwExponent hα hβ zero_lt_one hx0 hx1).le
    have h1m_mono : 1 - Real.exp (-Real.exp (fwExponent α β 1)) ≤
        1 - Real.exp (-Real.exp (fwExponent α β x)) := by
      gcongr
    have h1m_pos : 0 < 1 - Real.exp (-Real.exp (fwExponent α β 1)) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (Real.exp_pos _)))
    have h1m_x_pos : 0 < 1 - Real.exp (-Real.exp (fwExponent α β x)) :=
      h1m_pos.trans_le h1m_mono
    have h1m_lt1 : 1 - Real.exp (-Real.exp (fwExponent α β x)) ≤ 1 := by
      linarith [Real.exp_pos (-Real.exp (fwExponent α β x))]
    have hrpow_le : (1 - Real.exp (-Real.exp (fwExponent α β x))) ^ (p - 1) ≤
        (1 - Real.exp (-Real.exp (fwExponent α β 1))) ^ min (p - 1) 0 := by
      rcases le_or_gt 0 (p - 1) with hp1 | hp1
      · rw [min_eq_right hp1, Real.rpow_zero]
        exact Real.rpow_le_one h1m_x_pos.le h1m_lt1 hp1
      · rw [min_eq_left hp1.le]
        exact Real.rpow_le_rpow_of_nonpos h1m_pos h1m_mono hp1.le
    have hexp_fw_le : Real.exp (fwExponent α β x) ≤ Real.exp (α * x) := by
      rw [Real.exp_le_exp, fwExponent_def]
      linarith [div_pos hβ hx0]
    have hexp_small : Real.exp ((A + 2 + α) * x - q * Real.exp (fwExponent α β x)) ≤ 1 := by
      have hd := hM x (hBM.trans hx.le)
      rw [Real.dist_eq, sub_zero, abs_of_pos (Real.exp_pos _)] at hd
      exact hd.le
    have hexp_prod : Real.exp (A * x) * Real.exp (α * x) *
        Real.exp (-q * Real.exp (fwExponent α β x)) ≤ Real.exp (-x) := by
      have hle : Real.exp ((A + 2 + α) * x - q * Real.exp (fwExponent α β x)) *
          Real.exp (-(2 * x)) ≤ 1 * Real.exp (-x) := by
        gcongr
        linarith
      calc Real.exp (A * x) * Real.exp (α * x) * Real.exp (-q * Real.exp (fwExponent α β x))
          = Real.exp ((A + 2 + α) * x - q * Real.exp (fwExponent α β x)) *
              Real.exp (-(2 * x)) := by
            rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (-x) := by simpa using hle
    have hGp := Real.Gamma_pos_of_pos hp
    have hGq := Real.Gamma_pos_of_pos hq
    have hGpq := Real.Gamma_pos_of_pos (add_pos hp hq)
    have hgx_le : |g x| ≤ Real.exp (A * x) := hg_bound x hx1
    have hpdf_le : ((Real.Gamma (p + q) / (Real.Gamma p * Real.Gamma q)) *
          (α + β / x ^ 2) * Real.exp (fwExponent α β x) *
          Real.exp (-q * Real.exp (fwExponent α β x)) *
          (1 - Real.exp (-Real.exp (fwExponent α β x))) ^ (p - 1)) ≤
        ((Real.Gamma (p + q) / (Real.Gamma p * Real.Gamma q)) *
          (α + β) * Real.exp (α * x) *
          Real.exp (-q * Real.exp (fwExponent α β x)) *
          (1 - Real.exp (-Real.exp (fwExponent α β 1))) ^ min (p - 1) 0) := by
      have h1 : 0 ≤ Real.Gamma (p + q) / (Real.Gamma p * Real.Gamma q) := by positivity
      have h2 : 0 ≤ (1 - Real.exp (-Real.exp (fwExponent α β x))) ^ (p - 1) :=
        Real.rpow_nonneg h1m_x_pos.le _
      gcongr
    have hpdf_nn : 0 ≤ ((Real.Gamma (p + q) / (Real.Gamma p * Real.Gamma q)) *
          (α + β / x ^ 2) * Real.exp (fwExponent α β x) *
          Real.exp (-q * Real.exp (fwExponent α β x)) *
          (1 - Real.exp (-Real.exp (fwExponent α β x))) ^ (p - 1)) := by
      have h2 : 0 ≤ (1 - Real.exp (-Real.exp (fwExponent α β x))) ^ (p - 1) :=
        Real.rpow_nonneg h1m_x_pos.le _
      positivity
    calc |g x| * ((Real.Gamma (p + q) / (Real.Gamma p * Real.Gamma q)) *
          (α + β / x ^ 2) * Real.exp (fwExponent α β x) *
          Real.exp (-q * Real.exp (fwExponent α β x)) *
          (1 - Real.exp (-Real.exp (fwExponent α β x))) ^ (p - 1))
        ≤ Real.exp (A * x) * ((Real.Gamma (p + q) / (Real.Gamma p * Real.Gamma q)) *
            (α + β) * Real.exp (α * x) *
            Real.exp (-q * Real.exp (fwExponent α β x)) *
            (1 - Real.exp (-Real.exp (fwExponent α β 1))) ^ min (p - 1) 0) :=
          mul_le_mul hgx_le hpdf_le hpdf_nn (Real.exp_nonneg _)
      _ = K * (Real.exp (A * x) * Real.exp (α * x) *
            Real.exp (-q * Real.exp (fwExponent α β x))) := by
          dsimp only [K]; ring
      _ ≤ K * Real.exp (-x) := by
          have hK_nn : 0 ≤ K := by dsimp only [K]; positivity
          gcongr
  refine (hmid.union htail).mono_set fun x (hx : 1 < x) ↦ ?_
  exact (le_or_gt x B).elim (fun h ↦ Or.inl ⟨hx.le, h⟩) Or.inr

/-- Every real-order power $x^r$ ($r \in \mathbb{R}$) is integrable against `bfwPDFReal α β p q`
on $(0, \infty)$ for $\alpha, \beta, p, q > 0$. -/
theorem integrableOn_rpow_mul_bfwPDFReal {α β p q : ℝ} (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p)
    (hq : 0 < q) (r : ℝ) :
    IntegrableOn (fun x ↦ x ^ r * bfwPDFReal α β p q x) (Ioi 0) := by
  have hcont_rpow : ContinuousOn (fun x : ℝ ↦ x ^ r) (Ioi 0) :=
    fun x (hx : 0 < x) ↦ (Real.continuousAt_rpow_const x r (Or.inl hx.ne')).continuousWithinAt
  have hhead : IntegrableOn (fun x ↦ x ^ r * bfwPDFReal α β p q x) (Ioc 0 1) :=
    integrableOn_Ioc_of_continuousOn_tendsto_zero zero_lt_one
      ((hcont_rpow.mul (continuousOn_bfwPDFReal α β p q)).mono Ioc_subset_Ioi_self)
      (tendsto_rpow_mul_bfwPDFReal_nhdsGT_zero hα hβ hp hq r)
  have htail : IntegrableOn (fun x ↦ x ^ r * bfwPDFReal α β p q x) (Ioi 1) := by
    refine integrableOn_tail_mul_bfwPDFReal hα hβ hp hq hcont_rpow (le_max_right |r| 0) ?_
    intro x hx1
    have hx0 : 0 < x := zero_lt_one.trans hx1
    rw [abs_of_pos (Real.rpow_pos_of_pos hx0 r)]
    calc x ^ r ≤ x ^ max |r| 0 := Real.rpow_le_rpow_of_exponent_le hx1.le
          ((le_abs_self r).trans (le_max_left |r| 0))
      _ = Real.exp (max |r| 0 * Real.log x) := by rw [Real.rpow_def_of_pos hx0, mul_comm]
      _ ≤ Real.exp (max |r| 0 * x) := by
          rw [Real.exp_le_exp]
          exact mul_le_mul_of_nonneg_left ((Real.log_le_sub_one_of_pos hx0).trans (by linarith))
            (le_max_right |r| 0)
  have hunion : Ioc (0 : ℝ) 1 ∪ Ioi 1 = Ioi 0 := Ioc_union_Ioi_eq_Ioi zero_le_one
  rw [← hunion]
  exact hhead.union htail

/-- For $\alpha, \beta, p, q > 0$ and every $t \in \mathbb{R}$, $e^{tx}$ is integrable against
`bfwPDFReal α β p q` on $(0, \infty)$ (the BFW distribution has a finite MGF on all of
$\mathbb{R}$ due to super-exponential right-tail decay). -/
theorem integrableOn_exp_mul_bfwPDFReal {α β p q : ℝ} (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p)
    (hq : 0 < q) (t : ℝ) :
    IntegrableOn (fun x ↦ Real.exp (t * x) * bfwPDFReal α β p q x) (Ioi 0) := by
  have hcont_exp : ContinuousOn (fun x : ℝ ↦ Real.exp (t * x)) (Ioi 0) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have h0 : Tendsto (fun x ↦ Real.exp (t * x) * bfwPDFReal α β p q x) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ Real.exp (t * x)) (𝓝[>] 0) (𝓝 (Real.exp (t * 0))) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousWithinAt
    have h2 : Tendsto (fun x ↦ bfwPDFReal α β p q x) (𝓝[>] 0) (𝓝 0) := by
      simpa using tendsto_rpow_mul_bfwPDFReal_nhdsGT_zero hα hβ hp hq 0
    simpa using h1.mul h2
  have hhead : IntegrableOn (fun x ↦ Real.exp (t * x) * bfwPDFReal α β p q x) (Ioc 0 1) :=
    integrableOn_Ioc_of_continuousOn_tendsto_zero zero_lt_one
      ((hcont_exp.mul (continuousOn_bfwPDFReal α β p q)).mono Ioc_subset_Ioi_self) h0
  have htail : IntegrableOn (fun x ↦ Real.exp (t * x) * bfwPDFReal α β p q x) (Ioi 1) := by
    refine integrableOn_tail_mul_bfwPDFReal hα hβ hp hq hcont_exp (abs_nonneg t) ?_
    intro x hx1
    rw [abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_right (le_abs_self t) (zero_lt_one.trans hx1).le
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
  exact hhead.union htail

/-! ### Basic properties of moments and `ProbabilityTheory` bridges -/

/-- The zeroth raw moment $\mu_0'$ equals `1` for $\alpha, \beta, p, q > 0$. -/
@[simp]
theorem bfwRawMoment_zero {α β p q : ℝ} (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) (hq : 0 < q) :
    bfwRawMoment α β p q 0 = 1 := by
  simp [bfwRawMoment_def, integral_bfwPDFReal_Ioi hα hβ hp hq]

/-- Strict positivity of every real-order raw moment $\mu_r' > 0$ for $\alpha, \beta, p, q > 0$. -/
theorem bfwRawMoment_pos {α β p q : ℝ} (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) (hq : 0 < q)
    (r : ℝ) : 0 < bfwRawMoment α β p q r := by
  rw [bfwRawMoment_def, setIntegral_pos_iff_support_of_nonneg_ae
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
        exact mul_nonneg (Real.rpow_nonneg hx.le r) (bfwPDFReal_nonneg α β p q x))
    (integrableOn_rpow_mul_bfwPDFReal hα hβ hp hq r)]
  have hsub : Ioi (0 : ℝ) ⊆ support (fun x ↦ x ^ r * bfwPDFReal α β p q x) ∩ Ioi 0 := fun x hx ↦
    ⟨(mul_pos (Real.rpow_pos_of_pos hx r) (bfwPDFReal_pos hα hβ hp hq hx)).ne', hx⟩
  exact (by simp : (0 : ℝ≥0∞) < volume (Ioi (0 : ℝ))).trans_le (measure_mono hsub)

/-- Strict positivity of the BFW mean $\mu > 0$ for $\alpha, \beta, p, q > 0$. -/
theorem bfwMean_pos {α β p q : ℝ} (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) (hq : 0 < q) :
    0 < bfwMean α β p q := bfwRawMoment_pos hα hβ hp hq 1

private lemma integrable_pow_bfwMeasure {α β p q : ℝ} (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p)
    (hq : 0 < q) (k : ℕ) : Integrable (fun x : ℝ ↦ x ^ k) (bfwMeasure α β p q) := by
  rw [integrable_bfwMeasure_iff]
  refine (integrableOn_rpow_mul_bfwPDFReal hα hβ hp hq k).congr_fun (fun x _ ↦ ?_)
    measurableSet_Ioi
  dsimp only
  rw [Real.rpow_natCast]

private lemma memLp_id_two_bfwMeasure {α β p q : ℝ} (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p)
    (hq : 0 < q) : MemLp (id : ℝ → ℝ) 2 (bfwMeasure α β p q) := by
  rw [memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable]
  exact integrable_pow_bfwMeasure hα hβ hp hq 2

/-- For all real parameters and $k \in \mathbb{N}$, `bfwRawMoment α β p q k` agrees with
`ProbabilityTheory.moment id k (bfwMeasure α β p q)`. -/
theorem bfwRawMoment_nat_eq_moment (α β p q : ℝ) (k : ℕ) :
    bfwRawMoment α β p q k = moment id k (bfwMeasure α β p q) := by
  rw [moment_def, Pi.pow_def, integral_bfwMeasure_eq, bfwRawMoment_def]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
  simp [Real.rpow_natCast]

/-- For all real parameters, `bfwMean α β p q` equals the expectation
$\int x\,\mathrm{d}(\mathrm{bfwMeasure}\,\alpha\,\beta\,p\,q)$. -/
theorem bfwMean_eq_integral (α β p q : ℝ) :
    bfwMean α β p q = ∫ x, x ∂bfwMeasure α β p q := by
  simpa [bfwMean_def, moment_one] using bfwRawMoment_nat_eq_moment α β p q 1

/-- For $\alpha, \beta, p, q > 0$, `bfwVariance α β p q` agrees with
`ProbabilityTheory.variance id (bfwMeasure α β p q)`. -/
theorem bfwVariance_eq_variance {α β p q : ℝ} (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p)
    (hq : 0 < q) :
    bfwVariance α β p q = variance id (bfwMeasure α β p q) := by
  let _ : IsProbabilityMeasure (bfwMeasure α β p q) := isProbabilityMeasure_bfwMeasure hα hβ hp hq
  rw [variance_eq_sub (memLp_id_two_bfwMeasure hα hβ hp hq), bfwVariance_def,
    bfwMean_eq_integral α β p q, ← moment_def,
    ← bfwRawMoment_nat_eq_moment α β p q 2, Nat.cast_ofNat]
  rfl

private lemma bfwMeasure_Ioo_pos {α β p q a : ℝ} (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p)
    (hq : 0 < q) (ha : 0 < a) : 0 < bfwMeasure α β p q (Ioo a (a + 1)) := by
  rw [bfwMeasure_def, withDensity_apply _ measurableSet_Ioo,
    lintegral_pos_iff_support (measurable_bfwPDF α β p q),
    Measure.restrict_apply (measurableSet_support (measurable_bfwPDF α β p q))]
  have hsub : Ioo a (a + 1) ⊆ support (bfwPDF α β p q) ∩ Ioo a (a + 1) := fun x hx ↦
    ⟨by rw [mem_support, bfwPDF_def, ne_eq, ENNReal.ofReal_eq_zero, not_le]
        exact bfwPDFReal_pos hα hβ hp hq (ha.trans hx.1), hx⟩
  have hvol : (0 : ℝ≥0∞) < volume (Ioo a (a + 1)) := by simp
  exact hvol.trans_le (measure_mono hsub)

/-- Strict positivity of the BFW variance $\sigma^2 > 0$ for $\alpha, \beta, p, q > 0$. -/
theorem bfwVariance_pos {α β p q : ℝ} (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) (hq : 0 < q) :
    0 < bfwVariance α β p q := by
  let _ : IsProbabilityMeasure (bfwMeasure α β p q) := isProbabilityMeasure_bfwMeasure hα hβ hp hq
  rw [bfwVariance_eq_variance hα hβ hp hq]
  refine (variance_nonneg id (bfwMeasure α β p q)).lt_of_ne' ?_
  intro hvar0
  have hae := ae_eq_integral_of_variance_eq_zero (memLp_id_two_bfwMeasure hα hβ hp hq) hvar0
  set c := ∫ x, id x ∂bfwMeasure α β p q
  rcases le_or_gt c 0 with hc | hc
  · have h0 : bfwMeasure α β p q (Ioo 1 (1 + 1)) = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hae] with x hx hmem
      have hx1 : 1 < x := hmem.1
      have hxc : x = c := hx
      linarith
    exact (bfwMeasure_Ioo_pos hα hβ hp hq zero_lt_one).ne' h0
  · have h0 : bfwMeasure α β p q (Ioo c (c + 1)) = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hae] with x hx hmem
      have hxc : x = c := hx
      linarith [hmem.1]
    exact (bfwMeasure_Ioo_pos hα hβ hp hq hc).ne' h0

/-- Connection between `bfwSkewness` and the standardized third central moment
`centralMoment id 3 (bfwMeasure α β p q) / (variance id (bfwMeasure α β p q)) ^ (3 / 2)` for
$\alpha, \beta, p, q > 0$. -/
theorem bfwSkewness_eq_centralMoment {α β p q : ℝ} (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p)
    (hq : 0 < q) :
    bfwSkewness α β p q =
      centralMoment id 3 (bfwMeasure α β p q) /
        (variance id (bfwMeasure α β p q)) ^ (3 / 2 : ℝ) := by
  let μ := bfwMeasure α β p q
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_bfwMeasure hα hβ hp hq
  rw [bfwSkewness_def, bfwVariance_eq_variance hα hβ hp hq]
  congr 1
  have hm := bfwMean_eq_integral α β p q
  have h1 : Integrable (fun x : ℝ ↦ x) μ := by simpa using integrable_pow_bfwMeasure hα hβ hp hq 1
  have h2 := integrable_pow_bfwMeasure hα hβ hp hq 2
  have h3 := integrable_pow_bfwMeasure hα hβ hp hq 3
  have hm2 := (bfwRawMoment_nat_eq_moment α β p q 2).trans (moment_def id 2 μ)
  have hm3 := (bfwRawMoment_nat_eq_moment α β p q 3).trans (moment_def id 3 μ)
  simp only [Nat.cast_ofNat, Pi.pow_def, id_eq] at hm2 hm3
  set m := ∫ x, x ∂μ
  have hcent : centralMoment id 3 μ =
      ∫ x, (x ^ 3 - 3 * m * x ^ 2 + 3 * m ^ 2 * x - m ^ 3) ∂μ := by
    unfold centralMoment
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [Pi.pow_apply, Pi.sub_apply, id_eq]
    ring
  have hi12 : Integrable (fun x : ℝ ↦ x ^ 3 - 3 * m * x ^ 2) μ := h3.sub (h2.const_mul _)
  have hi123 : Integrable (fun x : ℝ ↦ x ^ 3 - 3 * m * x ^ 2 + 3 * m ^ 2 * x) μ :=
    hi12.add (h1.const_mul _)
  rw [hcent, integral_sub hi123 (integrable_const _), integral_add hi12 (h1.const_mul _),
    integral_sub h3 (h2.const_mul _), integral_const_mul, integral_const_mul, integral_const]
  simp only [probReal_univ, smul_eq_mul, hm, hm2, hm3]
  ring

/-- Connection between `bfwKurtosis` and the standardized fourth central moment
`centralMoment id 4 (bfwMeasure α β p q) / (variance id (bfwMeasure α β p q)) ^ 2` for
$\alpha, \beta, p, q > 0$. -/
theorem bfwKurtosis_eq_centralMoment {α β p q : ℝ} (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p)
    (hq : 0 < q) :
    bfwKurtosis α β p q =
      centralMoment id 4 (bfwMeasure α β p q) / (variance id (bfwMeasure α β p q)) ^ 2 := by
  let μ := bfwMeasure α β p q
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_bfwMeasure hα hβ hp hq
  rw [bfwKurtosis_def, bfwVariance_eq_variance hα hβ hp hq]
  congr 1
  have hm := bfwMean_eq_integral α β p q
  have h1 : Integrable (fun x : ℝ ↦ x) μ := by simpa using integrable_pow_bfwMeasure hα hβ hp hq 1
  have h2 := integrable_pow_bfwMeasure hα hβ hp hq 2
  have h3 := integrable_pow_bfwMeasure hα hβ hp hq 3
  have h4 := integrable_pow_bfwMeasure hα hβ hp hq 4
  have hm2 := (bfwRawMoment_nat_eq_moment α β p q 2).trans (moment_def id 2 μ)
  have hm3 := (bfwRawMoment_nat_eq_moment α β p q 3).trans (moment_def id 3 μ)
  have hm4 := (bfwRawMoment_nat_eq_moment α β p q 4).trans (moment_def id 4 μ)
  simp only [Nat.cast_ofNat, Pi.pow_def, id_eq] at hm2 hm3 hm4
  set m := ∫ x, x ∂μ
  have hcent : centralMoment id 4 μ =
      ∫ x, (x ^ 4 - 4 * m * x ^ 3 + 6 * m ^ 2 * x ^ 2 - 4 * m ^ 3 * x + m ^ 4) ∂μ := by
    unfold centralMoment
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [Pi.pow_apply, Pi.sub_apply, id_eq]
    ring
  have hi12 : Integrable (fun x : ℝ ↦ x ^ 4 - 4 * m * x ^ 3) μ := h4.sub (h3.const_mul _)
  have hi123 : Integrable (fun x : ℝ ↦ x ^ 4 - 4 * m * x ^ 3 + 6 * m ^ 2 * x ^ 2) μ :=
    hi12.add (h2.const_mul _)
  have hi1234 : Integrable
      (fun x : ℝ ↦ x ^ 4 - 4 * m * x ^ 3 + 6 * m ^ 2 * x ^ 2 - 4 * m ^ 3 * x) μ :=
    hi123.sub (h1.const_mul _)
  rw [hcent, integral_add hi1234 (integrable_const _), integral_sub hi123 (h1.const_mul _),
    integral_add hi12 (h2.const_mul _), integral_sub h4 (h3.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const]
  simp only [probReal_univ, smul_eq_mul, hm, hm2, hm3, hm4]
  ring

/-- For all real parameters and all $t \in \mathbb{R}$, `bfwMGF α β p q t` agrees with
`ProbabilityTheory.mgf id (bfwMeasure α β p q) t`. -/
theorem bfwMGF_eq_mgf (α β p q t : ℝ) :
    bfwMGF α β p q t = mgf id (bfwMeasure α β p q) t := by
  rw [mgf, bfwMGF_def, ← integral_bfwMeasure_eq]
  rfl

/-! ### Convergent single-series moment representation and MGF power series -/

/-- Individual $n$-th term
$\frac{(-1)^n}{n!\,\Gamma(p - n)} \int_0^\infty (\mathrm{fwInvExponent}(\alpha, \beta, \ln z))^r
e^{-(q + n) z}\,\mathrm{d}z$ of the convergent single-series expansion for $\mu_r'$. -/
def bfwMomentSeriesTerm (α β p q r : ℝ) (n : ℕ) : ℝ :=
  ((-1 : ℝ) ^ n / ((n.factorial : ℝ) * Real.Gamma (p - n))) *
    ∫ z in Ioi 0, (fwInvExponent α β (Real.log z)) ^ r * Real.exp (-(q + n) * z)

/-- Definitional expansion of `bfwMomentSeriesTerm`. -/
theorem bfwMomentSeriesTerm_def (α β p q r : ℝ) (n : ℕ) :
    bfwMomentSeriesTerm α β p q r n =
      ((-1 : ℝ) ^ n / ((n.factorial : ℝ) * Real.Gamma (p - n))) *
        ∫ z in Ioi 0, (fwInvExponent α β (Real.log z)) ^ r * Real.exp (-(q + n) * z) := by rfl

private lemma image_fwInvExponent_log_Ioi {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    (fun z : ℝ ↦ fwInvExponent α β (Real.log z)) '' Ioi 0 = Ioi 0 := by
  ext x
  simp only [mem_image, mem_Ioi]
  refine ⟨fun ⟨z, _, hzx⟩ ↦ hzx ▸ fwInvExponent_pos hα hβ, fun hx ↦ ?_⟩
  refine ⟨Real.exp (fwExponent α β x), Real.exp_pos _, ?_⟩
  rw [Real.log_exp, fwInvExponent_fwExponent hα hβ hx]

private lemma injOn_fwInvExponent_log_Ioi {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    InjOn (fun z : ℝ ↦ fwInvExponent α β (Real.log z)) (Ioi 0) := by
  intro z₁ hz₁ z₂ hz₂ heq
  exact Real.log_injOn_pos hz₁ hz₂ ((strictMono_fwInvExponent hα hβ).injective heq)

private lemma hasDerivAt_fwInvExponent_log {α β z : ℝ} (hα : 0 < α) (hβ : 0 < β) (hz : 0 < z) :
    HasDerivAt (fun t : ℝ ↦ fwInvExponent α β (Real.log t))
      ((α + β / (fwInvExponent α β (Real.log z)) ^ 2)⁻¹ * z⁻¹) z :=
  (hasDerivAt_fwInvExponent_inv hα hβ).comp z (Real.hasDerivAt_log hz.ne')

/-- Change-of-variables representation of `bfwRawMoment α β p q r` under
$z = e^{\alpha x - \beta / x}$ ($x = \mathrm{fwInvExponent}(\alpha, \beta, \ln z)$ on
$z \in (0, \infty)$) for $\alpha, \beta, p, q > 0$. -/
theorem bfwRawMoment_eq_z_integral {α β p q : ℝ} (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p)
    (hq : 0 < q) (r : ℝ) :
    bfwRawMoment α β p q r =
      (Real.Gamma (p + q) / (Real.Gamma p * Real.Gamma q)) *
        ∫ z in Ioi 0, (fwInvExponent α β (Real.log z)) ^ r * Real.exp (-q * z) *
          (1 - Real.exp (-z)) ^ (p - 1) := by
  let ψ : ℝ → ℝ := fun z ↦ fwInvExponent α β (Real.log z)
  let ψ' : ℝ → ℝ := fun z ↦ (α + β / (ψ z) ^ 2)⁻¹ * z⁻¹
  have hjac : bfwRawMoment α β p q r =
      ∫ z in Ioi 0, |ψ' z| • ((ψ z) ^ r * bfwPDFReal α β p q (ψ z)) := by
    have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun z hz ↦ (hasDerivAt_fwInvExponent_log hα hβ hz).hasDerivWithinAt)
      (injOn_fwInvExponent_log_Ioi hα hβ) (fun x ↦ x ^ r * bfwPDFReal α β p q x)
    rwa [image_fwInvExponent_log_Ioi hα hβ, ← bfwRawMoment_def] at h
  rw [hjac, ← MeasureTheory.integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun z (hz : 0 < z) ↦ ?_
  have hψ_pos : 0 < ψ z := fwInvExponent_pos hα hβ
  have hd_pos : 0 < α + β / (ψ z) ^ 2 := fwExponent_deriv_pos hα hβ hψ_pos
  have hψ'_pos : 0 < ψ' z := mul_pos (inv_pos.mpr hd_pos) (inv_pos.mpr hz)
  dsimp only [ψ, ψ'] at hψ_pos hd_pos hψ'_pos ⊢
  simp only [smul_eq_mul, abs_of_pos hψ'_pos, bfwPDFReal_of_pos hα hβ hp hq hψ_pos]
  have hexp_ψ : Real.exp (fwExponent α β (fwInvExponent α β (Real.log z))) = z := by
    rw [fwExponent_fwInvExponent hα hβ, Real.exp_log hz]
  rw [hexp_ψ]
  field_simp [hd_pos.ne', hz.ne']

private lemma hasSum_one_sub_rpow_binomial_moment {a u : ℝ} (hu : |u| < 1) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n * Ring.choose a n * u ^ n) ((1 - u) ^ a) := by
  have hmem : (-u : ℝ) ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs, abs_neg,
      ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hu
  have hs := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := a)).hasSum hmem
  have h0u : (1 : ℝ) + ((0 : ℝ) + -u) = 1 - u := by ring
  rw [h0u] at hs
  simp only [binomialSeries_apply, smul_eq_mul] at hs
  refine hs.congr_fun fun n ↦ ?_
  simp only [List.ofFn_const, List.prod_replicate]
  rw [neg_eq_neg_one_mul, mul_pow]; ring

private lemma choose_succ_mul_moment (a : ℝ) (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) * Ring.choose a (n + 1) = Ring.choose a n * (a - n) := by
  have h1 := Ring.descPochhammer_eq_factorial_smul_choose a (n + 1)
  have h2 := Ring.descPochhammer_eq_factorial_smul_choose a n
  rw [nsmul_eq_mul, Nat.factorial_succ, Nat.cast_mul, descPochhammer_succ_right,
    Polynomial.smeval_mul, h2, nsmul_eq_mul] at h1
  simp only [Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast,
    pow_one, pow_zero, nsmul_one] at h1
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr n.factorial_ne_zero : (n.factorial : ℝ) ≠ 0)
  linear_combination -h1

private lemma choose_nonneg_of_le_ceil {a : ℝ} {k : ℕ} (hk : k ≤ ⌈a⌉₊) :
    0 ≤ Ring.choose a k := by
  induction k with
  | zero => simp
  | succ j ih =>
    have hj_lt : j < ⌈a⌉₊ := Nat.lt_of_succ_le hk
    have hja : (j : ℝ) < a := Nat.lt_ceil.mp hj_lt
    have hrec := choose_succ_mul_moment a j
    have hj1 : (0 : ℝ) < (j + 1 : ℕ) := by positivity
    have hpos : 0 ≤ Ring.choose a j * (a - (j : ℝ)) :=
      mul_nonneg (ih hj_lt.le) (by linarith)
    rw [← hrec] at hpos
    exact nonneg_of_mul_nonneg_right hpos hj1

private lemma alt_choose_const_sign_of_ge {a : ℝ} {n : ℕ} (hn : ⌈a⌉₊ ≤ n) :
    0 ≤ (-1 : ℝ) ^ ⌈a⌉₊ * ((-1 : ℝ) ^ n * Ring.choose a n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction m with
  | zero =>
    rw [Nat.add_zero, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
    exact choose_nonneg_of_le_ceil le_rfl
  | succ m ihm =>
    have hrec := choose_succ_mul_moment a (⌈a⌉₊ + m)
    have hk1 : (0 : ℝ) < (⌈a⌉₊ + m + 1 : ℕ) := by positivity
    have hsub_nonneg : 0 ≤ ((⌈a⌉₊ + m : ℕ) : ℝ) - a := by
      have ha_le : a ≤ (⌈a⌉₊ : ℝ) := Nat.le_ceil a
      push_cast
      linarith
    have hstep : ((⌈a⌉₊ + m + 1 : ℕ) : ℝ) *
        ((-1 : ℝ) ^ ⌈a⌉₊ * ((-1 : ℝ) ^ (⌈a⌉₊ + (m + 1)) * Ring.choose a (⌈a⌉₊ + (m + 1)))) =
        ((-1 : ℝ) ^ ⌈a⌉₊ * ((-1 : ℝ) ^ (⌈a⌉₊ + m) * Ring.choose a (⌈a⌉₊ + m))) *
          (((⌈a⌉₊ + m : ℕ) : ℝ) - a) := by
      have hpow : (-1 : ℝ) ^ (⌈a⌉₊ + (m + 1)) = -((-1 : ℝ) ^ (⌈a⌉₊ + m)) := by
        rw [show ⌈a⌉₊ + (m + 1) = (⌈a⌉₊ + m) + 1 by omega, pow_succ]; ring
      rw [hpow]
      linear_combination -((-1 : ℝ) ^ ⌈a⌉₊ * (-1 : ℝ) ^ (⌈a⌉₊ + m)) * hrec
    have hprod_nn : 0 ≤ ((⌈a⌉₊ + m + 1 : ℕ) : ℝ) *
        ((-1 : ℝ) ^ ⌈a⌉₊ * ((-1 : ℝ) ^ (⌈a⌉₊ + (m + 1)) * Ring.choose a (⌈a⌉₊ + (m + 1)))) := by
      rw [hstep]
      exact mul_nonneg ihm hsub_nonneg
    exact nonneg_of_mul_nonneg_right hprod_nn hk1

private lemma abs_choose_eq_of_ge_ceil {a : ℝ} {n : ℕ} (hn : ⌈a⌉₊ ≤ n) :
    |Ring.choose a n| = (-1 : ℝ) ^ ⌈a⌉₊ * ((-1 : ℝ) ^ n * Ring.choose a n) := by
  have hnn := alt_choose_const_sign_of_ge hn
  have habs : |(-1 : ℝ) ^ ⌈a⌉₊ * ((-1 : ℝ) ^ n * Ring.choose a n)| = |Ring.choose a n| := by
    rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_neg, abs_one, one_pow, one_pow, one_mul, one_mul]
  rw [← habs, abs_of_nonneg hnn]

private lemma integrableOn_z_bfwKernel {α β p q : ℝ} (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p)
    (hq : 0 < q) (r : ℝ) :
    IntegrableOn (fun z : ℝ ↦ (fwInvExponent α β (Real.log z)) ^ r * Real.exp (-q * z) *
      (1 - Real.exp (-z)) ^ (p - 1)) (Ioi 0) := by
  have hint_x := integrableOn_rpow_mul_bfwPDFReal hα hβ hp hq r
  rw [← image_fwInvExponent_log_Ioi hα hβ] at hint_x
  have hint_z := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun z hz ↦ (hasDerivAt_fwInvExponent_log hα hβ hz).hasDerivWithinAt)
    (injOn_fwInvExponent_log_Ioi hα hβ) (fun x ↦ x ^ r * bfwPDFReal α β p q x)).mp hint_x
  have hGp := (Real.Gamma_pos_of_pos hp).ne'
  have hGq := (Real.Gamma_pos_of_pos hq).ne'
  have hGpq := (Real.Gamma_pos_of_pos (add_pos hp hq)).ne'
  let c := (Real.Gamma p * Real.Gamma q) / Real.Gamma (p + q)
  refine IntegrableOn.congr_fun (hint_z.const_mul c) (fun z (hz : 0 < z) ↦ ?_) measurableSet_Ioi
  have hψ_pos : 0 < fwInvExponent α β (Real.log z) := fwInvExponent_pos hα hβ
  have hd_pos : 0 < α + β / (fwInvExponent α β (Real.log z)) ^ 2 :=
    fwExponent_deriv_pos hα hβ hψ_pos
  have hψ'_pos : 0 < (α + β / (fwInvExponent α β (Real.log z)) ^ 2)⁻¹ * z⁻¹ :=
    mul_pos (inv_pos.mpr hd_pos) (inv_pos.mpr hz)
  change c * (|(α + β / (fwInvExponent α β (Real.log z)) ^ 2)⁻¹ * z⁻¹| *
    ((fwInvExponent α β (Real.log z)) ^ r * bfwPDFReal α β p q (fwInvExponent α β (Real.log z)))) =
    (fwInvExponent α β (Real.log z)) ^ r * Real.exp (-q * z) * (1 - Real.exp (-z)) ^ (p - 1)
  rw [abs_of_pos hψ'_pos, bfwPDFReal_of_pos hα hβ hp hq hψ_pos,
    fwExponent_fwInvExponent hα hβ, Real.exp_log hz]
  dsimp only [c]
  field_simp [hd_pos.ne', hz.ne', hGp, hGq, hGpq]

private lemma integrableOn_z_single_term {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {c : ℝ}
    (hc : 0 < c) (r : ℝ) :
    IntegrableOn (fun z : ℝ ↦ (fwInvExponent α β (Real.log z)) ^ r * Real.exp (-c * z))
      (Ioi 0) := by
  simpa using integrableOn_z_bfwKernel hα hβ one_pos hc r

/-- Convergent single-series representation of `bfwRawMoment α β p q r` for all real
$\alpha, \beta, p, q > 0$ and all $r \in \mathbb{R}$, repairing Theorem 3.1 (`\label{26}`) by
retaining the valid binomial expansion of $(1 - e^{-z})^{p - 1}$. -/
theorem hasSum_bfwRawMoment_series {α β p q : ℝ} (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p)
    (hq : 0 < q) (r : ℝ) :
    HasSum (fun n ↦ (Real.Gamma (p + q) / Real.Gamma q) * bfwMomentSeriesTerm α β p q r n)
      (bfwRawMoment α β p q r) := by
  rw [bfwRawMoment_eq_z_integral hα hβ hp hq r]
  let ψ : ℝ → ℝ := fun z ↦ fwInvExponent α β (Real.log z)
  let N := ⌈p - 1⌉₊
  let F : ℕ → ℝ → ℝ := fun n z ↦
    (ψ z) ^ r * Real.exp (-q * z) * ((-1 : ℝ) ^ n * Ring.choose (p - 1) n * Real.exp (-z) ^ n)
  let bound : ℕ → ℝ → ℝ := fun n z ↦ ‖F n z‖
  have hcont_ψr : ContinuousOn (fun z : ℝ ↦ (ψ z) ^ r) (Ioi 0) := by
    intro z (hz : 0 < z)
    have hc : ContinuousAt ψ z :=
      (continuous_fwInvExponent α β).continuousAt.comp (Real.continuousAt_log hz.ne')
    exact (hc.rpow_const (Or.inl (fwInvExponent_pos hα hβ).ne')).continuousWithinAt
  have hFn_meas : ∀ n, ContinuousOn (F n) (Ioi 0) := fun n ↦
    (hcont_ψr.mul (Continuous.continuousOn (by fun_prop))).mul
      (Continuous.continuousOn (by fun_prop))
  have hFn_pointwise : ∀ z > 0,
      HasSum (fun n ↦ F n z) ((ψ z) ^ r * Real.exp (-q * z) * (1 - Real.exp (-z)) ^ (p - 1)) := by
    intro z hz
    have habs : |Real.exp (-z)| < 1 := by
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_lt_one_iff.mpr (neg_neg_of_pos hz)
    exact (hasSum_one_sub_rpow_binomial_moment habs).mul_left _
  have hbound_hasSum : ∀ z > 0,
      HasSum (fun n ↦ bound n z)
        ((-1 : ℝ) ^ N * ((ψ z) ^ r * Real.exp (-q * z) * (1 - Real.exp (-z)) ^ (p - 1)) +
          ∑ k ∈ Finset.range N, (‖F k z‖ - (-1 : ℝ) ^ N * F k z)) := by
    intro z hz
    have h1 := (hFn_pointwise z hz).mul_left ((-1 : ℝ) ^ N)
    let g : ℕ → ℝ := fun n ↦ if n ∈ Finset.range N then ‖F n z‖ - (-1 : ℝ) ^ N * F n z else 0
    have h2 : HasSum g (∑ k ∈ Finset.range N, g k) :=
      hasSum_sum_of_ne_finset_zero fun n hn ↦ ite_eq_right_iff.mpr fun h ↦ (hn h).elim
    have hsum_g : (∑ k ∈ Finset.range N, g k) =
        ∑ k ∈ Finset.range N, (‖F k z‖ - (-1 : ℝ) ^ N * F k z) :=
      Finset.sum_congr rfl fun k hk ↦ ite_eq_left_iff.mpr fun h ↦ (h hk).elim
    rw [hsum_g] at h2
    refine (h1.add h2).congr_fun fun n ↦ ?_
    dsimp only [bound, g]
    by_cases hn : n ∈ Finset.range N
    · simp [hn]
    · simp only [hn, ↓reduceIte, add_zero]
      rw [Finset.mem_range, not_lt] at hn
      have hψ_nn : 0 ≤ (ψ z) ^ r := Real.rpow_nonneg (fwInvExponent_pos hα hβ).le r
      have hexp_nn : 0 ≤ Real.exp (-z) ^ n := pow_nonneg (Real.exp_nonneg _) n
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg hψ_nn, abs_of_pos (Real.exp_pos _), abs_pow, abs_neg, abs_one, one_pow,
        one_mul, abs_of_nonneg hexp_nn, abs_choose_eq_of_ge_ceil hn]
      dsimp only [F]
      ring
  have hFn_int : ∀ k, IntegrableOn (F k) (Ioi 0) := by
    intro k
    have hc : 0 < q + (k : ℝ) := by positivity
    refine IntegrableOn.congr_fun ((integrableOn_z_single_term hα hβ hc r).const_mul
      ((-1 : ℝ) ^ k * Ring.choose (p - 1) k)) (fun z _ ↦ ?_) measurableSet_Ioi
    dsimp only [F]
    rw [← Real.exp_nat_mul, mul_comm (k : ℝ) (-z)]
    have hexp_eq : Real.exp (-q * z) * Real.exp (-z * (k : ℝ)) = Real.exp (-(q + k) * z) := by
      rw [← Real.exp_add]; congr 1; ring
    linear_combination ((-1 : ℝ) ^ k * Ring.choose (p - 1) k * (ψ z) ^ r) * hexp_eq.symm
  have hdom : HasSum (fun n ↦ ∫ z in Ioi 0, F n z)
      (∫ z in Ioi 0, (ψ z) ^ r * Real.exp (-q * z) * (1 - Real.exp (-z)) ^ (p - 1)) := by
    refine hasSum_integral_of_dominated_convergence bound
      (fun n ↦ (hFn_meas n).aestronglyMeasurable measurableSet_Ioi)
      (fun _ ↦ ae_of_all _ fun _ ↦ le_rfl)
      ?_ ?_ ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with z (hz : 0 < z)
      exact (hbound_hasSum z hz).summable
    · have hint_main := (integrableOn_z_bfwKernel hα hβ hp hq r).const_mul ((-1 : ℝ) ^ N)
      have hint_fin : ∀ m : ℕ, IntegrableOn
          (fun z ↦ ∑ k ∈ Finset.range m, (‖F k z‖ - (-1 : ℝ) ^ N * F k z)) (Ioi 0) := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm =>
          simp_rw [Finset.sum_range_succ]
          exact ihm.add ((hFn_int m).norm.sub ((hFn_int m).const_mul _))
      refine IntegrableOn.congr_fun (hint_main.add (hint_fin N)) (fun z (hz : 0 < z) ↦ ?_)
        measurableSet_Ioi
      exact ((hbound_hasSum z hz).tsum_eq).symm
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with z (hz : 0 < z)
      exact hFn_pointwise z hz
  have hGp := (Real.Gamma_pos_of_pos hp).ne'
  have hGq := (Real.Gamma_pos_of_pos hq).ne'
  refine (hdom.mul_left (Real.Gamma (p + q) / (Real.Gamma p * Real.Gamma q))).congr_fun fun n ↦ ?_
  have hint_eq : ∫ z in Ioi 0, F n z =
      ((-1 : ℝ) ^ n * Ring.choose (p - 1) n) *
        ∫ z in Ioi 0, (fwInvExponent α β (Real.log z)) ^ r * Real.exp (-(q + n) * z) := by
    rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ ?_
    dsimp only [F, ψ]
    rw [← Real.exp_nat_mul, mul_comm (n : ℝ) (-z)]
    have hexp_eq : Real.exp (-q * z) * Real.exp (-z * (n : ℝ)) = Real.exp (-(q + n) * z) := by
      rw [← Real.exp_add]; congr 1; ring
    linear_combination ((-1 : ℝ) ^ n * Ring.choose (p - 1) n *
      (fwInvExponent α β (Real.log z)) ^ r) * hexp_eq
  rw [hint_eq, ← alt_gamma_div_factorial_mul_gamma_eq_choose hp n, bfwMomentSeriesTerm_def]
  have hfn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  by_cases hGpn : Real.Gamma (p - (n : ℝ)) = 0
  · simp [hGpn]
  · field_simp [hGp, hGq, hfn, hGpn]

/-- Rigorous proof of Equation `(28a)` (Section 4, lines 407–410): for $\alpha, \beta, p, q > 0$
and every $t \in \mathbb{R}$, the power series $\sum_{r=0}^\infty \frac{t^r}{r!} \mu_r'$ converges
to `bfwMGF α β p q t`. -/
theorem hasSum_bfwMGF_powerSeries {α β p q : ℝ} (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p)
    (hq : 0 < q) (t : ℝ) :
    HasSum (fun r : ℕ ↦ t ^ r / (r.factorial : ℝ) * bfwRawMoment α β p q r)
      (bfwMGF α β p q t) := by
  rw [bfwMGF_def]
  let F : ℕ → ℝ → ℝ := fun r x ↦ t ^ r / (r.factorial : ℝ) * (x ^ (r : ℝ) * bfwPDFReal α β p q x)
  let bound : ℕ → ℝ → ℝ := fun r x ↦
    |t| ^ r / (r.factorial : ℝ) * (x ^ r * bfwPDFReal α β p q x)
  have hexp_hasSum : ∀ u : ℝ, HasSum (fun r : ℕ ↦ u ^ r / (r.factorial : ℝ)) (Real.exp u) := by
    intro u
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp u
  have hbound_hasSum : ∀ x : ℝ,
      HasSum (fun r : ℕ ↦ bound r x) (Real.exp (|t| * x) * bfwPDFReal α β p q x) := by
    intro x
    refine ((hexp_hasSum (|t| * x)).mul_right (bfwPDFReal α β p q x)).congr_fun fun r ↦ ?_
    dsimp only [bound]
    rw [mul_pow]; ring
  have hdom : HasSum (fun r : ℕ ↦ ∫ x in Ioi 0, F r x)
      (∫ x in Ioi 0, Real.exp (t * x) * bfwPDFReal α β p q x) := by
    refine hasSum_integral_of_dominated_convergence bound
      (fun r ↦ ?_) (fun r ↦ ?_) ?_ ?_ ?_
    · have hcont_rpow : ContinuousOn (fun x : ℝ ↦ x ^ (r : ℝ)) (Ioi 0) :=
        fun x (hx : 0 < x) ↦ (Real.continuousAt_rpow_const x r (Or.inl hx.ne')).continuousWithinAt
      exact ((hcont_rpow.mul (continuousOn_bfwPDFReal α β p q)).const_mul _).aestronglyMeasurable
        measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
      dsimp only [F, bound]
      rw [Real.rpow_natCast, Real.norm_eq_abs, abs_mul, abs_div, abs_pow,
        abs_of_pos (Nat.cast_pos.mpr r.factorial_pos : (0 : ℝ) < r.factorial),
        abs_mul, abs_of_pos (pow_pos hx r), abs_of_nonneg (bfwPDFReal_nonneg α β p q x)]
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
      exact (hbound_hasSum x).summable
    · refine (integrableOn_exp_mul_bfwPDFReal hα hβ hp hq |t|).congr_fun
        (fun x _ ↦ ?_) measurableSet_Ioi
      exact (hbound_hasSum x).tsum_eq.symm
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
      refine ((hexp_hasSum (t * x)).mul_right (bfwPDFReal α β p q x)).congr_fun fun r ↦ ?_
      dsimp only [F]
      rw [Real.rpow_natCast, mul_pow]; ring
  refine hdom.congr_fun fun r ↦ ?_
  dsimp only [F]
  rw [integral_const_mul, ← bfwRawMoment_def]

/-! ### Source-discrepancy witnesses for Theorem 3.1 and kurtosis -/

/-- Fisher and Kilicman's regularized negative-integer Gamma value
$\Gamma(-r) = \frac{(-1)^r}{r!} (\phi(r) - \gamma)$ with $\phi(r) = \sum_{i=1}^r \frac{1}{i}$
(Section 3.2, line 263). -/
def fisherKilicmanNegGamma (r : ℕ) : ℝ :=
  (-1 : ℝ) ^ r / (r.factorial : ℝ) *
    ((∑ i ∈ Finset.range r, (1 / ((i + 1 : ℕ) : ℝ))) - Real.eulerMascheroniConstant)

/-- Definitional expansion of `fisherKilicmanNegGamma`. -/
theorem fisherKilicmanNegGamma_def (r : ℕ) :
    fisherKilicmanNegGamma r =
      (-1 : ℝ) ^ r / (r.factorial : ℝ) *
        ((∑ i ∈ Finset.range r, (1 / ((i + 1 : ℕ) : ℝ))) - Real.eulerMascheroniConstant) := by
  rfl

/-- For every $r \in \mathbb{N}$, Fisher and Kilicman's regularized expression disagrees with the
standard analytic continuation `Real.Gamma (-r) = 0`. -/
theorem fisherKilicmanNegGamma_ne_gamma (r : ℕ) :
    fisherKilicmanNegGamma r ≠ Real.Gamma (-(r : ℝ)) := by
  rw [Real.Gamma_neg_nat_eq_zero, fisherKilicmanNegGamma_def, ne_eq, mul_eq_zero, not_or]
  refine ⟨div_ne_zero (pow_ne_zero r (by norm_num : (-1 : ℝ) ≠ 0))
    (Nat.cast_ne_zero.mpr r.factorial_ne_zero), ?_⟩
  rcases r with _ | r
  · simp only [Finset.range_zero, Finset.sum_empty, zero_sub, neg_eq_zero]
    linarith [Real.one_half_lt_eulerMascheroniConstant]
  · have h1 : (1 : ℝ) ≤ ∑ i ∈ Finset.range (r + 1), (1 / ((i + 1 : ℕ) : ℝ)) := by
      rw [Finset.sum_range_succ']
      have hnn : 0 ≤ ∑ k ∈ Finset.range r, (1 / ((k + 1 + 1 : ℕ) : ℝ)) :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      simp only [one_div] at hnn
      push_cast at hnn
      norm_num
      linarith
    linarith [Real.eulerMascheroniConstant_lt_two_thirds]

/-- Non-integrability of Euler's Gamma kernel $t \mapsto e^{-tc} t^{\nu - 1}$ on $(0, \infty)$ for
all $\nu \le 0$ and $c > 0$, invalidating the step at lines 328–335 of `BFWED.tex`. -/
theorem not_integrableOn_neg_gamma_kernel {ν c : ℝ} (hν : ν ≤ 0) (hc : 0 < c) :
    ¬IntegrableOn (fun t : ℝ ↦ Real.exp (-t * c) * t ^ (ν - 1)) (Ioi 0) := by
  intro hint
  have hIoc : IntegrableOn (fun t : ℝ ↦ Real.exp (-t * c) * t ^ (ν - 1)) (Ioc 0 1) :=
    hint.mono_set Ioc_subset_Ioi_self
  have hinv_Ioc : IntegrableOn (fun t : ℝ ↦ t⁻¹) (Ioc 0 1) := by
    refine ((hIoc.const_mul (Real.exp c)).mono'
      ((ContinuousOn.inv₀ continuousOn_id fun _ (hx : _ ∈ Ioc (0 : ℝ) 1) ↦
        hx.1.ne').aestronglyMeasurable measurableSet_Ioc) ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ⟨ht0, ht1⟩
    rw [Real.norm_of_nonneg (inv_nonneg.mpr ht0.le), ← Real.rpow_neg_one]
    have hrpow : t ^ (-1 : ℝ) ≤ t ^ (ν - 1) :=
      Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by linarith)
    have hexp : 1 ≤ Real.exp c * Real.exp (-t * c) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]
      nlinarith
    calc t ^ (-1 : ℝ) = 1 * t ^ (-1 : ℝ) := (one_mul _).symm
      _ ≤ (Real.exp c * Real.exp (-t * c)) * t ^ (ν - 1) :=
          mul_le_mul hexp hrpow (Real.rpow_nonneg ht0.le _) (by positivity)
      _ = Real.exp c * (Real.exp (-t * c) * t ^ (ν - 1)) := by ring
  have hnot : ¬IntegrableOn (fun t : ℝ ↦ t ^ (-1 : ℝ)) (Ioo (0 : ℝ) 1) := by
    rw [intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one]
    norm_num
  exact hnot ((hinv_Ioc.mono_set Ioo_subset_Ioc_self).congr_fun
    (fun t ht ↦ (Real.rpow_neg_one t).symm) measurableSet_Ioo)

/-- Non-integrability of the intermediate integrand at line 314 of `BFWED.tex` after expanding
$e^{-(q+n)e^{\alpha x - \beta / x}}$ inside $\int_0^\infty$. -/
theorem not_integrableOn_paper_double_expansion_integrand {α β r : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (m : ℕ) :
    ¬IntegrableOn (fun x : ℝ ↦
      x ^ r * (α + β / x ^ 2) * Real.exp ((m + 1 : ℝ) * α * x) *
        Real.exp (-((m + 1 : ℝ) * (β / x)))) (Ioi 0) := by
  intro hint
  have hlim : Tendsto (fun x : ℝ ↦
      x ^ (-r) * Real.exp (-((m + 1 : ℝ) * α) * x)) atTop (𝓝 0) :=
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (-r) ((m + 1 : ℝ) * α) (by positivity)
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hlim (α * Real.exp (-((m + 1 : ℝ) * β))) (by positivity)
  let B := max 1 M
  have hnot : ¬IntegrableOn (fun x : ℝ ↦ x ^ (0 : ℝ)) (Ioi B) :=
    not_integrableOn_Ioi_rpow_of_neg_one_le (by norm_num)
  refine hnot ((hint.mono_set (Ioi_subset_Ioi (zero_le_one.trans (le_max_left 1 M)))).mono'
    (Continuous.aestronglyMeasurable (by fun_prop)) ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : B < x)
  have hx1 : 1 < x := (le_max_left 1 M).trans_lt hx
  have hx0 : 0 < x := zero_lt_one.trans hx1
  have hMx : x ^ (-r) * Real.exp (-((m + 1 : ℝ) * α) * x) ≤
      α * Real.exp (-((m + 1 : ℝ) * β)) := by
    have hd := hM x ((le_max_right 1 M).trans hx.le)
    rw [Real.dist_eq, sub_zero, abs_of_pos (mul_pos (Real.rpow_pos_of_pos hx0 _) (Real.exp_pos _))]
      at hd
    exact hd.le
  have h1_le : (1 : ℝ) ≤ α * Real.exp (-((m + 1 : ℝ) * β)) *
      x ^ r * Real.exp ((m + 1 : ℝ) * α * x) := by
    have hexp_inv : Real.exp (-((m + 1 : ℝ) * α) * x) * Real.exp ((m + 1 : ℝ) * α * x) = 1 := by
      rw [← Real.exp_add]; simp
    have hrpow_inv : x ^ (-r) * x ^ r = 1 := by
      rw [← Real.rpow_add hx0]; simp
    calc (1 : ℝ) = (x ^ (-r) * Real.exp (-((m + 1 : ℝ) * α) * x)) *
          (x ^ r * Real.exp ((m + 1 : ℝ) * α * x)) := by
          calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
            _ = (x ^ (-r) * x ^ r) *
                (Real.exp (-((m + 1 : ℝ) * α) * x) * Real.exp ((m + 1 : ℝ) * α * x)) := by
                rw [hrpow_inv, hexp_inv]
            _ = _ := by ring
      _ ≤ (α * Real.exp (-((m + 1 : ℝ) * β))) *
          (x ^ r * Real.exp ((m + 1 : ℝ) * α * x)) := by gcongr
      _ = _ := by ring
  have hcoeff_le : α ≤ α + β / x ^ 2 := le_add_of_nonneg_right (by positivity)
  have hexp_beta_le : Real.exp (-((m + 1 : ℝ) * β)) ≤ Real.exp (-((m + 1 : ℝ) * (β / x))) := by
    rw [Real.exp_le_exp]
    have hdiv : β / x ≤ β := div_le_self hβ.le hx1.le
    nlinarith
  rw [Real.rpow_zero, Real.norm_of_nonneg zero_le_one]
  calc (1 : ℝ) ≤ α * Real.exp (-((m + 1 : ℝ) * β)) *
        x ^ r * Real.exp ((m + 1 : ℝ) * α * x) := h1_le
    _ = x ^ r * α * Real.exp ((m + 1 : ℝ) * α * x) * Real.exp (-((m + 1 : ℝ) * β)) := by ring
    _ ≤ x ^ r * (α + β / x ^ 2) * Real.exp ((m + 1 : ℝ) * α * x) *
          Real.exp (-((m + 1 : ℝ) * (β / x))) := by gcongr

/-- Non-integrability of the first inner integral at line 328 of `BFWED.tex` whenever
$-1 \le r + \ell$ (in particular for all $r \ge 0$ and $\ell \in \mathbb{N}$). -/
theorem not_integrableOn_paper_triple_expansion_integrand {α β r : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (m l : ℕ) (hrl : -1 ≤ r + (l : ℝ)) :
    ¬IntegrableOn (fun x : ℝ ↦
      α * x ^ (r + (l : ℝ)) * Real.exp (-((m + 1 : ℝ) * (β / x)))) (Ioi 0) := by
  intro hint
  let c := α * Real.exp (-((m + 1 : ℝ) * β))
  have hc : 0 < c := by positivity
  have hnot : ¬IntegrableOn (fun x : ℝ ↦ x ^ (r + (l : ℝ))) (Ioi (1 : ℝ)) :=
    not_integrableOn_Ioi_rpow_of_neg_one_le hrl
  refine hnot (((hint.mono_set (Ioi_subset_Ioi zero_le_one)).const_mul c⁻¹).mono'
    ((ContinuousOn.rpow_const continuousOn_id fun _ hx ↦
      Or.inl (zero_lt_one.trans hx).ne').aestronglyMeasurable measurableSet_Ioi) ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 1 < x)
  have hx0 : 0 < x := zero_lt_one.trans hx
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _)]
  have hexp_beta_le : Real.exp (-((m + 1 : ℝ) * β)) ≤ Real.exp (-((m + 1 : ℝ) * (β / x))) := by
    rw [Real.exp_le_exp]
    have hdiv : β / x ≤ β := div_le_self hβ.le hx.le
    nlinarith
  have hle : c * x ^ (r + (l : ℝ)) ≤
      α * x ^ (r + (l : ℝ)) * Real.exp (-((m + 1 : ℝ) * (β / x))) := by
    dsimp only [c]
    calc α * Real.exp (-((m + 1 : ℝ) * β)) * x ^ (r + (l : ℝ))
        = α * x ^ (r + (l : ℝ)) * Real.exp (-((m + 1 : ℝ) * β)) := by ring
      _ ≤ α * x ^ (r + (l : ℝ)) * Real.exp (-((m + 1 : ℝ) * (β / x))) := by gcongr
  calc x ^ (r + (l : ℝ)) = c⁻¹ * (c * x ^ (r + (l : ℝ))) := by
        rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
    _ ≤ c⁻¹ * (α * x ^ (r + (l : ℝ)) * Real.exp (-((m + 1 : ℝ) * (β / x)))) :=
        mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hc.le)

/-- Individual $(n, m, \ell)$-th term of the compiled triple-series moment formula
`\label{26}` (Section 3.2, line 275). -/
def bfwPaperMomentTripleTerm (α β p q r : ℝ) (n m l : ℕ) : ℝ :=
  ((-1 : ℝ) ^ (n + m) * (q + n) ^ m * ((m + 1 : ℕ) : ℝ) ^ (r + 2 * (l : ℝ) + 1) *
      α ^ l * β ^ (r + (l : ℝ) + 1)) /
    ((n.factorial : ℝ) * (m.factorial : ℝ) * (l.factorial : ℝ) * Real.Gamma (p - n)) *
    (α * Real.Gamma (-r - l - 1) + Real.Gamma (-r - l + 1) / (((m + 1 : ℕ) : ℝ) ^ 2 * β))

/-- Definitional expansion of `bfwPaperMomentTripleTerm`. -/
theorem bfwPaperMomentTripleTerm_def (α β p q r : ℝ) (n m l : ℕ) :
    bfwPaperMomentTripleTerm α β p q r n m l =
      ((-1 : ℝ) ^ (n + m) * (q + n) ^ m * ((m + 1 : ℕ) : ℝ) ^ (r + 2 * (l : ℝ) + 1) *
          α ^ l * β ^ (r + (l : ℝ) + 1)) /
        ((n.factorial : ℝ) * (m.factorial : ℝ) * (l.factorial : ℝ) * Real.Gamma (p - n)) *
        (α * Real.Gamma (-r - l - 1) +
          Real.Gamma (-r - l + 1) / (((m + 1 : ℕ) : ℝ) ^ 2 * β)) := by rfl

/-- Counterexample disproving Theorem 3.1 (`\label{26}`) at
$(\alpha, \beta, p, q, r) = (1, 10, 1, 1, 0)$: the true zeroth moment equals `1`, whereas under
standard `Real.Gamma` the triple series evaluates to $1 - e^{-1} \ne 1$. -/
theorem bfwRawMoment_ne_paper_triple_series :
    bfwRawMoment 1 10 1 1 0 ≠
      (Real.Gamma (1 + 1) / Real.Gamma 1) *
        ∑' n : ℕ, ∑' m : ℕ, ∑' l : ℕ, bfwPaperMomentTripleTerm 1 10 1 1 0 n m l := by
  rw [bfwRawMoment_zero one_pos (by norm_num) one_pos one_pos]
  have hG2 : Real.Gamma (1 + 1 : ℝ) = 1 := by
    rw [Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
  rw [hG2, Real.Gamma_one, div_one, one_mul]
  have hterm_n_pos : ∀ (n m l : ℕ), 1 ≤ n → bfwPaperMomentTripleTerm 1 10 1 1 0 n m l = 0 := by
    intro n m l hn
    have hsub : (1 : ℝ) - (n : ℝ) = -((n - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hn]; push_cast; ring
    rw [bfwPaperMomentTripleTerm_def, hsub, Real.Gamma_neg_nat_eq_zero,
      mul_zero, div_zero, zero_mul]
  have hterm_l_pos : ∀ (m l : ℕ), 1 ≤ l → bfwPaperMomentTripleTerm 1 10 1 1 0 0 m l = 0 := by
    intro m l hl
    have hsub1 : -(0 : ℝ) - (l : ℝ) - 1 = -((l + 1 : ℕ) : ℝ) := by push_cast; ring
    have hsub2 : -(0 : ℝ) - (l : ℝ) + 1 = -((l - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hl]; push_cast; ring
    rw [bfwPaperMomentTripleTerm_def, hsub1, hsub2, Real.Gamma_neg_nat_eq_zero,
      Real.Gamma_neg_nat_eq_zero, mul_zero, zero_div, add_zero, mul_zero]
  have hterm_00 : ∀ m : ℕ,
      bfwPaperMomentTripleTerm 1 10 1 1 0 0 m 0 = (-1 : ℝ) ^ m / ((m + 1).factorial : ℝ) := by
    intro m
    have hsub1 : -(0 : ℝ) - ((0 : ℕ) : ℝ) - 1 = -((1 : ℕ) : ℝ) := by norm_num
    have hsub2 : -(0 : ℝ) - ((0 : ℕ) : ℝ) + 1 = 1 := by norm_num
    rw [bfwPaperMomentTripleTerm_def, hsub1, hsub2, Real.Gamma_neg_nat_eq_zero]
    simp only [Nat.cast_zero, sub_zero, Real.Gamma_one, mul_one, mul_zero, zero_add, add_zero,
      one_pow, Real.rpow_one, Nat.factorial_zero, Nat.cast_one, one_mul]
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hfm : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    rw [Nat.factorial_succ, Nat.cast_mul]
    field_simp [hm1, hfm]
  have hsum_l : ∀ m : ℕ,
      (∑' l : ℕ, bfwPaperMomentTripleTerm 1 10 1 1 0 0 m l) =
        (-1 : ℝ) ^ m / ((m + 1).factorial : ℝ) := by
    intro m
    rw [tsum_eq_single 0 (fun l hl ↦ hterm_l_pos m l (Nat.pos_of_ne_zero hl)), hterm_00 m]
  have hsum_m :
      (∑' m : ℕ, ∑' l : ℕ, bfwPaperMomentTripleTerm 1 10 1 1 0 0 m l) = 1 - Real.exp (-1) := by
    simp_rw [hsum_l]
    have hexp : HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ k / (k.factorial : ℝ)) (Real.exp (-1)) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp (-1 : ℝ)
    have hexp' : HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ k / (k.factorial : ℝ))
        ((Real.exp (-1) - 1) +
          ∑ i ∈ Finset.range 1, (-1 : ℝ) ^ i / (i.factorial : ℝ)) := by
      simpa using hexp
    have hshift := (hasSum_nat_add_iff 1).mpr hexp'
    have hneg : HasSum (fun m : ℕ ↦ (-1 : ℝ) ^ m / ((m + 1).factorial : ℝ))
        (-(Real.exp (-1) - 1)) := by
      refine hshift.neg.congr_fun fun m ↦ ?_
      rw [pow_succ]; ring
    convert hneg.tsum_eq using 1
    ring
  have hsum_n :
      (∑' n : ℕ, ∑' m : ℕ, ∑' l : ℕ, bfwPaperMomentTripleTerm 1 10 1 1 0 n m l) =
        1 - Real.exp (-1) := by
    rw [tsum_eq_single 0, hsum_m]
    intro n hn
    simp [hterm_n_pos n _ _ (Nat.pos_of_ne_zero hn)]
  rw [hsum_n]
  linarith [Real.exp_pos (-1)]

private lemma exp_five_sixths_lt : Real.exp (5 / 6 : ℝ) < 2305 / 1000 := by
  have hb := Real.exp_bound' (x := (5 / 6 : ℝ)) (by norm_num) (by norm_num) (n := 5) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hb
  norm_num at hb
  linarith

private lemma exp_neg_exp_five_sixths_gt : (100 / 1005 : ℝ) < Real.exp (-Real.exp (5 / 6 : ℝ)) := by
  have hb := Real.exp_bound' (x := (461 / 600 : ℝ)) (by norm_num) (by norm_num) (n := 5)
    (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hb
  norm_num at hb
  have h1 : Real.exp (461 / 600 : ℝ) < 2158 / 1000 := by linarith
  have h3 : Real.exp (2305 / 1000 : ℝ) < 1005 / 100 := by
    have heq : Real.exp (2305 / 1000 : ℝ) = (Real.exp (461 / 600 : ℝ)) ^ 3 := by
      rw [← Real.exp_nat_mul]; congr 1; norm_num
    rw [heq]
    calc (Real.exp (461 / 600 : ℝ)) ^ 3 < (2158 / 1000 : ℝ) ^ 3 :=
          pow_lt_pow_left₀ h1 (Real.exp_nonneg _) (by norm_num)
      _ < 1005 / 100 := by norm_num
  have h4 : Real.exp (Real.exp (5 / 6 : ℝ)) < 1005 / 100 :=
    (Real.exp_lt_exp.mpr exp_five_sixths_lt).trans h3
  rw [Real.exp_neg, inv_eq_one_div]
  exact (div_lt_div_iff₀ (by norm_num) (Real.exp_pos _)).mpr (by linarith)

private lemma bfwRawMoment_two_lt_three_one :
    bfwRawMoment 1 1 1 1 2 < bfwRawMoment 1 1 1 1 3 := by
  have hi2 := integrableOn_rpow_mul_bfwPDFReal one_pos one_pos one_pos one_pos 2
  have hi3 := integrableOn_rpow_mul_bfwPDFReal one_pos one_pos one_pos one_pos 3
  have hdiff : bfwRawMoment 1 1 1 1 3 - bfwRawMoment 1 1 1 1 2 =
      ∫ x in Ioi 0, x ^ 2 * (x - 1) * fwPDFReal 1 1 x := by
    rw [bfwRawMoment_def, bfwRawMoment_def, ← integral_sub hi3 hi2]
    refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
    rw [bfwPDFReal_one_one, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
    ring
  let g : ℝ → ℝ := fun x ↦ x ^ 2 * (x - 1) * fwPDFReal 1 1 x
  have hg_int : IntegrableOn g (Ioi 0) := by
    refine (hi3.sub hi2).congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
    dsimp only [g]
    rw [Pi.sub_apply, bfwPDFReal_one_one, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
    ring
  have hunion1 : Ioc (0 : ℝ) 1 ∪ Ioi 1 = Ioi 0 := Ioc_union_Ioi_eq_Ioi zero_le_one
  have hunion2 : Ioc (1 : ℝ) (3 / 2) ∪ Ioi (3 / 2) = Ioi 1 := Ioc_union_Ioi_eq_Ioi (by norm_num)
  have hsplit1 : ∫ x in Ioi 0, g x = (∫ x in Ioc 0 1, g x) + (∫ x in Ioi 1, g x) := by
    rw [← hunion1, setIntegral_union (Ioc_disjoint_Ioi_same) measurableSet_Ioi
      (hg_int.mono_set Ioc_subset_Ioi_self) (hg_int.mono_set (Ioi_subset_Ioi zero_le_one))]
  have hsplit2 : ∫ x in Ioi 1, g x = (∫ x in Ioc 1 (3 / 2), g x) + (∫ x in Ioi (3 / 2), g x) := by
    rw [← hunion2, setIntegral_union (Ioc_disjoint_Ioi_same) measurableSet_Ioi
      (hg_int.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi zero_le_one)))
      (hg_int.mono_set (Ioi_subset_Ioi (by norm_num)))]
  have hfw_int : IntegrableOn (fwPDFReal 1 1) (Ioi 0) := by
    refine (integrableOn_rpow_mul_bfwPDFReal one_pos one_pos one_pos one_pos 0).congr_fun
      (fun x (hx : 0 < x) ↦ ?_) measurableSet_Ioi
    simp [bfwPDFReal_one_one]
  have hint_fw_Ioi_one : ∫ x in Ioi (1 : ℝ), fwPDFReal 1 1 x = Real.exp (-1) := by
    rw [integral_Ioi_of_cdf_primitive zero_le_one (continuous_fwCDF 1 1)
      (tendsto_fwCDF_atTop one_pos one_pos) (fwPDFReal_nonneg 1 1)
      (fun _ hx ↦ hasDerivAt_fwCDF one_pos one_pos hx),
      fwCDF_of_pos one_pos one_pos one_pos, fwExponent_def]
    norm_num
  have hint_fw_Ioc : ∫ x in Ioc (0 : ℝ) 1, fwPDFReal 1 1 x = 1 - Real.exp (-1) := by
    have h1 := integral_fwPDFReal_Ioi one_pos one_pos
    rw [← hunion1, setIntegral_union (Ioc_disjoint_Ioi_same) measurableSet_Ioi
      (hfw_int.mono_set Ioc_subset_Ioi_self)
      (hfw_int.mono_set (Ioi_subset_Ioi zero_le_one)), hint_fw_Ioi_one] at h1
    linarith
  have hint_fw_Ioi_32 : ∫ x in Ioi (3 / 2 : ℝ), fwPDFReal 1 1 x = Real.exp (-Real.exp (5 / 6)) := by
    rw [integral_Ioi_of_cdf_primitive (by norm_num : (0 : ℝ) ≤ 3 / 2) (continuous_fwCDF 1 1)
      (tendsto_fwCDF_atTop one_pos one_pos) (fwPDFReal_nonneg 1 1)
      (fun _ hx ↦ hasDerivAt_fwCDF one_pos one_pos hx),
      fwCDF_of_pos one_pos one_pos (by norm_num), fwExponent_def]
    norm_num
  have hb1 : -(4 / 27 : ℝ) * (1 - Real.exp (-1)) ≤ ∫ x in Ioc 0 1, g x := by
    rw [← hint_fw_Ioc, ← MeasureTheory.integral_const_mul]
    refine setIntegral_mono_on ((hfw_int.mono_set Ioc_subset_Ioi_self).const_mul _)
      (hg_int.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc fun x ⟨hx0, _⟩ ↦ ?_
    dsimp only [g]
    have hpoly : -(4 / 27 : ℝ) ≤ x ^ 2 * (x - 1) := by
      have hsq : 0 ≤ (x - 2 / 3) ^ 2 * (x + 1 / 3) := by positivity
      linarith
    exact mul_le_mul_of_nonneg_right hpoly (fwPDFReal_nonneg 1 1 x)
  have hb2 : 0 ≤ ∫ x in Ioc (1 : ℝ) (3 / 2), g x := by
    refine setIntegral_nonneg measurableSet_Ioc fun x ⟨hx1, _⟩ ↦ ?_
    dsimp only [g]
    have hpoly : 0 ≤ x ^ 2 * (x - 1) := mul_nonneg (sq_nonneg x) (by linarith)
    exact mul_nonneg hpoly (fwPDFReal_nonneg 1 1 x)
  have hb3 : (9 / 8 : ℝ) * Real.exp (-Real.exp (5 / 6)) ≤ ∫ x in Ioi (3 / 2), g x := by
    rw [← hint_fw_Ioi_32, ← MeasureTheory.integral_const_mul]
    refine setIntegral_mono_on
      ((hfw_int.mono_set (Ioi_subset_Ioi (by norm_num))).const_mul _)
      (hg_int.mono_set (Ioi_subset_Ioi (by norm_num))) measurableSet_Ioi fun x (hx : 3 / 2 < x) ↦ ?_
    dsimp only [g]
    have hpoly : (9 / 8 : ℝ) ≤ x ^ 2 * (x - 1) := by nlinarith
    exact mul_le_mul_of_nonneg_right hpoly (fwPDFReal_nonneg 1 1 x)
  have hnum : 0 < (9 / 8 : ℝ) * Real.exp (-Real.exp (5 / 6)) - (4 / 27) * (1 - Real.exp (-1)) := by
    have he1 := exp_neg_exp_five_sixths_gt
    have he2 : (36 / 100 : ℝ) < Real.exp (-1) := by linarith [Real.exp_neg_one_gt_d9]
    linarith
  have hg_eq : (∫ x in Ioi 0, g x) = bfwRawMoment 1 1 1 1 3 - bfwRawMoment 1 1 1 1 2 :=
    hdiff.symm
  linarith

/-- Counterexample disproving the compiled kurtosis formula at line 365 of `BFWED.tex`
at $(\alpha, \beta, p, q) = (1, 1, 1, 1)$:
`bfwKurtosis 1 1 1 1 ≠ bfwPaperKurtosis 1 1 1 1`. -/
theorem bfwKurtosis_ne_bfwPaperKurtosis :
    bfwKurtosis 1 1 1 1 ≠ bfwPaperKurtosis 1 1 1 1 := by
  rw [bfwKurtosis_def, bfwPaperKurtosis_def]
  have hvar : bfwVariance 1 1 1 1 ≠ 0 :=
    (bfwVariance_pos one_pos one_pos one_pos one_pos).ne'
  have hmean : bfwMean 1 1 1 1 ≠ 0 :=
    (bfwMean_pos one_pos one_pos one_pos one_pos).ne'
  have hm23 : bfwRawMoment 1 1 1 1 3 ≠ bfwRawMoment 1 1 1 1 2 :=
    bfwRawMoment_two_lt_three_one.ne'
  intro heq
  have hnum := (div_left_inj₀ (pow_ne_zero 2 hvar)).mp heq
  have hprod : 4 * bfwMean 1 1 1 1 * (bfwRawMoment 1 1 1 1 3 - bfwRawMoment 1 1 1 1 2) = 0 := by
    linear_combination -hnum
  rcases mul_eq_zero.mp hprod with h1 | h2
  · rcases mul_eq_zero.mp h1 with h4 | hm
    · norm_num at h4
    · exact hmean hm
  · exact hm23 (sub_eq_zero.mp h2)

end Papers.arxiv_1703_05757
