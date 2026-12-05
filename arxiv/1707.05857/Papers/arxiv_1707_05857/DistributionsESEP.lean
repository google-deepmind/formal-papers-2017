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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Density
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.GeneralizedNormal.Basic
public import TauCeti.Probability.Distributions.Laplace.Basic
public import TauCeti.Probability.Distributions.StudentT.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Affine
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.PDF
import TauCeti.Probability.Distributions.GeneralizedNormal.Relations

/-!
# Epsilon-Skew Scale Factors, Half-Line Integrals, and ESEP Distribution

This module formalizes in Lean with standard axioms the shared asymmetry scale factor, half-line
Euler-type integrals, the epsilon-skew exponential power ($\mathrm{ESEP}$) density, probability
measure, Gaussian/Laplace specializations, central moments, sample log-likelihood, score partial
derivatives, and iterative reweighting algorithm (IRA) estimating equations for
`arXiv:1707.05857v1` (Sections 2, 2.1, and 2.2).

## Main declarations

* `Papers.arxiv_1707_05857.skewScaleFactor`: the asymmetry factor
  $1 - \mathrm{sign}(u)\varepsilon$.
* `Papers.arxiv_1707_05857.esepPDFReal`, `esepPDF`, `esepMeasure`: density and probability
  measure of $\mathrm{ESEP}(\theta, \sigma, \varepsilon, \alpha)$, with Gaussian ($\varepsilon = 0,
  \alpha = 2$) and Laplace ($\varepsilon = 0, \alpha = 1$) specializations and central moments.
* `Papers.arxiv_1707_05857.esepSingleLogLik`, `esepSampleLogLik`, `esepWeight`, `esepIRAStep`:
  log-likelihood, score derivatives, weight function, one-step IRA operator, and fixed-point
  equivalence with the zero-score likelihood equations.

## Source correspondence

* Section 2, Definition 2.1, Equation (2.2), and the half-line Gamma integral (line 125).
* Section 2.1, Equations (2.3)–(2.10).
* Section 2.2, Steps 1–6 (lines 156–181): one-step IRA update and stopping rule.

## Formalization notes

* In Section 2.1, Equation (2.6) displays $\frac{\partial}{\partial\varepsilon}\log L$ without its
  leading minus sign; differentiating the negative exponent term
  $-|x_i - \theta|^\alpha / (\sqrt{2}(1 - \mathrm{sign}(x_i - \theta)\varepsilon)\sigma)^\alpha$
  with respect to $\varepsilon$ yields the opposite sign (`hasDerivAt_esepSampleLogLik_eps` and
  `counterexample_esep_logLik_deriv_eps_sign`). Setting the derivative equal to zero gives the same
  estimating equation (2.9).
* In Section 2.2, Step 5 (line 177) prints $\hat{\varepsilon}^{(k+1)}$ in the RHS denominator
  rather than $\hat{\varepsilon}^{(k)}$; `esepIRAStep` formalizes the explicit update (with
  fixed-point equivalence `esepIRAStep_fixedPoint_iff_score_eq_zero`), alongside the literal
  implicit Step 5 relation `esepIRAStep5Implicit`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

namespace Papers.arxiv_1707_05857

/-! ### Asymmetry scale factor and half-line decomposition helpers -/

/-- The epsilon-skew scale factor $1 - \mathrm{sign}(u)\varepsilon$ multiplying $\sqrt{2}\sigma$
on either side of the location parameter. -/
def skewScaleFactor (ε u : ℝ) : ℝ :=
  1 - Real.sign u * ε

/-- Unfolding identity for `skewScaleFactor`. -/
theorem skewScaleFactor_def (ε u : ℝ) : skewScaleFactor ε u = 1 - Real.sign u * ε :=
  rfl

/-- On the positive half-line the asymmetry scale factor equals $1 - \varepsilon$. -/
@[simp, grind =]
theorem skewScaleFactor_of_pos {ε u : ℝ} (hu : 0 < u) : skewScaleFactor ε u = 1 - ε := by
  rw [skewScaleFactor, Real.sign_of_pos hu, one_mul]

/-- On the negative half-line the asymmetry scale factor equals $1 + \varepsilon$. -/
@[simp, grind =]
theorem skewScaleFactor_of_neg {ε u : ℝ} (hu : u < 0) : skewScaleFactor ε u = 1 + ε := by
  rw [skewScaleFactor, Real.sign_of_neg hu]
  ring

/-- At the origin the asymmetry scale factor equals $1$. -/
@[simp, grind =]
theorem skewScaleFactor_zero (ε : ℝ) : skewScaleFactor ε 0 = 1 := by
  rw [skewScaleFactor, Real.sign_zero, zero_mul, sub_zero]

/-- At zero skewness parameter the asymmetry scale factor equals $1$ everywhere. -/
@[simp, grind =]
theorem skewScaleFactor_zero_left (u : ℝ) : skewScaleFactor 0 u = 1 := by
  rw [skewScaleFactor, mul_zero, sub_zero]

/-- Negating the argument of `skewScaleFactor` negates the skewness parameter. -/
@[simp]
theorem skewScaleFactor_neg (ε u : ℝ) : skewScaleFactor ε (-u) = skewScaleFactor (-ε) u := by
  rw [skewScaleFactor, skewScaleFactor, Real.sign_neg]
  ring

/-- Rescaling the argument by a positive constant preserves `skewScaleFactor`. -/
theorem skewScaleFactor_mul_pos {ε u c : ℝ} (hc : 0 < c) :
    skewScaleFactor ε (c * u) = skewScaleFactor ε u := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · rw [skewScaleFactor_of_neg (mul_neg_of_pos_of_neg hc hu), skewScaleFactor_of_neg hu]
  · rw [mul_zero]
  · rw [skewScaleFactor_of_pos (mul_pos hc hu), skewScaleFactor_of_pos hu]

/-- For $\varepsilon \in (-1, 1)$, the asymmetry scale factor is strictly positive everywhere. -/
theorem skewScaleFactor_pos {ε : ℝ} (hε : ε ∈ Ioo (-1) 1) (u : ℝ) :
    0 < skewScaleFactor ε u := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · rw [skewScaleFactor_of_neg hu]
    linarith [hε.1]
  · rw [skewScaleFactor_zero]
    exact one_pos
  · rw [skewScaleFactor_of_pos hu]
    linarith [hε.2]

/-- For $\varepsilon \in (-1, 1)$, the asymmetry scale factor is nonzero everywhere. -/
theorem skewScaleFactor_ne_zero {ε : ℝ} (hε : ε ∈ Ioo (-1) 1) (u : ℝ) :
    skewScaleFactor ε u ≠ 0 :=
  (skewScaleFactor_pos hε u).ne'

/-- Measurability of `Real.sign`. -/
theorem measurable_real_sign : Measurable Real.sign := by
  unfold Real.sign
  exact Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite measurableSet_Ioi measurable_const measurable_const)

/-- Measurability of `skewScaleFactor` in its second argument. -/
@[fun_prop]
theorem measurable_skewScaleFactor (ε : ℝ) : Measurable (skewScaleFactor ε) := by
  unfold skewScaleFactor
  exact measurable_const.sub (measurable_real_sign.mul measurable_const)

/-- Pointwise identity $|u| \cdot \mathrm{sign}(u) = u$ on $\mathbb{R}$. -/
theorem abs_mul_sign (u : ℝ) : |u| * Real.sign u = u := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · rw [abs_of_neg hu, Real.sign_of_neg hu]
    ring
  · simp
  · rw [abs_of_pos hu, Real.sign_of_pos hu, mul_one]

/-- Away from zero, $\mathrm{sign}(u)^2 = 1$. -/
theorem sign_sq_of_ne_zero {u : ℝ} (hu : u ≠ 0) : Real.sign u ^ 2 = 1 := by
  rcases hu.lt_or_gt with h | h
  · rw [Real.sign_of_neg h]
    norm_num
  · rw [Real.sign_of_pos h]
    norm_num

/-- Decomposes integrability and Lebesgue integration on $\mathbb{R}$ across a location point
$\theta$ into two integrals over $(0, \infty)$ without touching the measure-zero singleton
$\{\theta\}$. -/
theorem integrable_and_integral_eq_add_Ioi {f : ℝ → ℝ} (θ : ℝ)
    (hneg : IntegrableOn (fun y ↦ f (θ - y)) (Ioi 0))
    (hpos : IntegrableOn (fun y ↦ f (θ + y)) (Ioi 0)) :
    Integrable f ∧
      ∫ x : ℝ, f x = (∫ y in Ioi (0 : ℝ), f (θ - y)) + ∫ y in Ioi (0 : ℝ), f (θ + y) := by
  let g : ℝ → ℝ := fun y ↦ f (θ + y)
  have hg_pos : IntegrableOn g (Ioi 0) := hpos
  have hg_neg_Ioi : IntegrableOn (fun y ↦ g (-y)) (Ioi 0) := by
    simpa only [g, sub_eq_add_neg] using hneg
  have hg_neg_Ici : IntegrableOn (fun y ↦ g (-y)) (Ici 0) :=
    hg_neg_Ioi.congr_set_ae Ioi_ae_eq_Ici.symm
  have hg_Iic : IntegrableOn g (Iic 0) := by
    have hmap : Measure.map (fun y : ℝ ↦ -y) (volume : Measure ℝ) = volume :=
      Measure.map_neg_eq_self volume
    have he := (Homeomorph.neg ℝ).measurableEmbedding
    have hiff := he.integrableOn_map_iff (μ := (volume : Measure ℝ)) (f := g) (s := Iic 0)
    have hmap' : Measure.map (⇑(Homeomorph.neg ℝ)) (volume : Measure ℝ) = volume := hmap
    rw [hmap'] at hiff
    refine hiff.mpr ?_
    simpa only [Function.comp_def, Homeomorph.coe_neg, neg_preimage, neg_Iic, neg_zero] using
      hg_neg_Ici
  have hg_int : Integrable g := by
    rw [← integrableOn_univ, ← Iic_union_Ioi]
    exact hg_Iic.union hg_pos
  have hf_int : Integrable f := by
    have h := hg_int.comp_sub_right θ
    refine h.congr (ae_of_all _ fun t ↦ ?_)
    simp only [g, add_sub_cancel]
  refine ⟨hf_int, ?_⟩
  have hshift : ∫ x : ℝ, f x = ∫ y : ℝ, g y := by
    simpa only [g] using (integral_add_left_eq_self f θ).symm
  rw [hshift, ← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
    setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hg_Iic hg_pos]
  congr 1
  have hcomp := integral_comp_neg_Iic (0 : ℝ) (fun u ↦ g (-u))
  simp only [neg_neg, neg_zero] at hcomp
  simpa only [g, sub_eq_add_neg] using hcomp

/-! ### Half-line Gamma integral and ESEP distribution -/

/-- Half-line generalized Gamma integral: for $\beta > 0$, $m > -1$, and $n > 0$,
$\int_0^\infty x^m \exp(-\beta x^n)\,dx = \frac{\Gamma((m+1)/n)}{n \beta^{(m+1)/n}}$. -/
theorem integral_rpow_mul_exp_neg_mul_rpow_Ioi {β m n : ℝ} (hβ : 0 < β) (hm : -1 < m)
    (hn : 0 < n) :
    ∫ x in Ioi (0 : ℝ), x ^ m * Real.exp (-β * x ^ n) =
      Real.Gamma ((m + 1) / n) / (n * β ^ ((m + 1) / n)) := by
  rw [integral_rpow_mul_exp_neg_mul_rpow hn hm hβ,
    show -(m + 1) / n = -((m + 1) / n) by ring, Real.rpow_neg hβ.le]
  field_simp

/-- Integrability of the half-line generalized Gamma kernel $x^m \exp(-\beta x^n)$ on $(0, \infty)$
for $\beta > 0$, $m > -1$, and $n > 0$. -/
theorem integrableOn_rpow_mul_exp_neg_mul_rpow_Ioi {β m n : ℝ} (hβ : 0 < β) (hm : -1 < m)
    (hn : 0 < n) :
    IntegrableOn (fun x : ℝ ↦ x ^ m * Real.exp (-β * x ^ n)) (Ioi 0) := by
  apply Integrable.of_integral_ne_zero
  rw [integral_rpow_mul_exp_neg_mul_rpow_Ioi hβ hm hn]
  have hγ : 0 < (m + 1) / n := div_pos (by linarith) hn
  have hG : 0 < Real.Gamma ((m + 1) / n) := Real.Gamma_pos_of_pos hγ
  positivity

/-- Real-valued probability density function of the epsilon-skew exponential power distribution
$\mathrm{ESEP}(\theta, \sigma, \varepsilon, \alpha)$, defined piecewise across $\theta$ for valid
parameters $\sigma > 0$, $\varepsilon \in (-1, 1)$, and $\alpha > 0$, and $0$ otherwise. -/
def esepPDFReal (θ σ ε α x : ℝ) : ℝ :=
  if 0 < σ ∧ ε ∈ Ioo (-1) 1 ∧ 0 < α then
    if x < θ then
      α / (2 * √2 * σ * Real.Gamma α⁻¹) *
        Real.exp (-((θ - x) / (√2 * (1 + ε) * σ)) ^ α)
    else
      α / (2 * √2 * σ * Real.Gamma α⁻¹) *
        Real.exp (-((x - θ) / (√2 * (1 - ε) * σ)) ^ α)
  else 0

/-- Unfolding identity for `esepPDFReal`. -/
theorem esepPDFReal_def (θ σ ε α x : ℝ) :
    esepPDFReal θ σ ε α x =
      if 0 < σ ∧ ε ∈ Ioo (-1) 1 ∧ 0 < α then
        if x < θ then
          α / (2 * √2 * σ * Real.Gamma α⁻¹) *
            Real.exp (-((θ - x) / (√2 * (1 + ε) * σ)) ^ α)
        else
          α / (2 * √2 * σ * Real.Gamma α⁻¹) *
            Real.exp (-((x - θ) / (√2 * (1 - ε) * σ)) ^ α)
      else 0 :=
  rfl

/-- Extended nonnegative density of $\mathrm{ESEP}(\theta, \sigma, \varepsilon, \alpha)$. -/
def esepPDF (θ σ ε α x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (esepPDFReal θ σ ε α x)

/-- Unfolding identity for `esepPDF`. -/
theorem esepPDF_def (θ σ ε α x : ℝ) :
    esepPDF θ σ ε α x = ENNReal.ofReal (esepPDFReal θ σ ε α x) :=
  rfl

/-- Probability measure of $\mathrm{ESEP}(\theta, \sigma, \varepsilon, \alpha)$ on $\mathbb{R}$. -/
def esepMeasure (θ σ ε α : ℝ) : Measure ℝ :=
  volume.withDensity (esepPDF θ σ ε α)

/-- Unfolding identity for `esepMeasure`. -/
theorem esepMeasure_def (θ σ ε α : ℝ) :
    esepMeasure θ σ ε α = volume.withDensity (esepPDF θ σ ε α) :=
  rfl

/-- Outside the valid parameter domain, `esepPDFReal` vanishes. -/
theorem esepPDFReal_of_not_valid {θ σ ε α : ℝ}
    (h : ¬ (0 < σ ∧ ε ∈ Ioo (-1) 1 ∧ 0 < α)) (x : ℝ) :
    esepPDFReal θ σ ε α x = 0 := by
  rw [esepPDFReal, ite_eq_right h]

/-- Left-branch formula of `esepPDFReal` for $x < \theta$ and valid parameters. -/
@[simp]
theorem esepPDFReal_of_lt {θ σ ε α x : ℝ} (hσ : 0 < σ) (hε : ε ∈ Ioo (-1) 1) (hα : 0 < α)
    (hx : x < θ) :
    esepPDFReal θ σ ε α x =
      α / (2 * √2 * σ * Real.Gamma α⁻¹) *
        Real.exp (-((θ - x) / (√2 * (1 + ε) * σ)) ^ α) := by
  rw [esepPDFReal, ite_eq_left ⟨hσ, hε, hα⟩, ite_eq_left hx]

/-- Right-branch formula of `esepPDFReal` for $\theta \le x$ and valid parameters. -/
@[simp]
theorem esepPDFReal_of_ge {θ σ ε α x : ℝ} (hσ : 0 < σ) (hε : ε ∈ Ioo (-1) 1) (hα : 0 < α)
    (hx : θ ≤ x) :
    esepPDFReal θ σ ε α x =
      α / (2 * √2 * σ * Real.Gamma α⁻¹) *
        Real.exp (-((x - θ) / (√2 * (1 - ε) * σ)) ^ α) := by
  rw [esepPDFReal, ite_eq_left ⟨hσ, hε, hα⟩, ite_eq_right (not_lt.mpr hx)]

/-- Unified representation of `esepPDFReal` using `skewScaleFactor` across all
$x \in \mathbb{R}$. -/
theorem esepPDFReal_of_valid {θ σ ε α : ℝ} (hσ : 0 < σ) (hε : ε ∈ Ioo (-1) 1) (hα : 0 < α)
    (x : ℝ) :
    esepPDFReal θ σ ε α x =
      α / (2 * √2 * σ * Real.Gamma α⁻¹) *
        Real.exp (-(|x - θ| / (√2 * skewScaleFactor ε (x - θ) * σ)) ^ α) := by
  rcases lt_trichotomy x θ with hx | rfl | hx
  · have hsub : x - θ < 0 := sub_neg.mpr hx
    rw [esepPDFReal_of_lt hσ hε hα hx, abs_of_neg hsub, neg_sub, skewScaleFactor_of_neg hsub]
  · rw [esepPDFReal_of_ge hσ hε hα le_rfl, sub_self, abs_zero, zero_div, zero_div,
      Real.zero_rpow hα.ne']
  · have hsub : 0 < x - θ := sub_pos.mpr hx
    rw [esepPDFReal_of_ge hσ hε hα hx.le, abs_of_pos hsub, skewScaleFactor_of_pos hsub]

/-- Outside the valid parameter domain, `esepPDF` vanishes. -/
theorem esepPDF_of_not_valid {θ σ ε α : ℝ}
    (h : ¬ (0 < σ ∧ ε ∈ Ioo (-1) 1 ∧ 0 < α)) (x : ℝ) :
    esepPDF θ σ ε α x = 0 := by
  rw [esepPDF, esepPDFReal_of_not_valid h, ENNReal.ofReal_zero]

/-- Outside the valid parameter domain, `esepMeasure` is the zero measure. -/
theorem esepMeasure_of_not_valid {θ σ ε α : ℝ}
    (h : ¬ (0 < σ ∧ ε ∈ Ioo (-1) 1 ∧ 0 < α)) :
    esepMeasure θ σ ε α = 0 := by
  rw [esepMeasure, show esepPDF θ σ ε α = 0 from funext (esepPDF_of_not_valid h), withDensity_zero]

/-- Strict positivity of `esepPDFReal` everywhere on $\mathbb{R}$ for valid parameters. -/
theorem esepPDFReal_pos {θ σ ε α : ℝ} (hσ : 0 < σ) (hε : ε ∈ Ioo (-1) 1) (hα : 0 < α) (x : ℝ) :
    0 < esepPDFReal θ σ ε α x := by
  rw [esepPDFReal_of_valid hσ hε hα]
  have hG : 0 < Real.Gamma α⁻¹ := Real.Gamma_pos_of_pos (inv_pos.mpr hα)
  positivity

/-- Nonnegativity of `esepPDFReal` for all parameter and sample values. -/
theorem esepPDFReal_nonneg (θ σ ε α x : ℝ) : 0 ≤ esepPDFReal θ σ ε α x := by
  by_cases h : 0 < σ ∧ ε ∈ Ioo (-1) 1 ∧ 0 < α
  · exact (esepPDFReal_pos h.1 h.2.1 h.2.2 x).le
  · rw [esepPDFReal_of_not_valid h]

/-- `ENNReal.toReal` recovers `esepPDFReal` from `esepPDF`. -/
@[simp]
theorem toReal_esepPDF (θ σ ε α x : ℝ) : (esepPDF θ σ ε α x).toReal = esepPDFReal θ σ ε α x :=
  ENNReal.toReal_ofReal (esepPDFReal_nonneg θ σ ε α x)

/-- Measurability of `esepPDFReal` in the sample variable. -/
@[fun_prop]
theorem measurable_esepPDFReal (θ σ ε α : ℝ) : Measurable (esepPDFReal θ σ ε α) := by
  unfold esepPDFReal
  split_ifs
  · exact Measurable.ite (measurableSet_Iio) (by fun_prop) (by fun_prop)
  · exact measurable_const

/-- Measurability of `esepPDF` in the sample variable. -/
@[fun_prop]
theorem measurable_esepPDF (θ σ ε α : ℝ) : Measurable (esepPDF θ σ ε α) :=
  (measurable_esepPDFReal θ σ ε α).ennreal_ofReal

/-- Integrability transfer from `esepMeasure` to Lebesgue measure weighted by `esepPDFReal`. -/
theorem integrable_esepMeasure_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (θ σ ε α : ℝ) {g : ℝ → E} :
    Integrable g (esepMeasure θ σ ε α) ↔
      Integrable fun x ↦ esepPDFReal θ σ ε α x • g x := by
  rw [esepMeasure_def, funext (esepPDF_def θ σ ε α)]
  exact TauCeti.Probability.integrable_withDensity_ofReal_iff
    (measurable_esepPDFReal θ σ ε α).aemeasurable
    (ae_of_all _ (esepPDFReal_nonneg θ σ ε α))

/-- Integral transfer from `esepMeasure` to Lebesgue measure weighted by `esepPDFReal`. -/
theorem integral_esepMeasure_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (θ σ ε α : ℝ) (g : ℝ → E) :
    ∫ x, g x ∂esepMeasure θ σ ε α = ∫ x, esepPDFReal θ σ ε α x • g x := by
  rw [esepMeasure_def, funext (esepPDF_def θ σ ε α)]
  exact TauCeti.Probability.integral_withDensity_ofReal
    (measurable_esepPDFReal θ σ ε α).aemeasurable
    (ae_of_all _ (esepPDFReal_nonneg θ σ ε α)) g

/-- Half-line Gamma evaluation for a single branch of an `esepPDFReal` moment integral. -/
private theorem esep_halfLine_moment {σ α s r : ℝ} (hσ : 0 < σ) (hα : 0 < α) (hs : 0 < s)
    (hr : -1 < r) :
    IntegrableOn
      (fun y : ℝ ↦ α / (2 * √2 * σ * Real.Gamma α⁻¹) *
        Real.exp (-((y / (√2 * s * σ)) ^ α)) * y ^ r) (Ioi 0) ∧
    (∫ y in Ioi (0 : ℝ),
      α / (2 * √2 * σ * Real.Gamma α⁻¹) *
        Real.exp (-((y / (√2 * s * σ)) ^ α)) * y ^ r) =
      (2 : ℝ) ^ (r / 2) * σ ^ r * Real.Gamma ((r + 1) / α) * s ^ (r + 1) /
        (2 * Real.Gamma α⁻¹) := by
  let scale := √2 * s * σ
  have hscale : 0 < scale := by positivity
  let β := scale ^ (-α)
  have hβ : 0 < β := Real.rpow_pos_of_pos hscale _
  let c := α / (2 * √2 * σ * Real.Gamma α⁻¹)
  have hcongr : EqOn
      (fun y : ℝ ↦ c * Real.exp (-((y / scale) ^ α)) * y ^ r)
      (fun y : ℝ ↦ c * (y ^ r * Real.exp (-β * y ^ α))) (Ioi 0) := by
    intro y (hy : 0 < y)
    dsimp only
    have hdiv : (y / scale) ^ α = β * y ^ α := by
      rw [div_eq_mul_inv, Real.mul_rpow hy.le (inv_nonneg.mpr hscale.le),
        Real.inv_rpow hscale.le, ← Real.rpow_neg hscale.le, mul_comm]
    rw [hdiv, neg_mul]
    ring
  have hint : IntegrableOn (fun y : ℝ ↦ c * (y ^ r * Real.exp (-β * y ^ α))) (Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_mul_rpow_Ioi hβ hr hα).const_mul c
  refine ⟨hint.congr_fun (fun y hy ↦ (hcongr hy).symm) measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    integral_rpow_mul_exp_neg_mul_rpow_Ioi hβ hr hα]
  have hβpow : β ^ ((r + 1) / α) = (scale ^ (r + 1))⁻¹ := by
    dsimp only [β]
    rw [← Real.rpow_mul hscale.le,
      show -α * ((r + 1) / α) = -(r + 1) by field_simp, Real.rpow_neg hscale.le]
  have hscalepow : scale ^ (r + 1) = √2 * (2 : ℝ) ^ (r / 2) * s ^ (r + 1) * σ * σ ^ r := by
    dsimp only [scale]
    rw [Real.mul_rpow (by positivity) hσ.le, Real.mul_rpow (by positivity) hs.le,
      Real.rpow_add_one hσ.ne', Real.rpow_add_one (Real.sqrt_pos.mpr two_pos).ne',
      Real.sqrt_eq_rpow, ← Real.rpow_mul two_pos.le]
    ring_nf
  have hG : Real.Gamma α⁻¹ ≠ 0 := (Real.Gamma_pos_of_pos (inv_pos.mpr hα)).ne'
  rw [hβpow, div_eq_mul_inv, mul_inv, inv_inv, hscalepow]
  dsimp only [c]
  field_simp

/-- Weighted integrability and absolute central moment of `esepPDFReal` on $\mathbb{R}$ for
$r > -1$. -/
private theorem integrable_and_integral_esepPDFReal_mul_abs_rpow {θ σ ε α r : ℝ}
    (hσ : 0 < σ) (hε : ε ∈ Ioo (-1) 1) (hα : 0 < α) (hr : -1 < r) :
    Integrable (fun x ↦ esepPDFReal θ σ ε α x * |x - θ| ^ r) ∧
      ∫ x, esepPDFReal θ σ ε α x * |x - θ| ^ r =
        (2 : ℝ) ^ (r / 2) * σ ^ r * Real.Gamma ((r + 1) / α) *
          ((1 + ε) ^ (r + 1) + (1 - ε) ^ (r + 1)) / (2 * Real.Gamma α⁻¹) := by
  have h1 : 0 < 1 + ε := by linarith [hε.1]
  have h2 : 0 < 1 - ε := by linarith [hε.2]
  obtain ⟨hint_neg, hval_neg⟩ := esep_halfLine_moment hσ hα h1 hr
  obtain ⟨hint_pos, hval_pos⟩ := esep_halfLine_moment hσ hα h2 hr
  let f : ℝ → ℝ := fun x ↦ esepPDFReal θ σ ε α x * |x - θ| ^ r
  have hcongr_neg : EqOn (fun y ↦ f (θ - y))
      (fun y ↦ α / (2 * √2 * σ * Real.Gamma α⁻¹) *
        Real.exp (-((y / (√2 * (1 + ε) * σ)) ^ α)) * y ^ r) (Ioi 0) := by
    intro y (hy : 0 < y)
    dsimp only [f]
    have hlt : θ - y < θ := sub_lt_self θ hy
    rw [esepPDFReal_of_lt hσ hε hα hlt, show θ - (θ - y) = y by ring,
      show θ - y - θ = -y by ring, abs_neg, abs_of_pos hy]
  have hcongr_pos : EqOn (fun y ↦ f (θ + y))
      (fun y ↦ α / (2 * √2 * σ * Real.Gamma α⁻¹) *
        Real.exp (-((y / (√2 * (1 - ε) * σ)) ^ α)) * y ^ r) (Ioi 0) := by
    intro y (hy : 0 < y)
    dsimp only [f]
    have hge : θ ≤ θ + y := le_add_of_nonneg_right hy.le
    rw [esepPDFReal_of_ge hσ hε hα hge, show θ + y - θ = y by ring, abs_of_pos hy]
  have hneg' := hint_neg.congr_fun (fun y hy ↦ (hcongr_neg hy).symm) measurableSet_Ioi
  have hpos' := hint_pos.congr_fun (fun y hy ↦ (hcongr_pos hy).symm) measurableSet_Ioi
  obtain ⟨hf_int, hf_eq⟩ := integrable_and_integral_eq_add_Ioi θ hneg' hpos'
  refine ⟨hf_int, ?_⟩
  rw [hf_eq, setIntegral_congr_fun measurableSet_Ioi hcongr_neg,
    setIntegral_congr_fun measurableSet_Ioi hcongr_pos, hval_neg, hval_pos]
  ring

/-- `esepPDFReal` is Lebesgue integrable on $\mathbb{R}$ for all parameter values. -/
theorem integrable_esepPDFReal (θ σ ε α : ℝ) : Integrable (esepPDFReal θ σ ε α) := by
  by_cases h : 0 < σ ∧ ε ∈ Ioo (-1) 1 ∧ 0 < α
  · simpa using
      (integrable_and_integral_esepPDFReal_mul_abs_rpow h.1 h.2.1 h.2.2
        (by norm_num : (-1 : ℝ) < 0)).1
  · rw [show esepPDFReal θ σ ε α = 0 from funext (esepPDFReal_of_not_valid h)]
    exact integrable_zero _ _ _

/-- For valid parameters, `esepPDFReal` integrates to $1$ over $\mathbb{R}$. -/
theorem integral_esepPDFReal {θ σ ε α : ℝ} (hσ : 0 < σ) (hε : ε ∈ Ioo (-1) 1) (hα : 0 < α) :
    ∫ x, esepPDFReal θ σ ε α x = 1 := by
  have h := (integrable_and_integral_esepPDFReal_mul_abs_rpow
    (θ := θ) hσ hε hα (by norm_num : (-1 : ℝ) < 0)).2
  simp only [Real.rpow_zero, mul_one, zero_div, zero_add, one_div, Real.rpow_one] at h
  have hG : Real.Gamma α⁻¹ ≠ 0 := (Real.Gamma_pos_of_pos (inv_pos.mpr hα)).ne'
  rw [h]
  field_simp
  ring

/-- The extended density `esepPDF` has total Lebesgue integral $1$ for valid parameters. -/
theorem lintegral_esepPDF_eq_one {θ σ ε α : ℝ} (hσ : 0 < σ) (hε : ε ∈ Ioo (-1) 1) (hα : 0 < α) :
    ∫⁻ x, esepPDF θ σ ε α x = 1 := by
  simp_rw [esepPDF_def]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_esepPDFReal θ σ ε α)
      (ae_of_all _ (esepPDFReal_nonneg θ σ ε α)),
    integral_esepPDFReal hσ hε hα, ENNReal.ofReal_one]

/-- For valid parameters, `esepMeasure θ σ ε α` is a probability measure. -/
theorem isProbabilityMeasure_esepMeasure {θ σ ε α : ℝ} (hσ : 0 < σ) (hε : ε ∈ Ioo (-1) 1)
    (hα : 0 < α) :
    IsProbabilityMeasure (esepMeasure θ σ ε α) := by
  constructor
  rw [esepMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_esepPDF_eq_one hσ hε hα]

/-- Any random variable with law `esepMeasure θ σ ε α` admits a Lebesgue density (`HasPDF`). -/
theorem hasPDF_of_hasLaw_esepMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    {θ σ ε α : ℝ} (hX : HasLaw X (esepMeasure θ σ ε α) P) :
    HasPDF X P volume :=
  TauCeti.Probability.hasPDF_of_hasLaw_withDensity (measurable_esepPDF θ σ ε α).aemeasurable hX

/-- The probability density function of a random variable with law `esepMeasure θ σ ε α` agrees
almost everywhere with `esepPDF θ σ ε α`. -/
theorem pdf_eq_esepPDF_of_hasLaw_esepMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {θ σ ε α : ℝ} (hX : HasLaw X (esepMeasure θ σ ε α) P) :
    pdf X P volume =ᵐ[volume] esepPDF θ σ ε α :=
  TauCeti.Probability.pdf_eq_of_hasLaw_withDensity (measurable_esepPDF θ σ ε α).aemeasurable hX

/-- At zero skewness $\varepsilon = 0$, `esepPDFReal` coincides with the generalized normal density
of location $\theta$, scale $\sqrt{2}\sigma$, and shape $\alpha$. -/
theorem esepPDFReal_zero_skew (θ σ α x : ℝ) :
    esepPDFReal θ σ 0 α x = TauCeti.Probability.generalizedNormalPDFReal θ (√2 * σ) α x := by
  by_cases h : 0 < σ ∧ 0 < α
  · have hε : (0 : ℝ) ∈ Ioo (-1) 1 := by norm_num
    have hs : 0 < √2 * σ := mul_pos (Real.sqrt_pos.mpr two_pos) h.1
    rw [esepPDFReal_of_valid h.1 hε h.2,
      TauCeti.Probability.generalizedNormalPDFReal_of_pos hs h.2, skewScaleFactor_zero_left,
      abs_div, abs_of_pos hs]
    ring_nf
  · have hnot : ¬ (0 < σ ∧ (0 : ℝ) ∈ Ioo (-1) 1 ∧ 0 < α) := fun h' ↦ h ⟨h'.1, h'.2.2⟩
    have hnot' : ¬ (0 < √2 * σ ∧ 0 < α) := by
      rintro ⟨hs, hα⟩
      exact h ⟨pos_of_mul_pos_right hs (Real.sqrt_nonneg 2), hα⟩
    rw [esepPDFReal_of_not_valid hnot,
      TauCeti.Probability.generalizedNormalPDFReal_of_not_pos hnot']

/-- At zero skewness $\varepsilon = 0$, `esepMeasure` coincides with the generalized normal measure
of location $\theta$, scale $\sqrt{2}\sigma$, and shape $\alpha$. -/
theorem esepMeasure_zero_skew (θ σ α : ℝ) :
    esepMeasure θ σ 0 α = TauCeti.Probability.generalizedNormalMeasure θ (√2 * σ) α := by
  rw [esepMeasure_def, TauCeti.Probability.generalizedNormalMeasure_eq_withDensity]
  congr 1
  funext x
  rw [esepPDF_def, TauCeti.Probability.generalizedNormalPDF_eq_ofReal, esepPDFReal_zero_skew]

/-- Special case $\varepsilon = 0, \alpha = 2$: for $\sigma > 0$, `esepPDFReal θ σ 0 2` is the
normal $\mathcal{N}(\theta, \sigma^2)$ density. -/
theorem esepPDFReal_zero_two {θ σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    esepPDFReal θ σ 0 2 x = ProbabilityTheory.gaussianPDFReal θ (σ ^ 2).toNNReal x := by
  have hε : (0 : ℝ) ∈ Ioo (-1) 1 := by norm_num
  have hv : ((σ ^ 2).toNNReal : ℝ) = σ ^ 2 := Real.coe_toNNReal _ (sq_nonneg σ)
  rw [esepPDFReal_of_valid hσ hε two_pos, ProbabilityTheory.gaussianPDFReal_def, hv,
    skewScaleFactor_zero_left, show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, Real.Gamma_one_half_eq]
  have hsqrt : √(2 * Real.pi * σ ^ 2) = √2 * √Real.pi * σ := by
    rw [show 2 * Real.pi * σ ^ 2 = (2 * Real.pi) * σ ^ 2 by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_mul two_pos.le, Real.sqrt_sq hσ.le]
  have hexp : -(|x - θ| / (√2 * 1 * σ)) ^ (2 : ℝ) = -(x - θ) ^ 2 / (2 * σ ^ 2) := by
    rw [Real.rpow_two, div_pow, sq_abs, mul_one, mul_pow, Real.sq_sqrt two_pos.le]
    ring
  rw [hsqrt, hexp]
  have := Real.sqrt_pos.mpr Real.pi_pos
  field_simp

/-- Special case $\varepsilon = 0, \alpha = 2$: for $\sigma > 0$, `esepMeasure θ σ 0 2` is the
Gaussian measure $\mathcal{N}(\theta, \sigma^2)$. -/
theorem esepMeasure_zero_two {θ σ : ℝ} (hσ : 0 < σ) :
    esepMeasure θ σ 0 2 = ProbabilityTheory.gaussianReal θ (σ ^ 2).toNNReal := by
  have hs : 0 < √2 * σ := mul_pos (Real.sqrt_pos.mpr two_pos) hσ
  rw [esepMeasure_zero_skew, TauCeti.Probability.generalizedNormalMeasure_two hs]
  congr 2
  rw [mul_pow, Real.sq_sqrt two_pos.le]
  ring

/-- Special case $\varepsilon = 0, \alpha = 1$: `esepPDFReal θ σ 0 1` is the Laplace density with
location $\theta$ and scale $\sqrt{2}\sigma$. -/
theorem esepPDFReal_zero_one (θ σ x : ℝ) :
    esepPDFReal θ σ 0 1 x = TauCeti.Probability.laplacePDFReal θ (√2 * σ) x := by
  by_cases hσ : 0 < σ
  · have hε : (0 : ℝ) ∈ Ioo (-1) 1 := by norm_num
    have hs : 0 < √2 * σ := mul_pos (Real.sqrt_pos.mpr two_pos) hσ
    rw [esepPDFReal_of_valid hσ hε one_pos, TauCeti.Probability.laplacePDFReal_of_pos hs,
      skewScaleFactor_zero_left, inv_one, Real.Gamma_one, Real.rpow_one]
    field_simp
  · have hs : √2 * σ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg 2) (not_lt.mp hσ)
    rw [esepPDFReal_of_not_valid (fun h ↦ hσ h.1),
      TauCeti.Probability.laplacePDFReal_of_nonpos hs]

/-- Special case $\varepsilon = 0, \alpha = 1$: `esepMeasure θ σ 0 1` is the Laplace measure with
location $\theta$ and scale $\sqrt{2}\sigma$. -/
theorem esepMeasure_zero_one (θ σ : ℝ) :
    esepMeasure θ σ 0 1 = TauCeti.Probability.laplaceMeasure θ (√2 * σ) := by
  rw [esepMeasure_zero_skew, TauCeti.Probability.generalizedNormalMeasure_one]

/-- Integrability of $|x - \theta|^r$ under `esepMeasure θ σ ε α` for $r > -1$. -/
theorem integrable_abs_sub_rpow_esepMeasure {θ σ ε α r : ℝ} (hσ : 0 < σ)
    (hε : ε ∈ Ioo (-1) 1) (hα : 0 < α) (hr : -1 < r) :
    Integrable (fun x ↦ |x - θ| ^ r) (esepMeasure θ σ ε α) := by
  rw [integrable_esepMeasure_iff]
  simpa only [smul_eq_mul] using
    (integrable_and_integral_esepPDFReal_mul_abs_rpow hσ hε hα hr).1

/-- Absolute real-power central moments of $\mathrm{ESEP}(\theta, \sigma, \varepsilon, \alpha)$
for $r > -1$ (in particular $r > 0$). -/
theorem integral_abs_sub_rpow_esepMeasure {θ σ ε α r : ℝ} (hσ : 0 < σ)
    (hε : ε ∈ Ioo (-1) 1) (hα : 0 < α) (hr : -1 < r) :
    ∫ x, |x - θ| ^ r ∂esepMeasure θ σ ε α =
      (2 : ℝ) ^ (r / 2) * σ ^ r * Real.Gamma ((r + 1) / α) *
        ((1 + ε) ^ (r + 1) + (1 - ε) ^ (r + 1)) / (2 * Real.Gamma α⁻¹) := by
  rw [integral_esepMeasure_eq]
  simpa only [smul_eq_mul] using
    (integrable_and_integral_esepPDFReal_mul_abs_rpow hσ hε hα hr).2

/-- Signed integer central moments $\mathbb{E}[(X - \theta)^r]$ ($r \in \mathbb{N}$) of
$\mathrm{ESEP}(\theta, \sigma, \varepsilon, \alpha)$. -/
theorem integral_sub_pow_esepMeasure {θ σ ε α : ℝ} (hσ : 0 < σ) (hε : ε ∈ Ioo (-1) 1)
    (hα : 0 < α) (r : ℕ) :
    ∫ x, (x - θ) ^ r ∂esepMeasure θ σ ε α =
      (2 : ℝ) ^ ((r : ℝ) / 2) * σ ^ r * Real.Gamma (((r : ℝ) + 1) / α) *
        ((-1 : ℝ) ^ r * (1 + ε) ^ (r + 1) + (1 - ε) ^ (r + 1)) /
          (2 * Real.Gamma α⁻¹) := by
  rw [integral_esepMeasure_eq]
  simp only [smul_eq_mul]
  have h1 : 0 < 1 + ε := by linarith [hε.1]
  have h2 : 0 < 1 - ε := by linarith [hε.2]
  have hr : (-1 : ℝ) < (r : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) r]
  obtain ⟨hint_neg, hval_neg⟩ := esep_halfLine_moment hσ hα h1 hr
  obtain ⟨hint_pos, hval_pos⟩ := esep_halfLine_moment hσ hα h2 hr
  let f : ℝ → ℝ := fun x ↦ esepPDFReal θ σ ε α x * (x - θ) ^ r
  have hcongr_neg : EqOn (fun y ↦ f (θ - y))
      (fun y ↦ (-1 : ℝ) ^ r * (α / (2 * √2 * σ * Real.Gamma α⁻¹) *
        Real.exp (-((y / (√2 * (1 + ε) * σ)) ^ α)) * y ^ (r : ℝ))) (Ioi 0) := by
    intro y (hy : 0 < y)
    dsimp only [f]
    have hlt : θ - y < θ := sub_lt_self θ hy
    rw [esepPDFReal_of_lt hσ hε hα hlt, show θ - (θ - y) = y by ring,
      show θ - y - θ = -1 * y by ring, mul_pow, Real.rpow_natCast]
    ring
  have hcongr_pos : EqOn (fun y ↦ f (θ + y))
      (fun y ↦ α / (2 * √2 * σ * Real.Gamma α⁻¹) *
        Real.exp (-((y / (√2 * (1 - ε) * σ)) ^ α)) * y ^ (r : ℝ)) (Ioi 0) := by
    intro y (hy : 0 < y)
    dsimp only [f]
    have hge : θ ≤ θ + y := le_add_of_nonneg_right hy.le
    rw [esepPDFReal_of_ge hσ hε hα hge, show θ + y - θ = y by ring, Real.rpow_natCast]
  have hneg' : IntegrableOn (fun y ↦ f (θ - y)) (Ioi 0) :=
    IntegrableOn.congr_fun (hint_neg.const_mul ((-1 : ℝ) ^ r))
      (fun y hy ↦ (hcongr_neg hy).symm) measurableSet_Ioi
  have hpos' : IntegrableOn (fun y ↦ f (θ + y)) (Ioi 0) :=
    IntegrableOn.congr_fun hint_pos (fun y hy ↦ (hcongr_pos hy).symm) measurableSet_Ioi
  obtain ⟨_, hf_eq⟩ := integrable_and_integral_eq_add_Ioi θ hneg' hpos'
  rw [hf_eq, setIntegral_congr_fun measurableSet_Ioi hcongr_neg,
    setIntegral_congr_fun measurableSet_Ioi hcongr_pos, integral_const_mul, hval_neg, hval_pos]
  have h1pow : (1 + ε) ^ ((r : ℝ) + 1) = (1 + ε) ^ (r + 1) := by
    rw [← Nat.cast_one, ← Nat.cast_add, Real.rpow_natCast]
  have h2pow : (1 - ε) ^ ((r : ℝ) + 1) = (1 - ε) ^ (r + 1) := by
    rw [← Nat.cast_one, ← Nat.cast_add, Real.rpow_natCast]
  have hrpow : (σ : ℝ) ^ (r : ℝ) = σ ^ r := Real.rpow_natCast σ r
  rw [hrpow, h1pow, h2pow]
  ring

/-! ### ESEP log-likelihood, score derivatives, and IRA equations -/

/-- Single-observation log-likelihood for $\mathrm{ESEP}(\theta, \sigma, \varepsilon, \alpha)$. -/
def esepSingleLogLik (θ σ ε α x : ℝ) : ℝ :=
  Real.log (α / ((2 : ℝ) ^ ((3 : ℝ) / 2) * Real.Gamma α⁻¹ * σ)) -
    |x - θ| ^ α / (√2 * skewScaleFactor ε (x - θ) * σ) ^ α

/-- Unfolding identity for `esepSingleLogLik`. -/
theorem esepSingleLogLik_def (θ σ ε α x : ℝ) :
    esepSingleLogLik θ σ ε α x =
      Real.log (α / ((2 : ℝ) ^ ((3 : ℝ) / 2) * Real.Gamma α⁻¹ * σ)) -
        |x - θ| ^ α / (√2 * skewScaleFactor ε (x - θ) * σ) ^ α :=
  rfl

/-- Sample log-likelihood for $n$ observations from $\mathrm{ESEP}(\theta, \sigma, \varepsilon,
\alpha)$ with shape parameter $\alpha$ held fixed. -/
def esepSampleLogLik (α : ℝ) {n : ℕ} (x : Fin n → ℝ) (θ σ ε : ℝ) : ℝ :=
  (n : ℝ) * Real.log (α / ((2 : ℝ) ^ ((3 : ℝ) / 2) * Real.Gamma α⁻¹ * σ)) -
    ∑ i : Fin n, |x i - θ| ^ α / (√2 * skewScaleFactor ε (x i - θ) * σ) ^ α

/-- Unfolding identity for `esepSampleLogLik`. -/
theorem esepSampleLogLik_def (α : ℝ) {n : ℕ} (x : Fin n → ℝ) (θ σ ε : ℝ) :
    esepSampleLogLik α x θ σ ε =
      (n : ℝ) * Real.log (α / ((2 : ℝ) ^ ((3 : ℝ) / 2) * Real.Gamma α⁻¹ * σ)) -
        ∑ i : Fin n, |x i - θ| ^ α / (√2 * skewScaleFactor ε (x i - θ) * σ) ^ α :=
  rfl

/-- `esepSampleLogLik` equals the sum of single-observation log-likelihoods `esepSingleLogLik`. -/
theorem esepSampleLogLik_eq_sum_single (α : ℝ) {n : ℕ} (x : Fin n → ℝ) (θ σ ε : ℝ) :
    esepSampleLogLik α x θ σ ε = ∑ i : Fin n, esepSingleLogLik θ σ ε α (x i) := by
  simp only [esepSampleLogLik, esepSingleLogLik, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_fin, nsmul_eq_mul]

/-- Algebraic identity $2^{3/2} = 2\sqrt{2}$. -/
theorem two_rpow_three_halves : (2 : ℝ) ^ ((3 : ℝ) / 2) = 2 * √2 := by
  rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by ring, Real.rpow_add two_pos, Real.rpow_one,
    Real.sqrt_eq_rpow]

/-- For valid parameters, `esepSingleLogLik` equals $\log f_{\mathrm{ESEP}}(x)$. -/
theorem esepSingleLogLik_eq_log_pdf {θ σ ε α : ℝ} (hσ : 0 < σ) (hε : ε ∈ Ioo (-1) 1)
    (hα : 0 < α) (x : ℝ) :
    esepSingleLogLik θ σ ε α x = Real.log (esepPDFReal θ σ ε α x) := by
  have hG : 0 < Real.Gamma α⁻¹ := Real.Gamma_pos_of_pos (inv_pos.mpr hα)
  have hden : 0 < √2 * skewScaleFactor ε (x - θ) * σ :=
    mul_pos (mul_pos (Real.sqrt_pos.mpr two_pos) (skewScaleFactor_pos hε _)) hσ
  have hc : 0 < α / (2 * √2 * σ * Real.Gamma α⁻¹) := by positivity
  rw [esepPDFReal_of_valid hσ hε hα, Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp,
    Real.div_rpow (abs_nonneg _) hden.le, esepSingleLogLik, two_rpow_three_halves]
  ring_nf

/-- For valid parameters, `esepSampleLogLik` equals $\sum_{i=1}^n \log f_{\mathrm{ESEP}}(x_i)$. -/
theorem esepSampleLogLik_eq_sum_log_pdf {θ σ ε α : ℝ} (hσ : 0 < σ) (hε : ε ∈ Ioo (-1) 1)
    (hα : 0 < α) {n : ℕ} (x : Fin n → ℝ) :
    esepSampleLogLik α x θ σ ε = ∑ i : Fin n, Real.log (esepPDFReal θ σ ε α (x i)) := by
  rw [esepSampleLogLik_eq_sum_single]
  exact Finset.sum_congr rfl fun i _ ↦ esepSingleLogLik_eq_log_pdf hσ hε hα (x i)

/-- Partial derivative of `esepSingleLogLik` with respect to $\theta$ at any point
$x \ne \theta$. -/
theorem hasDerivAt_esepSingleLogLik_theta {θ σ ε α x : ℝ} (hx : x ≠ θ) :
    HasDerivAt (fun t ↦ esepSingleLogLik t σ ε α x)
      (α * |x - θ| ^ (α - 1) * Real.sign (x - θ) /
        (√2 * skewScaleFactor ε (x - θ) * σ) ^ α) θ := by
  let C := Real.log (α / ((2 : ℝ) ^ ((3 : ℝ) / 2) * Real.Gamma α⁻¹ * σ))
  rcases hx.lt_or_gt with hlt | hgt
  · let D := (√2 * (1 + ε) * σ) ^ α
    have hsub : 0 < θ - x := sub_pos.mpr hlt
    have hneg : x - θ < 0 := sub_neg.mpr hlt
    have hpow : HasDerivAt (fun t ↦ (t - x) ^ α) (α * (θ - x) ^ (α - 1) * 1) θ :=
      HasDerivAt.comp θ (Real.hasDerivAt_rpow_const (Or.inl hsub.ne'))
        ((hasDerivAt_id θ).sub_const x)
    have hd : HasDerivAt (fun t ↦ C - (t - x) ^ α / D)
        (0 - α * (θ - x) ^ (α - 1) * 1 / D) θ :=
      (hasDerivAt_const θ C).fun_sub (hpow.div_const D)
    have heq : (fun t ↦ C - (t - x) ^ α / D) =ᶠ[nhds θ]
        fun t ↦ esepSingleLogLik t σ ε α x := by
      filter_upwards [Ioi_mem_nhds hlt] with t (ht : x < t)
      have hxt : x - t < 0 := sub_neg.mpr ht
      simp only [esepSingleLogLik, C, D, abs_of_neg hxt, neg_sub, skewScaleFactor_of_neg hxt]
    refine (hd.congr_of_eventuallyEq heq.symm).congr_deriv ?_
    rw [abs_of_neg hneg, neg_sub, Real.sign_of_neg hneg, skewScaleFactor_of_neg hneg]
    dsimp only [D]
    ring
  · let D := (√2 * (1 - ε) * σ) ^ α
    have hpos : 0 < x - θ := sub_pos.mpr hgt
    have hpow : HasDerivAt (fun t ↦ (x - t) ^ α) (α * (x - θ) ^ (α - 1) * (-1)) θ :=
      HasDerivAt.comp θ (Real.hasDerivAt_rpow_const (Or.inl hpos.ne'))
        ((hasDerivAt_id θ).const_sub x)
    have hd : HasDerivAt (fun t ↦ C - (x - t) ^ α / D)
        (0 - α * (x - θ) ^ (α - 1) * (-1) / D) θ :=
      (hasDerivAt_const θ C).fun_sub (hpow.div_const D)
    have heq : (fun t ↦ C - (x - t) ^ α / D) =ᶠ[nhds θ]
        fun t ↦ esepSingleLogLik t σ ε α x := by
      filter_upwards [Iio_mem_nhds hgt] with t (ht : t < x)
      have hxt : 0 < x - t := sub_pos.mpr ht
      simp only [esepSingleLogLik, C, D, abs_of_pos hxt, skewScaleFactor_of_pos hxt]
    refine (hd.congr_of_eventuallyEq heq.symm).congr_deriv ?_
    rw [abs_of_pos hpos, Real.sign_of_pos hpos, skewScaleFactor_of_pos hpos]
    dsimp only [D]
    ring

/-- Partial derivative $\frac{\partial}{\partial\theta}\log L$ of `esepSampleLogLik` when
$x_i \ne \theta$ for all $i$. -/
theorem hasDerivAt_esepSampleLogLik_theta {α θ σ ε : ℝ} {n : ℕ} {x : Fin n → ℝ}
    (hx : ∀ i, x i ≠ θ) :
    HasDerivAt (fun t ↦ esepSampleLogLik α x t σ ε)
      (∑ i : Fin n, α * |x i - θ| ^ (α - 1) * Real.sign (x i - θ) /
        (√2 * skewScaleFactor ε (x i - θ) * σ) ^ α) θ := by
  simp_rw [esepSampleLogLik_eq_sum_single]
  exact HasDerivAt.fun_sum fun i _ ↦ hasDerivAt_esepSingleLogLik_theta (hx i)

/-- Partial derivative of `esepSingleLogLik` with respect to $\sigma$ for $\sigma > 0$,
$\varepsilon \in (-1, 1)$, and $\alpha > 0$. -/
theorem hasDerivAt_esepSingleLogLik_sigma {θ σ ε α : ℝ} (hσ : 0 < σ) (hε : ε ∈ Ioo (-1) 1)
    (hα : 0 < α) (x : ℝ) :
    HasDerivAt (fun s ↦ esepSingleLogLik θ s ε α x)
      (-1 / σ + α * |x - θ| ^ α /
        ((√2 * skewScaleFactor ε (x - θ) * σ) ^ α * σ)) σ := by
  let c := α / ((2 : ℝ) ^ ((3 : ℝ) / 2) * Real.Gamma α⁻¹)
  have hG : 0 < Real.Gamma α⁻¹ := Real.Gamma_pos_of_pos (inv_pos.mpr hα)
  have hc : 0 < c := by positivity
  let k := √2 * skewScaleFactor ε (x - θ)
  have hk : 0 < k := mul_pos (Real.sqrt_pos.mpr two_pos) (skewScaleFactor_pos hε _)
  let A := |x - θ| ^ α / k ^ α
  have hd : HasDerivAt (fun s ↦ (Real.log c - Real.log s) - A * s ^ (-α))
      ((0 - σ⁻¹) - A * (-α * σ ^ (-α - 1))) σ := by
    have hlog : HasDerivAt (fun s ↦ Real.log c - Real.log s) (0 - σ⁻¹) σ :=
      (hasDerivAt_const σ (Real.log c)).fun_sub (Real.hasDerivAt_log hσ.ne')
    have hpow : HasDerivAt (fun s ↦ A * s ^ (-α)) (A * (-α * σ ^ (-α - 1))) σ :=
      (Real.hasDerivAt_rpow_const (Or.inl hσ.ne')).const_mul A
    exact hlog.fun_sub hpow
  have heq : (fun s ↦ (Real.log c - Real.log s) - A * s ^ (-α)) =ᶠ[nhds σ]
      fun s ↦ esepSingleLogLik θ s ε α x := by
    filter_upwards [Ioi_mem_nhds hσ] with s (hs : 0 < s)
    simp only [esepSingleLogLik]
    have hlog : Real.log c - Real.log s =
        Real.log (α / ((2 : ℝ) ^ ((3 : ℝ) / 2) * Real.Gamma α⁻¹ * s)) := by
      rw [← Real.log_div hc.ne' hs.ne']
      congr 1
      dsimp only [c]
      rw [div_div]
    have hterm : A * s ^ (-α) = |x - θ| ^ α / (√2 * skewScaleFactor ε (x - θ) * s) ^ α := by
      dsimp only [A, k]
      rw [Real.mul_rpow hk.le hs.le, Real.rpow_neg hs.le, div_eq_mul_inv, div_eq_mul_inv,
        mul_inv, mul_assoc]
    rw [hlog, hterm]
  refine (hd.congr_of_eventuallyEq heq.symm).congr_deriv ?_
  have hpow_rewrite : σ ^ (-α - 1) = 1 / (σ ^ α * σ) := by
    rw [show -α - 1 = -(α + 1) by ring, Real.rpow_neg hσ.le, Real.rpow_add_one hσ.ne', one_div]
  rw [hpow_rewrite]
  have hk_ne : k ^ α ≠ 0 := (Real.rpow_pos_of_pos hk α).ne'
  have hσ_ne : σ ≠ 0 := hσ.ne'
  have hσa_ne : σ ^ α ≠ 0 := (Real.rpow_pos_of_pos hσ α).ne'
  have hks_pow : (k * σ) ^ α = k ^ α * σ ^ α := Real.mul_rpow hk.le hσ.le
  dsimp only [A]
  change 0 - σ⁻¹ - |x - θ| ^ α / k ^ α * (-α * (1 / (σ ^ α * σ))) =
    -1 / σ + α * |x - θ| ^ α / ((k * σ) ^ α * σ)
  rw [hks_pow]
  field_simp
  ring

/-- Partial derivative $\frac{\partial}{\partial\sigma}\log L$ of `esepSampleLogLik` for
$\sigma > 0$, $\varepsilon \in (-1, 1)$, and $\alpha > 0$. -/
theorem hasDerivAt_esepSampleLogLik_sigma {θ σ ε α : ℝ} (hσ : 0 < σ) (hε : ε ∈ Ioo (-1) 1)
    (hα : 0 < α) {n : ℕ} (x : Fin n → ℝ) :
    HasDerivAt (fun s ↦ esepSampleLogLik α x θ s ε)
      (-(n : ℝ) / σ + ∑ i : Fin n, α * |x i - θ| ^ α /
        ((√2 * skewScaleFactor ε (x i - θ) * σ) ^ α * σ)) σ := by
  simp_rw [esepSampleLogLik_eq_sum_single]
  refine (HasDerivAt.fun_sum fun i _ ↦
    hasDerivAt_esepSingleLogLik_sigma hσ hε hα (x i)).congr_deriv ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  ring

/-- Partial derivative of `esepSingleLogLik` with respect to $\varepsilon$ for $\sigma > 0$ and
$\varepsilon \in (-1, 1)$ (carrying the minus sign omitted in the printed display). -/
theorem hasDerivAt_esepSingleLogLik_eps {θ σ ε α : ℝ} (hσ : 0 < σ) (hε : ε ∈ Ioo (-1) 1)
    (x : ℝ) :
    HasDerivAt (fun e ↦ esepSingleLogLik θ σ e α x)
      (-(α * |x - θ| ^ α * Real.sign (x - θ) /
        ((√2 * skewScaleFactor ε (x - θ) * σ) ^ α * skewScaleFactor ε (x - θ)))) ε := by
  let C := Real.log (α / ((2 : ℝ) ^ ((3 : ℝ) / 2) * Real.Gamma α⁻¹ * σ))
  let sgn := Real.sign (x - θ)
  let g : ℝ → ℝ := fun e ↦ √2 * (1 - sgn * e) * σ
  have hg_pos : 0 < g ε :=
    mul_pos (mul_pos (Real.sqrt_pos.mpr two_pos) (skewScaleFactor_pos hε (x - θ))) hσ
  have hg_deriv : HasDerivAt g (-√2 * sgn * σ) ε := by
    have h1 : HasDerivAt (fun e ↦ 1 - sgn * e) (0 - sgn * 1) ε :=
      (hasDerivAt_const ε 1).fun_sub ((hasDerivAt_id ε).const_mul sgn)
    exact ((h1.const_mul √2).mul_const σ).congr_deriv (by ring)
  have hpow_deriv : HasDerivAt (fun e ↦ |x - θ| ^ α * (g e) ^ (-α))
      (|x - θ| ^ α * (-α * (g ε) ^ (-α - 1) * (-√2 * sgn * σ))) ε :=
    ((Real.hasDerivAt_rpow_const (Or.inl hg_pos.ne')).comp ε hg_deriv).const_mul (|x - θ| ^ α)
  have hd : HasDerivAt (fun e ↦ C - |x - θ| ^ α * (g e) ^ (-α))
      (0 - |x - θ| ^ α * (-α * (g ε) ^ (-α - 1) * (-√2 * sgn * σ))) ε :=
    (hasDerivAt_const ε C).fun_sub hpow_deriv
  have heq : (fun e ↦ C - |x - θ| ^ α * (g e) ^ (-α)) =ᶠ[nhds ε]
      fun e ↦ esepSingleLogLik θ σ e α x := by
    filter_upwards [isOpen_Ioo.mem_nhds hε] with e he
    have hge : 0 < g e :=
      mul_pos (mul_pos (Real.sqrt_pos.mpr two_pos) (skewScaleFactor_pos he (x - θ))) hσ
    simp only [esepSingleLogLik]
    rw [Real.rpow_neg hge.le, div_eq_mul_inv]
    rfl
  refine (hd.congr_of_eventuallyEq heq.symm).congr_deriv ?_
  have hg_pow : (g ε) ^ (-α - 1) = 1 / ((g ε) ^ α * g ε) := by
    rw [show -α - 1 = -(α + 1) by ring, Real.rpow_neg hg_pos.le, Real.rpow_add_one hg_pos.ne',
      one_div]
  rw [hg_pow]
  dsimp only [g, sgn]
  change 0 - |x - θ| ^ α *
      (-α * (1 / ((√2 * skewScaleFactor ε (x - θ) * σ) ^ α *
        (√2 * skewScaleFactor ε (x - θ) * σ))) * (-√2 * Real.sign (x - θ) * σ)) = _
  have hs_ne : skewScaleFactor ε (x - θ) ≠ 0 := skewScaleFactor_ne_zero hε _
  have h2_ne : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hσ_ne : σ ≠ 0 := hσ.ne'
  have hp_ne : (√2 * skewScaleFactor ε (x - θ) * σ) ^ α ≠ 0 := (Real.rpow_pos_of_pos hg_pos α).ne'
  field_simp
  ring

/-- True partial derivative $\frac{\partial}{\partial\varepsilon}\log L$ of `esepSampleLogLik`
for $\sigma > 0$ and $\varepsilon \in (-1, 1)$. -/
theorem hasDerivAt_esepSampleLogLik_eps {θ σ ε α : ℝ} (hσ : 0 < σ) (hε : ε ∈ Ioo (-1) 1)
    {n : ℕ} (x : Fin n → ℝ) :
    HasDerivAt (fun e ↦ esepSampleLogLik α x θ σ e)
      (-∑ i : Fin n, α * |x i - θ| ^ α * Real.sign (x i - θ) /
        ((√2 * skewScaleFactor ε (x i - θ) * σ) ^ α * skewScaleFactor ε (x i - θ))) ε := by
  simp_rw [esepSampleLogLik_eq_sum_single]
  refine (HasDerivAt.fun_sum fun i _ ↦ hasDerivAt_esepSingleLogLik_eps hσ hε (x i)).congr_deriv ?_
  rw [Finset.sum_neg_distrib]

/-- Concrete witness for the sign discrepancy in the skewness score derivative: at $n = 1$,
$x_0 = 1$, $\theta = 0$, $\sigma = 1$, $\varepsilon = 0$, and $\alpha = 2$ (all within the paper's
standing parameter domain), the true derivative of `esepSampleLogLik` with respect to
$\varepsilon$ is $-1$, whereas the unsigned sum printed in the source evaluates to $+1 \ne -1$. -/
theorem counterexample_esep_logLik_deriv_eps_sign :
    let x : Fin 1 → ℝ := ![1]
    let printed := ∑ i : Fin 1, (2 : ℝ) * |x i - 0| ^ (2 : ℝ) * Real.sign (x i - 0) /
      ((√2 * skewScaleFactor 0 (x i - 0) * 1) ^ (2 : ℝ) * skewScaleFactor 0 (x i - 0))
    deriv (fun e ↦ esepSampleLogLik 2 x 0 1 e) 0 = -1 ∧
      printed = 1 ∧
      deriv (fun e ↦ esepSampleLogLik 2 x 0 1 e) 0 ≠ printed := by
  dsimp only
  have hε : (0 : ℝ) ∈ Ioo (-1) 1 := by norm_num
  have hd := (hasDerivAt_esepSampleLogLik_eps (θ := 0) (σ := 1) (ε := 0) (α := 2)
    one_pos hε ![1]).deriv
  have hval : (∑ i : Fin 1, (2 : ℝ) * |(![1] : Fin 1 → ℝ) i - 0| ^ (2 : ℝ) *
      Real.sign ((![1] : Fin 1 → ℝ) i - 0) /
      ((√2 * skewScaleFactor 0 ((![1] : Fin 1 → ℝ) i - 0) * 1) ^ (2 : ℝ) *
        skewScaleFactor 0 ((![1] : Fin 1 → ℝ) i - 0))) = 1 := by
    rw [Fin.sum_univ_one]
    simp only [Matrix.cons_val_zero, sub_zero, abs_one, Real.sign_one,
      skewScaleFactor_zero_left, mul_one, Real.rpow_two, Real.sq_sqrt two_pos.le]
    norm_num
  rw [hd, hval]
  norm_num

/-- Weight function $w(x)$ for the $\mathrm{ESEP}$ iterative reweighting equations. -/
def esepWeight (α θ σ ε x : ℝ) : ℝ :=
  α * |x - θ| ^ (α - 2) / ((√2 * skewScaleFactor ε (x - θ)) ^ α * σ ^ (α - 2))

/-- Unfolding identity for `esepWeight`. -/
theorem esepWeight_def (α θ σ ε x : ℝ) :
    esepWeight α θ σ ε x =
      α * |x - θ| ^ (α - 2) / ((√2 * skewScaleFactor ε (x - θ)) ^ α * σ ^ (α - 2)) :=
  rfl

/-- Strict positivity of `esepWeight` for valid parameters and $x \ne \theta$. -/
theorem esepWeight_pos {α θ σ ε x : ℝ} (hα : 0 < α) (hσ : 0 < σ) (hε : ε ∈ Ioo (-1) 1)
    (hx : x ≠ θ) :
    0 < esepWeight α θ σ ε x := by
  rw [esepWeight]
  have habs : 0 < |x - θ| := abs_pos.mpr (sub_ne_zero.mpr hx)
  have hs : 0 < √2 * skewScaleFactor ε (x - θ) :=
    mul_pos (Real.sqrt_pos.mpr two_pos) (skewScaleFactor_pos hε _)
  positivity

/-- Shared weighted location fixed-point algebra: for $\sum_i w_i \ne 0$,
$\sum_i w_i (x_i - \theta) = 0 \iff \theta = (\sum_i w_i x_i) / \sum_i w_i$. -/
theorem sum_weight_sub_eq_zero_iff {n : ℕ} {w x : Fin n → ℝ} {θ : ℝ}
    (hw : ∑ i, w i ≠ 0) :
    ∑ i, w i * (x i - θ) = 0 ↔ θ = (∑ i, w i * x i) / ∑ i, w i := by
  have hlin : ∑ i, w i * (x i - θ) = (∑ i, w i * x i) - θ * ∑ i, w i := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    congr 1
    simp only [mul_comm θ, Finset.sum_mul]
  rw [hlin, sub_eq_zero, eq_div_iff hw, eq_comm]

/-- Shared weighted scale fixed-point algebra: for $n > 0$ and $\sigma \ne 0$,
$-n/\sigma + (\sum_i w_i (x_i - \theta)^2)/\sigma^3 = 0 \iff \sigma^2 = \frac{1}{n}\sum_i w_i
(x_i - \theta)^2$. -/
theorem neg_div_add_sum_weight_sq_eq_zero_iff {n : ℕ} (hn : 0 < n) {w x : Fin n → ℝ}
    {θ σ : ℝ} (hσ : σ ≠ 0) :
    -(n : ℝ) / σ + (∑ i, w i * (x i - θ) ^ 2) / σ ^ 3 = 0 ↔
      σ ^ 2 = (1 / (n : ℝ)) * ∑ i, w i * (x i - θ) ^ 2 := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hcomb : -(n : ℝ) / σ + (∑ i, w i * (x i - θ) ^ 2) / σ ^ 3 =
      ((∑ i, w i * (x i - θ) ^ 2) - (n : ℝ) * σ ^ 2) / σ ^ 3 := by
    field_simp
    ring
  rw [hcomb, div_eq_zero_iff, or_iff_left (pow_ne_zero 3 hσ), sub_eq_zero]
  constructor <;> intro h
  · field_simp
    linarith
  · rw [h]
    field_simp

/-- Shared weighted skewness fixed-point algebra: when $x_i \ne \theta$ for all $i$,
$\varepsilon \in (-1, 1)$, and the weighted denominator is nonzero,
$\sum_i w_i (x_i - \theta)^2 \mathrm{sign}(x_i - \theta) / s_i = 0$ is equivalent to the IRA
skewness fixed-point equation. -/
theorem sum_weight_sq_sign_div_skew_eq_zero_iff {n : ℕ} {w x : Fin n → ℝ} {θ ε : ℝ}
    (hε : ε ∈ Ioo (-1) 1) (hx : ∀ i, x i ≠ θ)
    (hden : ∑ i, w i * (x i - θ) ^ 2 / skewScaleFactor ε (x i - θ) ^ 2 ≠ 0) :
    ∑ i, w i * (x i - θ) ^ 2 * Real.sign (x i - θ) / skewScaleFactor ε (x i - θ) = 0 ↔
      ε = (∑ i, w i * (x i - θ) ^ 2 * Real.sign (x i - θ) /
            skewScaleFactor ε (x i - θ) ^ 2) /
          (∑ i, w i * (x i - θ) ^ 2 / skewScaleFactor ε (x i - θ) ^ 2) := by
  have hterm : ∀ i : Fin n,
      w i * (x i - θ) ^ 2 * Real.sign (x i - θ) / skewScaleFactor ε (x i - θ) =
        w i * (x i - θ) ^ 2 * Real.sign (x i - θ) / skewScaleFactor ε (x i - θ) ^ 2 -
          ε * (w i * (x i - θ) ^ 2 / skewScaleFactor ε (x i - θ) ^ 2) := by
    intro i
    have hs_ne : skewScaleFactor ε (x i - θ) ≠ 0 := skewScaleFactor_ne_zero hε _
    have hsgn_sq : Real.sign (x i - θ) ^ 2 = 1 := sign_sq_of_ne_zero (sub_ne_zero.mpr (hx i))
    have hnum : Real.sign (x i - θ) * skewScaleFactor ε (x i - θ) = Real.sign (x i - θ) - ε := by
      rw [skewScaleFactor]
      linear_combination -ε * hsgn_sq
    calc
      w i * (x i - θ) ^ 2 * Real.sign (x i - θ) / skewScaleFactor ε (x i - θ)
          = w i * (x i - θ) ^ 2 * (Real.sign (x i - θ) * skewScaleFactor ε (x i - θ)) /
              skewScaleFactor ε (x i - θ) ^ 2 := by
            field_simp
      _ = w i * (x i - θ) ^ 2 * (Real.sign (x i - θ) - ε) /
              skewScaleFactor ε (x i - θ) ^ 2 := by rw [hnum]
      _ = w i * (x i - θ) ^ 2 * Real.sign (x i - θ) / skewScaleFactor ε (x i - θ) ^ 2 -
            ε * (w i * (x i - θ) ^ 2 / skewScaleFactor ε (x i - θ) ^ 2) := by ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [sub_eq_zero, eq_div_iff hden, eq_comm]

/-- Key algebraic bridge expressing the three `esepSingleLogLik` score terms via `esepWeight`. -/
private theorem esep_score_terms_eq_weight {α θ σ ε x : ℝ} (hσ : 0 < σ) (hε : ε ∈ Ioo (-1) 1)
    (hx : x ≠ θ) :
    (α * |x - θ| ^ (α - 1) * Real.sign (x - θ) /
        (√2 * skewScaleFactor ε (x - θ) * σ) ^ α =
      esepWeight α θ σ ε x * (x - θ) / σ ^ 2) ∧
    (α * |x - θ| ^ α / ((√2 * skewScaleFactor ε (x - θ) * σ) ^ α * σ) =
      esepWeight α θ σ ε x * (x - θ) ^ 2 / σ ^ 3) ∧
    (α * |x - θ| ^ α * Real.sign (x - θ) /
        ((√2 * skewScaleFactor ε (x - θ) * σ) ^ α * skewScaleFactor ε (x - θ)) =
      esepWeight α θ σ ε x * (x - θ) ^ 2 * Real.sign (x - θ) /
        (σ ^ 2 * skewScaleFactor ε (x - θ))) := by
  have habs : 0 < |x - θ| := abs_pos.mpr (sub_ne_zero.mpr hx)
  have hk : 0 < √2 * skewScaleFactor ε (x - θ) :=
    mul_pos (Real.sqrt_pos.mpr two_pos) (skewScaleFactor_pos hε _)
  have hpow1 : |x - θ| ^ (α - 2) * |x - θ| = |x - θ| ^ (α - 1) := by
    rw [← Real.rpow_add_one habs.ne', show α - 2 + 1 = α - 1 by ring]
  have hpow2 : |x - θ| ^ (α - 2) * (x - θ) ^ 2 = |x - θ| ^ α := by
    rw [← sq_abs, ← Real.rpow_two, ← Real.rpow_add habs, show α - 2 + 2 = α by ring]
  have hσpow : σ ^ (α - 2) * σ ^ 2 = σ ^ α := by
    rw [← Real.rpow_two, ← Real.rpow_add hσ, show α - 2 + 2 = α by ring]
  have hmulpow : (√2 * skewScaleFactor ε (x - θ) * σ) ^ α =
      (√2 * skewScaleFactor ε (x - θ)) ^ α * σ ^ α := Real.mul_rpow hk.le hσ.le
  have hs_ne : skewScaleFactor ε (x - θ) ≠ 0 := skewScaleFactor_ne_zero hε _
  have hk_ne : (√2 * skewScaleFactor ε (x - θ)) ^ α ≠ 0 := (Real.rpow_pos_of_pos hk α).ne'
  have hσa_ne : σ ^ (α - 2) ≠ 0 := (Real.rpow_pos_of_pos hσ _).ne'
  have hσ_ne : σ ≠ 0 := hσ.ne'
  refine ⟨?_, ?_, ?_⟩
  · have hnum : α * |x - θ| ^ (α - 1) * Real.sign (x - θ) =
        α * |x - θ| ^ (α - 2) * (x - θ) := by
      rw [← hpow1, mul_assoc, mul_assoc, abs_mul_sign (x - θ), ← mul_assoc]
    rw [esepWeight, hmulpow, ← hσpow, hnum]
    field_simp
  · rw [esepWeight, hmulpow, ← hσpow, ← hpow2]
    field_simp
  · rw [esepWeight, hmulpow, ← hσpow, ← hpow2]
    field_simp

/-- Algebraic equivalence between the zero-score equation for $\theta$ and the weighted-mean IRA
equation in $\mathrm{ESEP}$ when $x_i \ne \theta$ for all $i$ and $\sum_i w(x_i) \ne 0$. -/
theorem esep_score_theta_eq_zero_iff_ira {α θ σ ε : ℝ} {n : ℕ} {x : Fin n → ℝ}
    (hσ : 0 < σ) (hε : ε ∈ Ioo (-1) 1) (hx : ∀ i, x i ≠ θ)
    (hw : ∑ i, esepWeight α θ σ ε (x i) ≠ 0) :
    (∑ i : Fin n, α * |x i - θ| ^ (α - 1) * Real.sign (x i - θ) /
        (√2 * skewScaleFactor ε (x i - θ) * σ) ^ α = 0) ↔
      θ = (∑ i, esepWeight α θ σ ε (x i) * x i) / ∑ i, esepWeight α θ σ ε (x i) := by
  have hcongr : (∑ i : Fin n, α * |x i - θ| ^ (α - 1) * Real.sign (x i - θ) /
      (√2 * skewScaleFactor ε (x i - θ) * σ) ^ α) =
      (∑ i, esepWeight α θ σ ε (x i) * (x i - θ)) / σ ^ 2 := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ ↦ (esep_score_terms_eq_weight hσ hε (hx i)).1
  rw [hcongr, div_eq_zero_iff, or_iff_left (pow_ne_zero 2 hσ.ne'), sum_weight_sub_eq_zero_iff hw]

/-- Algebraic equivalence between the zero-score equation for $\sigma$ and the weighted-variance
IRA equation in $\mathrm{ESEP}$ for $n > 0$, $\sigma > 0$, $\varepsilon \in (-1, 1)$, and
$x_i \ne \theta$. -/
theorem esep_score_sigma_eq_zero_iff_ira {α θ σ ε : ℝ} {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hσ : 0 < σ) (hε : ε ∈ Ioo (-1) 1) (hx : ∀ i, x i ≠ θ) :
    (-(n : ℝ) / σ + ∑ i : Fin n, α * |x i - θ| ^ α /
        ((√2 * skewScaleFactor ε (x i - θ) * σ) ^ α * σ) = 0) ↔
      σ ^ 2 = (1 / (n : ℝ)) * ∑ i, esepWeight α θ σ ε (x i) * (x i - θ) ^ 2 := by
  have hcongr : (∑ i : Fin n, α * |x i - θ| ^ α /
      ((√2 * skewScaleFactor ε (x i - θ) * σ) ^ α * σ)) =
      (∑ i, esepWeight α θ σ ε (x i) * (x i - θ) ^ 2) / σ ^ 3 := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ ↦ (esep_score_terms_eq_weight hσ hε (hx i)).2.1
  rw [hcongr, neg_div_add_sum_weight_sq_eq_zero_iff hn hσ.ne']

/-- Algebraic equivalence between the zero-score equation for $\varepsilon$ and the IRA skewness
fixed-point equation in $\mathrm{ESEP}$ (valid both for the true negative score and the unsigned
expression). -/
theorem esep_score_eps_eq_zero_iff_ira {α θ σ ε : ℝ} {n : ℕ} {x : Fin n → ℝ}
    (hσ : 0 < σ) (hε : ε ∈ Ioo (-1) 1) (hx : ∀ i, x i ≠ θ)
    (hden : ∑ i, esepWeight α θ σ ε (x i) * (x i - θ) ^ 2 /
      skewScaleFactor ε (x i - θ) ^ 2 ≠ 0) :
    (-∑ i : Fin n, α * |x i - θ| ^ α * Real.sign (x i - θ) /
        ((√2 * skewScaleFactor ε (x i - θ) * σ) ^ α * skewScaleFactor ε (x i - θ)) = 0) ↔
      ε = (∑ i, esepWeight α θ σ ε (x i) * (x i - θ) ^ 2 * Real.sign (x i - θ) /
            skewScaleFactor ε (x i - θ) ^ 2) /
          (∑ i, esepWeight α θ σ ε (x i) * (x i - θ) ^ 2 /
            skewScaleFactor ε (x i - θ) ^ 2) := by
  rw [neg_eq_zero]
  have hcongr : (∑ i : Fin n, α * |x i - θ| ^ α * Real.sign (x i - θ) /
      ((√2 * skewScaleFactor ε (x i - θ) * σ) ^ α * skewScaleFactor ε (x i - θ))) =
      (∑ i, esepWeight α θ σ ε (x i) * (x i - θ) ^ 2 * Real.sign (x i - θ) /
        skewScaleFactor ε (x i - θ)) / σ ^ 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(esep_score_terms_eq_weight hσ hε (hx i)).2.2, div_div, mul_comm (σ ^ 2)]
  rw [hcongr, div_eq_zero_iff, or_iff_left (pow_ne_zero 2 hσ.ne'),
    sum_weight_sq_sign_div_skew_eq_zero_iff hε hx hden]

/-- Explicit one-step iterative reweighting algorithm (IRA) update operator for
$\mathrm{ESEP}(\theta, \sigma, \varepsilon, \alpha)$ mapping $(\theta^{(k)}, \sigma^{(k)},
\varepsilon^{(k)})$ to $(\theta^{(k+1)}, \sigma^{(k+1)}, \varepsilon^{(k+1)})$, using the
recomputed weights $w(\theta^{(k+1)}, \sigma^{(k+1)}, \varepsilon^{(k)})$ in the skewness step. -/
def esepIRAStep (α : ℝ) {n : ℕ} (x : Fin n → ℝ) (τ : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let θ := τ.1
  let σ := τ.2.1
  let ε := τ.2.2
  let w := fun i ↦ esepWeight α θ σ ε (x i)
  let θ' := (∑ i, w i * x i) / ∑ i, w i
  let σ' := √((1 / (n : ℝ)) * ∑ i, w i * (x i - θ') ^ 2)
  let w' := fun i ↦ esepWeight α θ' σ' ε (x i)
  let ε' := (∑ i, w' i * (x i - θ') ^ 2 * Real.sign (x i - θ') /
      skewScaleFactor ε (x i - θ') ^ 2) /
    (∑ i, w' i * (x i - θ') ^ 2 / skewScaleFactor ε (x i - θ') ^ 2)
  (θ', σ', ε')

/-- Unfolding identity for `esepIRAStep`. -/
theorem esepIRAStep_def (α : ℝ) {n : ℕ} (x : Fin n → ℝ) (τ : ℝ × ℝ × ℝ) :
    esepIRAStep α x τ =
      let w := fun i ↦ esepWeight α τ.1 τ.2.1 τ.2.2 (x i)
      let θ' := (∑ i, w i * x i) / ∑ i, w i
      let σ' := √((1 / (n : ℝ)) * ∑ i, w i * (x i - θ') ^ 2)
      let w' := fun i ↦ esepWeight α θ' σ' τ.2.2 (x i)
      let ε' := (∑ i, w' i * (x i - θ') ^ 2 * Real.sign (x i - θ') /
          skewScaleFactor τ.2.2 (x i - θ') ^ 2) /
        (∑ i, w' i * (x i - θ') ^ 2 / skewScaleFactor τ.2.2 (x i - θ') ^ 2)
      (θ', σ', ε') :=
  rfl

/-- Implicit skewness update equation from the iterative reweighting display, where the denominator
uses the updated skewness parameter $\varepsilon^{(k+1)}$. -/
def esepIRAStep5Implicit (α : ℝ) {n : ℕ} (x : Fin n → ℝ) (θ' σ' ε ε' : ℝ) : Prop :=
  let w' := fun i ↦ esepWeight α θ' σ' ε (x i)
  ε' = (∑ i, w' i * (x i - θ') ^ 2 * Real.sign (x i - θ') /
      skewScaleFactor ε (x i - θ') ^ 2) /
    (∑ i, w' i * (x i - θ') ^ 2 / skewScaleFactor ε' (x i - θ') ^ 2)

/-- Unfolding identity for `esepIRAStep5Implicit`. -/
theorem esepIRAStep5Implicit_def (α : ℝ) {n : ℕ} (x : Fin n → ℝ) (θ' σ' ε ε' : ℝ) :
    esepIRAStep5Implicit α x θ' σ' ε ε' ↔
      ε' = (∑ i, esepWeight α θ' σ' ε (x i) * (x i - θ') ^ 2 * Real.sign (x i - θ') /
          skewScaleFactor ε (x i - θ') ^ 2) /
        (∑ i, esepWeight α θ' σ' ε (x i) * (x i - θ') ^ 2 /
          skewScaleFactor ε' (x i - θ') ^ 2) :=
  Iff.rfl

/-- Euclidean step-difference norm $\|( \theta' - \theta, \sigma' - \sigma, \varepsilon' -
\varepsilon )\|_2$ used in the IRA stopping rule. -/
def iraStepDiffNorm (τ τ' : ℝ × ℝ × ℝ) : ℝ :=
  ‖(WithLp.toLp 2 ![τ'.1 - τ.1, τ'.2.1 - τ.2.1, τ'.2.2 - τ.2.2] :
    EuclideanSpace ℝ (Fin 3))‖

/-- Unfolding identity for `iraStepDiffNorm`. -/
theorem iraStepDiffNorm_def (τ τ' : ℝ × ℝ × ℝ) :
    iraStepDiffNorm τ τ' =
      ‖(WithLp.toLp 2 ![τ'.1 - τ.1, τ'.2.1 - τ.2.1, τ'.2.2 - τ.2.2] :
        EuclideanSpace ℝ (Fin 3))‖ :=
  rfl

/-- The IRA step-difference norm vanishes if and only if the iterate is a fixed point. -/
@[simp]
theorem iraStepDiffNorm_eq_zero_iff (τ τ' : ℝ × ℝ × ℝ) :
    iraStepDiffNorm τ τ' = 0 ↔ τ' = τ := by
  rw [iraStepDiffNorm, norm_eq_zero]
  constructor
  · intro h
    have hfun : (![τ'.1 - τ.1, τ'.2.1 - τ.2.1, τ'.2.2 - τ.2.2] : Fin 3 → ℝ) = 0 := by
      simpa using congrArg WithLp.ofLp h
    have h0 : τ'.1 - τ.1 = 0 := congr_fun hfun 0
    have h1 : τ'.2.1 - τ.2.1 = 0 := congr_fun hfun 1
    have h2 : τ'.2.2 - τ.2.2 = 0 := congr_fun hfun 2
    exact Prod.ext (sub_eq_zero.mp h0) (Prod.ext (sub_eq_zero.mp h1) (sub_eq_zero.mp h2))
  · rintro rfl
    ext i
    fin_cases i <;> simp

/-- Fixed-point consistency of `esepIRAStep`: for $n > 0$, $\alpha > 0$, $\sigma > 0$,
$\varepsilon \in (-1, 1)$, and $x_i \ne \theta$ for all $i$, `iraStepDiffNorm (θ, σ, ε)
(esepIRAStep α x (θ, σ, ε)) = 0` holds if and only if all three log-likelihood score derivatives
vanish simultaneously. -/
theorem esepIRAStep_fixedPoint_iff_score_eq_zero {α θ σ ε : ℝ} {n : ℕ} (hn : 0 < n)
    {x : Fin n → ℝ} (hα : 0 < α) (hσ : 0 < σ) (hε : ε ∈ Ioo (-1) 1) (hx : ∀ i, x i ≠ θ) :
    iraStepDiffNorm (θ, σ, ε) (esepIRAStep α x (θ, σ, ε)) = 0 ↔
      deriv (fun t ↦ esepSampleLogLik α x t σ ε) θ = 0 ∧
      deriv (fun s ↦ esepSampleLogLik α x θ s ε) σ = 0 ∧
      deriv (fun e ↦ esepSampleLogLik α x θ σ e) ε = 0 := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hw_pos : 0 < ∑ i, esepWeight α θ σ ε (x i) :=
    Finset.sum_pos (fun i _ ↦ esepWeight_pos hα hσ hε (hx i)) Finset.univ_nonempty
  have hden_pos : 0 < ∑ i, esepWeight α θ σ ε (x i) * (x i - θ) ^ 2 /
      skewScaleFactor ε (x i - θ) ^ 2 := by
    refine Finset.sum_pos (fun i _ ↦ ?_) Finset.univ_nonempty
    have hwi := esepWeight_pos hα hσ hε (hx i)
    have hsq : 0 < (x i - θ) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (hx i))
    have hs : 0 < skewScaleFactor ε (x i - θ) ^ 2 := sq_pos_of_pos (skewScaleFactor_pos hε _)
    positivity
  have hS_nonneg : 0 ≤ (1 / (n : ℝ)) * ∑ i, esepWeight α θ σ ε (x i) * (x i - θ) ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦
      mul_nonneg (esepWeight_pos hα hσ hε (hx i)).le (sq_nonneg _))
  rw [iraStepDiffNorm_eq_zero_iff, (hasDerivAt_esepSampleLogLik_theta hx).deriv,
    (hasDerivAt_esepSampleLogLik_sigma hσ hε hα x).deriv,
    (hasDerivAt_esepSampleLogLik_eps hσ hε x).deriv,
    esep_score_theta_eq_zero_iff_ira hσ hε hx hw_pos.ne',
    esep_score_sigma_eq_zero_iff_ira hn hσ hε hx,
    esep_score_eps_eq_zero_iff_ira hσ hε hx hden_pos.ne', esepIRAStep_def]
  dsimp only
  simp only [Prod.mk.injEq]
  constructor
  · rintro ⟨hθ, hσ_eq, hε_eq⟩
    have hθ' : θ = (∑ i, esepWeight α θ σ ε (x i) * x i) / ∑ i, esepWeight α θ σ ε (x i) :=
      hθ.symm
    have hσ_eq' : √((1 / (n : ℝ)) * ∑ i, esepWeight α θ σ ε (x i) * (x i - θ) ^ 2) = σ := by
      have htmp := hσ_eq
      rw [← hθ'] at htmp
      exact htmp
    have hσ_sq : σ ^ 2 = (1 / (n : ℝ)) * ∑ i, esepWeight α θ σ ε (x i) * (x i - θ) ^ 2 := by
      calc
        σ ^ 2 = (√((1 / (n : ℝ)) * ∑ i, esepWeight α θ σ ε (x i) * (x i - θ) ^ 2)) ^ 2 := by
          rw [hσ_eq']
        _ = (1 / (n : ℝ)) * ∑ i, esepWeight α θ σ ε (x i) * (x i - θ) ^ 2 :=
          Real.sq_sqrt hS_nonneg
    have hε' : ε = (∑ i, esepWeight α θ σ ε (x i) * (x i - θ) ^ 2 * Real.sign (x i - θ) /
          skewScaleFactor ε (x i - θ) ^ 2) /
        (∑ i, esepWeight α θ σ ε (x i) * (x i - θ) ^ 2 /
          skewScaleFactor ε (x i - θ) ^ 2) := by
      have htmp := hε_eq
      rw [← hθ'] at htmp
      have hσ_sub : √((1 / (n : ℝ)) * ∑ i, esepWeight α θ σ ε (x i) * (x i - θ) ^ 2) = σ :=
        hσ_eq'
      conv at htmp => lhs; rw [hσ_sub]
      exact htmp.symm
    exact ⟨hθ', hσ_sq, hε'⟩
  · rintro ⟨hθ, hσ_sq, hε_eq⟩
    have hσ_eq : √((1 / (n : ℝ)) * ∑ i, esepWeight α θ σ ε (x i) * (x i - θ) ^ 2) = σ := by
      rw [← hσ_sq, Real.sqrt_sq hσ.le]
    refine ⟨hθ.symm, ?_, ?_⟩
    · rw [← hθ]
      exact hσ_eq
    · rw [← hθ, hσ_eq, ← hε_eq]

end Papers.arxiv_1707_05857
