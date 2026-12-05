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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Density
public import Mathlib.Probability.Distributions.Uniform

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Probability.Density

/-!
# The Two-Parameter Flexible Weibull Baseline Distribution

Formalization of Section 1 (Equations `(1)`–`(2)`) of `arXiv:1703.05757v1`: the baseline
two-parameter Flexible Weibull (FW) distribution of Bebbington, Lai, and Zitikis (2007), its
exponent and positive-root inverse, cumulative distribution function, probability density function,
measure-theoretic law on $\mathbb{R}$, and quantile function, together with reusable density-to-CDF
primitives on $(0, \infty)$.

## Main declarations

* Density-to-CDF infrastructure on $(0, \infty)$:
  `Papers.«arxiv-1703.05757».withDensity_Iic_zero_of_nonpos`,
  `Papers.«arxiv-1703.05757».ae_pos_withDensity_of_nonpos`,
  `Papers.«arxiv-1703.05757».integrable_withDensity_iff_integrableOn_Ioi`,
  `Papers.«arxiv-1703.05757».integral_withDensity_eq_setIntegral_Ioi`,
  `Papers.«arxiv-1703.05757».integrable_of_cdf_primitive`,
  `Papers.«arxiv-1703.05757».integral_Ioi_of_cdf_primitive`,
  `Papers.«arxiv-1703.05757».lintegral_ofReal_eq_one_of_cdf_primitive`,
  `Papers.«arxiv-1703.05757».cdf_withDensity_eq_of_cdf_primitive`.
* Flexible Weibull baseline (`fwExponent`, `fwInvExponent`, `fwCDF`, `fwPDFReal`, `fwPDF`,
  `fwMeasure`, `fwQuantile`):
  `Papers.«arxiv-1703.05757».hasDerivAt_fwExponent`,
  `Papers.«arxiv-1703.05757».fwExponent_deriv_pos`,
  `Papers.«arxiv-1703.05757».strictMonoOn_fwExponent`,
  `Papers.«arxiv-1703.05757».tendsto_fwExponent_nhdsGT_zero`,
  `Papers.«arxiv-1703.05757».tendsto_fwExponent_atTop`,
  `Papers.«arxiv-1703.05757».fwInvExponent_pos`,
  `Papers.«arxiv-1703.05757».fwExponent_fwInvExponent`,
  `Papers.«arxiv-1703.05757».fwInvExponent_fwExponent`,
  `Papers.«arxiv-1703.05757».strictMono_fwInvExponent`,
  `Papers.«arxiv-1703.05757».continuous_fwInvExponent`,
  `Papers.«arxiv-1703.05757».hasDerivAt_fwInvExponent`,
  `Papers.«arxiv-1703.05757».hasDerivAt_fwInvExponent_inv`,
  `Papers.«arxiv-1703.05757».hasDerivAt_fwCDF`,
  `Papers.«arxiv-1703.05757».fwCDF_mem_Ioo`,
  `Papers.«arxiv-1703.05757».strictMonoOn_fwCDF`,
  `Papers.«arxiv-1703.05757».continuous_fwCDF`,
  `Papers.«arxiv-1703.05757».tendsto_fwCDF_atTop`,
  `Papers.«arxiv-1703.05757».integral_fwPDFReal_Ioi`,
  `Papers.«arxiv-1703.05757».lintegral_fwPDF_eq_one`,
  `Papers.«arxiv-1703.05757».isProbabilityMeasure_fwMeasure`,
  `Papers.«arxiv-1703.05757».isProbabilityMeasure_fwMeasure_iff`,
  `Papers.«arxiv-1703.05757».cdf_fwMeasure_eq`,
  `Papers.«arxiv-1703.05757».ae_pos_fwMeasure`,
  `Papers.«arxiv-1703.05757».hasPDF_fwMeasure`,
  `Papers.«arxiv-1703.05757».fwCDF_fwQuantile`,
  `Papers.«arxiv-1703.05757».fwQuantile_fwCDF`,
  `Papers.«arxiv-1703.05757».strictMonoOn_fwQuantile`,
  `Papers.«arxiv-1703.05757».measurable_fwQuantile`.

## Source correspondence

Cited from `BFWED.tex` (`arXiv:1703.05757v1`):
* `\label{1}`–`\label{2}` (Flexible Weibull CDF and PDF, Section 1, lines 94–101): `fwExponent`,
  `fwInvExponent`, `fwCDF`, `fwPDFReal`, `fwPDF`, `fwMeasure`, `cdf_fwMeasure_eq`,
  `hasDerivAt_fwCDF`, `fwQuantile`.
-/

public section

noncomputable section

namespace Papers.arxiv_1703_05757

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Nat Topology

/-! ### Reusable density-to-CDF infrastructure on `(0, ∞)` -/

section PositiveSupportHelpers

/-- A measure with density vanishing on $(-\infty, 0]$ assigns zero mass to $(-\infty, 0]$. -/
theorem withDensity_Iic_zero_of_nonpos {f : ℝ → ℝ} (hf : ∀ x ≤ 0, f x = 0) :
    (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (Iic 0) = 0 := by
  rw [withDensity_apply _ measurableSet_Iic]
  refine lintegral_eq_zero_of_ae_eq_zero ?_
  filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
  simp [hf x hx]

/-- A measure with density vanishing on $(-\infty, 0]$ is concentrated on $(0, \infty)$. -/
theorem ae_pos_withDensity_of_nonpos {f : ℝ → ℝ} (hf : ∀ x ≤ 0, f x = 0) :
    ∀ᵐ x ∂(volume.withDensity fun x ↦ ENNReal.ofReal (f x)), 0 < x := by
  rw [ae_iff]
  simpa only [not_lt, ← Iic_def] using withDensity_Iic_zero_of_nonpos hf

/-- Integrability against a density supported on $(0, \infty)$ reduces to Lebesgue integrability on
$(0, \infty)$. -/
theorem integrable_withDensity_iff_integrableOn_Ioi {f g : ℝ → ℝ}
    (hfm : Measurable f) (hfnn : ∀ x, 0 ≤ f x) (hf0 : ∀ x ≤ 0, f x = 0) :
    Integrable g (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) ↔
      IntegrableOn (fun x ↦ g x * f x) (Ioi 0) := by
  rw [TauCeti.Probability.integrable_withDensity_ofReal_iff hfm.aemeasurable (ae_of_all _ hfnn)]
  simp_rw [smul_eq_mul, mul_comm (f _)]
  refine ⟨Integrable.integrableOn, fun h ↦
    (integrableOn_iff_integrable_of_support_subset fun x hx ↦ ?_).mp h⟩
  by_contra hx0
  exact hx (by dsimp only; rw [hf0 x (not_lt.mp hx0), mul_zero])

/-- Integration against a density supported on $(0, \infty)$ equals the set integral over
$(0, \infty)$. -/
theorem integral_withDensity_eq_setIntegral_Ioi {f g : ℝ → ℝ}
    (hfm : Measurable f) (hfnn : ∀ x, 0 ≤ f x) (hf0 : ∀ x ≤ 0, f x = 0) :
    ∫ x, g x ∂(volume.withDensity fun x ↦ ENNReal.ofReal (f x)) = ∫ x in Ioi 0, g x * f x := by
  rw [TauCeti.Probability.integral_withDensity_ofReal hfm.aemeasurable (ae_of_all _ hfnn)]
  simp_rw [smul_eq_mul, mul_comm (f _)]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
    rw [hf0 x (not_lt.mp hx), mul_zero]).symm

/-- A nonnegative density supported on $(0, \infty)$ with continuous primitive tending to `1` at
$+\infty$ is Lebesgue integrable on $\mathbb{R}$. -/
theorem integrable_of_cdf_primitive {F f : ℝ → ℝ}
    (hF_cont : Continuous F) (hF_top : Tendsto F atTop (𝓝 1))
    (hf_nn : ∀ x, 0 ≤ f x) (hf0 : ∀ x ≤ 0, f x = 0) (hderiv : ∀ x > 0, HasDerivAt F (f x) x) :
    Integrable f := by
  refine (integrableOn_iff_integrable_of_support_subset fun x hx ↦ ?_).mp
    (integrableOn_Ioi_deriv_of_nonneg hF_cont.continuousWithinAt
      (fun x hx ↦ hderiv x hx) (fun x _ ↦ hf_nn x) hF_top)
  by_contra hx0
  exact hx (hf0 x (not_lt.mp hx0))

/-- Fundamental theorem of calculus evaluation of $\int_{(a, \infty)} f(x)\,\mathrm{d}x = 1 - F(a)$
for a continuous CDF primitive $F$ tending to `1` at $+\infty$. -/
theorem integral_Ioi_of_cdf_primitive {F f : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hF_cont : Continuous F) (hF_top : Tendsto F atTop (𝓝 1))
    (hf_nn : ∀ x, 0 ≤ f x) (hderiv : ∀ x > 0, HasDerivAt F (f x) x) :
    ∫ x in Ioi a, f x = 1 - F a :=
  integral_Ioi_of_hasDerivAt_of_nonneg hF_cont.continuousWithinAt
    (fun x hx ↦ hderiv x (ha.trans_lt hx)) (fun x _ ↦ hf_nn x) hF_top

/-- Total Lebesgue lintegral equals `1` for a density with continuous CDF primitive vanishing at
`0` and tending to `1` at $+\infty$. -/
theorem lintegral_ofReal_eq_one_of_cdf_primitive {F f : ℝ → ℝ}
    (hF_cont : Continuous F) (hF0 : F 0 = 0) (hF_top : Tendsto F atTop (𝓝 1))
    (hf_nn : ∀ x, 0 ≤ f x) (hf0 : ∀ x ≤ 0, f x = 0) (hderiv : ∀ x > 0, HasDerivAt F (f x) x) :
    ∫⁻ x, ENNReal.ofReal (f x) = 1 := by
  have hint := integrable_of_cdf_primitive hF_cont hF_top hf_nn hf0 hderiv
  have hcompl : ∀ x ∉ Ioi (0 : ℝ), f x = 0 := fun x hx ↦ hf0 x (not_lt.mp hx)
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hf_nn),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl,
    integral_Ioi_of_cdf_primitive le_rfl hF_cont hF_top hf_nn hderiv, hF0, sub_zero,
    ENNReal.ofReal_one]

/-- Identification of `cdf (volume.withDensity ...)` with a continuous primitive $F$ vanishing on
$(-\infty, 0]$ and tending to `1` at $+\infty$. -/
theorem cdf_withDensity_eq_of_cdf_primitive {F f : ℝ → ℝ}
    (hF_cont : Continuous F) (hF0 : ∀ x ≤ 0, F x = 0) (hF_top : Tendsto F atTop (𝓝 1))
    (hf_nn : ∀ x, 0 ≤ f x) (hf0 : ∀ x ≤ 0, f x = 0)
    (hderiv : ∀ x > 0, HasDerivAt F (f x) x) (x : ℝ) :
    cdf (volume.withDensity fun t ↦ ENNReal.ofReal (f t)) x = F x := by
  let μ : Measure ℝ := volume.withDensity fun t ↦ ENNReal.ofReal (f t)
  have hp : IsProbabilityMeasure μ := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_ofReal_eq_one_of_cdf_primitive hF_cont (hF0 0 le_rfl) hF_top hf_nn hf0 hderiv]⟩
  have hint := integrable_of_cdf_primitive hF_cont hF_top hf_nn hf0 hderiv
  have hreal : ∀ {s : Set ℝ}, MeasurableSet s → μ.real s = ∫ t in s, f t := fun {s} hs ↦ by
    have his : IntegrableOn f s := hint.integrableOn
    rw [measureReal_def, withDensity_apply _ hs,
      ← ofReal_integral_eq_lintegral_ofReal his (ae_of_all _ hf_nn),
      ENNReal.toReal_ofReal (setIntegral_nonneg hs fun t _ ↦ hf_nn t)]
  rw [cdf_eq_real]
  rcases le_or_gt x 0 with hx | hx
  · rw [hreal measurableSet_Iic, hF0 x hx]
    exact integral_eq_zero_of_ae
      ((ae_restrict_mem measurableSet_Iic).mono fun t ht ↦ hf0 t (ht.trans hx))
  · rw [← compl_Ioi, probReal_compl_eq_one_sub measurableSet_Ioi, hreal measurableSet_Ioi,
      integral_Ioi_of_cdf_primitive hx.le hF_cont hF_top hf_nn hderiv, sub_sub_cancel]

end PositiveSupportHelpers

/-! ### Section 1: Flexible Weibull (FW) exponent, inverse, CDF, PDF, measure, and quantile -/

/-- The exponent $\alpha x - \beta / x$ of the two-parameter Flexible Weibull distribution. -/
def fwExponent (α β x : ℝ) : ℝ := α * x - β / x

/-- Definitional expansion of `fwExponent`. -/
theorem fwExponent_def (α β x : ℝ) : fwExponent α β x = α * x - β / x := by rfl

@[simp, grind =] theorem fwExponent_zero (α β : ℝ) : fwExponent α β 0 = 0 := by
  simp [fwExponent_def]

@[simp, grind =] theorem fwExponent_neg (α β x : ℝ) : fwExponent α β (-x) = -fwExponent α β x := by
  rw [fwExponent_def, fwExponent_def, mul_neg, div_neg]; ring

/-- Derivative of `fwExponent α β` away from zero. -/
theorem hasDerivAt_fwExponent {α β x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fwExponent α β) (α + β / x ^ 2) x := by
  rw [funext (fwExponent_def α β)]
  refine (((hasDerivAt_id x).const_mul α).sub ((hasDerivAt_inv hx).const_mul β)).congr_deriv ?_
  ring

/-- Continuity of `fwExponent α β` away from the origin. -/
theorem continuousOn_fwExponent (α β : ℝ) : ContinuousOn (fwExponent α β) {0}ᶜ :=
  fun _ hx ↦ (hasDerivAt_fwExponent hx).continuousAt.continuousWithinAt

/-- Borel measurability of `fwExponent α β`. -/
@[fun_prop] theorem measurable_fwExponent (α β : ℝ) : Measurable (fwExponent α β) := by
  rw [funext (fwExponent_def α β)]; fun_prop

/-- Positivity of the derivative $\alpha + \beta / x^2$ for positive $\alpha, \beta, x$. -/
theorem fwExponent_deriv_pos {α β x : ℝ} (hα : 0 < α) (hβ : 0 < β) (hx : 0 < x) :
    0 < α + β / x ^ 2 := by positivity

/-- For $\alpha, \beta > 0$, `fwExponent α β` is strictly increasing on $(0, \infty)$. -/
theorem strictMonoOn_fwExponent {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    StrictMonoOn (fwExponent α β) (Ioi 0) := by
  intro x hx y _ hxy
  rw [fwExponent_def, fwExponent_def]
  linarith [mul_lt_mul_of_pos_left hxy hα, div_lt_div_of_pos_left hβ hx hxy]

/-- As $x \to 0^+$, $\alpha x - \beta / x \to -\infty$ whenever $\beta > 0$. -/
theorem tendsto_fwExponent_nhdsGT_zero {α β : ℝ} (hβ : 0 < β) :
    Tendsto (fwExponent α β) (𝓝[>] 0) atBot := by
  have h1 : Tendsto (fun x : ℝ ↦ α * x) (𝓝[>] 0) (𝓝 (α * 0)) :=
    (continuous_const.mul continuous_id).continuousWithinAt
  have h2 : Tendsto (fun x : ℝ ↦ -(β * x⁻¹)) (𝓝[>] 0) atBot :=
    tendsto_neg_atTop_atBot.comp (Filter.Tendsto.const_mul_atTop hβ tendsto_inv_nhdsGT_zero)
  refine (h1.add_atBot h2).congr fun x ↦ ?_
  rw [fwExponent_def, div_eq_mul_inv, sub_eq_add_neg]

/-- As $x \to +\infty$, $\alpha x - \beta / x \to +\infty$ whenever $\alpha > 0$. -/
theorem tendsto_fwExponent_atTop {α β : ℝ} (hα : 0 < α) :
    Tendsto (fwExponent α β) atTop atTop := by
  have h1 : Tendsto (fun x : ℝ ↦ α * x) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hα tendsto_id
  have h2 : Tendsto (fun x : ℝ ↦ -(β / x)) atTop (𝓝 (-0)) :=
    (tendsto_const_nhds.div_atTop tendsto_id).neg
  refine (h1.atTop_add h2).congr fun x ↦ ?_
  rw [fwExponent_def, sub_eq_add_neg]

/-- Positive-root inverse $(u + \sqrt{u^2 + 4\alpha\beta}) / (2\alpha)$ of `fwExponent α β` on
$(0, \infty)$. -/
def fwInvExponent (α β u : ℝ) : ℝ := (u + Real.sqrt (u ^ 2 + 4 * α * β)) / (2 * α)

/-- Definitional expansion of `fwInvExponent`. -/
theorem fwInvExponent_def (α β u : ℝ) :
    fwInvExponent α β u = (u + Real.sqrt (u ^ 2 + 4 * α * β)) / (2 * α) := by rfl

@[simp, grind =]
theorem fwInvExponent_zero_left (β u : ℝ) : fwInvExponent 0 β u = 0 := by simp [fwInvExponent_def]

/-- For $\alpha, \beta > 0$, `fwInvExponent α β u` is strictly positive for all real $u$. -/
theorem fwInvExponent_pos {α β u : ℝ} (hα : 0 < α) (hβ : 0 < β) : 0 < fwInvExponent α β u := by
  rw [fwInvExponent_def]
  have habs : |u| < Real.sqrt (u ^ 2 + 4 * α * β) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg u) (lt_add_of_pos_right (u ^ 2) (by positivity))
  exact div_pos (by linarith [neg_abs_le u]) (by positivity)

/-- Right-inverse identity `fwExponent α β (fwInvExponent α β u) = u` for $\alpha, \beta > 0$. -/
@[simp, grind =]
theorem fwExponent_fwInvExponent {α β u : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    fwExponent α β (fwInvExponent α β u) = u := by
  have hx : 0 < fwInvExponent α β u := fwInvExponent_pos hα hβ
  rw [fwInvExponent_def] at hx
  rw [fwExponent_def, fwInvExponent_def]
  set s := Real.sqrt (u ^ 2 + 4 * α * β)
  have hnum : u + s ≠ 0 := fun h0 ↦ by rw [h0, zero_div] at hx; exact lt_irrefl 0 hx
  have hsq : s ^ 2 = u ^ 2 + 4 * α * β := Real.sq_sqrt (by positivity)
  field_simp [hα.ne', hnum]
  linear_combination hsq

/-- Left-inverse identity `fwInvExponent α β (fwExponent α β x) = x` on $(0, \infty)$ for
$\alpha, \beta > 0$. -/
@[simp, grind =]
theorem fwInvExponent_fwExponent {α β x : ℝ} (hα : 0 < α) (hβ : 0 < β) (hx : 0 < x) :
    fwInvExponent α β (fwExponent α β x) = x :=
  (strictMonoOn_fwExponent hα hβ).injOn
    (fwInvExponent_pos hα hβ) hx (fwExponent_fwInvExponent hα hβ)

/-- For $\alpha, \beta > 0$, `fwInvExponent α β` is strictly increasing on all of $\mathbb{R}$. -/
theorem strictMono_fwInvExponent {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    StrictMono (fwInvExponent α β) := by
  intro u v huv
  by_contra! hle
  have hmono := (strictMonoOn_fwExponent hα hβ).monotoneOn
    (fwInvExponent_pos hα hβ) (fwInvExponent_pos hα hβ) hle
  rw [fwExponent_fwInvExponent hα hβ, fwExponent_fwInvExponent hα hβ] at hmono
  linarith

/-- Continuity of `fwInvExponent α β` on $\mathbb{R}$. -/
@[fun_prop] theorem continuous_fwInvExponent (α β : ℝ) : Continuous (fwInvExponent α β) := by
  rw [funext (fwInvExponent_def α β)]; fun_prop

/-- Borel measurability of `fwInvExponent α β`. -/
@[fun_prop] theorem measurable_fwInvExponent (α β : ℝ) : Measurable (fwInvExponent α β) :=
  (continuous_fwInvExponent α β).measurable

/-- Explicit derivative of `fwInvExponent α β` at any $u \in \mathbb{R}$ for $\alpha, \beta > 0$. -/
theorem hasDerivAt_fwInvExponent {α β u : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    HasDerivAt (fwInvExponent α β)
      ((1 + u / Real.sqrt (u ^ 2 + 4 * α * β)) / (2 * α)) u := by
  have hdisc : 0 < u ^ 2 + 4 * α * β := by positivity
  have hquad : HasDerivAt (fun t : ℝ ↦ t ^ 2 + 4 * α * β) (2 * u) u := by
    simpa using (hasDerivAt_pow 2 u).add_const (4 * α * β)
  have hsqrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt (t ^ 2 + 4 * α * β))
      (u / Real.sqrt (u ^ 2 + 4 * α * β)) u := by
    refine (HasDerivAt.sqrt hquad hdisc.ne').congr_deriv ?_
    field_simp [(Real.sqrt_pos.mpr hdisc).ne']
  rw [funext (fwInvExponent_def α β)]
  exact ((hasDerivAt_id u).add hsqrt).div_const (2 * α)

/-- Inverse-derivative form of `hasDerivAt_fwInvExponent` with Jacobian
$(\alpha + \beta / x^2)^{-1}$ at $x = \mathrm{fwInvExponent}(\alpha, \beta, u)$. -/
theorem hasDerivAt_fwInvExponent_inv {α β u : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    HasDerivAt (fwInvExponent α β) (α + β / (fwInvExponent α β u) ^ 2)⁻¹ u := by
  refine (hasDerivAt_fwInvExponent hα hβ).congr_deriv ?_
  have hx : 0 < fwInvExponent α β u := fwInvExponent_pos hα hβ
  have hd : α + β / (fwInvExponent α β u) ^ 2 ≠ 0 := (fwExponent_deriv_pos hα hβ hx).ne'
  rw [inv_eq_one_div, eq_div_iff hd, fwInvExponent_def]
  rw [fwInvExponent_def] at hx
  set s := Real.sqrt (u ^ 2 + 4 * α * β)
  have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hsq : s ^ 2 = u ^ 2 + 4 * α * β := Real.sq_sqrt (by positivity)
  have hsum : u + s ≠ 0 := fun h0 ↦ by rw [h0, zero_div] at hx; exact lt_irrefl 0 hx
  field_simp [hα.ne', hs.ne', hsum]
  linear_combination -(u + s) * hsq

/-- Cumulative distribution function of the Flexible Weibull distribution (`0` off support). -/
def fwCDF (α β x : ℝ) : ℝ :=
  if 0 < α ∧ 0 < β ∧ 0 < x then 1 - Real.exp (-Real.exp (fwExponent α β x)) else 0

/-- Definitional expansion of `fwCDF`. -/
theorem fwCDF_def (α β x : ℝ) :
    fwCDF α β x =
      if 0 < α ∧ 0 < β ∧ 0 < x then 1 - Real.exp (-Real.exp (fwExponent α β x)) else 0 := by rfl

@[simp, grind =] theorem fwCDF_of_pos {α β x : ℝ} (hα : 0 < α) (hβ : 0 < β) (hx : 0 < x) :
    fwCDF α β x = 1 - Real.exp (-Real.exp (fwExponent α β x)) := by simp [fwCDF_def, hα, hβ, hx]

@[simp, grind =] theorem fwCDF_of_nonpos {α β x : ℝ} (hx : x ≤ 0) : fwCDF α β x = 0 := by
  simp [fwCDF_def, not_lt.mpr hx]

private lemma fwCDF_of_not_valid {α β : ℝ} (h : ¬(0 < α ∧ 0 < β)) (x : ℝ) : fwCDF α β x = 0 := by
  rw [fwCDF_def, ite_eq_right_iff]; exact fun hx ↦ (h ⟨hx.1, hx.2.1⟩).elim

/-- For $\alpha, \beta, x > 0$, `fwCDF α β x` lies strictly in $(0, 1)$. -/
theorem fwCDF_mem_Ioo {α β x : ℝ} (hα : 0 < α) (hβ : 0 < β) (hx : 0 < x) :
    fwCDF α β x ∈ Ioo 0 1 := by
  rw [fwCDF_of_pos hα hβ hx]
  exact ⟨sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (Real.exp_pos _))),
    by linarith [Real.exp_pos (-Real.exp (fwExponent α β x))]⟩

/-- Nonnegativity of `fwCDF` at all parameters and arguments. -/
theorem fwCDF_nonneg (α β x : ℝ) : 0 ≤ fwCDF α β x := by
  rw [fwCDF_def]; split_ifs with h
  · exact (fwCDF_mem_Ioo h.1 h.2.1 h.2.2).1.le.trans_eq (fwCDF_of_pos h.1 h.2.1 h.2.2)
  · exact le_rfl

/-- Upper bound `fwCDF α β x ≤ 1` at all parameters and arguments. -/
theorem fwCDF_le_one (α β x : ℝ) : fwCDF α β x ≤ 1 := by
  rw [fwCDF_def]; split_ifs with h
  · linarith [Real.exp_pos (-Real.exp (fwExponent α β x))]
  · exact zero_le_one

/-- Real-valued probability density function of the Flexible Weibull distribution. -/
def fwPDFReal (α β x : ℝ) : ℝ :=
  if 0 < α ∧ 0 < β ∧ 0 < x then
    (α + β / x ^ 2) * Real.exp (fwExponent α β x) * Real.exp (-Real.exp (fwExponent α β x))
  else 0

/-- Definitional expansion of `fwPDFReal`. -/
theorem fwPDFReal_def (α β x : ℝ) :
    fwPDFReal α β x =
      if 0 < α ∧ 0 < β ∧ 0 < x then
        (α + β / x ^ 2) * Real.exp (fwExponent α β x) * Real.exp (-Real.exp (fwExponent α β x))
      else 0 := by rfl

@[simp, grind =] theorem fwPDFReal_of_pos {α β x : ℝ} (hα : 0 < α) (hβ : 0 < β) (hx : 0 < x) :
    fwPDFReal α β x =
      (α + β / x ^ 2) * Real.exp (fwExponent α β x) * Real.exp (-Real.exp (fwExponent α β x)) := by
  simp [fwPDFReal_def, hα, hβ, hx]

@[simp, grind =] theorem fwPDFReal_of_nonpos {α β x : ℝ} (hx : x ≤ 0) : fwPDFReal α β x = 0 := by
  simp [fwPDFReal_def, not_lt.mpr hx]

private lemma fwPDFReal_of_not_valid {α β : ℝ} (h : ¬(0 < α ∧ 0 < β)) (x : ℝ) :
    fwPDFReal α β x = 0 := by
  rw [fwPDFReal_def, ite_eq_right_iff]; exact fun hx ↦ (h ⟨hx.1, hx.2.1⟩).elim

/-- Strict positivity of `fwPDFReal α β x` on $(0, \infty)$ for $\alpha, \beta > 0$. -/
theorem fwPDFReal_pos {α β x : ℝ} (hα : 0 < α) (hβ : 0 < β) (hx : 0 < x) :
    0 < fwPDFReal α β x := by rw [fwPDFReal_of_pos hα hβ hx]; positivity

/-- Nonnegativity of `fwPDFReal` for all real parameters and arguments. -/
theorem fwPDFReal_nonneg (α β x : ℝ) : 0 ≤ fwPDFReal α β x := by
  rw [fwPDFReal_def]; split_ifs with h
  · have h1 := h.1; have h2 := h.2.1; have h3 := h.2.2; positivity
  · exact le_rfl

/-- Borel measurability of `fwPDFReal α β`. -/
@[fun_prop] theorem measurable_fwPDFReal (α β : ℝ) : Measurable (fwPDFReal α β) := by
  rw [funext (fwPDFReal_def α β)]
  exact Measurable.ite (by measurability) (by fun_prop) measurable_const

/-- Continuity of `fwPDFReal α β` on the positive half-line $(0, \infty)$. -/
theorem continuousOn_fwPDFReal (α β : ℝ) : ContinuousOn (fwPDFReal α β) (Ioi 0) := by
  by_cases h : 0 < α ∧ 0 < β
  · refine ContinuousOn.congr ?_ (fun x hx ↦ fwPDFReal_of_pos h.1 h.2 hx)
    intro x (hx : 0 < x)
    have hexp : ContinuousAt (fwExponent α β) x := (hasDerivAt_fwExponent hx.ne').continuousAt
    have hdiv : ContinuousAt (fun y : ℝ ↦ α + β / y ^ 2) x :=
      continuousAt_const.add
        (continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 hx.ne'))
    exact ((hdiv.mul (Real.continuous_exp.continuousAt.comp hexp)).mul
      (Real.continuous_exp.continuousAt.comp
        (Real.continuous_exp.continuousAt.comp hexp).neg)).continuousWithinAt
  · rw [funext (fwPDFReal_of_not_valid h)]; exact continuousOn_const

/-- Extended-nonnegative-real density of the Flexible Weibull distribution. -/
def fwPDF (α β x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (fwPDFReal α β x)

/-- Definitional expansion of `fwPDF`. -/
theorem fwPDF_def (α β x : ℝ) : fwPDF α β x = ENNReal.ofReal (fwPDFReal α β x) := by rfl

@[simp, grind =] theorem fwPDF_of_pos {α β x : ℝ} (hα : 0 < α) (hβ : 0 < β) (hx : 0 < x) :
    fwPDF α β x = ENNReal.ofReal ((α + β / x ^ 2) * Real.exp (fwExponent α β x) *
      Real.exp (-Real.exp (fwExponent α β x))) := by
  rw [fwPDF_def, fwPDFReal_of_pos hα hβ hx]

@[simp, grind =] theorem fwPDF_of_nonpos {α β x : ℝ} (hx : x ≤ 0) : fwPDF α β x = 0 := by
  rw [fwPDF_def, fwPDFReal_of_nonpos hx, ENNReal.ofReal_zero]

@[simp, grind =] theorem toReal_fwPDF (α β x : ℝ) : (fwPDF α β x).toReal = fwPDFReal α β x :=
  ENNReal.toReal_ofReal (fwPDFReal_nonneg α β x)

/-- Borel measurability of `fwPDF α β`. -/
@[fun_prop] theorem measurable_fwPDF (α β : ℝ) : Measurable (fwPDF α β) :=
  (measurable_fwPDFReal α β).ennreal_ofReal

/-- Probability measure of the two-parameter Flexible Weibull distribution on $\mathbb{R}$. -/
def fwMeasure (α β : ℝ) : Measure ℝ := volume.withDensity (fwPDF α β)

/-- Definitional expansion of `fwMeasure`. -/
theorem fwMeasure_def (α β : ℝ) : fwMeasure α β = volume.withDensity (fwPDF α β) := by rfl

@[simp] theorem fwMeasure_of_not_valid {α β : ℝ} (h : ¬(0 < α ∧ 0 < β)) : fwMeasure α β = 0 := by
  have hpdf : fwPDF α β = 0 := by
    ext x; rw [fwPDF_def, fwPDFReal_of_not_valid h, ENNReal.ofReal_zero, Pi.zero_apply]
  rw [fwMeasure_def, hpdf, withDensity_zero]

/-- On $(0, \infty)$, `fwCDF α β` has derivative `fwPDFReal α β x` when $\alpha, \beta > 0$. -/
theorem hasDerivAt_fwCDF {α β x : ℝ} (hα : 0 < α) (hβ : 0 < β) (hx : 0 < x) :
    HasDerivAt (fwCDF α β) (fwPDFReal α β x) x := by
  have hd : HasDerivAt (fun y ↦ 1 - Real.exp (-Real.exp (fwExponent α β y)))
      (fwPDFReal α β x) x := by
    refine ((((hasDerivAt_fwExponent hx.ne').exp).neg).exp.const_sub 1).congr_deriv ?_
    simp only [Pi.neg_apply, fwPDFReal_of_pos hα hβ hx]
    ring
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hx] with y hy using fwCDF_of_pos hα hβ hy

/-- For $\alpha, \beta > 0$, `fwCDF α β` is strictly increasing on $(0, \infty)$. -/
theorem strictMonoOn_fwCDF {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    StrictMonoOn (fwCDF α β) (Ioi 0) := by
  intro x hx y hy hxy
  rw [fwCDF_of_pos hα hβ hx, fwCDF_of_pos hα hβ hy, sub_lt_sub_iff_left, Real.exp_lt_exp,
    neg_lt_neg_iff, Real.exp_lt_exp]
  exact strictMonoOn_fwExponent hα hβ hx hy hxy

/-- Continuity of `fwCDF α β` on the entire real line $\mathbb{R}$. -/
theorem continuous_fwCDF (α β : ℝ) : Continuous (fwCDF α β) := by
  by_cases h : 0 < α ∧ 0 < β
  · rw [continuous_iff_continuousAt]
    intro x
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · refine (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (0 : ℝ)) x).congr ?_
      filter_upwards [Iio_mem_nhds hx] with y hy using (fwCDF_of_nonpos hy.le).symm
    · rw [continuousAt_iff_continuous_left'_right']
      unfold ContinuousWithinAt
      rw [fwCDF_of_nonpos le_rfl]
      refine ⟨?_, ?_⟩
      · refine Tendsto.congr' ?_ (tendsto_const_nhds (x := (0 : ℝ)))
        filter_upwards [self_mem_nhdsWithin] with y (hy : y < 0) using (fwCDF_of_nonpos hy.le).symm
      · have hexp1 : Tendsto (fun y ↦ Real.exp (fwExponent α β y)) (𝓝[>] 0) (𝓝 0) :=
          Real.tendsto_exp_atBot.comp (tendsto_fwExponent_nhdsGT_zero h.2)
        have hexp2 : Tendsto (fun y ↦ 1 - Real.exp (-Real.exp (fwExponent α β y)))
            (𝓝[>] 0) (𝓝 0) := by
          simpa using
            (tendsto_const_nhds (x := (1 : ℝ))).sub ((Real.continuous_exp.tendsto _).comp hexp1.neg)
        refine hexp2.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
          using (fwCDF_of_pos h.1 h.2 hy).symm
    · exact (hasDerivAt_fwCDF h.1 h.2 hx).continuousAt
  · rw [funext (fwCDF_of_not_valid h)]; exact continuous_const

/-- As $x \to +\infty$, `fwCDF α β x` tends to `1` for $\alpha, \beta > 0$. -/
theorem tendsto_fwCDF_atTop {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    Tendsto (fwCDF α β) atTop (𝓝 1) := by
  have hexp1 : Tendsto (fun x ↦ Real.exp (fwExponent α β x)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_fwExponent_atTop hα)
  have hexp2 : Tendsto (fun x ↦ 1 - Real.exp (-Real.exp (fwExponent α β x))) atTop (𝓝 1) := by
    simpa using
      tendsto_const_nhds.sub (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hexp1))
  refine hexp2.congr' ?_
  filter_upwards [Ioi_mem_atTop (0 : ℝ)] with _ hx using (fwCDF_of_pos hα hβ hx).symm

/-- For $\alpha, \beta > 0$, `fwPDFReal α β` integrates to `1` over $(0, \infty)$. -/
theorem integral_fwPDFReal_Ioi {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∫ x in Ioi 0, fwPDFReal α β x = 1 := by
  simpa [fwCDF_of_nonpos le_rfl] using
    integral_Ioi_of_cdf_primitive le_rfl (continuous_fwCDF α β) (tendsto_fwCDF_atTop hα hβ)
      (fwPDFReal_nonneg α β) (fun _ hx ↦ hasDerivAt_fwCDF hα hβ hx)

/-- Total Lebesgue lintegral of `fwPDF α β` equals `1` for $\alpha, \beta > 0$. -/
theorem lintegral_fwPDF_eq_one {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∫⁻ x, fwPDF α β x = 1 :=
  lintegral_ofReal_eq_one_of_cdf_primitive (continuous_fwCDF α β) (fwCDF_of_nonpos le_rfl)
    (tendsto_fwCDF_atTop hα hβ) (fwPDFReal_nonneg α β) (fun _ hx ↦ fwPDFReal_of_nonpos hx)
    (fun _ hx ↦ hasDerivAt_fwCDF hα hβ hx)

/-- For $\alpha, \beta > 0$, `fwMeasure α β` is a probability measure on $\mathbb{R}$. -/
theorem isProbabilityMeasure_fwMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    IsProbabilityMeasure (fwMeasure α β) := ⟨by
  rw [fwMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_fwPDF_eq_one hα hβ]⟩

/-- `fwMeasure α β` is a probability measure if and only if $\alpha > 0$ and $\beta > 0$. -/
@[simp] theorem isProbabilityMeasure_fwMeasure_iff {α β : ℝ} :
    IsProbabilityMeasure (fwMeasure α β) ↔ 0 < α ∧ 0 < β := by
  refine ⟨fun hp ↦ ?_, fun ⟨hα, hβ⟩ ↦ isProbabilityMeasure_fwMeasure hα hβ⟩
  by_contra h
  rw [fwMeasure_of_not_valid h] at hp
  exact zero_ne_one (@IsProbabilityMeasure.measure_univ ℝ _ (0 : Measure ℝ) hp)

/-- Closed-form CDF of `fwMeasure α β` across the entire real line for $\alpha, \beta > 0$. -/
theorem cdf_fwMeasure_eq {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (x : ℝ) :
    cdf (fwMeasure α β) x = fwCDF α β x :=
  cdf_withDensity_eq_of_cdf_primitive (continuous_fwCDF α β) (fun _ hx ↦ fwCDF_of_nonpos hx)
    (tendsto_fwCDF_atTop hα hβ) (fwPDFReal_nonneg α β) (fun _ hx ↦ fwPDFReal_of_nonpos hx)
    (fun _ hx ↦ hasDerivAt_fwCDF hα hβ hx) x

@[simp] theorem fwMeasure_Iic_zero (α β : ℝ) : fwMeasure α β (Iic 0) = 0 :=
  withDensity_Iic_zero_of_nonpos fun _ hx ↦ fwPDFReal_of_nonpos hx

/-- `fwMeasure α β` is concentrated on $(0, \infty)$ for all $\alpha, \beta \in \mathbb{R}$. -/
theorem ae_pos_fwMeasure (α β : ℝ) : ∀ᵐ x ∂fwMeasure α β, 0 < x :=
  ae_pos_withDensity_of_nonpos fun _ hx ↦ fwPDFReal_of_nonpos hx

/-- Integrability against `fwMeasure α β` transfers to Lebesgue integrability on $(0, \infty)$. -/
theorem integrable_fwMeasure_iff (α β : ℝ) {g : ℝ → ℝ} :
    Integrable g (fwMeasure α β) ↔ IntegrableOn (fun x ↦ g x * fwPDFReal α β x) (Ioi 0) :=
  integrable_withDensity_iff_integrableOn_Ioi (measurable_fwPDFReal α β)
    (fwPDFReal_nonneg α β) (fun _ hx ↦ fwPDFReal_of_nonpos hx)

/-- Integration against `fwMeasure α β` transfers to Lebesgue integration on $(0, \infty)$. -/
theorem integral_fwMeasure_eq (α β : ℝ) (g : ℝ → ℝ) :
    ∫ x, g x ∂fwMeasure α β = ∫ x in Ioi 0, g x * fwPDFReal α β x :=
  integral_withDensity_eq_setIntegral_Ioi (measurable_fwPDFReal α β)
    (fwPDFReal_nonneg α β) (fun _ hx ↦ fwPDFReal_of_nonpos hx)

/-- A random variable with law `fwMeasure α β` has a Lebesgue probability density. -/
theorem hasPDF_fwMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    {α β : ℝ} (hX : HasLaw X (fwMeasure α β) P) : HasPDF X P volume :=
  TauCeti.Probability.hasPDF_of_hasLaw_withDensity (measurable_fwPDF α β).aemeasurable hX

/-- Quantile function of the Flexible Weibull distribution on $(0, 1)$ (`0` off $(0, 1)$). -/
def fwQuantile (α β u : ℝ) : ℝ :=
  if u ∈ Ioo 0 1 then fwInvExponent α β (Real.log (-Real.log (1 - u))) else 0

/-- Definitional expansion of `fwQuantile`. -/
theorem fwQuantile_def (α β u : ℝ) :
    fwQuantile α β u =
      if u ∈ Ioo 0 1 then fwInvExponent α β (Real.log (-Real.log (1 - u))) else 0 := by rfl

@[simp, grind =] theorem fwQuantile_of_mem_Ioo {α β u : ℝ} (hu : u ∈ Ioo 0 1) :
    fwQuantile α β u = fwInvExponent α β (Real.log (-Real.log (1 - u))) := by
  simp [fwQuantile_def, hu]

@[simp, grind =] theorem fwQuantile_of_notMem_Ioo {α β u : ℝ} (hu : u ∉ Ioo 0 1) :
    fwQuantile α β u = 0 := by simp [fwQuantile_def, hu]

/-- Positivity of `fwQuantile α β u` for $\alpha, \beta > 0$ and $u \in (0, 1)$. -/
theorem fwQuantile_pos {α β u : ℝ} (hα : 0 < α) (hβ : 0 < β) (hu : u ∈ Ioo 0 1) :
    0 < fwQuantile α β u := by rw [fwQuantile_of_mem_Ioo hu]; exact fwInvExponent_pos hα hβ

/-- Right-inverse law `fwCDF α β (fwQuantile α β u) = u` for $\alpha, \beta > 0$, $u \in (0, 1)$. -/
@[grind =] theorem fwCDF_fwQuantile {α β u : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hu : u ∈ Ioo 0 1) : fwCDF α β (fwQuantile α β u) = u := by
  have hq : 0 < fwQuantile α β u := fwQuantile_pos hα hβ hu
  have h1u : 0 < 1 - u := sub_pos.mpr hu.2
  have hlog : 0 < -Real.log (1 - u) := neg_pos.mpr (Real.log_neg h1u (by linarith [hu.1]))
  rw [fwCDF_of_pos hα hβ hq, fwQuantile_of_mem_Ioo hu, fwExponent_fwInvExponent hα hβ,
    Real.exp_log hlog, neg_neg, Real.exp_log h1u, sub_sub_cancel]

/-- Left-inverse law `fwQuantile α β (fwCDF α β x) = x` for $\alpha, \beta, x > 0$. -/
@[grind =] theorem fwQuantile_fwCDF {α β x : ℝ} (hα : 0 < α) (hβ : 0 < β) (hx : 0 < x) :
    fwQuantile α β (fwCDF α β x) = x :=
  (strictMonoOn_fwCDF hα hβ).injOn
    (fwQuantile_pos hα hβ (fwCDF_mem_Ioo hα hβ hx)) hx
    (fwCDF_fwQuantile hα hβ (fwCDF_mem_Ioo hα hβ hx))

/-- Strict monotonicity of `fwQuantile α β` on $(0, 1)$ for $\alpha, \beta > 0$. -/
theorem strictMonoOn_fwQuantile {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    StrictMonoOn (fwQuantile α β) (Ioo 0 1) := by
  intro u hu v hv huv
  by_contra! hle
  have hmono := (strictMonoOn_fwCDF hα hβ).monotoneOn
    (fwQuantile_pos hα hβ hv) (fwQuantile_pos hα hβ hu) hle
  rw [fwCDF_fwQuantile hα hβ hv, fwCDF_fwQuantile hα hβ hu] at hmono
  linarith

/-- Borel measurability of `fwQuantile α β`. -/
@[fun_prop] theorem measurable_fwQuantile (α β : ℝ) : Measurable (fwQuantile α β) := by
  rw [funext (fwQuantile_def α β)]
  exact Measurable.ite measurableSet_Ioo (by fun_prop) measurable_const

end Papers.arxiv_1703_05757
