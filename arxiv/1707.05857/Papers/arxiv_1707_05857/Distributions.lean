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

public import Papers.arxiv_1707_05857.DistributionsESEP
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
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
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
# Epsilon-Skew Generalized t and Student t Distributions, Scores, and IRA

This module re-exports `Papers.arxiv-1707.05857.DistributionsESEP` and formalizes in Lean with
standard axioms the epsilon-skew generalized $t$ ($\mathrm{ESGT}$) and epsilon-skew Student $t$
($\mathrm{ESt}$) probability distributions, central moments, log-likelihoods, score partial
derivatives, and iterative reweighting algorithm (IRA) estimating equations from
`arXiv:1707.05857v1` (Section 2.3). Section 5 sampling laws live in
`Papers.arxiv-1707.05857.DistributionsSampling`.

## Main declarations

* `Papers.arxiv_1707_05857.integral_rpow_mul_one_add_mul_rpow_Ioi`: generalized half-line beta
  integral.
* `Papers.arxiv_1707_05857.esgtPDFReal`, `esgtPDF`, `esgtMeasure`: density, probability measure,
  and central moments of $\mathrm{ESGT}(\theta, \sigma, \varepsilon, \alpha, q)$.
* `Papers.arxiv_1707_05857.estPDFReal`, `estPDF`, `estMeasure`, `estWeight`: the specialization
  $\mathrm{ESt}(\theta, \sigma, \varepsilon, \nu) = \mathrm{ESGT}(\theta, \sigma, \varepsilon, 2,
  \nu/2)$, its closed density, standard Student $t$ specialization, score derivatives, central
  moments, and IRA estimating equations.

## Source correspondence

* Section 2.3, Definition 2.2, Equations (2.12)–(2.14).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

namespace Papers.arxiv_1707_05857

/-! ### Generalized beta half-line integral and ESGT distribution -/

/-- Generalized half-line beta integral: for $u > 0$, $k > 0$, $r > -1$, and
$(r + 1) / k < m$,
$\int_0^\infty y^r (1 + u y^k)^{-m}\,dy = \frac{B((r+1)/k, m - (r+1)/k)}{k u^{(r+1)/k}}$. -/
theorem integral_rpow_mul_one_add_mul_rpow_Ioi {u k r m : ℝ} (hu : 0 < u) (hk : 0 < k)
    (hr : -1 < r) (hrm : (r + 1) / k < m) :
    ∫ y in Ioi (0 : ℝ), y ^ r * (1 + u * y ^ k) ^ (-m) =
      ProbabilityTheory.beta ((r + 1) / k) (m - (r + 1) / k) /
        (k * u ^ ((r + 1) / k)) := by
  let a := (r + 1) / k
  let b := m - (r + 1) / k
  have ha : 0 < a := div_pos (by linarith) hk
  have hb : 0 < b := by linarith
  have hab : a + b = m := by dsimp [a, b]; ring
  let c := u ^ (-k⁻¹)
  have hc : 0 < c := Real.rpow_pos_of_pos hu _
  have hck : u * c ^ k = 1 := by
    dsimp only [c]
    rw [← Real.rpow_mul hu.le, neg_mul, inv_mul_cancel₀ hk.ne', Real.rpow_neg_one,
      mul_inv_cancel₀ hu.ne']
  have hbase : ∫ x in Ioi (0 : ℝ), x ^ r * (1 + x ^ k) ^ (-m) =
      ProbabilityTheory.beta a b / k := by
    have hcomp := MeasureTheory.integral_comp_rpow_Ioi
      (fun t : ℝ ↦ t ^ (a - 1) * (1 + t) ^ (-m)) hk.ne'
    rw [← hab] at hcomp ⊢
    rw [TauCeti.integral_rpow_mul_one_add_rpow ha hb] at hcomp
    rw [← hcomp, ← integral_div]
    refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
    have hpow : (y ^ k) ^ (a - 1) * y ^ (k - 1) = y ^ r := by
      rw [← Real.rpow_mul hy.le, ← Real.rpow_add hy]
      congr 1
      dsimp only [a]
      field_simp
      ring
    rw [abs_of_pos hk, smul_eq_mul]
    calc
      y ^ r * (1 + y ^ k) ^ (-(a + b))
          = (y ^ k) ^ (a - 1) * y ^ (k - 1) * (1 + y ^ k) ^ (-(a + b)) := by rw [hpow]
      _ = k * y ^ (k - 1) * ((y ^ k) ^ (a - 1) * (1 + y ^ k) ^ (-(a + b))) / k := by
            field_simp
  have hscale := MeasureTheory.integral_comp_mul_left_Ioi
    (fun y : ℝ ↦ y ^ r * (1 + u * y ^ k) ^ (-m)) 0 hc
  rw [mul_zero, smul_eq_mul] at hscale
  have hrew : ∫ y in Ioi (0 : ℝ), (c * y) ^ r * (1 + u * (c * y) ^ k) ^ (-m) =
      c ^ r * ∫ y in Ioi (0 : ℝ), y ^ r * (1 + y ^ k) ^ (-m) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
    rw [Real.mul_rpow hc.le hy.le, Real.mul_rpow hc.le hy.le, ← mul_assoc u (c ^ k), hck, one_mul]
    ring
  rw [hrew, hbase] at hscale
  have hcr : c ^ (r + 1) = (u ^ a)⁻¹ := by
    dsimp only [c, a]
    rw [← Real.rpow_mul hu.le, ← Real.rpow_neg hu.le]
    congr 1
    ring
  have hprod : c * c ^ r = c ^ (r + 1) := by
    rw [← Real.rpow_one_add' hc.le (by linarith : (1 : ℝ) + r ≠ 0), add_comm 1 r]
  have h1 : c ^ (r + 1) * (ProbabilityTheory.beta a b / k) =
      ∫ x in Ioi (0 : ℝ), x ^ r * (1 + u * x ^ k) ^ (-m) := by
    rw [← hprod, mul_assoc, hscale, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  rw [← h1, hcr]
  dsimp only [a, b]
  ring

/-- Integrability of $y^r (1 + u y^k)^{-m}$ on $(0, \infty)$ for $u > 0$, $k > 0$, $r > -1$, and
$(r + 1)/k < m$. -/
theorem integrableOn_rpow_mul_one_add_mul_rpow_Ioi {u k r m : ℝ} (hu : 0 < u) (hk : 0 < k)
    (hr : -1 < r) (hrm : (r + 1) / k < m) :
    IntegrableOn (fun y : ℝ ↦ y ^ r * (1 + u * y ^ k) ^ (-m)) (Ioi 0) := by
  apply Integrable.of_integral_ne_zero
  rw [integral_rpow_mul_one_add_mul_rpow_Ioi hu hk hr hrm]
  have ha : 0 < (r + 1) / k := div_pos (by linarith) hk
  have hb : 0 < m - (r + 1) / k := by linarith
  have hbeta : 0 < ProbabilityTheory.beta ((r + 1) / k) (m - (r + 1) / k) := by
    rw [ProbabilityTheory.beta]
    have h1 := Real.Gamma_pos_of_pos ha
    have h2 := Real.Gamma_pos_of_pos hb
    have h3 := Real.Gamma_pos_of_pos (add_pos ha hb)
    positivity
  positivity

/-- Real-valued probability density function of the epsilon-skew generalized $t$ distribution
$\mathrm{ESGT}(\theta, \sigma, \varepsilon, \alpha, q)$, defined for $\sigma > 0$,
$\varepsilon \in (-1, 1)$, $\alpha > 0$, $q > 0$, and $0$ otherwise. -/
def esgtPDFReal (θ σ ε α q x : ℝ) : ℝ :=
  if 0 < σ ∧ ε ∈ Ioo (-1) 1 ∧ 0 < α ∧ 0 < q then
    α / (2 * √2 * ProbabilityTheory.beta α⁻¹ q * q ^ α⁻¹ * σ) *
      (1 + |x - θ| ^ α /
        ((2 : ℝ) ^ (α / 2) * skewScaleFactor ε (x - θ) ^ α * q * σ ^ α)) ^
        (-((α * q + 1) / α))
  else 0

/-- Unfolding identity for `esgtPDFReal`. -/
theorem esgtPDFReal_def (θ σ ε α q x : ℝ) :
    esgtPDFReal θ σ ε α q x =
      if 0 < σ ∧ ε ∈ Ioo (-1) 1 ∧ 0 < α ∧ 0 < q then
        α / (2 * √2 * ProbabilityTheory.beta α⁻¹ q * q ^ α⁻¹ * σ) *
          (1 + |x - θ| ^ α /
            ((2 : ℝ) ^ (α / 2) * skewScaleFactor ε (x - θ) ^ α * q * σ ^ α)) ^
            (-((α * q + 1) / α))
      else 0 :=
  rfl

/-- Extended nonnegative density of $\mathrm{ESGT}(\theta, \sigma, \varepsilon, \alpha, q)$. -/
def esgtPDF (θ σ ε α q x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (esgtPDFReal θ σ ε α q x)

/-- Unfolding identity for `esgtPDF`. -/
theorem esgtPDF_def (θ σ ε α q x : ℝ) :
    esgtPDF θ σ ε α q x = ENNReal.ofReal (esgtPDFReal θ σ ε α q x) :=
  rfl

/-- Probability measure of $\mathrm{ESGT}(\theta, \sigma, \varepsilon, \alpha, q)$ on
$\mathbb{R}$. -/
def esgtMeasure (θ σ ε α q : ℝ) : Measure ℝ :=
  volume.withDensity (esgtPDF θ σ ε α q)

/-- Unfolding identity for `esgtMeasure`. -/
theorem esgtMeasure_def (θ σ ε α q : ℝ) :
    esgtMeasure θ σ ε α q = volume.withDensity (esgtPDF θ σ ε α q) :=
  rfl

/-- Outside the valid parameter domain, `esgtPDFReal` vanishes. -/
theorem esgtPDFReal_of_not_valid {θ σ ε α q : ℝ}
    (h : ¬ (0 < σ ∧ ε ∈ Ioo (-1) 1 ∧ 0 < α ∧ 0 < q)) (x : ℝ) :
    esgtPDFReal θ σ ε α q x = 0 := by
  rw [esgtPDFReal, ite_eq_right h]

/-- Inside the valid parameter domain, `esgtPDFReal` equals its closed algebraic formula. -/
@[simp]
theorem esgtPDFReal_of_valid {θ σ ε α q : ℝ}
    (hσ : 0 < σ) (hε : ε ∈ Ioo (-1) 1) (hα : 0 < α) (hq : 0 < q) (x : ℝ) :
    esgtPDFReal θ σ ε α q x =
      α / (2 * √2 * ProbabilityTheory.beta α⁻¹ q * q ^ α⁻¹ * σ) *
        (1 + |x - θ| ^ α /
          ((2 : ℝ) ^ (α / 2) * skewScaleFactor ε (x - θ) ^ α * q * σ ^ α)) ^
          (-((α * q + 1) / α)) := by
  rw [esgtPDFReal, ite_eq_left ⟨hσ, hε, hα, hq⟩]

/-- Outside the valid parameter domain, `esgtPDF` vanishes. -/
theorem esgtPDF_of_not_valid {θ σ ε α q : ℝ}
    (h : ¬ (0 < σ ∧ ε ∈ Ioo (-1) 1 ∧ 0 < α ∧ 0 < q)) (x : ℝ) :
    esgtPDF θ σ ε α q x = 0 := by
  rw [esgtPDF, esgtPDFReal_of_not_valid h, ENNReal.ofReal_zero]

/-- Outside the valid parameter domain, `esgtMeasure` is the zero measure. -/
theorem esgtMeasure_of_not_valid {θ σ ε α q : ℝ}
    (h : ¬ (0 < σ ∧ ε ∈ Ioo (-1) 1 ∧ 0 < α ∧ 0 < q)) :
    esgtMeasure θ σ ε α q = 0 := by
  rw [esgtMeasure, show esgtPDF θ σ ε α q = 0 from funext (esgtPDF_of_not_valid h),
    withDensity_zero]

private theorem beta_pos_of_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < ProbabilityTheory.beta a b := by
  rw [ProbabilityTheory.beta]
  have h1 := Real.Gamma_pos_of_pos ha
  have h2 := Real.Gamma_pos_of_pos hb
  have h3 := Real.Gamma_pos_of_pos (add_pos ha hb)
  positivity

/-- Strict positivity of `esgtPDFReal` everywhere on $\mathbb{R}$ for valid parameters. -/
theorem esgtPDFReal_pos {θ σ ε α q : ℝ} (hσ : 0 < σ) (hε : ε ∈ Ioo (-1) 1) (hα : 0 < α)
    (hq : 0 < q) (x : ℝ) :
    0 < esgtPDFReal θ σ ε α q x := by
  rw [esgtPDFReal_of_valid hσ hε hα hq]
  have hB : 0 < ProbabilityTheory.beta α⁻¹ q := beta_pos_of_pos (inv_pos.mpr hα) hq
  have hs : 0 < skewScaleFactor ε (x - θ) := skewScaleFactor_pos hε _
  positivity

/-- Nonnegativity of `esgtPDFReal` for all parameters and sample values. -/
theorem esgtPDFReal_nonneg (θ σ ε α q x : ℝ) : 0 ≤ esgtPDFReal θ σ ε α q x := by
  by_cases h : 0 < σ ∧ ε ∈ Ioo (-1) 1 ∧ 0 < α ∧ 0 < q
  · exact (esgtPDFReal_pos h.1 h.2.1 h.2.2.1 h.2.2.2 x).le
  · rw [esgtPDFReal_of_not_valid h]

/-- `ENNReal.toReal` recovers `esgtPDFReal` from `esgtPDF`. -/
@[simp]
theorem toReal_esgtPDF (θ σ ε α q x : ℝ) :
    (esgtPDF θ σ ε α q x).toReal = esgtPDFReal θ σ ε α q x :=
  ENNReal.toReal_ofReal (esgtPDFReal_nonneg θ σ ε α q x)

/-- Measurability of `esgtPDFReal` in the sample variable. -/
@[fun_prop]
theorem measurable_esgtPDFReal (θ σ ε α q : ℝ) : Measurable (esgtPDFReal θ σ ε α q) := by
  unfold esgtPDFReal
  split_ifs
  · fun_prop
  · exact measurable_const

/-- Measurability of `esgtPDF` in the sample variable. -/
@[fun_prop]
theorem measurable_esgtPDF (θ σ ε α q : ℝ) : Measurable (esgtPDF θ σ ε α q) :=
  (measurable_esgtPDFReal θ σ ε α q).ennreal_ofReal

/-- Integrability transfer from `esgtMeasure` to Lebesgue measure weighted by `esgtPDFReal`. -/
theorem integrable_esgtMeasure_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (θ σ ε α q : ℝ) {g : ℝ → E} :
    Integrable g (esgtMeasure θ σ ε α q) ↔
      Integrable fun x ↦ esgtPDFReal θ σ ε α q x • g x := by
  rw [esgtMeasure_def, funext (esgtPDF_def θ σ ε α q)]
  exact TauCeti.Probability.integrable_withDensity_ofReal_iff
    (measurable_esgtPDFReal θ σ ε α q).aemeasurable
    (ae_of_all _ (esgtPDFReal_nonneg θ σ ε α q))

/-- Integral transfer from `esgtMeasure` to Lebesgue measure weighted by `esgtPDFReal`. -/
theorem integral_esgtMeasure_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (θ σ ε α q : ℝ) (g : ℝ → E) :
    ∫ x, g x ∂esgtMeasure θ σ ε α q = ∫ x, esgtPDFReal θ σ ε α q x • g x := by
  rw [esgtMeasure_def, funext (esgtPDF_def θ σ ε α q)]
  exact TauCeti.Probability.integral_withDensity_ofReal
    (measurable_esgtPDFReal θ σ ε α q).aemeasurable
    (ae_of_all _ (esgtPDFReal_nonneg θ σ ε α q)) g

/-- Half-line evaluation of a single branch of an `esgtPDFReal` moment integral. -/
private theorem esgt_halfLine_moment {σ α q s r : ℝ} (hσ : 0 < σ) (hα : 0 < α) (hq : 0 < q)
    (hs : 0 < s) (hr : -1 < r) (hraq : r < α * q) :
    let C := α / (2 * √2 * ProbabilityTheory.beta α⁻¹ q * q ^ α⁻¹ * σ)
    let u := ((2 : ℝ) ^ (α / 2) * s ^ α * q * σ ^ α)⁻¹
    IntegrableOn (fun y : ℝ ↦ C * (1 + u * y ^ α) ^ (-((α * q + 1) / α)) * y ^ r) (Ioi 0) ∧
    (∫ y in Ioi (0 : ℝ), C * (1 + u * y ^ α) ^ (-((α * q + 1) / α)) * y ^ r) =
      (2 : ℝ) ^ (r / 2 - 1) * q ^ (r / α) * σ ^ r * Real.Gamma ((r + 1) / α) *
        Real.Gamma (q - r / α) * s ^ (r + 1) / (Real.Gamma α⁻¹ * Real.Gamma q) := by
  intro C u
  have hu : 0 < u := by dsimp [u]; positivity
  have hrm : (r + 1) / α < (α * q + 1) / α := by
    rw [div_lt_div_iff_of_pos_right hα]
    linarith
  have hint := (integrableOn_rpow_mul_one_add_mul_rpow_Ioi hu hα hr hrm).const_mul C
  have hcongr : EqOn
      (fun y : ℝ ↦ C * (y ^ r * (1 + u * y ^ α) ^ (-((α * q + 1) / α))))
      (fun y : ℝ ↦ C * (1 + u * y ^ α) ^ (-((α * q + 1) / α)) * y ^ r) (Ioi 0) := by
    intro y _
    ring
  refine ⟨IntegrableOn.congr_fun hint hcongr measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    integral_rpow_mul_one_add_mul_rpow_Ioi hu hα hr hrm]
  have hsub : (α * q + 1) / α - (r + 1) / α = q - r / α := by field_simp; ring
  have hu_pow : u ^ ((r + 1) / α) =
      ((2 : ℝ) ^ (α / 2) * s ^ α * q * σ ^ α) ^ (-((r + 1) / α)) := by
    dsimp only [u]
    rw [Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
  have hbase_pos : 0 < (2 : ℝ) ^ (α / 2) * s ^ α * q * σ ^ α := by positivity
  have hu_inv : (u ^ ((r + 1) / α))⁻¹ =
      (2 : ℝ) ^ ((r + 1) / 2) * s ^ (r + 1) * q ^ ((r + 1) / α) * σ ^ (r + 1) := by
    rw [hu_pow, Real.rpow_neg hbase_pos.le, inv_inv,
      Real.mul_rpow (by positivity) (Real.rpow_nonneg hσ.le α),
      Real.mul_rpow (by positivity) hq.le,
      Real.mul_rpow (by positivity) (Real.rpow_nonneg hs.le α),
      ← Real.rpow_mul two_pos.le, ← Real.rpow_mul hs.le, ← Real.rpow_mul hσ.le]
    have e2 : α / 2 * ((r + 1) / α) = (r + 1) / 2 := by field_simp
    have es : α * ((r + 1) / α) = r + 1 := by field_simp
    rw [e2, es]
  have h2pow : (2 : ℝ) ^ ((r + 1) / 2) / (2 * √2) = (2 : ℝ) ^ (r / 2 - 1) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' two_pos.le (by norm_num : (1 : ℝ) + 1 / 2 ≠ 0),
      ← Real.rpow_sub two_pos]
    congr 1
    ring
  have hqpow : q ^ ((r + 1) / α) / q ^ α⁻¹ = q ^ (r / α) := by
    rw [← Real.rpow_sub hq]
    congr 1
    field_simp
    ring
  have hσpow : σ ^ (r + 1) / σ = σ ^ r := by
    rw [Real.rpow_add_one hσ.ne', mul_div_cancel_right₀ _ hσ.ne']
  have hB : ProbabilityTheory.beta ((r + 1) / α) (q - r / α) / ProbabilityTheory.beta α⁻¹ q =
      (Real.Gamma ((r + 1) / α) * Real.Gamma (q - r / α)) /
        (Real.Gamma α⁻¹ * Real.Gamma q) := by
    rw [ProbabilityTheory.beta, ProbabilityTheory.beta]
    have hsum1 : (r + 1) / α + (q - r / α) = α⁻¹ + q := by field_simp; ring
    have hGsum : Real.Gamma (α⁻¹ + q) ≠ 0 :=
      (Real.Gamma_pos_of_pos (add_pos (inv_pos.mpr hα) hq)).ne'
    have hG1 : Real.Gamma α⁻¹ ≠ 0 := (Real.Gamma_pos_of_pos (inv_pos.mpr hα)).ne'
    have hGq : Real.Gamma q ≠ 0 := (Real.Gamma_pos_of_pos hq).ne'
    rw [hsum1]
    field_simp
  rw [hsub]
  dsimp only [C]
  rw [div_eq_mul_inv (ProbabilityTheory.beta _ _), mul_inv, hu_inv]
  have hG1 : Real.Gamma α⁻¹ ≠ 0 := (Real.Gamma_pos_of_pos (inv_pos.mpr hα)).ne'
  have hGq : Real.Gamma q ≠ 0 := (Real.Gamma_pos_of_pos hq).ne'
  have hBq : ProbabilityTheory.beta α⁻¹ q ≠ 0 := (beta_pos_of_pos (inv_pos.mpr hα) hq).ne'
  calc
    α / (2 * √2 * ProbabilityTheory.beta α⁻¹ q * q ^ α⁻¹ * σ) *
        (ProbabilityTheory.beta ((r + 1) / α) (q - r / α) *
          (α⁻¹ * ((2 : ℝ) ^ ((r + 1) / 2) * s ^ (r + 1) * q ^ ((r + 1) / α) * σ ^ (r + 1))))
        = (ProbabilityTheory.beta ((r + 1) / α) (q - r / α) / ProbabilityTheory.beta α⁻¹ q) *
            ((2 : ℝ) ^ ((r + 1) / 2) / (2 * √2)) * (q ^ ((r + 1) / α) / q ^ α⁻¹) *
            (σ ^ (r + 1) / σ) * s ^ (r + 1) := by
          field_simp
    _ = (Real.Gamma ((r + 1) / α) * Real.Gamma (q - r / α)) / (Real.Gamma α⁻¹ * Real.Gamma q) *
          (2 : ℝ) ^ (r / 2 - 1) * q ^ (r / α) * σ ^ r * s ^ (r + 1) := by
          rw [hB, h2pow, hqpow, hσpow]
    _ = _ := by ring

/-- Weighted integrability and absolute central moment of `esgtPDFReal` on $\mathbb{R}$ for
$-1 < r < \alpha q$. -/
private theorem integrable_and_integral_esgtPDFReal_mul_abs_rpow {θ σ ε α q r : ℝ}
    (hσ : 0 < σ) (hε : ε ∈ Ioo (-1) 1) (hα : 0 < α) (hq : 0 < q) (hr : -1 < r)
    (hraq : r < α * q) :
    Integrable (fun x ↦ esgtPDFReal θ σ ε α q x * |x - θ| ^ r) ∧
      ∫ x, esgtPDFReal θ σ ε α q x * |x - θ| ^ r =
        (2 : ℝ) ^ (r / 2 - 1) * q ^ (r / α) * σ ^ r * Real.Gamma ((r + 1) / α) *
          Real.Gamma (q - r / α) / (Real.Gamma α⁻¹ * Real.Gamma q) *
            ((1 + ε) ^ (r + 1) + (1 - ε) ^ (r + 1)) := by
  have h1 : 0 < 1 + ε := by linarith [hε.1]
  have h2 : 0 < 1 - ε := by linarith [hε.2]
  obtain ⟨hint_neg, hval_neg⟩ := esgt_halfLine_moment hσ hα hq h1 hr hraq
  obtain ⟨hint_pos, hval_pos⟩ := esgt_halfLine_moment hσ hα hq h2 hr hraq
  let f : ℝ → ℝ := fun x ↦ esgtPDFReal θ σ ε α q x * |x - θ| ^ r
  have hcongr_neg : EqOn (fun y ↦ f (θ - y))
      (fun y ↦ α / (2 * √2 * ProbabilityTheory.beta α⁻¹ q * q ^ α⁻¹ * σ) *
        (1 + ((2 : ℝ) ^ (α / 2) * (1 + ε) ^ α * q * σ ^ α)⁻¹ * y ^ α) ^
          (-((α * q + 1) / α)) * y ^ r) (Ioi 0) := by
    intro y (hy : 0 < y)
    dsimp only [f]
    rw [esgtPDFReal_of_valid hσ hε hα hq, show θ - y - θ = -y by ring, abs_neg, abs_of_pos hy,
      skewScaleFactor_of_neg (neg_lt_zero.mpr hy), div_eq_inv_mul]
    congr 1
    congr 1
    congr 1
    ring
  have hcongr_pos : EqOn (fun y ↦ f (θ + y))
      (fun y ↦ α / (2 * √2 * ProbabilityTheory.beta α⁻¹ q * q ^ α⁻¹ * σ) *
        (1 + ((2 : ℝ) ^ (α / 2) * (1 - ε) ^ α * q * σ ^ α)⁻¹ * y ^ α) ^
          (-((α * q + 1) / α)) * y ^ r) (Ioi 0) := by
    intro y (hy : 0 < y)
    dsimp only [f]
    rw [esgtPDFReal_of_valid hσ hε hα hq, show θ + y - θ = y by ring, abs_of_pos hy,
      skewScaleFactor_of_pos hy, div_eq_inv_mul]
    congr 1
    congr 1
    congr 1
    ring
  have hneg' : IntegrableOn (fun y ↦ f (θ - y)) (Ioi 0) :=
    IntegrableOn.congr_fun hint_neg (fun y hy ↦ (hcongr_neg hy).symm) measurableSet_Ioi
  have hpos' : IntegrableOn (fun y ↦ f (θ + y)) (Ioi 0) :=
    IntegrableOn.congr_fun hint_pos (fun y hy ↦ (hcongr_pos hy).symm) measurableSet_Ioi
  obtain ⟨hf_int, hf_eq⟩ := integrable_and_integral_eq_add_Ioi θ hneg' hpos'
  refine ⟨hf_int, ?_⟩
  rw [hf_eq, setIntegral_congr_fun measurableSet_Ioi hcongr_neg,
    setIntegral_congr_fun measurableSet_Ioi hcongr_pos, hval_neg, hval_pos]
  ring

/-- `esgtPDFReal` is Lebesgue integrable on $\mathbb{R}$ for all parameter values. -/
theorem integrable_esgtPDFReal (θ σ ε α q : ℝ) : Integrable (esgtPDFReal θ σ ε α q) := by
  by_cases h : 0 < σ ∧ ε ∈ Ioo (-1) 1 ∧ 0 < α ∧ 0 < q
  · have hraq : (0 : ℝ) < α * q := mul_pos h.2.2.1 h.2.2.2
    simpa using (integrable_and_integral_esgtPDFReal_mul_abs_rpow h.1 h.2.1 h.2.2.1 h.2.2.2
      (by norm_num : (-1 : ℝ) < 0) hraq).1
  · rw [show esgtPDFReal θ σ ε α q = 0 from funext (esgtPDFReal_of_not_valid h)]
    exact integrable_zero _ _ _

/-- For valid parameters, `esgtPDFReal` integrates to $1$ over $\mathbb{R}$. -/
theorem integral_esgtPDFReal {θ σ ε α q : ℝ} (hσ : 0 < σ) (hε : ε ∈ Ioo (-1) 1) (hα : 0 < α)
    (hq : 0 < q) :
    ∫ x, esgtPDFReal θ σ ε α q x = 1 := by
  have hraq : (0 : ℝ) < α * q := mul_pos hα hq
  have h := (integrable_and_integral_esgtPDFReal_mul_abs_rpow (θ := θ) hσ hε hα hq
    (by norm_num : (-1 : ℝ) < 0) hraq).2
  simp only [Real.rpow_zero, mul_one, zero_div, sub_zero, zero_sub, zero_add, one_div,
    Real.rpow_one] at h
  have h2half : (2 : ℝ) ^ (-1 : ℝ) = 1 / 2 := by norm_num
  have hG1 : Real.Gamma α⁻¹ ≠ 0 := (Real.Gamma_pos_of_pos (inv_pos.mpr hα)).ne'
  have hGq : Real.Gamma q ≠ 0 := (Real.Gamma_pos_of_pos hq).ne'
  rw [h, h2half]
  field_simp
  ring

/-- The extended density `esgtPDF` has total Lebesgue integral $1$ for valid parameters. -/
theorem lintegral_esgtPDF_eq_one {θ σ ε α q : ℝ} (hσ : 0 < σ) (hε : ε ∈ Ioo (-1) 1) (hα : 0 < α)
    (hq : 0 < q) :
    ∫⁻ x, esgtPDF θ σ ε α q x = 1 := by
  simp_rw [esgtPDF_def]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_esgtPDFReal θ σ ε α q)
      (ae_of_all _ (esgtPDFReal_nonneg θ σ ε α q)),
    integral_esgtPDFReal hσ hε hα hq, ENNReal.ofReal_one]

/-- For valid parameters, `esgtMeasure θ σ ε α q` is a probability measure. -/
theorem isProbabilityMeasure_esgtMeasure {θ σ ε α q : ℝ} (hσ : 0 < σ) (hε : ε ∈ Ioo (-1) 1)
    (hα : 0 < α) (hq : 0 < q) :
    IsProbabilityMeasure (esgtMeasure θ σ ε α q) := by
  constructor
  rw [esgtMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_esgtPDF_eq_one hσ hε hα hq]

/-- Any random variable with law `esgtMeasure θ σ ε α q` admits a Lebesgue density (`HasPDF`). -/
theorem hasPDF_of_hasLaw_esgtMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    {θ σ ε α q : ℝ} (hX : HasLaw X (esgtMeasure θ σ ε α q) P) :
    HasPDF X P volume :=
  TauCeti.Probability.hasPDF_of_hasLaw_withDensity (measurable_esgtPDF θ σ ε α q).aemeasurable hX

/-- The probability density function of a random variable with law `esgtMeasure θ σ ε α q` agrees
almost everywhere with `esgtPDF θ σ ε α q`. -/
theorem pdf_eq_esgtPDF_of_hasLaw_esgtMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {θ σ ε α q : ℝ} (hX : HasLaw X (esgtMeasure θ σ ε α q) P) :
    pdf X P volume =ᵐ[volume] esgtPDF θ σ ε α q :=
  TauCeti.Probability.pdf_eq_of_hasLaw_withDensity (measurable_esgtPDF θ σ ε α q).aemeasurable hX

/-- Integrability of $|x - \theta|^r$ under `esgtMeasure θ σ ε α q` for $-1 < r < \alpha q$. -/
theorem integrable_abs_sub_rpow_esgtMeasure {θ σ ε α q r : ℝ} (hσ : 0 < σ)
    (hε : ε ∈ Ioo (-1) 1) (hα : 0 < α) (hq : 0 < q) (hr : -1 < r) (hraq : r < α * q) :
    Integrable (fun x ↦ |x - θ| ^ r) (esgtMeasure θ σ ε α q) := by
  rw [integrable_esgtMeasure_iff]
  simpa only [smul_eq_mul] using
    (integrable_and_integral_esgtPDFReal_mul_abs_rpow hσ hε hα hq hr hraq).1

/-- Absolute real-power central moments of $\mathrm{ESGT}(\theta, \sigma, \varepsilon, \alpha, q)$
for $-1 < r < \alpha q$. -/
theorem integral_abs_sub_rpow_esgtMeasure {θ σ ε α q r : ℝ} (hσ : 0 < σ)
    (hε : ε ∈ Ioo (-1) 1) (hα : 0 < α) (hq : 0 < q) (hr : -1 < r) (hraq : r < α * q) :
    ∫ x, |x - θ| ^ r ∂esgtMeasure θ σ ε α q =
      (2 : ℝ) ^ (r / 2 - 1) * q ^ (r / α) * σ ^ r * Real.Gamma ((r + 1) / α) *
        Real.Gamma (q - r / α) / (Real.Gamma α⁻¹ * Real.Gamma q) *
          ((1 + ε) ^ (r + 1) + (1 - ε) ^ (r + 1)) := by
  rw [integral_esgtMeasure_eq]
  simpa only [smul_eq_mul] using
    (integrable_and_integral_esgtPDFReal_mul_abs_rpow hσ hε hα hq hr hraq).2

/-- Signed integer central moments $\mathbb{E}[(X - \theta)^r]$ of
$\mathrm{ESGT}(\theta, \sigma, \varepsilon, \alpha, q)$ when $r < \alpha q$. -/
theorem integral_sub_pow_esgtMeasure {θ σ ε α q : ℝ} (hσ : 0 < σ) (hε : ε ∈ Ioo (-1) 1)
    (hα : 0 < α) (hq : 0 < q) {r : ℕ} (hraq : (r : ℝ) < α * q) :
    ∫ x, (x - θ) ^ r ∂esgtMeasure θ σ ε α q =
      (2 : ℝ) ^ ((r : ℝ) / 2 - 1) * q ^ ((r : ℝ) / α) * σ ^ r *
        Real.Gamma (((r : ℝ) + 1) / α) * Real.Gamma (q - (r : ℝ) / α) /
          (Real.Gamma α⁻¹ * Real.Gamma q) *
            ((1 - ε) ^ (r + 1) + (-1 : ℝ) ^ r * (1 + ε) ^ (r + 1)) := by
  rw [integral_esgtMeasure_eq]
  simp only [smul_eq_mul]
  have h1 : 0 < 1 + ε := by linarith [hε.1]
  have h2 : 0 < 1 - ε := by linarith [hε.2]
  have hr : (-1 : ℝ) < (r : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) r]
  obtain ⟨hint_neg, hval_neg⟩ := esgt_halfLine_moment hσ hα hq h1 hr hraq
  obtain ⟨hint_pos, hval_pos⟩ := esgt_halfLine_moment hσ hα hq h2 hr hraq
  let f : ℝ → ℝ := fun x ↦ esgtPDFReal θ σ ε α q x * (x - θ) ^ r
  have hcongr_neg : EqOn (fun y ↦ f (θ - y))
      (fun y ↦ (-1 : ℝ) ^ r *
        (α / (2 * √2 * ProbabilityTheory.beta α⁻¹ q * q ^ α⁻¹ * σ) *
          (1 + ((2 : ℝ) ^ (α / 2) * (1 + ε) ^ α * q * σ ^ α)⁻¹ * y ^ α) ^
            (-((α * q + 1) / α)) * y ^ (r : ℝ))) (Ioi 0) := by
    intro y (hy : 0 < y)
    dsimp only [f]
    rw [esgtPDFReal_of_valid hσ hε hα hq, show θ - y - θ = -1 * y by ring,
      abs_mul, abs_neg, abs_one, one_mul, abs_of_pos hy,
      skewScaleFactor_of_neg (by linarith), mul_pow, Real.rpow_natCast,
      div_eq_inv_mul (y ^ α)]
    ring
  have hcongr_pos : EqOn (fun y ↦ f (θ + y))
      (fun y ↦ α / (2 * √2 * ProbabilityTheory.beta α⁻¹ q * q ^ α⁻¹ * σ) *
        (1 + ((2 : ℝ) ^ (α / 2) * (1 - ε) ^ α * q * σ ^ α)⁻¹ * y ^ α) ^
          (-((α * q + 1) / α)) * y ^ (r : ℝ)) (Ioi 0) := by
    intro y (hy : 0 < y)
    dsimp only [f]
    rw [esgtPDFReal_of_valid hσ hε hα hq, show θ + y - θ = y by ring, abs_of_pos hy,
      skewScaleFactor_of_pos hy, Real.rpow_natCast, div_eq_inv_mul (y ^ α)]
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

/-! ### Epsilon-skew Student t (ESt) specialization, weights, and IRA equations -/

/-- Real-valued probability density function of the epsilon-skew Student $t$ distribution
$\mathrm{ESt}(\theta, \sigma, \varepsilon, \nu) = \mathrm{ESGT}(\theta, \sigma, \varepsilon, 2,
\nu/2)$. -/
def estPDFReal (θ σ ε ν x : ℝ) : ℝ :=
  if 0 < σ ∧ ε ∈ Ioo (-1) 1 ∧ 0 < ν then
    Real.Gamma ((ν + 1) / 2) / (√(ν * Real.pi) * σ * Real.Gamma (ν / 2)) *
      (1 + (x - θ) ^ 2 / (ν * skewScaleFactor ε (x - θ) ^ 2 * σ ^ 2)) ^
        (-((ν + 1) / 2))
  else 0

/-- Unfolding identity for `estPDFReal`. -/
theorem estPDFReal_def (θ σ ε ν x : ℝ) :
    estPDFReal θ σ ε ν x =
      if 0 < σ ∧ ε ∈ Ioo (-1) 1 ∧ 0 < ν then
        Real.Gamma ((ν + 1) / 2) / (√(ν * Real.pi) * σ * Real.Gamma (ν / 2)) *
          (1 + (x - θ) ^ 2 / (ν * skewScaleFactor ε (x - θ) ^ 2 * σ ^ 2)) ^
            (-((ν + 1) / 2))
      else 0 :=
  rfl

/-- Extended nonnegative density of $\mathrm{ESt}(\theta, \sigma, \varepsilon, \nu)$. -/
def estPDF (θ σ ε ν x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (estPDFReal θ σ ε ν x)

/-- Unfolding identity for `estPDF`. -/
theorem estPDF_def (θ σ ε ν x : ℝ) :
    estPDF θ σ ε ν x = ENNReal.ofReal (estPDFReal θ σ ε ν x) :=
  rfl

/-- Probability measure of $\mathrm{ESt}(\theta, \sigma, \varepsilon, \nu)$ on $\mathbb{R}$. -/
def estMeasure (θ σ ε ν : ℝ) : Measure ℝ :=
  volume.withDensity (estPDF θ σ ε ν)

/-- Unfolding identity for `estMeasure`. -/
theorem estMeasure_def (θ σ ε ν : ℝ) :
    estMeasure θ σ ε ν = volume.withDensity (estPDF θ σ ε ν) :=
  rfl

/-- Outside the valid parameter domain, `estPDFReal` vanishes. -/
theorem estPDFReal_of_not_valid {θ σ ε ν : ℝ}
    (h : ¬ (0 < σ ∧ ε ∈ Ioo (-1) 1 ∧ 0 < ν)) (x : ℝ) :
    estPDFReal θ σ ε ν x = 0 := by
  rw [estPDFReal, ite_eq_right h]

/-- Inside the valid parameter domain, `estPDFReal` equals its closed Student-$t$-type formula. -/
@[simp]
theorem estPDFReal_of_valid {θ σ ε ν : ℝ} (hσ : 0 < σ) (hε : ε ∈ Ioo (-1) 1) (hν : 0 < ν)
    (x : ℝ) :
    estPDFReal θ σ ε ν x =
      Real.Gamma ((ν + 1) / 2) / (√(ν * Real.pi) * σ * Real.Gamma (ν / 2)) *
        (1 + (x - θ) ^ 2 / (ν * skewScaleFactor ε (x - θ) ^ 2 * σ ^ 2)) ^
          (-((ν + 1) / 2)) := by
  rw [estPDFReal, ite_eq_left ⟨hσ, hε, hν⟩]

/-- Outside the valid parameter domain, `estPDF` vanishes. -/
theorem estPDF_of_not_valid {θ σ ε ν : ℝ}
    (h : ¬ (0 < σ ∧ ε ∈ Ioo (-1) 1 ∧ 0 < ν)) (x : ℝ) :
    estPDF θ σ ε ν x = 0 := by
  rw [estPDF, estPDFReal_of_not_valid h, ENNReal.ofReal_zero]

/-- Outside the valid parameter domain, `estMeasure` is the zero measure. -/
theorem estMeasure_of_not_valid {θ σ ε ν : ℝ}
    (h : ¬ (0 < σ ∧ ε ∈ Ioo (-1) 1 ∧ 0 < ν)) :
    estMeasure θ σ ε ν = 0 := by
  rw [estMeasure, show estPDF θ σ ε ν = 0 from funext (estPDF_of_not_valid h),
    withDensity_zero]

/-- Strict positivity of `estPDFReal` everywhere on $\mathbb{R}$ for valid parameters. -/
theorem estPDFReal_pos {θ σ ε ν : ℝ} (hσ : 0 < σ) (hε : ε ∈ Ioo (-1) 1) (hν : 0 < ν) (x : ℝ) :
    0 < estPDFReal θ σ ε ν x := by
  rw [estPDFReal_of_valid hσ hε hν]
  have hG1 : 0 < Real.Gamma ((ν + 1) / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hG2 : 0 < Real.Gamma (ν / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hs : 0 < skewScaleFactor ε (x - θ) := skewScaleFactor_pos hε _
  positivity

/-- Nonnegativity of `estPDFReal` for all parameters and sample values. -/
theorem estPDFReal_nonneg (θ σ ε ν x : ℝ) : 0 ≤ estPDFReal θ σ ε ν x := by
  by_cases h : 0 < σ ∧ ε ∈ Ioo (-1) 1 ∧ 0 < ν
  · exact (estPDFReal_pos h.1 h.2.1 h.2.2 x).le
  · rw [estPDFReal_of_not_valid h]

/-- `ENNReal.toReal` recovers `estPDFReal` from `estPDF`. -/
@[simp]
theorem toReal_estPDF (θ σ ε ν x : ℝ) :
    (estPDF θ σ ε ν x).toReal = estPDFReal θ σ ε ν x :=
  ENNReal.toReal_ofReal (estPDFReal_nonneg θ σ ε ν x)

/-- Measurability of `estPDFReal` in the sample variable. -/
@[fun_prop]
theorem measurable_estPDFReal (θ σ ε ν : ℝ) : Measurable (estPDFReal θ σ ε ν) := by
  unfold estPDFReal
  split_ifs
  · fun_prop
  · exact measurable_const

/-- Measurability of `estPDF` in the sample variable. -/
@[fun_prop]
theorem measurable_estPDF (θ σ ε ν : ℝ) : Measurable (estPDF θ σ ε ν) :=
  (measurable_estPDFReal θ σ ε ν).ennreal_ofReal

/-- `estPDFReal θ σ ε ν` coincides everywhere on $\mathbb{R}$ with
`esgtPDFReal θ σ ε 2 (ν / 2)`. -/
theorem estPDFReal_eq_esgtPDFReal (θ σ ε ν x : ℝ) :
    estPDFReal θ σ ε ν x = esgtPDFReal θ σ ε 2 (ν / 2) x := by
  by_cases h : 0 < σ ∧ ε ∈ Ioo (-1) 1 ∧ 0 < ν
  · rcases h with ⟨hσ, hε, hν⟩
    rw [estPDFReal_of_valid hσ hε hν, esgtPDFReal_of_valid hσ hε two_pos (half_pos hν)]
    have hB : ProbabilityTheory.beta (2 : ℝ)⁻¹ (ν / 2) =
        √Real.pi * Real.Gamma (ν / 2) / Real.Gamma ((ν + 1) / 2) := by
      rw [ProbabilityTheory.beta, show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, Real.Gamma_one_half_eq,
        show (1 : ℝ) / 2 + ν / 2 = (ν + 1) / 2 by ring]
    have hqpow : (ν / 2) ^ (2 : ℝ)⁻¹ = √ν / √2 := by
      rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, Real.sqrt_div hν.le]
    have hconst : (2 : ℝ) / (2 * √2 * ProbabilityTheory.beta (2 : ℝ)⁻¹ (ν / 2) *
          (ν / 2) ^ (2 : ℝ)⁻¹ * σ) =
        Real.Gamma ((ν + 1) / 2) / (√(ν * Real.pi) * σ * Real.Gamma (ν / 2)) := by
      have hG1 : Real.Gamma ((ν + 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
      have hG2 : Real.Gamma (ν / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
      rw [hB, hqpow, Real.sqrt_mul hν.le]
      field_simp
    have hbase : |x - θ| ^ (2 : ℝ) /
          ((2 : ℝ) ^ ((2 : ℝ) / 2) * skewScaleFactor ε (x - θ) ^ (2 : ℝ) * (ν / 2) * σ ^ (2 : ℝ)) =
        (x - θ) ^ 2 / (ν * skewScaleFactor ε (x - θ) ^ 2 * σ ^ 2) := by
      have h2half : (2 : ℝ) ^ ((2 : ℝ) / 2) = 2 := by norm_num
      rw [Real.rpow_two, sq_abs, Real.rpow_two, Real.rpow_two, h2half]
      ring
    have hexp : -((2 * (ν / 2) + 1) / 2) = -((ν + 1) / 2) := by ring
    rw [hconst, hbase, hexp]
  · have h' : ¬ (0 < σ ∧ ε ∈ Ioo (-1) 1 ∧ (0 : ℝ) < 2 ∧ 0 < ν / 2) := by
      rintro ⟨hσ, hε, -, hν⟩
      exact h ⟨hσ, hε, by linarith⟩
    rw [estPDFReal_of_not_valid h, esgtPDFReal_of_not_valid h']

/-- `estMeasure θ σ ε ν` coincides with `esgtMeasure θ σ ε 2 (ν / 2)`. -/
theorem estMeasure_eq_esgtMeasure (θ σ ε ν : ℝ) :
    estMeasure θ σ ε ν = esgtMeasure θ σ ε 2 (ν / 2) := by
  rw [estMeasure_def, esgtMeasure_def]
  congr 1
  funext x
  rw [estPDF_def, esgtPDF_def, estPDFReal_eq_esgtPDFReal]

/-- For valid parameters, `estMeasure θ σ ε ν` is a probability measure. -/
theorem isProbabilityMeasure_estMeasure {θ σ ε ν : ℝ} (hσ : 0 < σ) (hε : ε ∈ Ioo (-1) 1)
    (hν : 0 < ν) :
    IsProbabilityMeasure (estMeasure θ σ ε ν) := by
  rw [estMeasure_eq_esgtMeasure]
  exact isProbabilityMeasure_esgtMeasure hσ hε two_pos (half_pos hν)

/-- Any random variable with law `estMeasure θ σ ε ν` admits a Lebesgue density (`HasPDF`). -/
theorem hasPDF_of_hasLaw_estMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    {θ σ ε ν : ℝ} (hX : HasLaw X (estMeasure θ σ ε ν) P) :
    HasPDF X P volume :=
  TauCeti.Probability.hasPDF_of_hasLaw_withDensity (measurable_estPDF θ σ ε ν).aemeasurable hX

/-- The probability density function of a random variable with law `estMeasure θ σ ε ν` agrees
almost everywhere with `estPDF θ σ ε ν`. -/
theorem pdf_eq_estPDF_of_hasLaw_estMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {θ σ ε ν : ℝ} (hX : HasLaw X (estMeasure θ σ ε ν) P) :
    pdf X P volume =ᵐ[volume] estPDF θ σ ε ν :=
  TauCeti.Probability.pdf_eq_of_hasLaw_withDensity (measurable_estPDF θ σ ε ν).aemeasurable hX

/-- At $\theta = 0$, $\sigma = 1$, $\varepsilon = 0$, `estPDFReal 0 1 0 ν` agrees with
`TauCeti.Probability.studentTPDFReal ν`. -/
theorem estPDFReal_zero_one_zero (ν x : ℝ) :
    estPDFReal 0 1 0 ν x = TauCeti.Probability.studentTPDFReal ν x := by
  by_cases hν : 0 < ν
  · have hε : (0 : ℝ) ∈ Ioo (-1) 1 := by norm_num
    rw [estPDFReal_of_valid one_pos hε hν, TauCeti.Probability.studentTPDFReal_of_pos hν,
      sub_zero, skewScaleFactor_zero_left, one_pow, mul_one, mul_one, mul_one]
  · rw [estPDFReal_of_not_valid (fun h ↦ hν h.2.2),
      TauCeti.Probability.studentTPDFReal_of_nonpos (not_lt.mp hν)]

/-- At $\theta = 0$, $\sigma = 1$, $\varepsilon = 0$, `estMeasure 0 1 0 ν` agrees with
`TauCeti.Probability.studentTMeasure ν`. -/
theorem estMeasure_zero_one_zero (ν : ℝ) :
    estMeasure 0 1 0 ν = TauCeti.Probability.studentTMeasure ν := by
  rw [estMeasure_def, TauCeti.Probability.studentTMeasure_def]
  congr 1
  funext x
  rw [estPDF_def, TauCeti.Probability.studentTPDF_eq_ofReal, estPDFReal_zero_one_zero]

/-- Central moments of $\mathrm{ESt}(\theta, \sigma, \varepsilon, \nu)$ obtained as the
$\alpha = 2, q = \nu/2$ specialization of `integral_sub_pow_esgtMeasure` for $r < \nu$. -/
theorem integral_sub_pow_estMeasure {θ σ ε ν : ℝ} (hσ : 0 < σ) (hε : ε ∈ Ioo (-1) 1)
    (hν : 0 < ν) {r : ℕ} (hrν : (r : ℝ) < ν) :
    ∫ x, (x - θ) ^ r ∂estMeasure θ σ ε ν =
      (2 : ℝ) ^ ((r : ℝ) / 2 - 1) * (ν / 2) ^ ((r : ℝ) / 2) * σ ^ r *
        Real.Gamma (((r : ℝ) + 1) / 2) * Real.Gamma ((ν - r) / 2) /
          (√Real.pi * Real.Gamma (ν / 2)) *
            ((1 - ε) ^ (r + 1) + (-1 : ℝ) ^ r * (1 + ε) ^ (r + 1)) := by
  rw [estMeasure_eq_esgtMeasure]
  have h := integral_sub_pow_esgtMeasure (θ := θ) (σ := σ) (ε := ε) (α := 2) (q := ν / 2)
    hσ hε two_pos (half_pos hν) (r := r) (by linarith)
  rw [h, show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, Real.Gamma_one_half_eq,
    show ((ν : ℝ) / 2 - (r : ℝ) / 2) = (ν - (r : ℝ)) / 2 by ring]

/-- Single-observation log-likelihood for $\mathrm{ESt}(\theta, \sigma, \varepsilon, \nu)$ with
$\nu > 0$ held fixed. -/
def estSingleLogLik (θ σ ε ν x : ℝ) : ℝ :=
  Real.log (Real.Gamma ((ν + 1) / 2) / (√(ν * Real.pi) * σ * Real.Gamma (ν / 2))) -
    ((ν + 1) / 2) *
      Real.log (1 + (x - θ) ^ 2 / (ν * skewScaleFactor ε (x - θ) ^ 2 * σ ^ 2))

/-- Unfolding identity for `estSingleLogLik`. -/
theorem estSingleLogLik_def (θ σ ε ν x : ℝ) :
    estSingleLogLik θ σ ε ν x =
      Real.log (Real.Gamma ((ν + 1) / 2) / (√(ν * Real.pi) * σ * Real.Gamma (ν / 2))) -
        ((ν + 1) / 2) *
          Real.log (1 + (x - θ) ^ 2 / (ν * skewScaleFactor ε (x - θ) ^ 2 * σ ^ 2)) :=
  rfl

/-- Sample log-likelihood for $n$ observations from $\mathrm{ESt}(\theta, \sigma, \varepsilon,
\nu)$ with $\nu > 0$ held fixed. -/
def estSampleLogLik (ν : ℝ) {n : ℕ} (x : Fin n → ℝ) (θ σ ε : ℝ) : ℝ :=
  ∑ i : Fin n, estSingleLogLik θ σ ε ν (x i)

/-- Unfolding identity for `estSampleLogLik`. -/
theorem estSampleLogLik_def (ν : ℝ) {n : ℕ} (x : Fin n → ℝ) (θ σ ε : ℝ) :
    estSampleLogLik ν x θ σ ε = ∑ i : Fin n, estSingleLogLik θ σ ε ν (x i) :=
  rfl

/-- For valid parameters, `estSingleLogLik` equals $\log f_{\mathrm{ESt}}(x)$. -/
theorem estSingleLogLik_eq_log_pdf {θ σ ε ν : ℝ} (hσ : 0 < σ) (hε : ε ∈ Ioo (-1) 1)
    (hν : 0 < ν) (x : ℝ) :
    estSingleLogLik θ σ ε ν x = Real.log (estPDFReal θ σ ε ν x) := by
  have hG1 : 0 < Real.Gamma ((ν + 1) / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hG2 : 0 < Real.Gamma (ν / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hc : 0 < Real.Gamma ((ν + 1) / 2) / (√(ν * Real.pi) * σ * Real.Gamma (ν / 2)) := by
    positivity
  have hden : 0 < ν * skewScaleFactor ε (x - θ) ^ 2 * σ ^ 2 :=
    mul_pos (mul_pos hν (sq_pos_of_pos (skewScaleFactor_pos hε _))) (sq_pos_of_pos hσ)
  have harg : 0 < 1 + (x - θ) ^ 2 / (ν * skewScaleFactor ε (x - θ) ^ 2 * σ ^ 2) := by
    positivity
  rw [estPDFReal_of_valid hσ hε hν,
    Real.log_mul hc.ne' (Real.rpow_pos_of_pos harg _).ne',
    Real.log_rpow harg, estSingleLogLik]
  ring

/-- Weight function $w(x)$ for the $\mathrm{ESt}$ iterative reweighting equations. -/
def estWeight (ν θ σ ε x : ℝ) : ℝ :=
  (ν + 1) / (ν * skewScaleFactor ε (x - θ) ^ 2 + ((x - θ) / σ) ^ 2)

/-- Unfolding identity for `estWeight`. -/
theorem estWeight_def (ν θ σ ε x : ℝ) :
    estWeight ν θ σ ε x =
      (ν + 1) / (ν * skewScaleFactor ε (x - θ) ^ 2 + ((x - θ) / σ) ^ 2) :=
  rfl

/-- Strict positivity of `estWeight` for valid parameters everywhere on $\mathbb{R}$. -/
theorem estWeight_pos {ν θ σ ε : ℝ} (hν : 0 < ν) (hσ : 0 < σ) (hε : ε ∈ Ioo (-1) 1) (x : ℝ) :
    0 < estWeight ν θ σ ε x := by
  rw [estWeight]
  have _ := hσ
  have hs : 0 < skewScaleFactor ε (x - θ) ^ 2 := sq_pos_of_pos (skewScaleFactor_pos hε _)
  have hden : 0 < ν * skewScaleFactor ε (x - θ) ^ 2 + ((x - θ) / σ) ^ 2 := by
    have h1 : 0 < ν * skewScaleFactor ε (x - θ) ^ 2 := mul_pos hν hs
    have h2 : 0 ≤ ((x - θ) / σ) ^ 2 := sq_nonneg _
    linarith
  positivity

/-- Partial derivative of `estSingleLogLik` with respect to $\theta$ at any $x \ne \theta$. -/
theorem hasDerivAt_estSingleLogLik_theta {θ σ ε ν x : ℝ} (hσ : 0 < σ) (hε : ε ∈ Ioo (-1) 1)
    (hν : 0 < ν) (hx : x ≠ θ) :
    HasDerivAt (fun t ↦ estSingleLogLik t σ ε ν x)
      (estWeight ν θ σ ε x * (x - θ) / σ ^ 2) θ := by
  let C := Real.log (Real.Gamma ((ν + 1) / 2) / (√(ν * Real.pi) * σ * Real.Gamma (ν / 2)))
  have hs_pos : 0 < skewScaleFactor ε (x - θ) := skewScaleFactor_pos hε _
  let D := ν * skewScaleFactor ε (x - θ) ^ 2 * σ ^ 2
  have hD : 0 < D := by dsimp [D]; positivity
  have harg : 0 < 1 + (x - θ) ^ 2 / D := by positivity
  have hq : HasDerivAt (fun t ↦ 1 + (x - t) ^ 2 / D) (0 + (2 * (x - θ) * (-1)) / D) θ := by
    have h1 : HasDerivAt (fun t ↦ x - t) (-1) θ := by
      simpa using (hasDerivAt_id θ).const_sub x
    have h2 : HasDerivAt (fun t ↦ (x - t) ^ 2) (2 * (x - θ) ^ 1 * (-1)) θ := by
      simpa using h1.fun_pow 2
    exact (hasDerivAt_const θ 1).fun_add ((h2.congr_deriv (by ring)).div_const D)
  have hlog := hq.log harg.ne'
  have hd := (hasDerivAt_const θ C).fun_sub (hlog.const_mul ((ν + 1) / 2))
  have heq : (fun t ↦ C - ((ν + 1) / 2) * Real.log (1 + (x - t) ^ 2 / D)) =ᶠ[nhds θ]
      fun t ↦ estSingleLogLik t σ ε ν x := by
    rcases hx.lt_or_gt with hlt | hgt
    · filter_upwards [Ioi_mem_nhds hlt] with t (ht : x < t)
      have ht_neg : x - t < 0 := sub_neg.mpr ht
      have hx_neg : x - θ < 0 := sub_neg.mpr hlt
      have hs_eq : skewScaleFactor ε (x - t) = skewScaleFactor ε (x - θ) := by
        rw [skewScaleFactor_of_neg ht_neg, skewScaleFactor_of_neg hx_neg]
      simp only [estSingleLogLik, C, D, hs_eq]
    · filter_upwards [Iio_mem_nhds hgt] with t (ht : t < x)
      have ht_pos : 0 < x - t := sub_pos.mpr ht
      have hx_pos : 0 < x - θ := sub_pos.mpr hgt
      have hs_eq : skewScaleFactor ε (x - t) = skewScaleFactor ε (x - θ) := by
        rw [skewScaleFactor_of_pos ht_pos, skewScaleFactor_of_pos hx_pos]
      simp only [estSingleLogLik, C, D, hs_eq]
  refine (hd.congr_of_eventuallyEq heq.symm).congr_deriv ?_
  rw [estWeight]
  have hden_ne : ν * skewScaleFactor ε (x - θ) ^ 2 + ((x - θ) / σ) ^ 2 ≠ 0 := by positivity
  have hσ_ne : σ ≠ 0 := hσ.ne'
  have harg_ne : 1 + (x - θ) ^ 2 / D ≠ 0 := harg.ne'
  have hD_ne : D ≠ 0 := hD.ne'
  dsimp only [D] at harg_ne hD_ne ⊢
  field_simp
  ring

/-- Partial derivative of `estSingleLogLik` with respect to $\sigma$ for $\sigma > 0$,
$\varepsilon \in (-1, 1)$, and $\nu > 0$. -/
theorem hasDerivAt_estSingleLogLik_sigma {θ σ ε ν : ℝ} (hσ : 0 < σ) (hε : ε ∈ Ioo (-1) 1)
    (hν : 0 < ν) (x : ℝ) :
    HasDerivAt (fun s ↦ estSingleLogLik θ s ε ν x)
      (-1 / σ + estWeight ν θ σ ε x * (x - θ) ^ 2 / σ ^ 3) σ := by
  let k := Real.Gamma ((ν + 1) / 2) / (√(ν * Real.pi) * Real.Gamma (ν / 2))
  have hG1 : 0 < Real.Gamma ((ν + 1) / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hG2 : 0 < Real.Gamma (ν / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hk : 0 < k := by dsimp [k]; positivity
  let A := (x - θ) ^ 2 / (ν * skewScaleFactor ε (x - θ) ^ 2)
  have hs_pos : 0 < skewScaleFactor ε (x - θ) := skewScaleFactor_pos hε _
  have hdenA : 0 < ν * skewScaleFactor ε (x - θ) ^ 2 := mul_pos hν (sq_pos_of_pos hs_pos)
  have harg : 0 < 1 + A * σ ^ (-2 : ℤ) := by positivity
  have hlogC : HasDerivAt (fun s ↦ Real.log k - Real.log s) (0 - σ⁻¹) σ :=
    (hasDerivAt_const σ (Real.log k)).fun_sub (Real.hasDerivAt_log hσ.ne')
  have hq : HasDerivAt (fun s ↦ 1 + A * s ^ (-2 : ℤ))
      (0 + A * ((-2 : ℤ) * σ ^ (-3 : ℤ))) σ := by
    have hz : HasDerivAt (fun s : ℝ ↦ s ^ (-2 : ℤ)) ((-2 : ℤ) * σ ^ ((-2 : ℤ) - 1)) σ :=
      hasDerivAt_zpow (-2) σ (Or.inl hσ.ne')
    exact (hasDerivAt_const σ 1).fun_add ((hz.congr_deriv (by norm_num)).const_mul A)
  have hd := hlogC.fun_sub ((hq.log harg.ne').const_mul ((ν + 1) / 2))
  have heq : (fun s ↦ (Real.log k - Real.log s) -
        ((ν + 1) / 2) * Real.log (1 + A * s ^ (-2 : ℤ))) =ᶠ[nhds σ]
      fun s ↦ estSingleLogLik θ s ε ν x := by
    filter_upwards [Ioi_mem_nhds hσ] with s (hs : 0 < s)
    simp only [estSingleLogLik]
    have hlog_eq : Real.log k - Real.log s =
        Real.log (Real.Gamma ((ν + 1) / 2) / (√(ν * Real.pi) * s * Real.Gamma (ν / 2))) := by
      rw [← Real.log_div hk.ne' hs.ne']
      congr 1
      dsimp only [k]
      rw [div_div]
      congr 1
      ring
    have hterm_eq : A * s ^ (-2 : ℤ) =
        (x - θ) ^ 2 / (ν * skewScaleFactor ε (x - θ) ^ 2 * s ^ 2) := by
      dsimp only [A]
      rw [zpow_neg, zpow_two, show (s * s)⁻¹ = (s ^ 2)⁻¹ from congrArg (·⁻¹) (sq s).symm]
      ring
    rw [hlog_eq, hterm_eq]
  refine (hd.congr_of_eventuallyEq heq.symm).congr_deriv ?_
  rw [estWeight]
  have hden_ne : ν * skewScaleFactor ε (x - θ) ^ 2 + ((x - θ) / σ) ^ 2 ≠ 0 := by positivity
  have hσ_ne : σ ≠ 0 := hσ.ne'
  have hz2 : σ ^ (-2 : ℤ) = (σ ^ 2)⁻¹ := by
    rw [zpow_neg, zpow_two, sq]
  have hz3 : σ ^ (-3 : ℤ) = (σ ^ 3)⁻¹ := by
    rw [zpow_neg, show (3 : ℤ) = (3 : ℕ) by rfl, zpow_natCast]
  rw [hz2, hz3]
  dsimp only [A]
  have h1 : 1 + (x - θ) ^ 2 / (ν * skewScaleFactor ε (x - θ) ^ 2) * (σ ^ 2)⁻¹ ≠ 0 := by
    positivity
  have h2 : ν * skewScaleFactor ε (x - θ) ^ 2 ≠ 0 := hdenA.ne'
  field_simp
  ring

/-- Partial derivative of `estSingleLogLik` with respect to $\varepsilon$ for $\sigma > 0$,
$\varepsilon \in (-1, 1)$, and $\nu > 0$. -/
theorem hasDerivAt_estSingleLogLik_eps {θ σ ε ν : ℝ} (hσ : 0 < σ) (hε : ε ∈ Ioo (-1) 1)
    (hν : 0 < ν) (x : ℝ) :
    HasDerivAt (fun e ↦ estSingleLogLik θ σ e ν x)
      (-(estWeight ν θ σ ε x * (x - θ) ^ 2 * Real.sign (x - θ) /
        (σ ^ 2 * skewScaleFactor ε (x - θ)))) ε := by
  let C := Real.log (Real.Gamma ((ν + 1) / 2) / (√(ν * Real.pi) * σ * Real.Gamma (ν / 2)))
  let sgn := Real.sign (x - θ)
  let B := (x - θ) ^ 2 / (ν * σ ^ 2)
  let s : ℝ → ℝ := fun e ↦ 1 - sgn * e
  have hs_pos : 0 < s ε := skewScaleFactor_pos hε _
  have hs_deriv : HasDerivAt s (-sgn) ε := by
    have h := (hasDerivAt_const ε 1).fun_sub ((hasDerivAt_id ε).const_mul sgn)
    exact h.congr_deriv (by ring)
  have hpow_deriv : HasDerivAt (fun e ↦ 1 + B * (s e) ^ (-2 : ℤ))
      (0 + B * ((-2 : ℤ) * (s ε) ^ (-3 : ℤ) * (-sgn))) ε := by
    have hz : HasDerivAt (fun u : ℝ ↦ u ^ (-2 : ℤ)) ((-2 : ℤ) * (s ε) ^ ((-2 : ℤ) - 1)) (s ε) :=
      hasDerivAt_zpow (-2) (s ε) (Or.inl hs_pos.ne')
    have hcomp := (hz.comp ε hs_deriv).congr_deriv (by
      rw [show (-2 : ℤ) - 1 = -3 by norm_num])
    exact (hasDerivAt_const ε 1).fun_add ((hcomp.congr_deriv (by push_cast; ring)).const_mul B)
  have harg : 0 < 1 + B * (s ε) ^ (-2 : ℤ) := by positivity
  have hd := (hasDerivAt_const ε C).fun_sub ((hpow_deriv.log harg.ne').const_mul ((ν + 1) / 2))
  have heq : (fun e ↦ C - ((ν + 1) / 2) * Real.log (1 + B * (s e) ^ (-2 : ℤ))) =ᶠ[nhds ε]
      fun e ↦ estSingleLogLik θ σ e ν x := by
    filter_upwards [isOpen_Ioo.mem_nhds hε] with e (he : e ∈ Ioo (-1) 1)
    simp only [estSingleLogLik]
    have hse_ne : s e ≠ 0 := (skewScaleFactor_pos he _).ne'
    have hterm : B * (s e) ^ (-2 : ℤ) =
        (x - θ) ^ 2 / (ν * skewScaleFactor e (x - θ) ^ 2 * σ ^ 2) := by
      dsimp only [B, s, sgn] at hse_ne ⊢
      rw [skewScaleFactor_def, zpow_neg, zpow_two,
        show ((1 - (x - θ).sign * e) * (1 - (x - θ).sign * e))⁻¹ =
          ((1 - (x - θ).sign * e) ^ 2)⁻¹ from congrArg (·⁻¹) (sq _).symm]
      have hν_ne : ν ≠ 0 := hν.ne'
      have hσ_ne : σ ≠ 0 := hσ.ne'
      field_simp
    rw [hterm]
  refine (hd.congr_of_eventuallyEq heq.symm).congr_deriv ?_
  rw [estWeight]
  have hs_pos' : 0 < skewScaleFactor ε (x - θ) := skewScaleFactor_pos hε _
  have hden_ne : ν * skewScaleFactor ε (x - θ) ^ 2 + ((x - θ) / σ) ^ 2 ≠ 0 := by positivity
  have hσ_ne : σ ≠ 0 := hσ.ne'
  have hs_ne : skewScaleFactor ε (x - θ) ≠ 0 := hs_pos'.ne'
  have hν_ne : ν ≠ 0 := hν.ne'
  have hz2 : (s ε) ^ (-2 : ℤ) = (skewScaleFactor ε (x - θ) ^ 2)⁻¹ := by
    dsimp only [s, sgn]
    rw [skewScaleFactor_def, zpow_neg, zpow_two, sq]
  have hz3 : (s ε) ^ (-3 : ℤ) = (skewScaleFactor ε (x - θ) ^ 3)⁻¹ := by
    dsimp only [s, sgn]
    rw [skewScaleFactor_def, zpow_neg, show (3 : ℤ) = (3 : ℕ) by rfl, zpow_natCast]
  rw [hz2, hz3]
  dsimp only [B, sgn]
  have harg_ne : 1 + (x - θ) ^ 2 / (ν * σ ^ 2) * (skewScaleFactor ε (x - θ) ^ 2)⁻¹ ≠ 0 := by
    positivity
  field_simp
  ring

/-- Partial derivative $\frac{\partial}{\partial\theta}\log L_{\mathrm{ESt}}$ of
`estSampleLogLik` when $x_i \ne \theta$ for all $i$. -/
theorem hasDerivAt_estSampleLogLik_theta {ν θ σ ε : ℝ} {n : ℕ} {x : Fin n → ℝ}
    (hσ : 0 < σ) (hε : ε ∈ Ioo (-1) 1) (hν : 0 < ν) (hx : ∀ i, x i ≠ θ) :
    HasDerivAt (fun t ↦ estSampleLogLik ν x t σ ε)
      (∑ i : Fin n, estWeight ν θ σ ε (x i) * (x i - θ) / σ ^ 2) θ := by
  simp_rw [estSampleLogLik_def]
  exact HasDerivAt.fun_sum fun i _ ↦ hasDerivAt_estSingleLogLik_theta hσ hε hν (hx i)

/-- Partial derivative $\frac{\partial}{\partial\sigma}\log L_{\mathrm{ESt}}$ of
`estSampleLogLik` for $\sigma > 0$, $\varepsilon \in (-1, 1)$, and $\nu > 0$. -/
theorem hasDerivAt_estSampleLogLik_sigma {ν θ σ ε : ℝ} {n : ℕ} (x : Fin n → ℝ)
    (hσ : 0 < σ) (hε : ε ∈ Ioo (-1) 1) (hν : 0 < ν) :
    HasDerivAt (fun s ↦ estSampleLogLik ν x θ s ε)
      (-(n : ℝ) / σ + ∑ i : Fin n, estWeight ν θ σ ε (x i) * (x i - θ) ^ 2 / σ ^ 3) σ := by
  simp_rw [estSampleLogLik_def]
  refine (HasDerivAt.fun_sum fun i _ ↦
    hasDerivAt_estSingleLogLik_sigma hσ hε hν (x i)).congr_deriv ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  ring

/-- Partial derivative $\frac{\partial}{\partial\varepsilon}\log L_{\mathrm{ESt}}$ of
`estSampleLogLik` for $\sigma > 0$, $\varepsilon \in (-1, 1)$, and $\nu > 0$. -/
theorem hasDerivAt_estSampleLogLik_eps {ν θ σ ε : ℝ} {n : ℕ} (x : Fin n → ℝ)
    (hσ : 0 < σ) (hε : ε ∈ Ioo (-1) 1) (hν : 0 < ν) :
    HasDerivAt (fun e ↦ estSampleLogLik ν x θ σ e)
      (-∑ i : Fin n, estWeight ν θ σ ε (x i) * (x i - θ) ^ 2 * Real.sign (x i - θ) /
        (σ ^ 2 * skewScaleFactor ε (x i - θ))) ε := by
  simp_rw [estSampleLogLik_def]
  refine (HasDerivAt.fun_sum fun i _ ↦
    hasDerivAt_estSingleLogLik_eps hσ hε hν (x i)).congr_deriv ?_
  rw [Finset.sum_neg_distrib]

/-- Explicit one-step IRA update operator for $\mathrm{ESt}(\theta, \sigma, \varepsilon, \nu)$. -/
def estIRAStep (ν : ℝ) {n : ℕ} (x : Fin n → ℝ) (τ : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let θ := τ.1
  let σ := τ.2.1
  let ε := τ.2.2
  let w := fun i ↦ estWeight ν θ σ ε (x i)
  let θ' := (∑ i, w i * x i) / ∑ i, w i
  let σ' := √((1 / (n : ℝ)) * ∑ i, w i * (x i - θ') ^ 2)
  let w' := fun i ↦ estWeight ν θ' σ' ε (x i)
  let ε' := (∑ i, w' i * (x i - θ') ^ 2 * Real.sign (x i - θ') /
      skewScaleFactor ε (x i - θ') ^ 2) /
    (∑ i, w' i * (x i - θ') ^ 2 / skewScaleFactor ε (x i - θ') ^ 2)
  (θ', σ', ε')

/-- Unfolding identity for `estIRAStep`. -/
theorem estIRAStep_def (ν : ℝ) {n : ℕ} (x : Fin n → ℝ) (τ : ℝ × ℝ × ℝ) :
    estIRAStep ν x τ =
      let w := fun i ↦ estWeight ν τ.1 τ.2.1 τ.2.2 (x i)
      let θ' := (∑ i, w i * x i) / ∑ i, w i
      let σ' := √((1 / (n : ℝ)) * ∑ i, w i * (x i - θ') ^ 2)
      let w' := fun i ↦ estWeight ν θ' σ' τ.2.2 (x i)
      let ε' := (∑ i, w' i * (x i - θ') ^ 2 * Real.sign (x i - θ') /
          skewScaleFactor τ.2.2 (x i - θ') ^ 2) /
        (∑ i, w' i * (x i - θ') ^ 2 / skewScaleFactor τ.2.2 (x i - θ') ^ 2)
      (θ', σ', ε') :=
  rfl

/-- Fixed-point consistency of `estIRAStep`: for $n > 0$, $\nu > 0$, $\sigma > 0$,
$\varepsilon \in (-1, 1)$, and $x_i \ne \theta$ for all $i$, `iraStepDiffNorm (θ, σ, ε)
(estIRAStep ν x (θ, σ, ε)) = 0` holds if and only if all three `estSampleLogLik` score
derivatives vanish simultaneously. -/
theorem estIRAStep_fixedPoint_iff_score_eq_zero {ν θ σ ε : ℝ} {n : ℕ} (hn : 0 < n)
    {x : Fin n → ℝ} (hν : 0 < ν) (hσ : 0 < σ) (hε : ε ∈ Ioo (-1) 1) (hx : ∀ i, x i ≠ θ) :
    iraStepDiffNorm (θ, σ, ε) (estIRAStep ν x (θ, σ, ε)) = 0 ↔
      deriv (fun t ↦ estSampleLogLik ν x t σ ε) θ = 0 ∧
      deriv (fun s ↦ estSampleLogLik ν x θ s ε) σ = 0 ∧
      deriv (fun e ↦ estSampleLogLik ν x θ σ e) ε = 0 := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hw_pos : 0 < ∑ i, estWeight ν θ σ ε (x i) :=
    Finset.sum_pos (fun i _ ↦ estWeight_pos hν hσ hε (x i)) Finset.univ_nonempty
  have hden_pos : 0 < ∑ i, estWeight ν θ σ ε (x i) * (x i - θ) ^ 2 /
      skewScaleFactor ε (x i - θ) ^ 2 := by
    refine Finset.sum_pos (fun i _ ↦ ?_) Finset.univ_nonempty
    have hwi : 0 < estWeight ν θ σ ε (x i) := estWeight_pos hν hσ hε (x i)
    have hsq : 0 < (x i - θ) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (hx i))
    have hs : 0 < skewScaleFactor ε (x i - θ) ^ 2 := sq_pos_of_pos (skewScaleFactor_pos hε _)
    positivity
  have hS_nonneg : 0 ≤ (1 / (n : ℝ)) * ∑ i, estWeight ν θ σ ε (x i) * (x i - θ) ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦
      mul_nonneg (estWeight_pos hν hσ hε (x i)).le (sq_nonneg _))
  have hθ_iff : (∑ i : Fin n, estWeight ν θ σ ε (x i) * (x i - θ) / σ ^ 2 = 0) ↔
      θ = (∑ i, estWeight ν θ σ ε (x i) * x i) / ∑ i, estWeight ν θ σ ε (x i) := by
    rw [← Finset.sum_div, div_eq_zero_iff, or_iff_left (pow_ne_zero 2 hσ.ne'),
      sum_weight_sub_eq_zero_iff hw_pos.ne']
  have hσ_iff : (-(n : ℝ) / σ + ∑ i : Fin n, estWeight ν θ σ ε (x i) * (x i - θ) ^ 2 / σ ^ 3 = 0) ↔
      σ ^ 2 = (1 / (n : ℝ)) * ∑ i, estWeight ν θ σ ε (x i) * (x i - θ) ^ 2 := by
    rw [← Finset.sum_div, neg_div_add_sum_weight_sq_eq_zero_iff hn hσ.ne']
  have hε_iff : (-∑ i : Fin n, estWeight ν θ σ ε (x i) * (x i - θ) ^ 2 * Real.sign (x i - θ) /
        (σ ^ 2 * skewScaleFactor ε (x i - θ)) = 0) ↔
      ε = (∑ i, estWeight ν θ σ ε (x i) * (x i - θ) ^ 2 * Real.sign (x i - θ) /
            skewScaleFactor ε (x i - θ) ^ 2) /
          (∑ i, estWeight ν θ σ ε (x i) * (x i - θ) ^ 2 /
            skewScaleFactor ε (x i - θ) ^ 2) := by
    rw [neg_eq_zero]
    have hcongr : (∑ i : Fin n, estWeight ν θ σ ε (x i) * (x i - θ) ^ 2 * Real.sign (x i - θ) /
        (σ ^ 2 * skewScaleFactor ε (x i - θ))) =
        (∑ i, estWeight ν θ σ ε (x i) * (x i - θ) ^ 2 * Real.sign (x i - θ) /
          skewScaleFactor ε (x i - θ)) / σ ^ 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [div_div, mul_comm (σ ^ 2)]
    rw [hcongr, div_eq_zero_iff, or_iff_left (pow_ne_zero 2 hσ.ne'),
      sum_weight_sq_sign_div_skew_eq_zero_iff hε hx hden_pos.ne']
  rw [iraStepDiffNorm_eq_zero_iff, (hasDerivAt_estSampleLogLik_theta hσ hε hν hx).deriv,
    (hasDerivAt_estSampleLogLik_sigma x hσ hε hν).deriv,
    (hasDerivAt_estSampleLogLik_eps x hσ hε hν).deriv, hθ_iff, hσ_iff, hε_iff, estIRAStep_def]
  dsimp only
  simp only [Prod.mk.injEq]
  constructor
  · rintro ⟨hθ, hσ_eq, hε_eq⟩
    have hθ' : θ = (∑ i, estWeight ν θ σ ε (x i) * x i) / ∑ i, estWeight ν θ σ ε (x i) :=
      hθ.symm
    have hσ_eq' : √((1 / (n : ℝ)) * ∑ i, estWeight ν θ σ ε (x i) * (x i - θ) ^ 2) = σ := by
      have htmp := hσ_eq
      rw [← hθ'] at htmp
      exact htmp
    have hσ_sq : σ ^ 2 = (1 / (n : ℝ)) * ∑ i, estWeight ν θ σ ε (x i) * (x i - θ) ^ 2 := by
      calc
        σ ^ 2 = (√((1 / (n : ℝ)) * ∑ i, estWeight ν θ σ ε (x i) * (x i - θ) ^ 2)) ^ 2 := by
          rw [hσ_eq']
        _ = (1 / (n : ℝ)) * ∑ i, estWeight ν θ σ ε (x i) * (x i - θ) ^ 2 :=
          Real.sq_sqrt hS_nonneg
    have hε' : ε = (∑ i, estWeight ν θ σ ε (x i) * (x i - θ) ^ 2 * Real.sign (x i - θ) /
          skewScaleFactor ε (x i - θ) ^ 2) /
        (∑ i, estWeight ν θ σ ε (x i) * (x i - θ) ^ 2 /
          skewScaleFactor ε (x i - θ) ^ 2) := by
      have htmp := hε_eq
      rw [← hθ'] at htmp
      have hσ_sub : √((1 / (n : ℝ)) * ∑ i, estWeight ν θ σ ε (x i) * (x i - θ) ^ 2) = σ :=
        hσ_eq'
      conv at htmp => lhs; rw [hσ_sub]
      exact htmp.symm
    exact ⟨hθ', hσ_sq, hε'⟩
  · rintro ⟨hθ, hσ_sq, hε_eq⟩
    have hσ_eq : √((1 / (n : ℝ)) * ∑ i, estWeight ν θ σ ε (x i) * (x i - θ) ^ 2) = σ := by
      rw [← hσ_sq, Real.sqrt_sq hσ.le]
    refine ⟨hθ.symm, ?_, ?_⟩
    · rw [← hθ]
      exact hσ_eq
    · rw [← hθ, hσ_eq, ← hε_eq]

end Papers.arxiv_1707_05857
