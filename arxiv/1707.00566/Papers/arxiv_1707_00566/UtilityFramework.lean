module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Ferrari, Anna Scaglione, "An Active
   Sequential Xampling Detector for Spectrum Sensing", arXiv:1707.00566 (v2),
   https://arxiv.org/abs/1707.00566. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Combinatorial.Submodular
public import TauCeti.Probability.Distributions.Exponential.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Utility Framework and Direct Inspection Analysis

This module formalizes the utility objective, no-sensing-no-utility conditions, exponential
generalized likelihood ratio test (GLRT), direct inspection (DI) error bounds, set-function
submodularity, greedy prefix optimization, and upper bounds from Ferrari and Scaglione
(`arXiv:1707.00566v2`, Section 3, Section 4.1, and Appendix A).

## Main declarations

* `SensingMode`, `totalUtility`, `fourOutcomeUtility`, `fourOutcomeUtility_ss_reduction`,
  `fourOutcomeUtility_radar_reduction`, `fourOutcomeUtility_ss_unique`,
  `fourOutcomeUtility_radar_unique`: spectrum sensing and radar utility objectives and unique
  reduction of general four-outcome rewards/penalties.
* `ss_unsensed_utility_nonpos_of_le`, `ss_unsensed_utility_lt`,
  `radar_unsensed_utility_nonpos_of_ge`, `radar_unsensed_utility_lt`: no-sensing-no-utility
  prior bounds ensuring unsensed declarations cannot yield positive expected utility.
* `glrtScaleStar`, `isGreatest_exponentialPDFReal_glrtScaleStar`, `thresholdGamma`,
  `thresholdGamma_ss_lt_one_of_assumption1`, `one_lt_inv_mul_exp_sub_one`,
  `glrt_accept_iff_ge_threshold`: GLRT scale maximizer, likelihood ratio threshold, and exact
  equivalence with the closed-form energy threshold.
* `alphaDI`, `betaDI`, `betaMaxDI`, `alphaDI_eq_expMeasure_Ioi`, `alphaDI_eq_expMeasure_Ici`,
  `betaDI_eq_one_sub_expMeasure_Ioi`, `betaDI_eq_one_sub_expMeasure_Ici`,
  `alphaDI_eq_expMeasure_glrt`, `betaDI_eq_expMeasure_glrt`, `betaDI_le_betaMaxDI`: direct
  inspection type-I and type-II error formulas and worst-case miss upper bound.
* `unitUtilityDI`, `unitUtilityDI_nonneg`, `diUtility`, `totalUtility_eq_diUtility`,
  `diUtility_empty`, `isSubmodular_diUtility`, `diUtility_nonneg`, `exists_not_monotone_diUtility`,
  `sortedPrefix`, `diUtility_le_sortedPrefix`, `diUtility_sortedPrefix_maximizer`,
  `diUtility_le_sq_div_four`: per-resource DI utility nonnegativity, reduction of
  `totalUtility` to `diUtility`, global submodularity, greedy maximization, and quadratic bound.
* `erratum_eq630_literal_sign`, `erratum_eq637_radar_mismatch`,
  `erratum_eq642_unclamped_neg_bound`: counterexamples documenting literal sign and clamping
  discrepancies in the source preprint.

## Source correspondence

Formalizes `Active_Sequential_Sampling_DOUBLE.tex` (`arXiv:1707.00566v2`) under standard
Lean axioms:

* Section 3 (Eqs. (16)–(18) and Remark 2): `SensingMode`, `totalUtility`, `fourOutcomeUtility`,
  `fourOutcomeUtility_ss_reduction`, `fourOutcomeUtility_radar_reduction`,
  `fourOutcomeUtility_ss_unique`, `fourOutcomeUtility_radar_unique`.
* Section 4.1 (Eqs. (19)–(29), GLRT, Assumption 1, DI error bounds, and DI objective):
  `glrtScaleStar`, `isGreatest_exponentialPDFReal_glrtScaleStar`, `glrt_accept_iff_ge_threshold`,
  `thresholdGamma`, `ss_unsensed_utility_nonpos_of_le`, `radar_unsensed_utility_nonpos_of_ge`,
  `alphaDI`, `betaDI`, `betaMaxDI`, `alphaDI_eq_expMeasure_glrt`, `betaDI_eq_expMeasure_glrt`,
  `betaDI_le_betaMaxDI`, `unitUtilityDI`, `unitUtilityDI_nonneg`, `diUtility`,
  `totalUtility_eq_diUtility`.
* Section 4.1 & Appendix A (Lemma 1 and greedy stopping rule): `diUtility_empty`,
  `isSubmodular_diUtility`, `diUtility_nonneg`, `exists_not_monotone_diUtility`, `sortedPrefix`,
  `diUtility_le_sortedPrefix`, `diUtility_sortedPrefix_maximizer`.
* Section 6 (DI upper bound): `diUtility_le_sq_div_four`.

## Formalization notes

Under the paper's standing convention `r_i > 0` and `ρ_i < 0`:
1. The SS threshold of Assumption 1 omits `|·|` around `ρ_i` in `ω_i < ρ_i / (ρ_i + r_i)`,
   rendering the denominator singular when `ρ_i + r_i = 0`, negative when `|ρ_i| < r_i`, and
   greater than `1` when `|ρ_i| > r_i` (`erratum_eq630_literal_sign`).
2. The closed-form formula for `α_i^{DI}` (Eq. (21)) states only the SS ratio without
   distinguishing the reciprocal ratio required in the R case (`erratum_eq637_radar_mismatch`).
3. The upper bound for `β_{i,\max}^{DI}` (Eq. (23)) omits both `|·|` around `ρ_i` and `[0, 1]`
   clamping from `α_i^{DI}`, giving values outside `[0, 1]` (`erratum_eq642_unclamped_neg_bound`).
4. Equivalence between the composite exponential GLRT and the closed-form energy threshold
   `y ≥ log (γ * τ) / (θ₀⁻¹ - θmin⁻¹)` requires `γ ≤ τ⁻¹ * exp (τ - 1)` (automatic in SS mode
   under Assumption 1, and carried explicitly in `glrt_accept_iff_ge_threshold`,
   `alphaDI_eq_expMeasure_glrt`, and `betaDI_eq_expMeasure_glrt`).
-/

@[expose] public section

namespace Papers.arxiv_1707_00566

open MeasureTheory ProbabilityTheory Real Set

/-! ### Utility objective and four-outcome reduction -/

/-- Sensing regime specifying whether utility is accrued from detecting empty sub-bands
(spectrum sensing) or busy resources (radar). -/
inductive SensingMode
  | spectrumSensing
  | radar
  deriving DecidableEq

noncomputable section

/-- Total expected utility `U(s, N, K, B, δ)` over a finite index set of resources `ι`, given
remaining exploitation horizon `K - κ`, idle priors `ω`, positive rewards `r`, negative penalties
`ρ`, type-I false-alarm probabilities `α`, and type-II miss probabilities `β`. -/
def totalUtility {ι : Type*} [Fintype ι] (mode : SensingMode) (K κ : ℝ)
    (ω r ρ α β : ι → ℝ) : ℝ :=
  match mode with
  | .spectrumSensing => (K - κ) * ∑ i : ι, (ω i * r i * (1 - α i) + (1 - ω i) * ρ i * β i)
  | .radar => (K - κ) * ∑ i : ι, ((1 - ω i) * (1 - β i) * r i + ω i * α i * ρ i)

/-- Definitional formula for `totalUtility`. -/
theorem totalUtility_def {ι : Type*} [Fintype ι] (mode : SensingMode) (K κ : ℝ)
    (ω r ρ α β : ι → ℝ) :
    totalUtility mode K κ ω r ρ α β =
      match mode with
      | .spectrumSensing => (K - κ) * ∑ i : ι, (ω i * r i * (1 - α i) + (1 - ω i) * ρ i * β i)
      | .radar => (K - κ) * ∑ i : ι, ((1 - ω i) * (1 - β i) * r i + ω i * α i * ρ i) :=
  rfl

/-- Evaluation of `totalUtility` in spectrum sensing mode. -/
@[simp, grind =] theorem totalUtility_spectrumSensing {ι : Type*} [Fintype ι] (K κ : ℝ)
    (ω r ρ α β : ι → ℝ) :
    totalUtility .spectrumSensing K κ ω r ρ α β =
      (K - κ) * ∑ i : ι, (ω i * r i * (1 - α i) + (1 - ω i) * ρ i * β i) :=
  rfl

/-- Evaluation of `totalUtility` in radar mode. -/
@[simp, grind =] theorem totalUtility_radar {ι : Type*} [Fintype ι] (K κ : ℝ)
    (ω r ρ α β : ι → ℝ) :
    totalUtility .radar K κ ω r ρ α β =
      (K - κ) * ∑ i : ι, ((1 - ω i) * (1 - β i) * r i + ω i * α i * ρ i) :=
  rfl

/-- General per-resource expected utility with four outcome payoffs `c00, c01, c10, c11`
corresponding to pairs `(state, decision) ∈ {0, 1} × {0, 1}`, idle probability `ω`, false-alarm
probability `α`, and miss probability `β`. -/
def fourOutcomeUtility (ω c00 c01 c10 c11 α β : ℝ) : ℝ :=
  ω * ((1 - α) * c00 + α * c01) + (1 - ω) * (β * c10 + (1 - β) * c11)

/-- Definitional formula for `fourOutcomeUtility`. -/
theorem fourOutcomeUtility_def (ω c00 c01 c10 c11 α β : ℝ) :
    fourOutcomeUtility ω c00 c01 c10 c11 α β =
      ω * ((1 - α) * c00 + α * c01) + (1 - ω) * (β * c10 + (1 - β) * c11) :=
  rfl

/-- Pointwise evaluation of `fourOutcomeUtility`. -/
@[simp, grind =] theorem fourOutcomeUtility_apply (ω c00 c01 c10 c11 α β : ℝ) :
    fourOutcomeUtility ω c00 c01 c10 c11 α β =
      ω * ((1 - α) * c00 + α * c01) + (1 - ω) * (β * c10 + (1 - β) * c11) :=
  rfl

/-- Reduction of any four-outcome utility to an `(α, β)`-independent baseline plus the spectrum
sensing utility with reward `c00 - c01` and penalty `c10 - c11`. -/
theorem fourOutcomeUtility_ss_reduction (ω c00 c01 c10 c11 α β : ℝ) :
    fourOutcomeUtility ω c00 c01 c10 c11 α β =
      (ω * c01 + (1 - ω) * c11) +
        (ω * (c00 - c01) * (1 - α) + (1 - ω) * (c10 - c11) * β) := by
  rw [fourOutcomeUtility_def]
  ring

/-- Reduction of any four-outcome utility to an `(α, β)`-independent baseline plus the radar
utility with reward `c11 - c10` and penalty `c01 - c00`. -/
theorem fourOutcomeUtility_radar_reduction (ω c00 c01 c10 c11 α β : ℝ) :
    fourOutcomeUtility ω c00 c01 c10 c11 α β =
      (ω * c00 + (1 - ω) * c10) +
        ((1 - ω) * (1 - β) * (c11 - c10) + ω * α * (c01 - c00)) := by
  rw [fourOutcomeUtility_def]
  ring

/-- Uniqueness of the spectrum sensing reduction parameters `(r, ρ, C)` matching a four-outcome
utility on `[0, 1] × [0, 1]` whenever `ω ∉ {0, 1}`. -/
theorem fourOutcomeUtility_ss_unique {ω c00 c01 c10 c11 r ρ C : ℝ} (hω0 : ω ≠ 0) (hω1 : ω ≠ 1)
    (h : ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ β ∈ Set.Icc (0 : ℝ) 1,
      fourOutcomeUtility ω c00 c01 c10 c11 α β = C + (ω * r * (1 - α) + (1 - ω) * ρ * β)) :
    r = c00 - c01 ∧ ρ = c10 - c11 ∧ C = ω * c01 + (1 - ω) * c11 := by
  have h00 := h 0 ⟨le_rfl, zero_le_one⟩ 0 ⟨le_rfl, zero_le_one⟩
  have h10 := h 1 ⟨zero_le_one, le_rfl⟩ 0 ⟨le_rfl, zero_le_one⟩
  have h11 := h 1 ⟨zero_le_one, le_rfl⟩ 1 ⟨zero_le_one, le_rfl⟩
  simp only [fourOutcomeUtility_apply, sub_zero, sub_self, one_mul, zero_mul, add_zero,
    mul_zero, zero_add, mul_one] at h00 h10 h11
  have hC : C = ω * c01 + (1 - ω) * c11 := h10.symm
  have hr : ω * r = ω * (c00 - c01) := by linarith
  have hρ : (1 - ω) * ρ = (1 - ω) * (c10 - c11) := by linarith
  have h1ω : 1 - ω ≠ 0 := sub_ne_zero.mpr hω1.symm
  exact ⟨mul_left_cancel₀ hω0 hr, mul_left_cancel₀ h1ω hρ, hC⟩

/-- Uniqueness of the radar reduction parameters `(r, ρ, C)` matching a four-outcome utility on
`[0, 1] × [0, 1]` whenever `ω ∉ {0, 1}`. -/
theorem fourOutcomeUtility_radar_unique {ω c00 c01 c10 c11 r ρ C : ℝ} (hω0 : ω ≠ 0)
    (hω1 : ω ≠ 1)
    (h : ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ β ∈ Set.Icc (0 : ℝ) 1,
      fourOutcomeUtility ω c00 c01 c10 c11 α β = C + ((1 - ω) * (1 - β) * r + ω * α * ρ)) :
    r = c11 - c10 ∧ ρ = c01 - c00 ∧ C = ω * c00 + (1 - ω) * c10 := by
  have h00 := h 0 ⟨le_rfl, zero_le_one⟩ 0 ⟨le_rfl, zero_le_one⟩
  have h01 := h 0 ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩
  have h11 := h 1 ⟨zero_le_one, le_rfl⟩ 1 ⟨zero_le_one, le_rfl⟩
  simp only [fourOutcomeUtility_apply, sub_zero, sub_self, one_mul, zero_mul, add_zero,
    mul_zero, zero_add, mul_one] at h00 h01 h11
  have hC : C = ω * c00 + (1 - ω) * c10 := h01.symm
  have hr : (1 - ω) * r = (1 - ω) * (c11 - c10) := by linarith
  have hρ : ω * ρ = ω * (c01 - c00) := by linarith
  have h1ω : 1 - ω ≠ 0 := sub_ne_zero.mpr hω1.symm
  exact ⟨mul_left_cancel₀ h1ω hr, mul_left_cancel₀ hω0 hρ, hC⟩

/-! ### No-sensing-no-utility prior bounds -/

/-- Under positive reward `r > 0` and negative penalty `ρ < 0`, the spectrum sensing unsensed
utility `ω * r + (1 - ω) * ρ` is nonpositive whenever `ω ≤ (-ρ) / (-ρ + r)`. -/
theorem ss_unsensed_utility_nonpos_of_le {ω r ρ : ℝ} (hr : 0 < r) (hρ : ρ < 0)
    (hω : ω ≤ (-ρ) / (-ρ + r)) : ω * r + (1 - ω) * ρ ≤ 0 := by
  have hden : 0 < -ρ + r := by linarith
  have hmul : ω * (-ρ + r) ≤ -ρ := (le_div_iff₀ hden).mp hω
  linarith

/-- Under positive reward `r > 0` and negative penalty `ρ < 0`, the spectrum sensing unsensed
utility `ω * r + (1 - ω) * ρ` is strictly negative whenever `ω < (-ρ) / (-ρ + r)`. -/
theorem ss_unsensed_utility_lt {ω r ρ : ℝ} (hr : 0 < r) (hρ : ρ < 0)
    (hω : ω < (-ρ) / (-ρ + r)) : ω * r + (1 - ω) * ρ < 0 := by
  have hden : 0 < -ρ + r := by linarith
  have hmul : ω * (-ρ + r) < -ρ := (lt_div_iff₀ hden).mp hω
  linarith

/-- Under positive reward `r > 0` and negative penalty `ρ < 0`, the radar unsensed utility
`(1 - ω) * r + ω * ρ` is nonpositive whenever `r / (-ρ + r) ≤ ω`. -/
theorem radar_unsensed_utility_nonpos_of_ge {ω r ρ : ℝ} (hr : 0 < r) (hρ : ρ < 0)
    (hω : r / (-ρ + r) ≤ ω) : (1 - ω) * r + ω * ρ ≤ 0 := by
  have hden : 0 < -ρ + r := by linarith
  have hmul : r ≤ ω * (-ρ + r) := (div_le_iff₀ hden).mp hω
  linarith

/-- Under positive reward `r > 0` and negative penalty `ρ < 0`, the radar unsensed utility
`(1 - ω) * r + ω * ρ` is strictly negative whenever `r / (-ρ + r) < ω`. -/
theorem radar_unsensed_utility_lt {ω r ρ : ℝ} (hr : 0 < r) (hρ : ρ < 0)
    (hω : r / (-ρ + r) < ω) : (1 - ω) * r + ω * ρ < 0 := by
  have hden : 0 < -ρ + r := by linarith
  have hmul : r < ω * (-ρ + r) := (div_lt_iff₀ hden).mp hω
  linarith

/-! ### Generalized likelihood ratio test and direct inspection thresholds -/

/-- Constrained maximum-likelihood scale estimator `max y θmin` over `θ ≥ θmin` for an
exponential observation `y`. -/
def glrtScaleStar (y θmin : ℝ) : ℝ := max y θmin

/-- Definitional formula for `glrtScaleStar`. -/
theorem glrtScaleStar_def (y θmin : ℝ) : glrtScaleStar y θmin = max y θmin := rfl

/-- Pointwise evaluation of `glrtScaleStar`. -/
@[simp, grind =] theorem glrtScaleStar_apply (y θmin : ℝ) :
    glrtScaleStar y θmin = max y θmin := rfl

private lemma exponentialPDFReal_eq_of_nonneg {r x : ℝ} (hr : 0 < r) (hx : 0 ≤ x) :
    exponentialPDFReal r x = r * Real.exp (-(r * x)) := by
  have h1 : ENNReal.ofReal (exponentialPDFReal r x) =
      ENNReal.ofReal (r * Real.exp (-(r * x))) := by
    calc
      ENNReal.ofReal (exponentialPDFReal r x) = exponentialPDF r x := rfl
      _ = ENNReal.ofReal (r * Real.exp (-(r * x))) := exponentialPDF_of_nonneg hx
  exact (ENNReal.ofReal_eq_ofReal_iff (exponentialPDFReal_nonneg hr x)
    (mul_nonneg hr.le (Real.exp_nonneg _))).mp h1

/-- For `0 < θmin` and `0 < y`, the exponential density `θ ↦ exponentialPDFReal θ⁻¹ y` attains its
constrained maximum over `Set.Ici θmin` at `glrtScaleStar y θmin = max y θmin`. -/
theorem isGreatest_exponentialPDFReal_glrtScaleStar {θmin y : ℝ} (hθ : 0 < θmin) (hy : 0 < y) :
    IsGreatest ((fun θ ↦ exponentialPDFReal θ⁻¹ y) '' Set.Ici θmin)
      (exponentialPDFReal (glrtScaleStar y θmin)⁻¹ y) := by
  refine ⟨⟨glrtScaleStar y θmin, le_max_right y θmin, rfl⟩, ?_⟩
  rintro _ ⟨θ, hθmem, rfl⟩
  have hθ_pos : 0 < θ := lt_of_lt_of_le hθ hθmem
  have hstar_pos : 0 < glrtScaleStar y θmin := lt_of_lt_of_le hθ (le_max_right y θmin)
  dsimp only
  rw [exponentialPDFReal_eq_of_nonneg (inv_pos.mpr hθ_pos) hy.le,
    exponentialPDFReal_eq_of_nonneg (inv_pos.mpr hstar_pos) hy.le]
  rcases le_or_gt θmin y with hymin | hymin
  · have hstar : glrtScaleStar y θmin = y := max_eq_left hymin
    rw [hstar, inv_mul_cancel₀ hy.ne']
    have hexp : y * θ⁻¹ ≤ Real.exp (y * θ⁻¹ - 1) := by
      linarith [Real.add_one_le_exp (y * θ⁻¹ - 1)]
    have hmul : y⁻¹ * Real.exp (-(θ⁻¹ * y)) * (y * θ⁻¹) ≤
        y⁻¹ * Real.exp (-(θ⁻¹ * y)) * Real.exp (y * θ⁻¹ - 1) :=
      mul_le_mul_of_nonneg_left hexp (by positivity)
    have hleft : y⁻¹ * Real.exp (-(θ⁻¹ * y)) * (y * θ⁻¹) = θ⁻¹ * Real.exp (-(θ⁻¹ * y)) := by
      field_simp [hy.ne', hθ_pos.ne']
    have hright : y⁻¹ * Real.exp (-(θ⁻¹ * y)) * Real.exp (y * θ⁻¹ - 1) = y⁻¹ * Real.exp (-1) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    linarith [hleft, hright]
  · have hstar : glrtScaleStar y θmin = θmin := max_eq_right hymin.le
    rw [hstar]
    set r := θ⁻¹
    set rStar := θmin⁻¹
    have hr_pos : 0 < r := inv_pos.mpr hθ_pos
    have hrStar_pos : 0 < rStar := inv_pos.mpr hθ
    have hrr : r ≤ rStar := (inv_le_inv₀ hθ_pos hθ).mpr hθmem
    have hyrStar : y * rStar ≤ 1 := by
      have : y ≤ θmin := hymin.le
      calc
        y * rStar = y / θmin := div_eq_mul_inv y θmin
        _ ≤ θmin / θmin := div_le_div_of_nonneg_right this hθ.le
        _ = 1 := div_self hθ.ne'
    have hexp_base : r / rStar ≤ Real.exp (r / rStar - 1) := by
      linarith [Real.add_one_le_exp (r / rStar - 1)]
    have hexp_inv : Real.exp (1 - r / rStar) ≤ rStar / r := by
      have hpos1 : 0 < r / rStar := div_pos hr_pos hrStar_pos
      have hrec := (inv_le_inv₀ (Real.exp_pos (r / rStar - 1)) hpos1).mpr hexp_base
      rwa [← Real.exp_neg, neg_sub, inv_div] at hrec
    have hybound : y * (rStar - r) ≤ 1 - r / rStar := by
      have hdiff : 0 ≤ rStar - r := sub_nonneg.mpr hrr
      calc
        y * (rStar - r) = (y * rStar) * (1 - r / rStar) := by
          field_simp [hrStar_pos.ne']
        _ ≤ 1 * (1 - r / rStar) := by
          refine mul_le_mul_of_nonneg_right hyrStar ?_
          rw [sub_nonneg, div_le_one hrStar_pos]
          exact hrr
        _ = 1 - r / rStar := one_mul _
    have hpow : Real.exp (y * (rStar - r)) ≤ rStar / r :=
      (Real.exp_le_exp.mpr hybound).trans hexp_inv
    have hmul := mul_le_mul_of_nonneg_left hpow
      (mul_nonneg hr_pos.le (Real.exp_pos (-(rStar * y))).le)
    have hleft : r * Real.exp (-(rStar * y)) * Real.exp (y * (rStar - r)) =
        r * Real.exp (-(r * y)) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    have hright : r * Real.exp (-(rStar * y)) * (rStar / r) = rStar * Real.exp (-(rStar * y)) := by
      field_simp [hr_pos.ne']
    linarith [hleft, hright]

/-- Optimal Bayes likelihood-ratio threshold `γ_i` for the binary hypothesis test in spectrum
sensing and radar modes. -/
def thresholdGamma (mode : SensingMode) (ω r ρ : ℝ) : ℝ :=
  match mode with
  | .spectrumSensing => r * ω / (|ρ| * (1 - ω))
  | .radar => |ρ| * ω / (r * (1 - ω))

/-- Definitional formula for `thresholdGamma`. -/
theorem thresholdGamma_def (mode : SensingMode) (ω r ρ : ℝ) :
    thresholdGamma mode ω r ρ =
      match mode with
      | .spectrumSensing => r * ω / (|ρ| * (1 - ω))
      | .radar => |ρ| * ω / (r * (1 - ω)) :=
  rfl

/-- Evaluation of `thresholdGamma` in spectrum sensing mode. -/
@[simp, grind =] theorem thresholdGamma_spectrumSensing (ω r ρ : ℝ) :
    thresholdGamma .spectrumSensing ω r ρ = r * ω / (|ρ| * (1 - ω)) :=
  rfl

/-- Evaluation of `thresholdGamma` in radar mode. -/
@[simp, grind =] theorem thresholdGamma_radar (ω r ρ : ℝ) :
    thresholdGamma .radar ω r ρ = |ρ| * ω / (r * (1 - ω)) :=
  rfl

/-- For every `τ > 1`, `1 < τ⁻¹ * Real.exp (τ - 1)`. -/
theorem one_lt_inv_mul_exp_sub_one {τ : ℝ} (hτ : 1 < τ) : 1 < τ⁻¹ * Real.exp (τ - 1) := by
  have hτpos : 0 < τ := zero_lt_one.trans hτ
  have hexp : τ < Real.exp (τ - 1) := by
    have h := Real.add_one_lt_exp (sub_ne_zero.mpr hτ.ne')
    linarith
  calc
    1 = τ⁻¹ * τ := (inv_mul_cancel₀ hτpos.ne').symm
    _ < τ⁻¹ * Real.exp (τ - 1) := mul_lt_mul_of_pos_left hexp (inv_pos.mpr hτpos)

/-- Under the repaired spectrum sensing assumption `ω < (-ρ) / (-ρ + r)` with `0 < r` and
`ρ < 0`, the spectrum sensing threshold satisfies `thresholdGamma < 1`. -/
theorem thresholdGamma_ss_lt_one_of_assumption1 {ω r ρ : ℝ} (hr : 0 < r) (hρ : ρ < 0)
    (hω : ω < (-ρ) / (-ρ + r)) :
    thresholdGamma .spectrumSensing ω r ρ < 1 := by
  have hden : 0 < -ρ + r := by linarith
  have hmul : ω * (-ρ + r) < -ρ := (lt_div_iff₀ hden).mp hω
  have hlt1 : ω < 1 := by
    have hfrac : (-ρ) / (-ρ + r) < 1 := (div_lt_one hden).mpr (by linarith)
    exact hω.trans hfrac
  have h1ω : 0 < 1 - ω := sub_pos.mpr hlt1
  have habs : |ρ| = -ρ := abs_of_neg hρ
  rw [thresholdGamma_spectrumSensing, habs]
  have hprod : 0 < (-ρ) * (1 - ω) := mul_pos (neg_pos.mpr hρ) h1ω
  rw [div_lt_one hprod]
  linarith

/-- Nonnegativity of `thresholdGamma` in spectrum sensing mode under standard parameters. -/
theorem thresholdGamma_ss_nonneg {ω r ρ : ℝ} (hr : 0 < r) (hρ : ρ < 0) (hω0 : 0 ≤ ω)
    (hω1 : ω < 1) : 0 ≤ thresholdGamma .spectrumSensing ω r ρ := by
  rw [thresholdGamma_spectrumSensing, abs_of_neg hρ]
  have h1ω : 0 < 1 - ω := sub_pos.mpr hω1
  have hnegρ : 0 < -ρ := neg_pos.mpr hρ
  positivity

/-- Under the repaired spectrum sensing no-sensing-no-utility condition
`0 ≤ ω < (-ρ) / (-ρ + r)`, `thresholdGamma .spectrumSensing ω r ρ` lies in `[0, 1)`. -/
theorem thresholdGamma_ss_mem_Ico_of_assumption1 {ω r ρ : ℝ} (hr : 0 < r) (hρ : ρ < 0)
    (hω0 : 0 ≤ ω) (hω : ω < (-ρ) / (-ρ + r)) :
    thresholdGamma .spectrumSensing ω r ρ ∈ Set.Ico 0 1 := by
  have hden : 0 < -ρ + r := by linarith
  have hlt1 : ω < 1 := hω.trans ((div_lt_one hden).mpr (by linarith))
  exact ⟨thresholdGamma_ss_nonneg hr hρ hω0 hlt1,
    thresholdGamma_ss_lt_one_of_assumption1 hr hρ hω⟩

/-- Under the repaired spectrum sensing no-sensing-no-utility condition and `1 < τ`,
`thresholdGamma .spectrumSensing ω r ρ` lies below `τ⁻¹ * Real.exp (τ - 1)`. -/
theorem thresholdGamma_ss_lt_inv_mul_exp {ω r ρ τ : ℝ} (hr : 0 < r) (hρ : ρ < 0)
    (hω : ω < (-ρ) / (-ρ + r)) (hτ : 1 < τ) :
    thresholdGamma .spectrumSensing ω r ρ < τ⁻¹ * Real.exp (τ - 1) :=
  (thresholdGamma_ss_lt_one_of_assumption1 hr hρ hω).trans (one_lt_inv_mul_exp_sub_one hτ)

/-- Under the radar assumption `r / (-ρ + r) < ω < 1` with `0 < r` and `ρ < 0`, the radar
threshold satisfies `1 < thresholdGamma .radar ω r ρ`. -/
theorem one_lt_thresholdGamma_radar_of_assumption1 {ω r ρ : ℝ} (hr : 0 < r) (hρ : ρ < 0)
    (hω : r / (-ρ + r) < ω) (hω1 : ω < 1) :
    1 < thresholdGamma .radar ω r ρ := by
  have hden : 0 < -ρ + r := by linarith
  have hmul : r < ω * (-ρ + r) := (div_lt_iff₀ hden).mp hω
  have h1ω : 0 < 1 - ω := sub_pos.mpr hω1
  rw [thresholdGamma_radar, abs_of_neg hρ, one_lt_div (mul_pos hr h1ω)]
  linarith

/-- For `0 < θ₀`, `1 < τ`, `θmin = τ * θ₀`, and `0 < γ ≤ τ⁻¹ * Real.exp (τ - 1)`, the GLRT
likelihood ratio test on `0 < y` is equivalent to comparing `y` against the closed-form threshold
`Real.log (γ * τ) / (θ₀⁻¹ - θmin⁻¹)`. -/
theorem glrt_accept_iff_ge_threshold {θ₀ τ θmin γ y : ℝ} (hθ₀ : 0 < θ₀) (hτ : 1 < τ)
    (hθmin : θmin = τ * θ₀) (hγ0 : 0 < γ) (hγ : γ ≤ τ⁻¹ * Real.exp (τ - 1)) (hy : 0 < y) :
    exponentialPDFReal (glrtScaleStar y θmin)⁻¹ y / exponentialPDFReal θ₀⁻¹ y ≥ γ ↔
      Real.log (γ * τ) / (θ₀⁻¹ - θmin⁻¹) ≤ y := by
  have hτ0 : 0 < τ := zero_lt_one.trans hτ
  have hθmin0 : 0 < θmin := hθmin ▸ mul_pos hτ0 hθ₀
  have hstar0 : 0 < glrtScaleStar y θmin := lt_of_lt_of_le hθmin0 (le_max_right y θmin)
  have hdiff0 : 0 < θ₀⁻¹ - θmin⁻¹ := by
    rw [sub_pos, hθmin]
    exact inv_strictAnti₀ hθ₀ (by nlinarith)
  rw [ge_iff_le,
    exponentialPDFReal_eq_of_nonneg (inv_pos.mpr hstar0) hy.le,
    exponentialPDFReal_eq_of_nonneg (inv_pos.mpr hθ₀) hy.le]
  rcases le_or_gt y θmin with hymin | hymin
  · have hstar : glrtScaleStar y θmin = θmin := max_eq_right hymin
    rw [hstar]
    have hratio : θmin⁻¹ * Real.exp (-(θmin⁻¹ * y)) / (θ₀⁻¹ * Real.exp (-(θ₀⁻¹ * y))) =
        τ⁻¹ * Real.exp (y * (θ₀⁻¹ - θmin⁻¹)) := by
      have hdiv : θmin⁻¹ / θ₀⁻¹ = τ⁻¹ := by
        rw [hθmin]
        field_simp [hθ₀.ne', hτ0.ne']
      rw [mul_div_mul_comm, hdiv, ← Real.exp_sub]
      congr 2
      ring
    rw [hratio]
    have h1 : γ ≤ τ⁻¹ * Real.exp (y * (θ₀⁻¹ - θmin⁻¹)) ↔
        γ * τ ≤ Real.exp (y * (θ₀⁻¹ - θmin⁻¹)) := by
      constructor <;> intro h
      · calc
          γ * τ ≤ (τ⁻¹ * Real.exp (y * (θ₀⁻¹ - θmin⁻¹))) * τ :=
            mul_le_mul_of_nonneg_right h hτ0.le
          _ = Real.exp (y * (θ₀⁻¹ - θmin⁻¹)) := by
            field_simp [hτ0.ne']
      · calc
          γ = (γ * τ) * τ⁻¹ := by field_simp [hτ0.ne']
          _ ≤ Real.exp (y * (θ₀⁻¹ - θmin⁻¹)) * τ⁻¹ :=
            mul_le_mul_of_nonneg_right h (inv_pos.mpr hτ0).le
          _ = τ⁻¹ * Real.exp (y * (θ₀⁻¹ - θmin⁻¹)) := mul_comm _ _
    rw [h1, ← Real.log_le_iff_le_exp (mul_pos hγ0 hτ0), div_le_iff₀ hdiff0, mul_comm]
  · have hstar : glrtScaleStar y θmin = y := max_eq_left hymin.le
    rw [hstar]
    have hlog : Real.log (γ * τ) ≤ τ - 1 := by
      rw [Real.log_le_iff_le_exp (mul_pos hγ0 hτ0)]
      calc
        γ * τ ≤ (τ⁻¹ * Real.exp (τ - 1)) * τ := mul_le_mul_of_nonneg_right hγ hτ0.le
        _ = Real.exp (τ - 1) := by field_simp [hτ0.ne']
    have hrhs : Real.log (γ * τ) / (θ₀⁻¹ - θmin⁻¹) ≤ y := by
      rw [div_le_iff₀ hdiff0]
      have hθmin_eq : θmin * (θ₀⁻¹ - θmin⁻¹) = τ - 1 := by
        rw [hθmin]
        field_simp [hθ₀.ne', hτ0.ne']
      have hmul : θmin * (θ₀⁻¹ - θmin⁻¹) ≤ y * (θ₀⁻¹ - θmin⁻¹) :=
        mul_le_mul_of_nonneg_right hymin.le hdiff0.le
      linarith [hlog, hθmin_eq, hmul]
    have hlhs : γ ≤ y⁻¹ * Real.exp (-(y⁻¹ * y)) / (θ₀⁻¹ * Real.exp (-(θ₀⁻¹ * y))) := by
      set u := y / θ₀
      have huτ : τ < u := by
        rw [lt_div_iff₀ hθ₀]
        rwa [← hθmin]
      have hu0 : 0 < u := hτ0.trans huτ
      have hratio : y⁻¹ * Real.exp (-(y⁻¹ * y)) / (θ₀⁻¹ * Real.exp (-(θ₀⁻¹ * y))) =
          u⁻¹ * Real.exp (u - 1) := by
        have hinv : y⁻¹ / θ₀⁻¹ = u⁻¹ := by
          dsimp [u]
          field_simp [hy.ne', hθ₀.ne']
        have hmul_y : y⁻¹ * y = 1 := inv_mul_cancel₀ hy.ne'
        rw [mul_div_mul_comm, hinv, hmul_y, ← Real.exp_sub]
        congr 2
        dsimp [u]
        field_simp [hθ₀.ne']
        ring
      rw [hratio]
      have hstep1 : u / τ ≤ Real.exp ((u - τ) / τ) := by
        have h := Real.add_one_le_exp ((u - τ) / τ)
        have heq : (u - τ) / τ + 1 = u / τ := by
          field_simp [hτ0.ne']
          ring
        rwa [heq] at h
      have hstep2 : Real.exp ((u - τ) / τ) ≤ Real.exp (u - τ) := by
        apply Real.exp_le_exp.mpr
        rw [div_le_iff₀ hτ0]
        nlinarith [sub_pos.mpr huτ, hτ]
      have hstep3 : u / τ ≤ Real.exp (u - τ) := hstep1.trans hstep2
      have hstep4 : τ⁻¹ * Real.exp (τ - 1) ≤ u⁻¹ * Real.exp (u - 1) := by
        have hpos : 0 < u⁻¹ * Real.exp (τ - 1) := by positivity
        have hmul := mul_le_mul_of_nonneg_left hstep3 hpos.le
        have hl : u⁻¹ * Real.exp (τ - 1) * (u / τ) = τ⁻¹ * Real.exp (τ - 1) := by
          field_simp [hu0.ne', hτ0.ne']
        have hr : u⁻¹ * Real.exp (τ - 1) * Real.exp (u - τ) = u⁻¹ * Real.exp (u - 1) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          ring
        linarith [hl, hr]
      exact hγ.trans hstep4
    simp [hlhs, hrhs]

/-! ### Direct inspection error probabilities and exponential-law bridge -/

/-- Closed-form direct inspection type-I (false alarm) probability `min ((γ * τ)^(-τ/(τ-1))) 1`
for likelihood threshold `γ` and minimum SNR ratio `τ = 1 + φmin / n_i`. -/
def alphaDI (γ τ : ℝ) : ℝ := min ((γ * τ) ^ (-(τ / (τ - 1)))) 1

/-- Definitional formula for `alphaDI`. -/
theorem alphaDI_def (γ τ : ℝ) :
    alphaDI γ τ = min ((γ * τ) ^ (-(τ / (τ - 1)))) 1 :=
  rfl

/-- Evaluation of `alphaDI`. -/
@[simp, grind =] theorem alphaDI_apply (γ τ : ℝ) :
    alphaDI γ τ = min ((γ * τ) ^ (-(τ / (τ - 1)))) 1 :=
  rfl

/-- Closed-form direct inspection type-II (miss) probability `1 - (alphaDI γ τ)^(1 / τ₁)` at
true alternative SNR ratio `τ₁ = 1 + φ_i / n_i`. -/
def betaDI (γ τ₁ τ : ℝ) : ℝ := 1 - (alphaDI γ τ) ^ (1 / τ₁)

/-- Definitional formula for `betaDI`. -/
theorem betaDI_def (γ τ₁ τ : ℝ) :
    betaDI γ τ₁ τ = 1 - (alphaDI γ τ) ^ (1 / τ₁) :=
  rfl

/-- Evaluation of `betaDI`. -/
@[grind =] theorem betaDI_apply (γ τ₁ τ : ℝ) :
    betaDI γ τ₁ τ = 1 - (alphaDI γ τ) ^ (1 / τ₁) :=
  rfl

/-- Worst-case direct inspection type-II (miss) probability upper bound
`1 - (alphaDI γ τ)^(1 / τ)` evaluated at the minimum SNR ratio `τ = 1 + φmin / n_i`. -/
def betaMaxDI (γ τ : ℝ) : ℝ := 1 - (alphaDI γ τ) ^ (1 / τ)

/-- Definitional formula for `betaMaxDI`. -/
theorem betaMaxDI_def (γ τ : ℝ) :
    betaMaxDI γ τ = 1 - (alphaDI γ τ) ^ (1 / τ) :=
  rfl

/-- Evaluation of `betaMaxDI`. -/
@[grind =] theorem betaMaxDI_apply (γ τ : ℝ) :
    betaMaxDI γ τ = 1 - (alphaDI γ τ) ^ (1 / τ) :=
  rfl

/-- Positivity of `alphaDI γ τ` whenever `0 < γ` and `0 < τ`. -/
theorem alphaDI_pos {γ τ : ℝ} (hγ : 0 < γ) (hτ : 0 < τ) : 0 < alphaDI γ τ := by
  rw [alphaDI_def]
  exact lt_min (Real.rpow_pos_of_pos (mul_pos hγ hτ) _) zero_lt_one

/-- `alphaDI γ τ` is always at most `1`. -/
theorem alphaDI_le_one (γ τ : ℝ) : alphaDI γ τ ≤ 1 := min_le_right _ _

/-- When `0 < γ`, `1 < τ`, and `γ * τ ≤ 1`, `alphaDI γ τ = 1`. -/
theorem alphaDI_eq_one_of_mul_le_one {γ τ : ℝ} (hγ : 0 < γ) (hτ : 1 < τ) (h : γ * τ ≤ 1) :
    alphaDI γ τ = 1 := by
  have hτ0 : 0 < τ := zero_lt_one.trans hτ
  have hgt : 0 < γ * τ := mul_pos hγ hτ0
  have hinv_ge : 1 ≤ (γ * τ)⁻¹ := one_le_inv₀ hgt |>.mpr h
  have hexp_nonneg : 0 ≤ τ / (τ - 1) := div_nonneg hτ0.le (sub_pos.mpr hτ).le
  have hrpow_ge : 1 ≤ (γ * τ) ^ (-(τ / (τ - 1))) := by
    rw [Real.rpow_neg hgt.le, ← Real.inv_rpow hgt.le]
    exact Real.one_le_rpow hinv_ge hexp_nonneg
  exact min_eq_right hrpow_ge

/-- When `1 < τ` and `1 < γ * τ`, `alphaDI γ τ = (γ * τ) ^ (-(τ / (τ - 1)))`. -/
theorem alphaDI_eq_rpow_of_one_lt_mul {γ τ : ℝ} (hτ : 1 < τ) (h : 1 < γ * τ) :
    alphaDI γ τ = (γ * τ) ^ (-(τ / (τ - 1))) := by
  have hexp_nonpos : -(τ / (τ - 1)) ≤ 0 :=
    neg_nonpos.mpr (div_nonneg (zero_lt_one.trans hτ).le (sub_pos.mpr hτ).le)
  exact min_eq_left (Real.rpow_le_one_of_one_le_of_nonpos h.le hexp_nonpos)

/-- For any exponential rate, the closed and open upper rays `[x, ∞)` and `(x, ∞)` have equal
real measure under `expMeasure r`. -/
theorem expMeasure_real_Ici_eq_Ioi (r x : ℝ) :
    (expMeasure r).real (Set.Ici x) = (expMeasure r).real (Set.Ioi x) := by
  have hIci : Set.Ici x = {x} ∪ Set.Ioi x := by
    ext y
    simp only [Set.mem_Ici, Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioi]
    exact le_iff_eq_or_lt.trans (or_congr eq_comm Iff.rfl)
  have hmeas : (expMeasure r) (Set.Ici x) = (expMeasure r) (Set.Ioi x) := by
    rw [hIci, measure_union (Set.disjoint_singleton_left.mpr (by simp)) measurableSet_Ioi,
      measure_singleton, zero_add]
  rw [measureReal_def, hmeas, ← measureReal_def]

private lemma exp_neg_inv_mul_max_threshold_eq_alphaDI {θ₀ τ γ : ℝ} (hθ₀ : 0 < θ₀) (hτ : 1 < τ)
    (hγ0 : 0 < γ) :
    Real.exp (-(θ₀⁻¹ * max (Real.log (γ * τ) / (θ₀⁻¹ - (τ * θ₀)⁻¹)) 0)) = alphaDI γ τ := by
  have hτ0 : 0 < τ := zero_lt_one.trans hτ
  have hdiff0 : 0 < θ₀⁻¹ - (τ * θ₀)⁻¹ := by
    rw [sub_pos]
    exact inv_strictAnti₀ hθ₀ (by nlinarith)
  set yStar := Real.log (γ * τ) / (θ₀⁻¹ - (τ * θ₀)⁻¹)
  rcases le_or_gt (γ * τ) 1 with hmul | hmul
  · have hy_nonpos : yStar ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos (mul_pos hγ0 hτ0).le hmul) hdiff0.le
    rw [max_eq_right hy_nonpos, mul_zero, neg_zero, Real.exp_zero,
      alphaDI_eq_one_of_mul_le_one hγ0 hτ hmul]
  · have hy_pos : 0 < yStar := div_pos (Real.log_pos hmul) hdiff0
    rw [max_eq_left hy_pos.le, alphaDI_eq_rpow_of_one_lt_mul hτ hmul]
    have hcoeff : θ₀⁻¹ / (θ₀⁻¹ - (τ * θ₀)⁻¹) = τ / (τ - 1) := by
      have hτ1 : τ - 1 ≠ 0 := (sub_pos.mpr hτ).ne'
      field_simp [hθ₀.ne', hτ0.ne', hτ1]
    rw [Real.rpow_def_of_pos (zero_lt_one.trans hmul)]
    congr 1
    calc
      -(θ₀⁻¹ * yStar) = -(θ₀⁻¹ / (θ₀⁻¹ - (τ * θ₀)⁻¹)) * Real.log (γ * τ) := by
        dsimp [yStar]
        ring
      _ = -(τ / (τ - 1)) * Real.log (γ * τ) := by rw [hcoeff]
      _ = Real.log (γ * τ) * -(τ / (τ - 1)) := mul_comm _ _

/-- Exact identification of `alphaDI γ τ` with the exponential-law open tail probability
`(expMeasure θ₀⁻¹).real (Set.Ioi (max y* 0))`. -/
theorem alphaDI_eq_expMeasure_Ioi {θ₀ τ γ : ℝ} (hθ₀ : 0 < θ₀) (hτ : 1 < τ) (hγ0 : 0 < γ) :
    alphaDI γ τ =
      (expMeasure θ₀⁻¹).real (Set.Ioi (max (Real.log (γ * τ) / (θ₀⁻¹ - (τ * θ₀)⁻¹)) 0)) := by
  rw [TauCeti.Probability.measureReal_Ioi_expMeasure (inv_pos.mpr hθ₀),
    ite_eq_left (le_max_right _ 0), exp_neg_inv_mul_max_threshold_eq_alphaDI hθ₀ hτ hγ0]

/-- Exact identification of `alphaDI γ τ` with the exponential-law closed tail probability
`(expMeasure θ₀⁻¹).real (Set.Ici (max y* 0))`. -/
theorem alphaDI_eq_expMeasure_Ici {θ₀ τ γ : ℝ} (hθ₀ : 0 < θ₀) (hτ : 1 < τ) (hγ0 : 0 < γ) :
    alphaDI γ τ =
      (expMeasure θ₀⁻¹).real (Set.Ici (max (Real.log (γ * τ) / (θ₀⁻¹ - (τ * θ₀)⁻¹)) 0)) := by
  rw [expMeasure_real_Ici_eq_Ioi]
  exact alphaDI_eq_expMeasure_Ioi hθ₀ hτ hγ0

/-- Exact identification of `betaDI γ τ₁ τ` with `1 - (expMeasure (τ₁ * θ₀)⁻¹).real
(Set.Ioi (max y* 0))`. -/
theorem betaDI_eq_one_sub_expMeasure_Ioi {θ₀ τ τ₁ γ : ℝ} (hθ₀ : 0 < θ₀) (hτ : 1 < τ)
    (hτ₁ : 0 < τ₁) (hγ0 : 0 < γ) :
    betaDI γ τ₁ τ =
      1 - (expMeasure (τ₁ * θ₀)⁻¹).real
        (Set.Ioi (max (Real.log (γ * τ) / (θ₀⁻¹ - (τ * θ₀)⁻¹)) 0)) := by
  have hr1 : 0 < (τ₁ * θ₀)⁻¹ := inv_pos.mpr (mul_pos hτ₁ hθ₀)
  rw [betaDI_def, TauCeti.Probability.measureReal_Ioi_expMeasure hr1,
    ite_eq_left (le_max_right _ 0)]
  congr 1
  set yStar := Real.log (γ * τ) / (θ₀⁻¹ - (τ * θ₀)⁻¹)
  have halpha := exp_neg_inv_mul_max_threshold_eq_alphaDI hθ₀ hτ hγ0
  rw [← halpha, ← Real.exp_mul]
  congr 1
  have hmul_inv : (τ₁ * θ₀)⁻¹ = (1 / τ₁) * θ₀⁻¹ := by
    field_simp [hτ₁.ne', hθ₀.ne']
  rw [hmul_inv]
  dsimp [yStar]
  ring

/-- Exact identification of `betaDI γ τ₁ τ` with `1 - (expMeasure (τ₁ * θ₀)⁻¹).real
(Set.Ici (max y* 0))`. -/
theorem betaDI_eq_one_sub_expMeasure_Ici {θ₀ τ τ₁ γ : ℝ} (hθ₀ : 0 < θ₀) (hτ : 1 < τ)
    (hτ₁ : 0 < τ₁) (hγ0 : 0 < γ) :
    betaDI γ τ₁ τ =
      1 - (expMeasure (τ₁ * θ₀)⁻¹).real
        (Set.Ici (max (Real.log (γ * τ) / (θ₀⁻¹ - (τ * θ₀)⁻¹)) 0)) := by
  rw [expMeasure_real_Ici_eq_Ioi]
  exact betaDI_eq_one_sub_expMeasure_Ioi hθ₀ hτ hτ₁ hγ0

private lemma glrt_accept_set_measureReal_eq {r θ₀ τ γ : ℝ} (hθ₀ : 0 < θ₀)
    (hτ : 1 < τ) (hγ0 : 0 < γ) (hγ : γ ≤ τ⁻¹ * Real.exp (τ - 1)) :
    (expMeasure r).real
        {y : ℝ | 0 < y ∧
          exponentialPDFReal (glrtScaleStar y (τ * θ₀))⁻¹ y / exponentialPDFReal θ₀⁻¹ y ≥ γ} =
      (expMeasure r).real (Set.Ioi (max (Real.log (γ * τ) / (θ₀⁻¹ - (τ * θ₀)⁻¹)) 0)) := by
  set yStar := Real.log (γ * τ) / (θ₀⁻¹ - (τ * θ₀)⁻¹)
  have hset :
      {y : ℝ | 0 < y ∧
        exponentialPDFReal (glrtScaleStar y (τ * θ₀))⁻¹ y / exponentialPDFReal θ₀⁻¹ y ≥ γ} =
      Set.Ioi 0 ∩ Set.Ici yStar := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ici]
    exact and_congr_right fun hy ↦ glrt_accept_iff_ge_threshold hθ₀ hτ rfl hγ0 hγ hy
  rw [hset]
  rcases le_or_gt yStar 0 with hy0 | hy0
  · have hinter : Set.Ioi (0 : ℝ) ∩ Set.Ici yStar = Set.Ioi 0 := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ici, and_iff_left_iff_imp]
      intro hy
      exact hy0.trans hy.le
    rw [hinter, max_eq_right hy0]
  · have hinter : Set.Ioi (0 : ℝ) ∩ Set.Ici yStar = Set.Ici yStar := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ici, and_iff_right_iff_imp]
      intro hy
      exact hy0.trans_le hy
    rw [hinter, max_eq_left hy0.le, expMeasure_real_Ici_eq_Ioi r yStar]

/-- Exact probability-measure equivalence between `alphaDI γ τ` and the false-alarm probability
of the GLRT acceptance event under the null law `expMeasure θ₀⁻¹`. -/
theorem alphaDI_eq_expMeasure_glrt {θ₀ τ γ : ℝ} (hθ₀ : 0 < θ₀) (hτ : 1 < τ) (hγ0 : 0 < γ)
    (hγ : γ ≤ τ⁻¹ * Real.exp (τ - 1)) :
    alphaDI γ τ =
      (expMeasure θ₀⁻¹).real
        {y : ℝ | 0 < y ∧
          exponentialPDFReal (glrtScaleStar y (τ * θ₀))⁻¹ y / exponentialPDFReal θ₀⁻¹ y ≥ γ} := by
  rw [glrt_accept_set_measureReal_eq hθ₀ hτ hγ0 hγ]
  exact alphaDI_eq_expMeasure_Ioi hθ₀ hτ hγ0

/-- Exact probability-measure equivalence between `betaDI γ τ₁ τ` and the missed-detection
probability of the GLRT acceptance event under the alternative law `expMeasure (τ₁ * θ₀)⁻¹`. -/
theorem betaDI_eq_expMeasure_glrt {θ₀ τ τ₁ γ : ℝ} (hθ₀ : 0 < θ₀) (hτ : 1 < τ) (hτ₁ : 0 < τ₁)
    (hγ0 : 0 < γ) (hγ : γ ≤ τ⁻¹ * Real.exp (τ - 1)) :
    betaDI γ τ₁ τ =
      1 - (expMeasure (τ₁ * θ₀)⁻¹).real
        {y : ℝ | 0 < y ∧
          exponentialPDFReal (glrtScaleStar y (τ * θ₀))⁻¹ y / exponentialPDFReal θ₀⁻¹ y ≥ γ} := by
  rw [glrt_accept_set_measureReal_eq hθ₀ hτ hγ0 hγ]
  exact betaDI_eq_one_sub_expMeasure_Ioi hθ₀ hτ hτ₁ hγ0

/-- Monotonicity of the DI miss probability in the true SNR ratio `τ₁ ≥ τ > 1`:
`betaDI γ τ₁ τ ≤ betaMaxDI γ τ`. -/
theorem betaDI_le_betaMaxDI {γ τ τ₁ : ℝ} (hτ : 1 < τ) (hτ₁ : τ ≤ τ₁) (hγ : 0 < γ) :
    betaDI γ τ₁ τ ≤ betaMaxDI γ τ := by
  have hτ0 : 0 < τ := zero_lt_one.trans hτ
  have hα0 : 0 < alphaDI γ τ := alphaDI_pos hγ hτ0
  have hα1 : alphaDI γ τ ≤ 1 := alphaDI_le_one γ τ
  have hexp : 1 / τ₁ ≤ 1 / τ := one_div_le_one_div_of_le hτ0 hτ₁
  have hrpow : (alphaDI γ τ) ^ (1 / τ) ≤ (alphaDI γ τ) ^ (1 / τ₁) :=
    Real.rpow_le_rpow_of_exponent_ge hα0 hα1 hexp
  rw [betaDI_def, betaMaxDI_def]
  linarith

/-! ### Unit DI utility, set DI utility, submodularity, and greedy maximization -/

/-- Worst-case per-resource expected DI utility `u_i^{DI}` for prior `ω`, positive reward `r`,
negative penalty `ρ`, and minimum SNR ratio `τ = 1 + φmin / n_i`. -/
def unitUtilityDI (mode : SensingMode) (ω r ρ τ : ℝ) : ℝ :=
  let γ := thresholdGamma mode ω r ρ
  match mode with
  | .spectrumSensing => ω * r * (1 - alphaDI γ τ) + (1 - ω) * ρ * betaMaxDI γ τ
  | .radar => (1 - ω) * r * (1 - betaMaxDI γ τ) + ω * ρ * alphaDI γ τ

/-- Definitional formula for `unitUtilityDI`. -/
theorem unitUtilityDI_def (mode : SensingMode) (ω r ρ τ : ℝ) :
    unitUtilityDI mode ω r ρ τ =
      let γ := thresholdGamma mode ω r ρ
      match mode with
      | .spectrumSensing => ω * r * (1 - alphaDI γ τ) + (1 - ω) * ρ * betaMaxDI γ τ
      | .radar => (1 - ω) * r * (1 - betaMaxDI γ τ) + ω * ρ * alphaDI γ τ :=
  rfl

/-- Evaluation of `unitUtilityDI` in spectrum sensing mode. -/
@[grind =] theorem unitUtilityDI_spectrumSensing (ω r ρ τ : ℝ) :
    unitUtilityDI .spectrumSensing ω r ρ τ =
      ω * r * (1 - alphaDI (thresholdGamma .spectrumSensing ω r ρ) τ) +
        (1 - ω) * ρ * betaMaxDI (thresholdGamma .spectrumSensing ω r ρ) τ :=
  rfl

/-- Evaluation of `unitUtilityDI` in radar mode. -/
@[grind =] theorem unitUtilityDI_radar (ω r ρ τ : ℝ) :
    unitUtilityDI .radar ω r ρ τ =
      (1 - ω) * r * (1 - betaMaxDI (thresholdGamma .radar ω r ρ) τ) +
        ω * ρ * alphaDI (thresholdGamma .radar ω r ρ) τ :=
  rfl

/-- Nonnegativity of `unitUtilityDI` in both spectrum sensing and radar modes whenever `0 < r`,
`ρ < 0`, `0 < ω < 1`, and `1 < τ`. -/
theorem unitUtilityDI_nonneg (mode : SensingMode) {ω r ρ τ : ℝ} (hr : 0 < r) (hρ : ρ < 0)
    (hω0 : 0 < ω) (hω1 : ω < 1) (hτ : 1 < τ) :
    0 ≤ unitUtilityDI mode ω r ρ τ := by
  have h1ω : 0 < 1 - ω := sub_pos.mpr hω1
  have habs : |ρ| = -ρ := abs_of_neg hρ
  have hnegρ : 0 < -ρ := neg_pos.mpr hρ
  have hτ0 : 0 < τ := zero_lt_one.trans hτ
  have hτ1 : 0 < τ - 1 := sub_pos.mpr hτ
  cases mode with
  | spectrumSensing =>
    rw [unitUtilityDI_spectrumSensing]
    set γ := thresholdGamma .spectrumSensing ω r ρ
    have hγ0 : 0 < γ := by
      dsimp [γ]
      rw [habs]
      positivity
    have hfact : ω * r * (1 - alphaDI γ τ) + (1 - ω) * ρ * betaMaxDI γ τ =
        (1 - ω) * (-ρ) * (γ * (1 - alphaDI γ τ) - betaMaxDI γ τ) := by
      have hωr : ω * r = (1 - ω) * (-ρ) * γ := by
        dsimp [γ]
        rw [habs]
        have hden : (-ρ) * (1 - ω) ≠ 0 := mul_ne_zero hnegρ.ne' h1ω.ne'
        rw [show (1 - ω) * (-ρ) * (r * ω / ((-ρ) * (1 - ω))) =
            ((-ρ) * (1 - ω)) * (r * ω) / ((-ρ) * (1 - ω)) by ring,
          mul_div_cancel_left₀ _ hden, mul_comm]
      rw [hωr]
      ring
    rw [hfact]
    refine mul_nonneg (mul_nonneg h1ω.le hnegρ.le) ?_
    rcases le_or_gt (γ * τ) 1 with hmul | hmul
    · rw [alphaDI_eq_one_of_mul_le_one hγ0 hτ hmul, betaMaxDI_def,
        alphaDI_eq_one_of_mul_le_one hγ0 hτ hmul, Real.one_rpow]
      norm_num
    · rw [betaMaxDI_def, alphaDI_eq_rpow_of_one_lt_mul hτ hmul]
      have hgt0 : 0 < γ * τ := mul_pos hγ0 hτ0
      have hrpow_tau : ((γ * τ) ^ (-(τ / (τ - 1)))) ^ (1 / τ) = (γ * τ) ^ (-(1 / (τ - 1))) := by
        rw [← Real.rpow_mul hgt0.le]
        congr 1
        field_simp [hτ0.ne', hτ1.ne']
      have hγ_alpha : γ * (γ * τ) ^ (-(τ / (τ - 1))) = τ⁻¹ * (γ * τ) ^ (-(1 / (τ - 1))) := by
        calc
          γ * (γ * τ) ^ (-(τ / (τ - 1))) =
              τ⁻¹ * ((γ * τ) ^ (1 : ℝ) * (γ * τ) ^ (-(τ / (τ - 1)))) := by
            rw [Real.rpow_one]
            field_simp [hτ0.ne']
          _ = τ⁻¹ * (γ * τ) ^ ((1 : ℝ) + -(τ / (τ - 1))) := by
            rw [Real.rpow_add hgt0]
          _ = τ⁻¹ * (γ * τ) ^ (-(1 / (τ - 1))) := by
            congr 2
            field_simp [hτ1.ne']
            ring
      set x := (γ * τ) ^ (-(1 / (τ - 1)))
      have hx0 : 0 ≤ x := Real.rpow_nonneg hgt0.le _
      have hw1 : 0 ≤ 1 / τ := (one_div_pos.mpr hτ0).le
      have hw2 : 0 ≤ (τ - 1) / τ := div_nonneg hτ1.le hτ0.le
      have hws : 1 / τ + (τ - 1) / τ = 1 := by
        field_simp [hτ0.ne']
        ring
      have hamgm := Real.geom_mean_le_arith_mean2_weighted hw1 hw2 hgt0.le hx0 hws
      have hgeom : (γ * τ) ^ (1 / τ) * x ^ ((τ - 1) / τ) = 1 := by
        dsimp [x]
        rw [← Real.rpow_mul hgt0.le, ← Real.rpow_add hgt0]
        have hexp0 : 1 / τ + -(1 / (τ - 1)) * ((τ - 1) / τ) = 0 := by
          field_simp [hτ0.ne', hτ1.ne']
          ring
        rw [hexp0, Real.rpow_zero]
      have harith : 1 / τ * (γ * τ) + (τ - 1) / τ * x = γ + (1 - τ⁻¹) * x := by
        field_simp [hτ0.ne']
      rw [hgeom, harith] at hamgm
      rw [hrpow_tau]
      calc
        0 ≤ γ + (1 - τ⁻¹) * x - 1 := sub_nonneg.mpr hamgm
        _ = γ * (1 - (γ * τ) ^ (-(τ / (τ - 1)))) - (1 - x) := by
          rw [mul_sub, mul_one, hγ_alpha]
          ring
  | radar =>
    rw [unitUtilityDI_radar]
    set γ := thresholdGamma .radar ω r ρ
    have hγ0 : 0 < γ := by
      dsimp [γ]
      rw [habs]
      positivity
    have hfact : (1 - ω) * r * (1 - betaMaxDI γ τ) + ω * ρ * alphaDI γ τ =
        (1 - ω) * r * (1 - betaMaxDI γ τ - γ * alphaDI γ τ) := by
      have hωρ : ω * ρ = -((1 - ω) * r * γ) := by
        dsimp [γ]
        rw [habs]
        have hden : r * (1 - ω) ≠ 0 := mul_ne_zero hr.ne' h1ω.ne'
        rw [show -((1 - ω) * r * ((-ρ) * ω / (r * (1 - ω)))) =
            -((r * (1 - ω)) * ((-ρ) * ω) / (r * (1 - ω))) by ring,
          mul_div_cancel_left₀ _ hden]
        ring
      rw [hωρ]
      ring
    rw [hfact]
    refine mul_nonneg (mul_nonneg h1ω.le hr.le) ?_
    rcases le_or_gt (γ * τ) 1 with hmul | hmul
    · rw [betaMaxDI_def, alphaDI_eq_one_of_mul_le_one hγ0 hτ hmul, Real.one_rpow]
      have hγ1 : γ ≤ 1 := by
        have hγinv : γ ≤ τ⁻¹ := by
          calc
            γ = (γ * τ) * τ⁻¹ := by field_simp [hτ0.ne']
            _ ≤ 1 * τ⁻¹ := mul_le_mul_of_nonneg_right hmul (inv_pos.mpr hτ0).le
            _ = τ⁻¹ := one_mul _
        exact hγinv.trans (inv_le_one_of_one_le₀ hτ.le)
      linarith
    · rw [betaMaxDI_def, alphaDI_eq_rpow_of_one_lt_mul hτ hmul]
      have hgt0 : 0 < γ * τ := mul_pos hγ0 hτ0
      have hrpow_tau : ((γ * τ) ^ (-(τ / (τ - 1)))) ^ (1 / τ) = (γ * τ) ^ (-(1 / (τ - 1))) := by
        rw [← Real.rpow_mul hgt0.le]
        congr 1
        field_simp [hτ0.ne', hτ1.ne']
      have hγ_alpha : γ * (γ * τ) ^ (-(τ / (τ - 1))) = τ⁻¹ * (γ * τ) ^ (-(1 / (τ - 1))) := by
        calc
          γ * (γ * τ) ^ (-(τ / (τ - 1))) =
              τ⁻¹ * ((γ * τ) ^ (1 : ℝ) * (γ * τ) ^ (-(τ / (τ - 1)))) := by
            rw [Real.rpow_one]
            field_simp [hτ0.ne']
          _ = τ⁻¹ * (γ * τ) ^ ((1 : ℝ) + -(τ / (τ - 1))) := by
            rw [Real.rpow_add hgt0]
          _ = τ⁻¹ * (γ * τ) ^ (-(1 / (τ - 1))) := by
            congr 2
            field_simp [hτ1.ne']
            ring
      have h1τ : 0 < 1 - τ⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hτ)
      rw [sub_sub_cancel, hrpow_tau, hγ_alpha]
      have heq : (γ * τ) ^ (-(1 / (τ - 1))) - τ⁻¹ * (γ * τ) ^ (-(1 / (τ - 1))) =
          (1 - τ⁻¹) * (γ * τ) ^ (-(1 / (τ - 1))) := by ring
      rw [heq]
      exact mul_nonneg h1τ.le (Real.rpow_nonneg hgt0.le _)

/-- Direct inspection set utility `U^{DI}(A) = (K - |A|) * ∑ i ∈ A, u i` for time horizon `K`
and per-resource utilities `u`. -/
def diUtility {ι : Type*} (K : ℝ) (u : ι → ℝ) (A : Finset ι) : ℝ :=
  (K - A.card) * ∑ i ∈ A, u i

/-- Definitional formula for `diUtility`. -/
theorem diUtility_def {ι : Type*} (K : ℝ) (u : ι → ℝ) (A : Finset ι) :
    diUtility K u A = (K - A.card) * ∑ i ∈ A, u i :=
  rfl

/-- Pointwise evaluation of `diUtility`. -/
@[simp, grind =] theorem diUtility_apply {ι : Type*} (K : ℝ) (u : ι → ℝ) (A : Finset ι) :
    diUtility K u A = (K - A.card) * ∑ i ∈ A, u i :=
  rfl

/-- Reduction of `totalUtility` to `diUtility` when sensed resources `i ∈ A` use the DI GLRT
rates `alphaDI` / `betaMaxDI` at `thresholdGamma` and unsensed resources `i ∉ A` use the
null-action decision (`α = 1, β = 0` in spectrum sensing; `α = 0, β = 1` in radar). -/
theorem totalUtility_eq_diUtility {ι : Type*} [Fintype ι] [DecidableEq ι]
    (mode : SensingMode) (K : ℝ) (ω r ρ τ : ι → ℝ) (A : Finset ι) :
    let γ : ι → ℝ := fun i ↦ thresholdGamma mode (ω i) (r i) (ρ i)
    let α : ι → ℝ := fun i ↦
      if i ∈ A then alphaDI (γ i) (τ i)
      else match mode with | .spectrumSensing => 1 | .radar => 0
    let β : ι → ℝ := fun i ↦
      if i ∈ A then betaMaxDI (γ i) (τ i)
      else match mode with | .spectrumSensing => 0 | .radar => 1
    totalUtility mode K (A.card : ℝ) ω r ρ α β =
      diUtility K (fun i ↦ unitUtilityDI mode (ω i) (r i) (ρ i) (τ i)) A := by
  dsimp only
  rw [diUtility_apply]
  cases mode with
  | spectrumSensing =>
    rw [totalUtility_spectrumSensing]
    congr 1
    have hterm : ∀ i : ι, (ω i * r i * (1 - if i ∈ A then alphaDI
          (thresholdGamma .spectrumSensing (ω i) (r i) (ρ i)) (τ i) else 1) +
        (1 - ω i) * ρ i * (if i ∈ A then betaMaxDI
          (thresholdGamma .spectrumSensing (ω i) (r i) (ρ i)) (τ i) else 0)) =
        if i ∈ A then unitUtilityDI .spectrumSensing (ω i) (r i) (ρ i) (τ i) else 0 := by
      intro i
      by_cases hi : i ∈ A <;> simp [hi, unitUtilityDI_spectrumSensing]
    simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter]
  | radar =>
    rw [totalUtility_radar]
    congr 1
    have hterm : ∀ i : ι, ((1 - ω i) * (1 - if i ∈ A then betaMaxDI
          (thresholdGamma .radar (ω i) (r i) (ρ i)) (τ i) else 1) * r i +
        ω i * (if i ∈ A then alphaDI
          (thresholdGamma .radar (ω i) (r i) (ρ i)) (τ i) else 0) * ρ i) =
        if i ∈ A then unitUtilityDI .radar (ω i) (r i) (ρ i) (τ i) else 0 := by
      intro i
      by_cases hi : i ∈ A
      · simp only [hi, ↓reduceIte, unitUtilityDI_radar]; ring
      · simp [hi]
    simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter]

/-- Normalization of `diUtility`: the empty sensed set yields zero utility. -/
@[grind =] theorem diUtility_empty {ι : Type*} (K : ℝ) (u : ι → ℝ) :
    diUtility K u ∅ = 0 := by
  simp

/-- Discrete marginal return of adjoining `e ∉ S` under `diUtility K u`. -/
theorem marginalReturn_diUtility_of_notMem {ι : Type*} [DecidableEq ι] (K : ℝ) (u : ι → ℝ)
    {e : ι} {S : Finset ι} (he : e ∉ S) :
    marginalReturn (diUtility K u) e S = (K - S.card - 1) * u e - ∑ i ∈ S, u i := by
  rw [marginalReturn_def, diUtility_apply, diUtility_apply, Finset.card_insert_of_notMem he,
    Finset.sum_insert he, Nat.cast_add, Nat.cast_one]
  ring

/-- Global submodularity of `diUtility K u` whenever all unit utilities are nonnegative. -/
theorem isSubmodular_diUtility {ι : Type*} [DecidableEq ι] (K : ℝ) {u : ι → ℝ}
    (hu : ∀ i, 0 ≤ u i) : TauCeti.IsSubmodular (diUtility K u) := by
  rw [isSubmodular_iff_marginalReturn_antitone]
  intro S T hST e heT
  have heS : e ∉ S := fun he ↦ heT (hST he)
  rw [marginalReturn_diUtility_of_notMem K u heT, marginalReturn_diUtility_of_notMem K u heS]
  have hcard : (S.card : ℝ) ≤ T.card := Nat.cast_le.mpr (Finset.card_le_card hST)
  have hsum : ∑ i ∈ S, u i ≤ ∑ i ∈ T, u i :=
    Finset.sum_le_sum_of_subset_of_nonneg hST fun i _ _ ↦ hu i
  have hmul : (K - T.card - 1) * u e ≤ (K - S.card - 1) * u e :=
    mul_le_mul_of_nonneg_right (by linarith) (hu e)
  linarith

/-- Nonnegativity of `diUtility K u A` when `A.card ≤ K` and unit utilities are nonnegative. -/
theorem diUtility_nonneg {ι : Type*} (K : ℝ) {u : ι → ℝ} {A : Finset ι}
    (hK : (A.card : ℝ) ≤ K) (hu : ∀ i, 0 ≤ u i) : 0 ≤ diUtility K u A := by
  rw [diUtility_apply]
  exact mul_nonneg (sub_nonneg.mpr hK) (Finset.sum_nonneg fun i _ ↦ hu i)

/-- Non-monotonicity witness for `diUtility`: even with strictly positive unit utilities and
`A.card ≤ K` on every subset, `diUtility` need not be monotone. -/
theorem exists_not_monotone_diUtility :
    ∃ (K : ℝ) (u : Fin 2 → ℝ), (∀ i, 0 < u i) ∧
      (∀ A : Finset (Fin 2), (A.card : ℝ) ≤ K) ∧ ¬ Monotone (diUtility K u) := by
  refine ⟨2, fun _ ↦ 1, fun _ ↦ zero_lt_one, fun A ↦ ?_, fun hmono ↦ ?_⟩
  · exact_mod_cast (Finset.card_le_univ A).trans_eq (Fintype.card_fin 2)
  · have hsub : ({0} : Finset (Fin 2)) ⊆ {0, 1} := by decide
    have hle := hmono hsub
    simp [diUtility_apply] at hle

/-- The prefix subset of the first `m` elements of `ι` along an ordering `σ : Fin N ≃ ι`. -/
def sortedPrefix {ι : Type*} {N : ℕ} (σ : Fin N ≃ ι) (m : ℕ) : Finset ι :=
  (Finset.univ.filter fun j : Fin N ↦ (j : ℕ) < m).map σ.toEmbedding

/-- Definitional formula for `sortedPrefix`. -/
theorem sortedPrefix_def {ι : Type*} {N : ℕ} (σ : Fin N ≃ ι) (m : ℕ) :
    sortedPrefix σ m = (Finset.univ.filter fun j : Fin N ↦ (j : ℕ) < m).map σ.toEmbedding :=
  rfl

/-- Evaluation of `sortedPrefix`. -/
@[simp, grind =] theorem sortedPrefix_apply {ι : Type*} {N : ℕ} (σ : Fin N ≃ ι) (m : ℕ) :
    sortedPrefix σ m = (Finset.univ.filter fun j : Fin N ↦ (j : ℕ) < m).map σ.toEmbedding :=
  rfl

/-- The empty prefix `sortedPrefix σ 0` is `∅`. -/
@[grind =] theorem sortedPrefix_zero {ι : Type*} {N : ℕ} (σ : Fin N ≃ ι) :
    sortedPrefix σ 0 = ∅ := by
  ext x
  simp

/-- For `m ≥ N`, `sortedPrefix σ m` covers all of `Finset.univ`. -/
theorem sortedPrefix_of_ge {ι : Type*} [Fintype ι] {N : ℕ} (σ : Fin N ≃ ι) {m : ℕ}
    (hm : N ≤ m) : sortedPrefix σ m = Finset.univ := by
  ext x
  simp only [sortedPrefix_def, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
    Equiv.coe_toEmbedding, true_and, iff_true]
  exact ⟨σ.symm x, (σ.symm x).isLt.trans_le hm, σ.apply_symm_apply x⟩

/-- Cardinality of `sortedPrefix σ m` is `min m N`. -/
theorem sortedPrefix_card {ι : Type*} {N : ℕ} (σ : Fin N ≃ ι) (m : ℕ) :
    (sortedPrefix σ m).card = min m N := by
  rw [sortedPrefix_def, Finset.card_map]
  have hbij : (Finset.univ.filter fun j : Fin N ↦ (j : ℕ) < m).card =
      (Finset.range (min m N)).card := by
    refine Finset.card_bij (fun j _ ↦ (j : ℕ)) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp [Finset.mem_range, hj, j.isLt]
    · intro j₁ _ j₂ _ h
      exact Fin.ext h
    · intro k hk
      simp only [Finset.mem_range, lt_min_iff] at hk
      exact ⟨⟨k, hk.2⟩, by simp [hk.1], rfl⟩
  simpa using hbij

/-- Inserting the `m`-th element along `σ` turns `sortedPrefix σ m` into
`sortedPrefix σ (m + 1)`. -/
theorem sortedPrefix_succ {ι : Type*} [DecidableEq ι] {N : ℕ} (σ : Fin N ≃ ι) {m : ℕ}
    (hm : m < N) :
    sortedPrefix σ (m + 1) = insert (σ ⟨m, hm⟩) (sortedPrefix σ m) := by
  ext x
  simp only [sortedPrefix_def, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
    Equiv.coe_toEmbedding, true_and, Finset.mem_insert]
  constructor
  · rintro ⟨j, hj, rfl⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjlt | hjeq
    · exact Or.inr ⟨j, hjlt, rfl⟩
    · exact Or.inl (congrArg σ (Fin.ext hjeq))
  · rintro (rfl | ⟨j, hj, rfl⟩)
    · exact ⟨⟨m, hm⟩, Nat.lt_succ_self m, rfl⟩
    · exact ⟨j, Nat.lt_succ_of_lt hj, rfl⟩

/-- The `m`-th element `σ ⟨m, hm⟩` is not already in `sortedPrefix σ m`. -/
theorem notMem_sortedPrefix {ι : Type*} {N : ℕ} (σ : Fin N ≃ ι) {m : ℕ} (hm : m < N) :
    σ ⟨m, hm⟩ ∉ sortedPrefix σ m := by
  simp only [sortedPrefix_def, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
    Equiv.coe_toEmbedding, true_and, not_exists, not_and]
  intro j hj hEq
  have hval := congrArg Fin.val (σ.injective hEq)
  exact (Nat.ne_of_lt hj) hval

/-- Along a nonincreasing ordering `σ : Fin N ≃ ι` of `u`, the prefix of size `A.card`
maximizes `∑ i ∈ A, u i` among all sets of cardinality `A.card`. -/
theorem sum_le_sum_sortedPrefix {ι : Type*} {N : ℕ} (σ : Fin N ≃ ι)
    {u : ι → ℝ} (hσ : Antitone (u ∘ σ)) (A : Finset ι) :
    ∑ i ∈ A, u i ≤ ∑ i ∈ sortedPrefix σ A.card, u i := by
  classical
  have _ : Fintype ι := Fintype.ofEquiv (Fin N) σ
  let P₀ : Finset (Fin N) := Finset.univ.filter fun j : Fin N ↦ (j : ℕ) < A.card
  let S : Finset (Fin N) := A.map σ.symm.toEmbedding
  have hA : ∑ i ∈ A, u i = ∑ j ∈ S, u (σ j) := by
    dsimp [S]
    rw [Finset.sum_map]
    exact Finset.sum_congr rfl fun i _ ↦ by simp
  have hP : ∑ i ∈ sortedPrefix σ A.card, u i = ∑ j ∈ P₀, u (σ j) := by
    rw [sortedPrefix_def, Finset.sum_map]
    rfl
  rw [hA, hP]
  have hcardA : A.card ≤ N :=
    (Finset.card_le_univ A).trans_eq ((Fintype.card_congr σ.symm).trans (Fintype.card_fin N))
  have hPcard : P₀.card = A.card := by
    have hs := sortedPrefix_card σ A.card
    rw [sortedPrefix_def, Finset.card_map, min_eq_left hcardA] at hs
    exact hs
  have hScard : S.card = A.card := Finset.card_map _
  have hdiff_card : (S \ P₀).card = (P₀ \ S).card := by
    have h1 := Finset.card_sdiff_add_card_inter S P₀
    have h2 := Finset.card_sdiff_add_card_inter P₀ S
    rw [Finset.inter_comm P₀ S] at h2
    linarith [hPcard, hScard]
  have hdiff_sum : ∑ j ∈ S \ P₀, u (σ j) ≤ ∑ j ∈ P₀ \ S, u (σ j) := by
    by_cases hne : (P₀ \ S).Nonempty
    · obtain ⟨j₀, hj₀, hmin⟩ := Finset.exists_min_image (P₀ \ S) (fun j ↦ u (σ j)) hne
      have hle_j₀ : ∀ k ∈ S \ P₀, u (σ k) ≤ u (σ j₀) := by
        intro k hk
        have hkP : k ∉ P₀ := (Finset.mem_sdiff.mp hk).2
        have hjP : j₀ ∈ P₀ := (Finset.mem_sdiff.mp hj₀).1
        simp only [P₀, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hkP hjP
        exact hσ (Fin.mk_le_mk.mpr (hjP.le.trans hkP))
      calc
        ∑ k ∈ S \ P₀, u (σ k) ≤ (S \ P₀).card • u (σ j₀) :=
          Finset.sum_le_card_nsmul _ _ _ hle_j₀
        _ = (P₀ \ S).card • u (σ j₀) := by rw [hdiff_card]
        _ ≤ ∑ j ∈ P₀ \ S, u (σ j) := Finset.card_nsmul_le_sum _ _ _ hmin
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hs : S \ P₀ = ∅ := Finset.card_eq_zero.mp (by rw [hdiff_card, hne, Finset.card_empty])
      rw [hne, hs]
  have hsplitS : ∑ j ∈ S, u (σ j) = ∑ j ∈ S \ P₀, u (σ j) + ∑ j ∈ S ∩ P₀, u (σ j) := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter S P₀), Finset.sdiff_union_inter]
  have hsplitP : ∑ j ∈ P₀, u (σ j) = ∑ j ∈ P₀ \ S, u (σ j) + ∑ j ∈ S ∩ P₀, u (σ j) := by
    rw [Finset.inter_comm S P₀, ← Finset.sum_union (Finset.disjoint_sdiff_inter P₀ S),
      Finset.sdiff_union_inter]
  linarith [hdiff_sum, hsplitS, hsplitP]

/-- Prefix dominance for `diUtility`: along a nonincreasing ordering `σ : Fin N ≃ ι` of `u`,
any feasible set `A` with `A.card ≤ K` has utility bounded by the prefix `sortedPrefix σ A.card`. -/
theorem diUtility_le_sortedPrefix {ι : Type*} {N : ℕ}
    (σ : Fin N ≃ ι) {K : ℝ} {u : ι → ℝ} (hσ : Antitone (u ∘ σ)) {A : Finset ι}
    (hK : (A.card : ℝ) ≤ K) :
    diUtility K u A ≤ diUtility K u (sortedPrefix σ A.card) := by
  have _ : Fintype ι := Fintype.ofEquiv (Fin N) σ
  have hcardA : A.card ≤ N :=
    (Finset.card_le_univ A).trans_eq ((Fintype.card_congr σ.symm).trans (Fintype.card_fin N))
  have hPcard : (sortedPrefix σ A.card).card = A.card := by
    rw [sortedPrefix_card, min_eq_left hcardA]
  rw [diUtility_apply, diUtility_apply, hPcard]
  exact mul_le_mul_of_nonneg_left (sum_le_sum_sortedPrefix σ hσ A) (sub_nonneg.mpr hK)

private lemma diUtility_sortedPrefix_step_antitone {ι : Type*} {N : ℕ}
    (σ : Fin N ≃ ι) {K : ℝ} {u : ι → ℝ} (hu : ∀ i, 0 ≤ u i) (hσ : Antitone (u ∘ σ))
    {m : ℕ} (hmK : (m : ℝ) ≤ K) (hmN : m + 1 < N) :
    diUtility K u (sortedPrefix σ (m + 2)) - diUtility K u (sortedPrefix σ (m + 1)) ≤
      diUtility K u (sortedPrefix σ (m + 1)) - diUtility K u (sortedPrefix σ m) := by
  classical
  have hmN' : m < N := Nat.lt_of_succ_lt hmN
  have h1 : diUtility K u (sortedPrefix σ (m + 2)) - diUtility K u (sortedPrefix σ (m + 1)) =
      (K - (m + 1) - 1) * u (σ ⟨m + 1, hmN⟩) - ∑ i ∈ sortedPrefix σ (m + 1), u i := by
    rw [sortedPrefix_succ σ hmN, ← marginalReturn_def,
      marginalReturn_diUtility_of_notMem K u (notMem_sortedPrefix σ hmN),
      sortedPrefix_card, min_eq_left (Nat.le_of_lt hmN)]
    push_cast
    ring
  have h0 : diUtility K u (sortedPrefix σ (m + 1)) - diUtility K u (sortedPrefix σ m) =
      (K - m - 1) * u (σ ⟨m, hmN'⟩) - ∑ i ∈ sortedPrefix σ m, u i := by
    rw [sortedPrefix_succ σ hmN', ← marginalReturn_def,
      marginalReturn_diUtility_of_notMem K u (notMem_sortedPrefix σ hmN'),
      sortedPrefix_card, min_eq_left (Nat.le_of_lt hmN')]
  have hsum : ∑ i ∈ sortedPrefix σ (m + 1), u i =
      u (σ ⟨m, hmN'⟩) + ∑ i ∈ sortedPrefix σ m, u i := by
    rw [sortedPrefix_succ σ hmN', Finset.sum_insert (notMem_sortedPrefix σ hmN')]
  have hle : u (σ ⟨m + 1, hmN⟩) ≤ u (σ ⟨m, hmN'⟩) := hσ (Fin.mk_le_mk.mpr (Nat.le_succ m))
  have hu1 : 0 ≤ u (σ ⟨m + 1, hmN⟩) := hu _
  have hdiff : (K - m) * (u (σ ⟨m, hmN'⟩) - u (σ ⟨m + 1, hmN⟩)) + 2 * u (σ ⟨m + 1, hmN⟩) ≥ 0 :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr hmK) (sub_nonneg.mpr hle)) (by linarith)
  linarith

private lemma diUtility_sortedPrefix_step_neg_mono {ι : Type*} {N : ℕ}
    (σ : Fin N ≃ ι) {K : ℝ} {u : ι → ℝ} (hu : ∀ i, 0 ≤ u i) (hσ : Antitone (u ∘ σ))
    {m : ℕ} (hmN : m < N)
    (hm_neg : diUtility K u (sortedPrefix σ (m + 1)) < diUtility K u (sortedPrefix σ m)) :
    ∀ k, m ≤ k → k < N →
      diUtility K u (sortedPrefix σ (k + 1)) < diUtility K u (sortedPrefix σ k) := by
  classical
  intro k hmk hkN
  induction k, hmk using Nat.le_induction with
  | base => exact hm_neg
  | succ k hmk ih =>
    have hkN' : k < N := Nat.lt_of_succ_lt hkN
    have ih' := ih hkN'
    rcases le_or_gt (k : ℝ) K with hkK | hkK
    · linarith [diUtility_sortedPrefix_step_antitone σ hu hσ hkK hkN, ih']
    · have hk1N : k + 1 < N := hkN
      have hstep : diUtility K u (sortedPrefix σ (k + 2)) -
          diUtility K u (sortedPrefix σ (k + 1)) =
          (K - (k + 1) - 1) * u (σ ⟨k + 1, hk1N⟩) - ∑ i ∈ sortedPrefix σ (k + 1), u i := by
        rw [sortedPrefix_succ σ hk1N, ← marginalReturn_def,
          marginalReturn_diUtility_of_notMem K u (notMem_sortedPrefix σ hk1N),
          sortedPrefix_card, min_eq_left (Nat.le_of_lt hk1N)]
        push_cast
        ring
      have hsum_pos : 0 < ∑ i ∈ sortedPrefix σ (k + 1), u i := by
        have hm1_le : m + 1 ≤ k + 1 := Nat.succ_le_succ hmk
        have hsub : sortedPrefix σ (m + 1) ⊆ sortedPrefix σ (k + 1) := by
          intro x hx
          simp only [sortedPrefix_def, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
            Equiv.coe_toEmbedding, true_and] at hx ⊢
          rcases hx with ⟨j, hj, rfl⟩
          exact ⟨j, hj.trans_le hm1_le, rfl⟩
        have hm_sum_pos : 0 < ∑ i ∈ sortedPrefix σ (m + 1), u i := by
          by_contra! hle0
          have heq0 : ∑ i ∈ sortedPrefix σ (m + 1), u i = 0 :=
            le_antisymm hle0 (Finset.sum_nonneg fun i _ ↦ hu i)
          have hu_zero : ∀ i ∈ sortedPrefix σ (m + 1), u i = 0 :=
            fun i hi ↦ (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hu j).mp heq0 i hi
          have hmem_m : σ ⟨m, hmN⟩ ∈ sortedPrefix σ (m + 1) := by
            rw [sortedPrefix_succ σ hmN]
            exact Finset.mem_insert_self _ _
          have hum : u (σ ⟨m, hmN⟩) = 0 := hu_zero _ hmem_m
          have hzero_diff : diUtility K u (sortedPrefix σ (m + 1)) -
              diUtility K u (sortedPrefix σ m) = 0 := by
            rw [sortedPrefix_succ σ hmN, ← marginalReturn_def,
              marginalReturn_diUtility_of_notMem K u (notMem_sortedPrefix σ hmN), hum, mul_zero,
              zero_sub]
            have hsubm : sortedPrefix σ m ⊆ sortedPrefix σ (m + 1) := by
              rw [sortedPrefix_succ σ hmN]
              exact Finset.subset_insert _ _
            have hsum_m0 : ∑ i ∈ sortedPrefix σ m, u i = 0 :=
              Finset.sum_eq_zero fun i hi ↦ hu_zero i (hsubm hi)
            rw [hsum_m0, neg_zero]
          linarith
        exact lt_of_lt_of_le hm_sum_pos
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ hu i)
      have hterm_nonpos : (K - (k + 1) - 1) * u (σ ⟨k + 1, hk1N⟩) ≤ 0 := by
        have hcoef : K - (k + 1) - 1 ≤ 0 := by linarith
        exact mul_nonpos_of_nonpos_of_nonneg hcoef (hu _)
      linarith

/-- Existence and discrete-concavity optimality of the greedy stopping index `iStar ≤ N` along a
nonincreasing ordering `σ : Fin N ≃ ι`: prefix utilities are nondecreasing up to `iStar`, strictly
decreasing from `iStar` onward, and `sortedPrefix σ iStar` maximizes `diUtility K u A` over all
subsets `A : Finset ι`. -/
theorem diUtility_sortedPrefix_maximizer {ι : Type*} {N : ℕ}
    (σ : Fin N ≃ ι) (K : ℝ) {u : ι → ℝ} (hu : ∀ i, 0 ≤ u i)
    (hσ : Antitone (u ∘ σ)) :
    ∃ iStar ≤ N,
      (∀ m < iStar,
        diUtility K u (sortedPrefix σ m) ≤ diUtility K u (sortedPrefix σ (m + 1))) ∧
      (∀ m, iStar ≤ m → m < N →
        diUtility K u (sortedPrefix σ (m + 1)) < diUtility K u (sortedPrefix σ m)) ∧
      (∀ A : Finset ι, diUtility K u A ≤ diUtility K u (sortedPrefix σ iStar)) := by
  classical
  have _ : Fintype ι := Fintype.ofEquiv (Fin N) σ
  let decSet : Finset ℕ := (Finset.range N).filter fun m ↦
    diUtility K u (sortedPrefix σ (m + 1)) < diUtility K u (sortedPrefix σ m)
  let iStar : ℕ := if h : decSet.Nonempty then decSet.min' h else N
  have hiStar_le : iStar ≤ N := by
    dsimp [iStar]
    split_ifs with h
    · exact Nat.le_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.min'_mem decSet h)).1)
    · exact le_rfl
  have hmono_pre : ∀ m < iStar,
      diUtility K u (sortedPrefix σ m) ≤ diUtility K u (sortedPrefix σ (m + 1)) := by
    intro m hm
    by_contra! hlt
    have hmN : m < N := hm.trans_le hiStar_le
    have hm_mem : m ∈ decSet := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hmN, hlt⟩
    have hne : decSet.Nonempty := ⟨m, hm_mem⟩
    have hi_eq : iStar = decSet.min' hne := by dsimp [iStar]; split_ifs; rfl
    exact (Nat.not_lt_of_ge (Finset.min'_le decSet m hm_mem)) (hi_eq ▸ hm)
  have hdec_post : ∀ m, iStar ≤ m → m < N →
      diUtility K u (sortedPrefix σ (m + 1)) < diUtility K u (sortedPrefix σ m) := by
    intro m hm hmN
    by_cases hne : decSet.Nonempty
    · have hi_eq : iStar = decSet.min' hne := by dsimp [iStar]; split_ifs; rfl
      have hi_mem := Finset.mem_filter.mp (Finset.min'_mem decSet hne)
      exact diUtility_sortedPrefix_step_neg_mono σ hu hσ
        (Finset.mem_range.mp hi_mem.1) hi_mem.2 m (hi_eq ▸ hm) hmN
    · exact absurd (Nat.lt_of_le_of_lt hm hmN) (Nat.not_lt_of_ge (by simp [iStar, hne]))
  have hprefix_le : ∀ m : ℕ,
      diUtility K u (sortedPrefix σ m) ≤ diUtility K u (sortedPrefix σ iStar) := by
    intro m
    rcases le_or_gt m iStar with hmi | him
    · have aux : ∀ d k : ℕ, k + d ≤ iStar →
          diUtility K u (sortedPrefix σ k) ≤ diUtility K u (sortedPrefix σ (k + d)) := by
        intro d
        induction d with
        | zero => intro k _; simp
        | succ d ih =>
          intro k hkd
          exact (ih k (by omega)).trans (hmono_pre (k + d) (by omega))
      exact (aux (iStar - m) m (by omega)).trans_eq (by rw [Nat.add_sub_cancel' hmi])
    · have hleN : ∀ m' : ℕ, iStar ≤ m' → m' ≤ N →
          diUtility K u (sortedPrefix σ m') ≤ diUtility K u (sortedPrefix σ iStar) := by
        intro m' hm' hm'N
        induction m', hm' using Nat.le_induction with
        | base => exact le_rfl
        | succ k hk ih =>
          have hkN : k < N := hm'N
          exact (hdec_post k hk hkN).le.trans (ih hkN.le)
      rcases le_or_gt m N with hmN | hNm
      · exact hleN m him.le hmN
      · rw [sortedPrefix_of_ge σ hNm.le, ← sortedPrefix_of_ge σ le_rfl]
        exact hleN N hiStar_le le_rfl
  refine ⟨iStar, hiStar_le, hmono_pre, hdec_post, fun A ↦ ?_⟩
  rcases le_or_gt (A.card : ℝ) K with hAK | hKA
  · exact (diUtility_le_sortedPrefix σ hσ hAK).trans (hprefix_le A.card)
  · have hA_nonpos : diUtility K u A ≤ 0 := by
      rw [diUtility_apply]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hKA.le)
        (Finset.sum_nonneg fun i _ ↦ hu i)
    have h0_eq : (0 : ℝ) = diUtility K u (sortedPrefix σ 0) := by simp
    exact hA_nonpos.trans (h0_eq ▸ hprefix_le 0)

/-- Quadratic time-horizon upper bound `diUtility K u A ≤ K ^ 2 * umax / 4` when `0 ≤ umax`
and `0 ≤ u i ≤ umax` for all `i ∈ A`. -/
theorem diUtility_le_sq_div_four {ι : Type*} (K umax : ℝ) {u : ι → ℝ} {A : Finset ι}
    (humax0 : 0 ≤ umax) (hu0 : ∀ i ∈ A, 0 ≤ u i) (humax : ∀ i ∈ A, u i ≤ umax) :
    diUtility K u A ≤ K ^ 2 * umax / 4 := by
  rw [diUtility_apply]
  rcases le_or_gt (A.card : ℝ) K with hAK | hKA
  · have hsum : ∑ i ∈ A, u i ≤ (A.card : ℝ) * umax := by
      calc
        ∑ i ∈ A, u i ≤ ∑ _i ∈ A, umax := Finset.sum_le_sum fun i hi ↦ humax i hi
        _ = (A.card : ℝ) * umax := by simp [nsmul_eq_mul]
    have hmul : (K - A.card) * ∑ i ∈ A, u i ≤ (K - A.card) * ((A.card : ℝ) * umax) :=
      mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hAK)
    have hquad : (K - A.card) * (A.card : ℝ) ≤ K ^ 2 / 4 := by
      have hsq : 0 ≤ (K - 2 * (A.card : ℝ)) ^ 2 := sq_nonneg _
      linarith
    calc
      (K - A.card) * ∑ i ∈ A, u i ≤ (K - A.card) * (A.card : ℝ) * umax := by linarith
      _ ≤ (K ^ 2 / 4) * umax := mul_le_mul_of_nonneg_right hquad humax0
      _ = K ^ 2 * umax / 4 := by ring
  · have hnonpos : (K - A.card) * ∑ i ∈ A, u i ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hKA.le) (Finset.sum_nonneg hu0)
    have hrhs : 0 ≤ K ^ 2 * umax / 4 := by positivity
    exact hnonpos.trans hrhs

/-- Quadratic time-horizon upper bound `diUtility K u A ≤ K ^ 2 * umax / 4` under the feasibility
condition `A.card ≤ K`, `0 ≤ umax`, and `∀ i ∈ A, u i ≤ umax`. -/
theorem diUtility_le_sq_div_four_of_card_le {ι : Type*} (K umax : ℝ) {u : ι → ℝ} {A : Finset ι}
    (hAK : (A.card : ℝ) ≤ K) (humax0 : 0 ≤ umax) (humax : ∀ i ∈ A, u i ≤ umax) :
    diUtility K u A ≤ K ^ 2 * umax / 4 := by
  rw [diUtility_apply]
  have hsum : ∑ i ∈ A, u i ≤ (A.card : ℝ) * umax := by
    calc
      ∑ i ∈ A, u i ≤ ∑ _i ∈ A, umax := Finset.sum_le_sum fun i hi ↦ humax i hi
      _ = (A.card : ℝ) * umax := by simp [nsmul_eq_mul]
  have hmul : (K - A.card) * ∑ i ∈ A, u i ≤ (K - A.card) * ((A.card : ℝ) * umax) :=
    mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hAK)
  have hquad : (K - A.card) * (A.card : ℝ) ≤ K ^ 2 / 4 := by
    have hsq : 0 ≤ (K - 2 * (A.card : ℝ)) ^ 2 := sq_nonneg _
    linarith
  calc
    (K - A.card) * ∑ i ∈ A, u i ≤ (K - A.card) * (A.card : ℝ) * umax := by linarith
    _ ≤ (K ^ 2 / 4) * umax := mul_le_mul_of_nonneg_right hquad humax0
    _ = K ^ 2 * umax / 4 := by ring

/-! ### Non-vacuity witness on genuine DI parameters -/

/-- Joint satisfiability witness verifying that a heterogeneous two-band direct inspection
instance satisfies all standing assumptions (`0 < r_i`, `ρ_i < 0`, `0 < ω_i < 1`, `1 < τ`),
the no-sensing-no-utility bound, the GLRT regime bound `γ_i ≤ τ⁻¹ * exp (τ - 1)`,
nonnegativity of `unitUtilityDI`, submodularity of `diUtility`, and nonnegative optimal greedy
set utility. -/
theorem nonvacuity_di_ss_instance :
    let ω : Fin 2 → ℝ := ![1 / 5, 1 / 4]
    let r : Fin 2 → ℝ := ![1, 1]
    let ρ : Fin 2 → ℝ := ![-2, -2]
    let τ : ℝ := 2
    let u : Fin 2 → ℝ := fun i ↦ unitUtilityDI .spectrumSensing (ω i) (r i) (ρ i) τ
    (∀ i, 0 < r i ∧ ρ i < 0 ∧ 0 < ω i ∧ ω i < (-ρ i) / (-ρ i + r i)) ∧
      (∀ i, thresholdGamma .spectrumSensing (ω i) (r i) (ρ i) ≤ τ⁻¹ * Real.exp (τ - 1)) ∧
      (∀ i, 0 ≤ u i) ∧
      TauCeti.IsSubmodular (diUtility 3 u) ∧
      0 ≤ diUtility 3 u (sortedPrefix (Equiv.refl (Fin 2)) 1) := by
  dsimp only
  refine ⟨fun i ↦ by fin_cases i <;> norm_num, fun i ↦ ?_, fun i ↦ ?_, ?_, ?_⟩
  · fin_cases i
    · exact (thresholdGamma_ss_lt_inv_mul_exp (by norm_num) (by norm_num) (by norm_num)
        (by norm_num : (1 : ℝ) < 2)).le
    · exact (thresholdGamma_ss_lt_inv_mul_exp (by norm_num) (by norm_num) (by norm_num)
        (by norm_num : (1 : ℝ) < 2)).le
  · fin_cases i
    · exact unitUtilityDI_nonneg .spectrumSensing (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num : (1 : ℝ) < 2)
    · exact unitUtilityDI_nonneg .spectrumSensing (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num : (1 : ℝ) < 2)
  · refine isSubmodular_diUtility 3 fun i ↦ ?_
    fin_cases i
    · exact unitUtilityDI_nonneg .spectrumSensing (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num : (1 : ℝ) < 2)
    · exact unitUtilityDI_nonneg .spectrumSensing (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num : (1 : ℝ) < 2)
  · refine diUtility_nonneg 3 ?_ fun i ↦ ?_
    · rw [sortedPrefix_card, min_eq_left (by norm_num)]
      norm_num
    · fin_cases i
      · exact unitUtilityDI_nonneg .spectrumSensing (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num : (1 : ℝ) < 2)
      · exact unitUtilityDI_nonneg .spectrumSensing (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num : (1 : ℝ) < 2)

/-! ### Counterexamples for Section 3 and Section 4.1 discrepancies -/

/-- Under `0 < r` and `ρ < 0`, the literal threshold `ω < ρ / (ρ + r)` omits `|·|` around `ρ`:
at `(r, ρ) = (2, -1)` the threshold evaluates to `-1 < 0` (rejecting valid priors such as `1 / 4`
where unsensed utility is negative, and falling below `ω = 1 / 2`), while at `(r, ρ) = (1, -2)` it
evaluates to `2 > 1` (admitting `ω = 3 / 4 < 2` with positive unsensed utility `1 / 4 > 0`). -/
theorem erratum_eq630_literal_sign :
    ((0 : ℝ) < 2 ∧ (-1 : ℝ) < 0 ∧ (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧
      (-1 : ℝ) / (-1 + 2) = -1 ∧ (-1 : ℝ) / (-1 + 2) < 0 ∧
      ((1 / 4 : ℝ) * 2 + (1 - 1 / 4) * (-1) < 0 ∧ ¬ ((1 / 4 : ℝ) < (-1) / (-1 + 2)))) ∧
    ((0 : ℝ) < 1 ∧ (-2 : ℝ) < 0 ∧ (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧
      (-2 : ℝ) / (-2 + 1) = 2 ∧ (1 : ℝ) < (-2 : ℝ) / (-2 + 1) ∧
      ((3 / 4 : ℝ) < (-2) / (-2 + 1) ∧ 0 < (3 / 4 : ℝ) * 1 + (1 - 3 / 4) * (-2))) := by
  norm_num

/-- In radar mode, the literal formula `min (((|ρ| * (1 - ω)) / (r * ω * (1 + φ / n))) ^
((1 + φ / n) / (φ / n))) 1` uses the spectrum sensing ratio and disagrees with
`alphaDI (thresholdGamma .radar ω r ρ) (1 + φ / n)` on valid parameters satisfying the radar
no-sensing-no-utility bound and the GLRT regime bound `γ ≤ τ⁻¹ * Real.exp (τ - 1)`. -/
theorem erratum_eq637_radar_mismatch :
    let ω : ℝ := 7 / 10
    let r : ℝ := 2
    let ρ : ℝ := -1
    let φ : ℝ := 1
    let n : ℝ := 1
    let τ : ℝ := 1 + φ / n
    (0 < r ∧ ρ < 0 ∧ 0 < ω ∧ ω < 1 ∧ r / (-ρ + r) < ω ∧ 0 < φ ∧ 0 < n ∧
      thresholdGamma .radar ω r ρ ≤ τ⁻¹ * Real.exp (τ - 1)) ∧
    min (((|ρ| * (1 - ω)) / (r * ω * τ)) ^ (τ / (φ / n))) 1 = 9 / 784 ∧
    alphaDI (thresholdGamma .radar ω r ρ) τ = 9 / 49 ∧
    min (((|ρ| * (1 - ω)) / (r * ω * τ)) ^ (τ / (φ / n))) 1 ≠
      alphaDI (thresholdGamma .radar ω r ρ) τ := by
  dsimp only
  have h2 : (1 + (1 : ℝ) / 1) = 2 := by norm_num
  have hγexp : thresholdGamma .radar (7 / 10) 2 (-1) ≤
      (1 + (1 : ℝ) / 1)⁻¹ * Real.exp ((1 + (1 : ℝ) / 1) - 1) := by
    rw [thresholdGamma_radar, h2]
    have hexp : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
    norm_num at hexp ⊢
    linarith
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, hγexp⟩, ?_, ?_, ?_⟩
  · norm_num [abs_of_neg]
  · rw [alphaDI_def, thresholdGamma_radar]
    norm_num [abs_of_neg]
  · rw [alphaDI_def, thresholdGamma_radar]
    norm_num [abs_of_neg]

/-- On valid spectrum sensing parameters `(ω, r, ρ, τ) = (1 / 10, 1, -1, 2)` satisfying the
spectrum sensing no-sensing-no-utility bound and the GLRT regime bound, omitting `[0, 1]` clamping
yields `-7 / 2 < 0` with `|ρ|` and `11 / 2 > 1` with literal signed `ρ`, whereas the true DI miss
probabilities satisfy `betaDI = 0 ≤ 0 = betaMaxDI`. -/
theorem erratum_eq642_unclamped_neg_bound :
    let ω : ℝ := 1 / 10
    let r : ℝ := 1
    let ρ : ℝ := -1
    let τ : ℝ := 2
    let γ : ℝ := thresholdGamma .spectrumSensing ω r ρ
    (0 < r ∧ ρ < 0 ∧ 0 < ω ∧ ω < (-ρ) / (-ρ + r) ∧ 1 < τ ∧
      γ ≤ τ⁻¹ * Real.exp (τ - 1)) ∧
    1 - (|ρ| * (1 - ω) / (r * ω * τ)) ^ (1 / (τ - 1)) = -7 / 2 ∧
    1 - (ρ * (1 - ω) / (r * ω * τ)) ^ (1 / (τ - 1)) = 11 / 2 ∧
    betaDI γ τ τ = 0 ∧
    betaMaxDI γ τ = 0 ∧
    betaDI γ τ τ ≤ betaMaxDI γ τ := by
  dsimp only
  have hγexp : thresholdGamma .spectrumSensing (1 / 10) 1 (-1) ≤
      (2 : ℝ)⁻¹ * Real.exp ((2 : ℝ) - 1) :=
    (thresholdGamma_ss_lt_inv_mul_exp (by norm_num) (by norm_num) (by norm_num)
      (by norm_num : (1 : ℝ) < 2)).le
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, hγexp⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [abs_of_neg]
  · norm_num
  · rw [betaDI_def, alphaDI_def, thresholdGamma_spectrumSensing]
    norm_num [abs_of_neg]
  · rw [betaMaxDI_def, alphaDI_def, thresholdGamma_spectrumSensing]
    norm_num [abs_of_neg]
  · rw [betaDI_def, betaMaxDI_def, alphaDI_def, thresholdGamma_spectrumSensing]

end

end Papers.arxiv_1707_00566

end
