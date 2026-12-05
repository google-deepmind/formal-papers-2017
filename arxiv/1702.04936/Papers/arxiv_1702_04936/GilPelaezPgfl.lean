module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bin Yang, Ming Ding, Guoqiang Mao, Xiaohu
   Ge, "Performance Analysis of Dense Small Cell Networks with Generalized Fading",
   arXiv:1702.04936 (v1), https://arxiv.org/abs/1702.04936. Original paper copyright (c) 2017
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.SineIntegral
public import PaperLib.Probability.PointProcess.KingmanCharacteristic
public import Papers.arxiv_1702_04936.PointProcessDisplacement
public import TauCeti.Probability.PointProcess.Poisson.Independence

import PaperLib.Probability.StochasticGeometry.PalmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Gil–Pelaez Characteristic Function Inversion and PGFL Factorization

Formalizes the Gil–Pelaez characteristic function inversion identity (Appendix Eq. (30)),
atomlessness of real random variables with `L¹` characteristic functions, the probability
generating functional (PGFL) factorization of the conditional characteristic function
`ℱ_{1/SINR}(ω)` for independent non-line-of-sight (NLOS) and line-of-sight (LOS) Poisson point
processes (Appendix Eqs. (31)–(33)), and the fixed-`y` inner `ω`-integral evaluation of
`tierCoverageIntegrand`.

## Main declarations

- `Papers.arxiv_1702_04936.gilPelaezKernel`: the Gil–Pelaez inversion kernel
  `(1 - exp(-i ω b)) / (2 π i ω)` continuously extended at `ω = 0`.
- `Papers.arxiv_1702_04936.intervalIntegral_gilPelaezKernel_mul_cexp`,
  `Papers.arxiv_1702_04936.tendsto_integral_gilPelaezKernel_charFun`,
  `Papers.arxiv_1702_04936.ae_ne_of_integrable_charFun`: exact sine-integral evaluation of the
  symmetric truncated inversion integral, Gil–Pelaez characteristic function inversion theorem
  (Appendix Eq. (30)), and atomlessness under `L¹` characteristic functions.
- `Papers.arxiv_1702_04936.interferenceFunctional`,
  `Papers.arxiv_1702_04936.condCharFunInvSinr`,
  `Papers.arxiv_1702_04936.pgfl_interference_charFun`,
  `Papers.arxiv_1702_04936.condCharFunInvSinr_eq_expectation`: PGFL evaluation of the aggregate
  interference characteristic function and conditional characteristic function of `1 / SINR`
  (Appendix Eqs. (31)–(33)).
- `Papers.arxiv_1702_04936.tierCoverageIntegrand`,
  `Papers.arxiv_1702_04936.tierCoverageIntegrand_eq_product`,
  `Papers.arxiv_1702_04936.integrable_tierCoverageIntegrand_of_integrable_condCharFun`,
  `Papers.arxiv_1702_04936.tierCoverage_inner_eq_prob_mul_density`: Appendix integrand
  factorization and fixed-`y` Gil–Pelaez/PGFL inner `ω`-integral evaluation.

## Source correspondence

- `Draft_ICC2017_v4.tex` (`arXiv:1702.04936v1`):
  - Section III-A, Eqs. (11)–(12): `tierCoverageIntegrand`.
  - Appendix (Eqs. (28)–(34)):
    `gilPelaezKernel`, `intervalIntegral_gilPelaezKernel_mul_cexp`,
    `tendsto_integral_gilPelaezKernel_charFun`, `ae_ne_of_integrable_charFun`,
    `interferenceFunctional`, `condCharFunInvSinr`, `pgfl_interference_charFun`,
    `condCharFunInvSinr_eq_expectation`, `tierCoverageIntegrand_eq_product`,
    `integrable_tierCoverageIntegrand_of_integrable_condCharFun`,
    `tierCoverage_inner_eq_prob_mul_density`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_1702_04936

/-! ### Gil–Pelaez characteristic function inversion (Appendix Eq. (30)) -/

/-- Continuous extension of the Gil–Pelaez inversion kernel
`(1 - exp(-i b ω)) / (2 π i ω)` at `ω = 0`, where it takes the limit `b / (2 π)`. -/
@[expose] def gilPelaezKernel (b ω : ℝ) : ℂ :=
  if ω = 0 then (b : ℂ) / (2 * Real.pi)
  else (1 - Complex.exp (-Complex.I * (b : ℂ) * (ω : ℂ))) / (2 * Real.pi * Complex.I * (ω : ℂ))

/-- Defining equation for `gilPelaezKernel`. -/
theorem gilPelaezKernel_def (b ω : ℝ) :
    gilPelaezKernel b ω =
      if ω = 0 then (b : ℂ) / (2 * Real.pi)
      else (1 - Complex.exp (-Complex.I * (b : ℂ) * (ω : ℂ))) /
        (2 * Real.pi * Complex.I * (ω : ℂ)) :=
  rfl

/-- Sinc-exponential factorization of `gilPelaezKernel` valid for all `b, ω : ℝ`, removing the
removable singularity at `ω = 0`. -/
theorem gilPelaezKernel_eq_sinc (b ω : ℝ) :
    gilPelaezKernel b ω =
      ((b / (2 * Real.pi) * Real.sinc (b * ω / 2) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((b * ω / 2 : ℝ) : ℂ)) := by
  by_cases hω : ω = 0
  · subst hω
    simp [gilPelaezKernel_def]
  · simp only [gilPelaezKernel_def, hω, ↓reduceIte]
    by_cases hb : b = 0
    · subst hb
      simp
    · set θ : ℝ := b * ω / 2
      have hθ : θ ≠ 0 := by
        dsimp [θ]
        positivity [hb, hω]
      have h2θ : (b : ℂ) * (ω : ℂ) = 2 * (θ : ℂ) := by
        dsimp [θ]; push_cast; ring
      have hexp_diff :
          1 - Complex.exp (-Complex.I * (b : ℂ) * (ω : ℂ)) =
            Complex.exp (-Complex.I * (θ : ℂ)) * (2 * Complex.I * (Real.sin θ : ℂ)) := by
        have h1 : -Complex.I * (b : ℂ) * (ω : ℂ) =
            -Complex.I * (θ : ℂ) + -Complex.I * (θ : ℂ) := by
          rw [mul_assoc, h2θ]; ring
        have h0 : (1 : ℂ) =
            Complex.exp (-Complex.I * (θ : ℂ)) * Complex.exp (Complex.I * (θ : ℂ)) := by
          rw [← Complex.exp_add]; simp
        rw [h1, Complex.exp_add]
        conv_lhs => rw [h0]
        rw [← mul_sub]
        congr 1
        have hp := Complex.exp_mul_I (θ : ℂ)
        have hm := Complex.exp_mul_I (-(θ : ℂ))
        rw [Complex.cos_neg, Complex.sin_neg] at hm
        have hp' : Complex.exp (Complex.I * (θ : ℂ)) =
            (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
          simpa [mul_comm] using hp
        have hm' : Complex.exp (-Complex.I * (θ : ℂ)) =
            (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
          simpa [neg_mul, mul_comm, sub_eq_add_neg] using hm
        rw [hp', hm']
        ring
      rw [hexp_diff, Real.sinc_of_ne_zero hθ]
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hωc : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
      have hbc : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb
      push_cast
      dsimp [θ]
      push_cast
      field_simp [hpi, hωc, hbc, Complex.I_ne_zero]

/-- Continuity of `gilPelaezKernel b` on `ℝ`. -/
theorem continuous_gilPelaezKernel (b : ℝ) : Continuous (gilPelaezKernel b) := by
  have heq : gilPelaezKernel b = fun ω ↦
      ((b / (2 * Real.pi) * Real.sinc (b * ω / 2) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((b * ω / 2 : ℝ) : ℂ)) :=
    funext (gilPelaezKernel_eq_sinc b)
  rw [heq]
  fun_prop

/-- Uniform norm bound `‖gilPelaezKernel b ω‖ ≤ |b| / (2 * π)` for all `b, ω : ℝ`. -/
theorem norm_gilPelaezKernel_le (b ω : ℝ) :
    ‖gilPelaezKernel b ω‖ ≤ |b| / (2 * Real.pi) := by
  rw [gilPelaezKernel_eq_sinc, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_div, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  have hexp1 : ‖Complex.exp (-Complex.I * ((b * ω / 2 : ℝ) : ℂ))‖ = 1 := by
    have hre : (-Complex.I * ((b * ω / 2 : ℝ) : ℂ)).re = 0 := by simp
    rw [Complex.norm_exp, hre, Real.exp_zero]
  rw [hexp1, mul_one]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_sinc_le_one _)

private lemma gilPelaezKernel_mul_cexp_re_of_ne_zero {b x ω : ℝ} (hω : ω ≠ 0) :
    (gilPelaezKernel b ω * Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ))).re =
      (Real.sin (ω * x) - Real.sin (ω * (x - b))) / (2 * Real.pi * ω) := by
  simp only [gilPelaezKernel_def, hω, ↓reduceIte]
  have h1 : (1 - Complex.exp (-Complex.I * (b : ℂ) * (ω : ℂ))) *
      Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)) =
      Complex.exp (Complex.I * ((ω * x : ℝ) : ℂ)) -
        Complex.exp (Complex.I * ((ω * (x - b) : ℝ) : ℂ)) := by
    rw [sub_mul, one_mul, ← Complex.exp_add]
    have ha : Complex.I * (ω : ℂ) * (x : ℂ) = Complex.I * ((ω * x : ℝ) : ℂ) := by
      push_cast; ring
    rw [ha]
    congr 2
    push_cast
    ring
  rw [div_mul_eq_mul_div, h1]
  have hp1 : Complex.exp (Complex.I * ((ω * x : ℝ) : ℂ)) =
      (Real.cos (ω * x) : ℂ) + (Real.sin (ω * x) : ℂ) * Complex.I := by
    simpa [mul_comm] using Complex.exp_mul_I ((ω * x : ℝ) : ℂ)
  have hp2 : Complex.exp (Complex.I * ((ω * (x - b) : ℝ) : ℂ)) =
      (Real.cos (ω * (x - b)) : ℂ) + (Real.sin (ω * (x - b)) : ℂ) * Complex.I := by
    simpa [mul_comm] using Complex.exp_mul_I ((ω * (x - b) : ℝ) : ℂ)
  rw [hp1, hp2]
  have hdivI : ∀ z : ℂ, z / (2 * (Real.pi : ℂ) * Complex.I * (ω : ℂ)) =
      (z * (-Complex.I)) / ((2 * Real.pi * ω : ℝ) : ℂ) := by
    intro z
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hωc : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
    push_cast
    field_simp [hpi, hωc, Complex.I_ne_zero]
    rw [Complex.I_sq]
    ring
  rw [hdivI, Complex.div_ofReal_re]
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.neg_re, Complex.neg_im]
  ring

private lemma gilPelaezKernel_mul_cexp_im_of_ne_zero {b x ω : ℝ} (hω : ω ≠ 0) :
    (gilPelaezKernel b ω * Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ))).im =
      -(Real.cos (ω * x) - Real.cos (ω * (x - b))) / (2 * Real.pi * ω) := by
  simp only [gilPelaezKernel_def, hω, ↓reduceIte]
  have h1 : (1 - Complex.exp (-Complex.I * (b : ℂ) * (ω : ℂ))) *
      Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)) =
      Complex.exp (Complex.I * ((ω * x : ℝ) : ℂ)) -
        Complex.exp (Complex.I * ((ω * (x - b) : ℝ) : ℂ)) := by
    rw [sub_mul, one_mul, ← Complex.exp_add]
    have ha : Complex.I * (ω : ℂ) * (x : ℂ) = Complex.I * ((ω * x : ℝ) : ℂ) := by
      push_cast; ring
    rw [ha]
    congr 2
    push_cast
    ring
  rw [div_mul_eq_mul_div, h1]
  have hp1 : Complex.exp (Complex.I * ((ω * x : ℝ) : ℂ)) =
      (Real.cos (ω * x) : ℂ) + (Real.sin (ω * x) : ℂ) * Complex.I := by
    simpa [mul_comm] using Complex.exp_mul_I ((ω * x : ℝ) : ℂ)
  have hp2 : Complex.exp (Complex.I * ((ω * (x - b) : ℝ) : ℂ)) =
      (Real.cos (ω * (x - b)) : ℂ) + (Real.sin (ω * (x - b)) : ℂ) * Complex.I := by
    simpa [mul_comm] using Complex.exp_mul_I ((ω * (x - b) : ℝ) : ℂ)
  rw [hp1, hp2]
  have hdivI : ∀ z : ℂ, z / (2 * (Real.pi : ℂ) * Complex.I * (ω : ℂ)) =
      (z * (-Complex.I)) / ((2 * Real.pi * ω : ℝ) : ℂ) := by
    intro z
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hωc : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
    push_cast
    field_simp [hpi, hωc, Complex.I_ne_zero]
    rw [Complex.I_sq]
    ring
  rw [hdivI, Complex.div_ofReal_im]
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.neg_re, Complex.neg_im]
  ring

private lemma integral_sin_mul_div_zero_to (a R : ℝ) :
    ∫ ω in (0 : ℝ)..R, Real.sin (a * ω) / ω = Real.sineIntegral (a * R) := by
  by_cases hR : R = 0
  · subst hR; simp
  · rw [Real.sineIntegral_eq_integral_unit]
    have h := intervalIntegral.integral_comp_mul_right (a := (0 : ℝ)) (b := 1)
      (fun ω : ℝ ↦ Real.sin (a * ω) / ω) hR
    simp only [zero_mul, one_mul, smul_eq_mul] at h
    have h' : ∫ ω in (0 : ℝ)..R, Real.sin (a * ω) / ω =
        R * ∫ t in (0 : ℝ)..1, Real.sin (a * (t * R)) / (t * R) := by
      rw [h, ← mul_assoc, mul_inv_cancel₀ hR, one_mul]
    rw [h', ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    by_cases ht : t = 0
    · subst ht; simp
    · field_simp [hR, ht]

/-- Exact evaluation of the symmetric truncated Gil–Pelaez inversion integral in terms of
`Real.sineIntegral`:
`∫ ω in (-R)..R, gilPelaezKernel b ω * exp(i ω x) = (Si(x R) - Si((x - b) R)) / π`. -/
theorem intervalIntegral_gilPelaezKernel_mul_cexp (b x R : ℝ) :
    ∫ ω in (-R)..R, gilPelaezKernel b ω * Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)) =
      (((Real.sineIntegral (x * R) - Real.sineIntegral ((x - b) * R)) / Real.pi : ℝ) : ℂ) := by
  let g : ℝ → ℂ := fun ω ↦ gilPelaezKernel b ω * Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ))
  have hg_cont : Continuous g :=
    (continuous_gilPelaezKernel b).mul (by fun_prop)
  have hre_cont : Continuous fun ω ↦ (g ω).re := Complex.continuous_re.comp hg_cont
  have him_cont : Continuous fun ω ↦ (g ω).im := Complex.continuous_im.comp hg_cont
  have hsplit : ∫ ω in (-R)..R, g ω =
      ((∫ ω in (-R)..R, (g ω).re : ℝ) : ℂ) +
        Complex.I * ((∫ ω in (-R)..R, (g ω).im : ℝ) : ℂ) := by
    have hadd := intervalIntegral.integral_add (μ := volume)
      ((Complex.continuous_ofReal.comp hre_cont).intervalIntegrable (-R) R)
      (((Complex.continuous_ofReal.comp him_cont).const_mul Complex.I).intervalIntegrable (-R) R)
    dsimp only [Function.comp_apply] at hadd
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_ofReal] at hadd
    convert hadd using 2
    ext ω
    rw [mul_comm Complex.I, Complex.re_add_im]
  have him_zero : ∫ ω in (-R)..R, (g ω).im = 0 := by
    have hneg : ∫ ω in (-R)..R, (g (-ω)).im = ∫ ω in (-R)..R, (g ω).im := by
      have h := intervalIntegral.integral_comp_neg (a := -R) (b := R) (fun ω ↦ (g ω).im)
      simpa only [neg_neg] using h
    have hae : ∀ᵐ ω ∂volume, ω ∈ uIoc (-R) R → (g (-ω)).im = -(g ω).im := by
      filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with ω hω _
      have hω0 : ω ≠ 0 := by simpa using hω
      rw [gilPelaezKernel_mul_cexp_im_of_ne_zero (neg_ne_zero.mpr hω0),
        gilPelaezKernel_mul_cexp_im_of_ne_zero hω0]
      simp only [neg_mul, Real.cos_neg]
      ring
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_neg] at hneg
    linarith
  have hre_even : ∫ ω in (-R)..R, (g ω).re = 2 * ∫ ω in (0 : ℝ)..R, (g ω).re := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hre_cont.intervalIntegrable (-R) 0) (hre_cont.intervalIntegrable 0 R)]
    have hleft : ∫ ω in (-R)..0, (g ω).re = ∫ ω in (0 : ℝ)..R, (g ω).re := by
      have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := R) (fun ω ↦ (g ω).re)
      simp only [neg_zero] at h
      have hae : ∀ᵐ ω ∂volume, ω ∈ uIoc (0 : ℝ) R → (g (-ω)).re = (g ω).re := by
        filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with ω hω _
        have hω0 : ω ≠ 0 := by simpa using hω
        rw [gilPelaezKernel_mul_cexp_re_of_ne_zero (neg_ne_zero.mpr hω0),
          gilPelaezKernel_mul_cexp_re_of_ne_zero hω0]
        simp only [neg_mul, Real.sin_neg]
        ring
      rw [intervalIntegral.integral_congr_ae hae] at h
      exact h.symm
    linarith
  have hre_half : ∫ ω in (0 : ℝ)..R, (g ω).re =
      (Real.sineIntegral (x * R) - Real.sineIntegral ((x - b) * R)) / (2 * Real.pi) := by
    have hae : ∀ᵐ ω ∂volume, ω ∈ uIoc (0 : ℝ) R →
        (g ω).re = (Real.sin (x * ω) - Real.sin ((x - b) * ω)) / (2 * Real.pi * ω) := by
      filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with ω hω _
      have hω0 : ω ≠ 0 := by simpa using hω
      rw [gilPelaezKernel_mul_cexp_re_of_ne_zero hω0]
      ring_nf
    have hc1 : Continuous (fun ω : ℝ ↦ x * Real.sinc (x * ω)) :=
      continuous_const.mul (Real.continuous_sinc.comp (continuous_const.mul continuous_id))
    have hc2 : Continuous (fun ω : ℝ ↦ (x - b) * Real.sinc ((x - b) * ω)) :=
      continuous_const.mul (Real.continuous_sinc.comp (continuous_const.mul continuous_id))
    have hint1 : IntervalIntegrable (fun ω ↦ Real.sin (x * ω) / ω) volume 0 R := by
      refine (hc1.intervalIntegrable 0 R).congr_ae ?_
      filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with ω hω
      have hω0 : ω ≠ 0 := by simpa using hω
      by_cases hx0 : x = 0
      · subst hx0; simp
      · rw [Real.sinc_of_ne_zero (mul_ne_zero hx0 hω0)]
        field_simp [hx0, hω0]
    have hint2 : IntervalIntegrable (fun ω ↦ Real.sin ((x - b) * ω) / ω) volume 0 R := by
      refine (hc2.intervalIntegrable 0 R).congr_ae ?_
      filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with ω hω
      have hω0 : ω ≠ 0 := by simpa using hω
      by_cases hxb0 : x - b = 0
      · simp [hxb0]
      · rw [Real.sinc_of_ne_zero (mul_ne_zero hxb0 hω0)]
        field_simp [hxb0, hω0]
    rw [intervalIntegral.integral_congr_ae hae]
    have hrew : (fun ω ↦ (Real.sin (x * ω) - Real.sin ((x - b) * ω)) / (2 * Real.pi * ω)) =
        fun ω ↦ (2 * Real.pi)⁻¹ * (Real.sin (x * ω) / ω - Real.sin ((x - b) * ω) / ω) := by
      ext ω; field_simp [Real.pi_ne_zero]
    rw [hrew, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hint1 hint2,
      integral_sin_mul_div_zero_to x R, integral_sin_mul_div_zero_to (x - b) R]
    ring
  rw [hsplit, him_zero, hre_even, hre_half]
  simp only [Complex.ofReal_zero, mul_zero, add_zero]
  congr 1
  field_simp [Real.pi_ne_zero]

/-- **Gil–Pelaez Characteristic Function Inversion Theorem** (Appendix Eq. (30)):
for any positive random variable `X > 0` a.s. with no atom at `b`, the symmetric truncated
Fourier integral of `gilPelaezKernel b ω * 𝔼[exp(i ω X)]` converges as `R → +∞` to
`P.real {u | X u < b}`. -/
theorem tendsto_integral_gilPelaezKernel_charFun {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → ℝ} (hX_meas : Measurable X)
    (b : ℝ) (hX_pos : ∀ᵐ u ∂P, 0 < X u) (hX_ne : ∀ᵐ u ∂P, X u ≠ b) :
    Tendsto
      (fun R : ℝ ↦ ∫ ω in (-R)..R,
        gilPelaezKernel b ω * ∫ u, Complex.exp (Complex.I * (ω : ℂ) * (X u : ℂ)) ∂P)
      atTop (𝓝 ((P.real {u | X u < b} : ℝ) : ℂ)) := by
  have hS_meas : MeasurableSet {u | X u < b} := measurableSet_lt hX_meas measurable_const
  have hfub (R : ℝ) (hR : 0 ≤ R) :
      (∫ ω in (-R)..R,
        gilPelaezKernel b ω * ∫ u, Complex.exp (Complex.I * (ω : ℂ) * (X u : ℂ)) ∂P) =
        ∫ u, (((Real.sineIntegral (X u * R) -
          Real.sineIntegral ((X u - b) * R)) / Real.pi : ℝ) : ℂ) ∂P := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    have hpull : (fun ω : ℝ ↦
        gilPelaezKernel b ω * ∫ u, Complex.exp (Complex.I * (ω : ℂ) * (X u : ℂ)) ∂P) =
        fun ω ↦ ∫ u, gilPelaezKernel b ω * Complex.exp (Complex.I * (ω : ℂ) * (X u : ℂ)) ∂P := by
      ext ω; rw [MeasureTheory.integral_const_mul]
    rw [hpull]
    have hint_prod : Integrable
        (fun p : ℝ × Ω ↦
          gilPelaezKernel b p.1 * Complex.exp (Complex.I * (p.1 : ℂ) * (X p.2 : ℂ)))
        ((volume.restrict (Ioc (-R) R)).prod P) := by
      have hmeas : AEStronglyMeasurable
          (fun p : ℝ × Ω ↦
            gilPelaezKernel b p.1 * Complex.exp (Complex.I * (p.1 : ℂ) * (X p.2 : ℂ)))
          ((volume.restrict (Ioc (-R) R)).prod P) :=
        (((continuous_gilPelaezKernel b).measurable.comp measurable_fst).mul
          (by fun_prop)).aestronglyMeasurable
      have hfin : IsFiniteMeasure ((volume.restrict (Ioc (-R) R)).prod P) := by
        have : Fact (volume (Ioc (-R) R) < ∞) := ⟨measure_Ioc_lt_top⟩
        infer_instance
      refine Integrable.of_bound hmeas (|b| / (2 * Real.pi)) (ae_of_all _ fun p ↦ ?_)
      rw [norm_mul]
      have hexp1 : ‖Complex.exp (Complex.I * (p.1 : ℂ) * (X p.2 : ℂ))‖ = 1 := by
        have hre : (Complex.I * (p.1 : ℂ) * (X p.2 : ℂ)).re = 0 := by simp
        rw [Complex.norm_exp, hre, Real.exp_zero]
      rw [hexp1, mul_one]
      exact norm_gilPelaezKernel_le b p.1
    rw [MeasureTheory.integral_integral_swap hint_prod]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    have h1 := intervalIntegral_gilPelaezKernel_mul_cexp b (X u) R
    rw [intervalIntegral.integral_of_le (by linarith)] at h1
    exact h1
  have hlim : Tendsto
      (fun R : ℝ ↦ ∫ u, (((Real.sineIntegral (X u * R) -
        Real.sineIntegral ((X u - b) * R)) / Real.pi : ℝ) : ℂ) ∂P)
      atTop (𝓝 (∫ u, ({u | X u < b}.indicator (fun _ ↦ (1 : ℂ)) u) ∂P)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ (2 * (Real.pi / 2 + 2)) / Real.pi)
      (Eventually.of_forall fun R ↦ (Complex.continuous_ofReal.measurable.comp
        (((Real.continuous_sineIntegral.measurable.comp (hX_meas.mul measurable_const)).sub
          (Real.continuous_sineIntegral.measurable.comp
            ((hX_meas.sub measurable_const).mul measurable_const))).div
          measurable_const)).aestronglyMeasurable)
      (Eventually.of_forall fun R ↦ ae_of_all _ fun u ↦ ?_)
      (integrable_const _) ?_
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos Real.pi_pos]
      refine div_le_div_of_nonneg_right ?_ Real.pi_pos.le
      calc |Real.sineIntegral (X u * R) - Real.sineIntegral ((X u - b) * R)|
          ≤ |Real.sineIntegral (X u * R)| + |Real.sineIntegral ((X u - b) * R)| := abs_sub _ _
        _ ≤ (Real.pi / 2 + 2) + (Real.pi / 2 + 2) :=
            add_le_add (Real.abs_sineIntegral_le _) (Real.abs_sineIntegral_le _)
        _ = 2 * (Real.pi / 2 + 2) := by ring
    · filter_upwards [hX_pos, hX_ne] with u hu_pos hu_ne
      have htop1 : Tendsto (fun R : ℝ ↦ Real.sineIntegral (X u * R)) atTop (𝓝 (Real.pi / 2)) :=
        Real.tendsto_sineIntegral_atTop.comp (tendsto_id.const_mul_atTop hu_pos)
      by_cases hlt : X u < b
      · have hneg : X u - b < 0 := sub_neg.mpr hlt
        have hbot2 : Tendsto (fun R : ℝ ↦ Real.sineIntegral ((X u - b) * R))
            atTop (𝓝 (-(Real.pi / 2))) :=
          Real.tendsto_sineIntegral_atBot.comp (tendsto_id.const_mul_atTop_of_neg hneg)
        have hdiv : Tendsto
            (fun R : ℝ ↦ (Real.sineIntegral (X u * R) -
              Real.sineIntegral ((X u - b) * R)) / Real.pi)
            atTop (𝓝 1) := by
          have h := (htop1.sub hbot2).div_const Real.pi
          have hval : (Real.pi / 2 - -(Real.pi / 2)) / Real.pi = 1 := by
            field_simp [Real.pi_ne_zero]; ring
          rwa [hval] at h
        have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp hdiv
        simpa only [mem_ofPred_eq, hlt, indicator_of_mem, Complex.ofReal_one,
          Function.comp_def] using hc
      · have hgt : 0 < X u - b := sub_pos.mpr (lt_of_le_of_ne (not_lt.mp hlt) hu_ne.symm)
        have htop2 : Tendsto (fun R : ℝ ↦ Real.sineIntegral ((X u - b) * R))
            atTop (𝓝 (Real.pi / 2)) :=
          Real.tendsto_sineIntegral_atTop.comp (tendsto_id.const_mul_atTop hgt)
        have hdiv : Tendsto
            (fun R : ℝ ↦ (Real.sineIntegral (X u * R) -
              Real.sineIntegral ((X u - b) * R)) / Real.pi)
            atTop (𝓝 0) := by
          have h := (htop1.sub htop2).div_const Real.pi
          have hval : (Real.pi / 2 - Real.pi / 2) / Real.pi = 0 := by ring
          rwa [hval] at h
        have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp hdiv
        simpa only [mem_ofPred_eq, hlt, not_false_eq_true, indicator_of_notMem,
          Complex.ofReal_zero, Function.comp_def] using hc
  have hind_eq : (∫ u, ({u | X u < b}.indicator (fun _ ↦ (1 : ℂ)) u) ∂P) =
      ((P.real {u | X u < b} : ℝ) : ℂ) := by
    rw [integral_indicator_const (1 : ℂ) hS_meas, Complex.real_smul, mul_one]
  rw [hind_eq] at hlim
  exact hlim.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun R hR ↦ (hfub R hR).symm)

/-! ### PGFL evaluation and conditional characteristic function (Appendix Eqs. (31)–(33)) -/

/-- Aggregate interference functional `∫ t, t ^ (-α) ∂N` induced by a 1D point process `N` of
equivalent distances with path-loss exponent `α`. -/
@[expose] def interferenceFunctional (α : ℝ) (N : Measure ℝ) : ℝ :=
  ∫ t, t ^ (-α) ∂N

/-- Defining equation for `interferenceFunctional`. -/
theorem interferenceFunctional_def (α : ℝ) (N : Measure ℝ) :
    interferenceFunctional α N = ∫ t, t ^ (-α) ∂N :=
  rfl

/-- Conditional characteristic function `ℱ_{1/SINR}(ω)` given serving equivalent distance `y`
and stronger serving power (`P^S > P^I`), where `(S, I)` is either `(NL, L)` or `(L, NL)`
(Appendix Eqs. (31)–(33)). -/
@[expose] def condCharFunInvSinr (αS αI : ℝ) (lamS lamI : ℝ → ℝ) (η y ω : ℝ) : ℂ :=
  Complex.exp
    (Complex.I * (ω : ℂ) * ((η * y ^ αS : ℝ) : ℂ) +
      (∫ t in Ioi (y ^ (αS / αI)),
        (Complex.exp (Complex.I * (ω : ℂ) * ((y ^ αS * t ^ (-αI) : ℝ) : ℂ)) - 1) *
          (lamI t : ℂ)) +
      (∫ t in Ioi y,
        (Complex.exp (Complex.I * (ω : ℂ) * (((y / t) ^ αS : ℝ) : ℂ)) - 1) *
          (lamS t : ℂ)))

/-- Defining equation for `condCharFunInvSinr`. -/
theorem condCharFunInvSinr_def (αS αI : ℝ) (lamS lamI : ℝ → ℝ) (η y ω : ℝ) :
    condCharFunInvSinr αS αI lamS lamI η y ω =
      Complex.exp
        (Complex.I * (ω : ℂ) * ((η * y ^ αS : ℝ) : ℂ) +
          (∫ t in Ioi (y ^ (αS / αI)),
            (Complex.exp (Complex.I * (ω : ℂ) * ((y ^ αS * t ^ (-αI) : ℝ) : ℂ)) - 1) *
              (lamI t : ℂ)) +
          (∫ t in Ioi y,
            (Complex.exp (Complex.I * (ω : ℂ) * (((y / t) ^ αS : ℝ) : ℂ)) - 1) *
              (lamS t : ℂ))) :=
  rfl

/-- Probability generating functional (PGFL) evaluation of the scaled interference characteristic
function on `(a, ∞)` for a 1D Poisson random measure `N` with intensity density `lam`
(Appendix Eqs. (32)–(33)). -/
theorem pgfl_interference_charFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure ℝ} {lam : ℝ → ℝ}
    (hN : IsPoissonRandomMeasure P N
      ((volume.restrict (Ioi (0 : ℝ))).withDensity fun t ↦ ENNReal.ofReal (lam t)))
    (hlam_meas : Measurable lam) (hlam_nonneg : ∀ t, 0 ≤ lam t)
    {a c α : ℝ} (ha : 0 ≤ a)
    (hint : IntegrableOn (fun t : ℝ ↦ min |c * t ^ (-α)| 1 * lam t) (Ioi a)) (ω : ℝ) :
    ∫ u, Complex.exp
        (Complex.I * (ω : ℂ) *
          ((c * interferenceFunctional α ((N u).restrict (Ioi a)) : ℝ) : ℂ)) ∂P =
      Complex.exp
        (∫ t in Ioi a,
          (Complex.exp (Complex.I * (ω : ℂ) * ((c * t ^ (-α) : ℝ) : ℂ)) - 1) *
            (lam t : ℂ)) := by
  let Λ : Measure ℝ := (volume.restrict (Ioi (0 : ℝ))).withDensity fun t ↦ ENNReal.ofReal (lam t)
  have hN_res : IsPoissonRandomMeasure P (fun u ↦ (N u).restrict (Ioi a)) (Λ.restrict (Ioi a)) :=
    hN.restrict measurableSet_Ioi
  let f : ℝ → ℝ := fun t ↦ c * t ^ (-α)
  have hf_meas : Measurable f := by fun_prop
  have hΛ_res : Λ.restrict (Ioi a) =
      (volume.restrict (Ioi a)).withDensity (ENNReal.ofReal ∘ lam) := by
    ext s hs
    rw [Measure.restrict_apply hs, withDensity_apply _ (hs.inter measurableSet_Ioi),
      withDensity_apply _ hs, Measure.restrict_restrict (hs.inter measurableSet_Ioi),
      Measure.restrict_restrict hs, inter_assoc, Ioi_inter_Ioi, max_eq_left ha]
    rfl
  have hf_int : Integrable (fun t ↦ min |f t| 1) (Λ.restrict (Ioi a)) := by
    rw [hΛ_res, integrable_withDensity_iff (ENNReal.measurable_ofReal.comp hlam_meas)
      (ae_of_all _ fun _ ↦ by dsimp; exact ENNReal.ofReal_lt_top)]
    refine hint.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    rw [Function.comp_apply, ENNReal.toReal_ofReal (hlam_nonneg t)]
  have hcf := hN_res.charFun_integral_eq hf_meas hf_int ω
  have hlhs :
      (∫ u, Complex.exp (Complex.I * (ω : ℂ) *
        ((c * interferenceFunctional α ((N u).restrict (Ioi a)) : ℝ) : ℂ)) ∂P) =
        ∫ u, Complex.exp (Complex.I * (ω : ℂ) *
          ((∫ t, f t ∂(N u).restrict (Ioi a) : ℝ) : ℂ)) ∂P := by
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    dsimp only
    have hlin : ∫ t, f t ∂(N u).restrict (Ioi a) =
        c * interferenceFunctional α ((N u).restrict (Ioi a)) := by
      dsimp [f, interferenceFunctional]
      exact MeasureTheory.integral_const_mul c _
    rw [hlin]
  rw [hlhs, hcf, hΛ_res,
    integral_withDensity_eq_integral_toReal_smul (ENNReal.measurable_ofReal.comp hlam_meas)
      (ae_of_all _ fun _ ↦ by dsimp; exact ENNReal.ofReal_lt_top)]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [Function.comp_apply, ENNReal.toReal_ofReal (hlam_nonneg t), Complex.real_smul, mul_comm]

/-- Factorization of the conditional characteristic function `ℱ_{1/SINR}(ω)` for two independent
displaced 1D Poisson point processes `N_S` and `N_I` (Appendix Eq. (31)). -/
theorem condCharFunInvSinr_eq_expectation {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {NS NI : Ω → Measure ℝ} {lamS lamI : ℝ → ℝ}
    (hNS : IsPoissonRandomMeasure P NS
      ((volume.restrict (Ioi (0 : ℝ))).withDensity fun t ↦ ENNReal.ofReal (lamS t)))
    (hNI : IsPoissonRandomMeasure P NI
      ((volume.restrict (Ioi (0 : ℝ))).withDensity fun t ↦ ENNReal.ofReal (lamI t)))
    (hindep : IndepFun NS NI P)
    (hlamS_meas : Measurable lamS) (hlamS_nonneg : ∀ t, 0 ≤ lamS t)
    (hlamI_meas : Measurable lamI) (hlamI_nonneg : ∀ t, 0 ≤ lamI t)
    {αS αI η y : ℝ} (hy : 0 < y)
    (hintI : IntegrableOn (fun t : ℝ ↦ min |y ^ αS * t ^ (-αI)| 1 * lamI t)
      (Ioi (y ^ (αS / αI))))
    (hintS : IntegrableOn (fun t : ℝ ↦ min |y ^ αS * t ^ (-αS)| 1 * lamS t) (Ioi y))
    (ω : ℝ) :
    ∫ u, Complex.exp
        (Complex.I * (ω : ℂ) *
          (((interferenceFunctional αI ((NI u).restrict (Ioi (y ^ (αS / αI)))) +
            interferenceFunctional αS ((NS u).restrict (Ioi y)) + η) * y ^ αS : ℝ) : ℂ)) ∂P =
      condCharFunInvSinr αS αI lamS lamI η y ω := by
  let a : ℝ := y ^ (αS / αI)
  have ha : 0 ≤ a := Real.rpow_nonneg hy.le _
  let φI : Measure ℝ → ℂ := fun μ ↦ Complex.exp
    (Complex.I * (ω : ℂ) * ((y ^ αS * interferenceFunctional αI (μ.restrict (Ioi a)) : ℝ) : ℂ))
  let φS : Measure ℝ → ℂ := fun μ ↦ Complex.exp
    (Complex.I * (ω : ℂ) * ((y ^ αS * interferenceFunctional αS (μ.restrict (Ioi y)) : ℝ) : ℂ))
  have hresI_meas : Measurable (fun μ : Measure ℝ ↦ μ.restrict (Ioi a)) :=
    Measure.measurable_of_measurable_coe _ fun s hs ↦ by
      simpa [Measure.restrict_apply hs] using Measure.measurable_coe (hs.inter measurableSet_Ioi)
  have hresS_meas : Measurable (fun μ : Measure ℝ ↦ μ.restrict (Ioi y)) :=
    Measure.measurable_of_measurable_coe _ fun s hs ↦ by
      simpa [Measure.restrict_apply hs] using Measure.measurable_coe (hs.inter measurableSet_Ioi)
  have hφI_meas : Measurable φI := by
    have h1 : Measurable (fun μ : Measure ℝ ↦ interferenceFunctional αI (μ.restrict (Ioi a))) :=
      ((by fun_prop : Measurable fun t : ℝ ↦ t ^ (-αI)).stronglyMeasurable.integral_kernel
        (κ := ⟨fun μ : Measure ℝ ↦ μ.restrict (Ioi a), hresI_meas⟩)).measurable
    fun_prop
  have hφS_meas : Measurable φS := by
    have h1 : Measurable (fun μ : Measure ℝ ↦ interferenceFunctional αS (μ.restrict (Ioi y))) :=
      ((by fun_prop : Measurable fun t : ℝ ↦ t ^ (-αS)).stronglyMeasurable.integral_kernel
        (κ := ⟨fun μ : Measure ℝ ↦ μ.restrict (Ioi y), hresS_meas⟩)).measurable
    fun_prop
  have hindep_φ : IndepFun (φI ∘ NI) (φS ∘ NS) P :=
    hindep.symm.comp hφI_meas hφS_meas
  have hφI_int : Integrable (φI ∘ NI) P := by
    have := hNI.isProbabilityMeasure
    refine Integrable.of_bound (hφI_meas.comp hNI.measurable).aestronglyMeasurable 1
      (ae_of_all _ fun u ↦ ?_)
    have hre : (Complex.I * (ω : ℂ) *
        ((y ^ αS * interferenceFunctional αI ((NI u).restrict (Ioi a)) : ℝ) : ℂ)).re = 0 := by
      simp
    rw [Function.comp_apply, Complex.norm_exp, hre, Real.exp_zero]
  have hφS_int : Integrable (φS ∘ NS) P := by
    have := hNS.isProbabilityMeasure
    refine Integrable.of_bound (hφS_meas.comp hNS.measurable).aestronglyMeasurable 1
      (ae_of_all _ fun u ↦ ?_)
    have hre : (Complex.I * (ω : ℂ) *
        ((y ^ αS * interferenceFunctional αS ((NS u).restrict (Ioi y)) : ℝ) : ℂ)).re = 0 := by
      simp
    rw [Function.comp_apply, Complex.norm_exp, hre, Real.exp_zero]
  have hlhs :
      (∫ u, Complex.exp (Complex.I * (ω : ℂ) *
        (((interferenceFunctional αI ((NI u).restrict (Ioi a)) +
          interferenceFunctional αS ((NS u).restrict (Ioi y)) + η) * y ^ αS : ℝ) : ℂ)) ∂P) =
        Complex.exp (Complex.I * (ω : ℂ) * ((η * y ^ αS : ℝ) : ℂ)) *
          ∫ u, (φI ∘ NI) u * (φS ∘ NS) u ∂P := by
    rw [← MeasureTheory.integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    dsimp [φI, φS, Function.comp_apply]
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hindep_prod := hindep_φ.integral_mul_eq_mul_integral hφI_int.aestronglyMeasurable
    hφS_int.aestronglyMeasurable
  simp only [Pi.mul_apply] at hindep_prod
  rw [hlhs, hindep_prod]
  have hI_eval := pgfl_interference_charFun hNI hlamI_meas hlamI_nonneg ha hintI ω
  have hS_eval := pgfl_interference_charFun hNS hlamS_meas hlamS_nonneg hy.le hintS ω
  dsimp [φI, φS, Function.comp_apply]
  rw [hI_eval, hS_eval]
  unfold condCharFunInvSinr
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  have hcongr_S :
      (∫ t in Ioi y,
        (Complex.exp (Complex.I * (ω : ℂ) * ((y ^ αS * t ^ (-αS) : ℝ) : ℂ)) - 1) * (lamS t : ℂ)) =
      ∫ t in Ioi y,
        (Complex.exp (Complex.I * (ω : ℂ) * (((y / t) ^ αS : ℝ) : ℂ)) - 1) * (lamS t : ℂ) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have ht_pos : 0 < t := lt_trans hy ht
    have hpow : y ^ αS * t ^ (-αS) = (y / t) ^ αS := by
      rw [Real.div_rpow hy.le ht_pos.le, div_eq_mul_inv, Real.rpow_neg ht_pos.le]
    rw [hpow]
  rw [hcongr_S]
  dsimp [a]
  ring

/-! ### Theorem 2: SINR Coverage Probability under Generalized Fading (Eqs. (10)–(12)) -/

/-- Joint integrand in `(y, ω)` appearing in Eqs. (11) and (12) for serving tier `S` and
interfering tier `I` (`(S, I) = (NL, L)` in Eq. (11) and `(S, I) = (L, NL)` in Eq. (12)). -/
@[expose] def tierCoverageIntegrand (αS αI : ℝ) (ΛS ΛI lamS lamI : ℝ → ℝ)
    (η T y ω : ℝ) : ℂ :=
  gilPelaezKernel (1 / T) ω * (lamS y : ℂ) *
    Complex.exp
      (-((ΛI (y ^ (αS / αI)) + ΛS y : ℝ) : ℂ) +
        Complex.I * (ω : ℂ) * ((η * y ^ αS : ℝ) : ℂ) +
        (∫ t in Ioi (y ^ (αS / αI)),
          (Complex.exp (Complex.I * (ω : ℂ) * ((y ^ αS * t ^ (-αI) : ℝ) : ℂ)) - 1) *
            (lamI t : ℂ)) +
        (∫ t in Ioi y,
          (Complex.exp (Complex.I * (ω : ℂ) * (((y / t) ^ αS : ℝ) : ℂ)) - 1) *
            (lamS t : ℂ)))

/-- Defining equation for `tierCoverageIntegrand`. -/
theorem tierCoverageIntegrand_def (αS αI : ℝ) (ΛS ΛI lamS lamI : ℝ → ℝ) (η T y ω : ℝ) :
    tierCoverageIntegrand αS αI ΛS ΛI lamS lamI η T y ω =
      gilPelaezKernel (1 / T) ω * (lamS y : ℂ) *
        Complex.exp
          (-((ΛI (y ^ (αS / αI)) + ΛS y : ℝ) : ℂ) +
            Complex.I * (ω : ℂ) * ((η * y ^ αS : ℝ) : ℂ) +
            (∫ t in Ioi (y ^ (αS / αI)),
              (Complex.exp (Complex.I * (ω : ℂ) * ((y ^ αS * t ^ (-αI) : ℝ) : ℂ)) - 1) *
                (lamI t : ℂ)) +
            (∫ t in Ioi y,
              (Complex.exp (Complex.I * (ω : ℂ) * (((y / t) ^ αS : ℝ) : ℂ)) - 1) *
                (lamS t : ℂ))) :=
  rfl

/-- Exact Appendix factorization (Eqs. (28)–(34)) of `tierCoverageIntegrand` into the Gil–Pelaez
inversion kernel, the conditional characteristic function `condCharFunInvSinr`, the void
probability `exp(-Λ_I(y^(αS/αI)))`, and the nearest-point density `f_{Y^S}(y)`. -/
theorem tierCoverageIntegrand_eq_product (αS αI : ℝ) (ΛS ΛI lamS lamI : ℝ → ℝ)
    (η T y ω : ℝ) :
    tierCoverageIntegrand αS αI ΛS ΛI lamS lamI η T y ω =
      gilPelaezKernel (1 / T) ω *
        condCharFunInvSinr αS αI lamS lamI η y ω *
        ((Real.exp (-ΛI (y ^ (αS / αI))) : ℝ) : ℂ) *
        ((nearestPointDensity (ΛS y) (lamS y) : ℝ) : ℂ) := by
  unfold tierCoverageIntegrand condCharFunInvSinr
  rw [nearestPointDensity_def]
  push_cast
  rw [mul_right_comm (gilPelaezKernel (1 / T) ω) (lamS y : ℂ)]
  have hexp :
      Complex.exp
        (-((ΛI (y ^ (αS / αI)) : ℂ) + (ΛS y : ℂ)) +
          Complex.I * (ω : ℂ) * ((η : ℂ) * ((y ^ αS : ℝ) : ℂ)) +
          (∫ t in Ioi (y ^ (αS / αI)),
            (Complex.exp
              (Complex.I * (ω : ℂ) * (((y ^ αS : ℝ) : ℂ) * ((t ^ (-αI) : ℝ) : ℂ))) - 1) *
              (lamI t : ℂ)) +
          (∫ t in Ioi y,
            (Complex.exp (Complex.I * (ω : ℂ) * (((y / t) ^ αS : ℝ) : ℂ)) - 1) *
              (lamS t : ℂ))) =
        Complex.exp
          (Complex.I * (ω : ℂ) * ((η : ℂ) * ((y ^ αS : ℝ) : ℂ)) +
            (∫ t in Ioi (y ^ (αS / αI)),
              (Complex.exp
                (Complex.I * (ω : ℂ) * (((y ^ αS : ℝ) : ℂ) * ((t ^ (-αI) : ℝ) : ℂ))) - 1) *
                (lamI t : ℂ)) +
            (∫ t in Ioi y,
              (Complex.exp (Complex.I * (ω : ℂ) * (((y / t) ^ αS : ℝ) : ℂ)) - 1) *
                (lamS t : ℂ))) *
        Complex.exp (-(ΛI (y ^ (αS / αI)) : ℂ)) *
        Complex.exp (-(ΛS y : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    ring
  rw [hexp]
  ring


/-- Fixed-`y` Gil–Pelaez/PGFL inner `ω`-integral evaluation (Appendix Eqs. (29)–(34)):
for each serving equivalent distance `y > 0`, the real part of the `ω`-integral of
`tierCoverageIntegrand` equals the product of the conditional SINR coverage probability, the
cross-tier association void probability, and the nearest-point density `f_{Y^S}(y)`. -/
theorem tierCoverage_inner_eq_prob_mul_density {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {NS NI : Ω → Measure ℝ} {ΛS ΛI lamS lamI : ℝ → ℝ}
    (hNS : IsPoissonRandomMeasure P NS
      ((volume.restrict (Ioi (0 : ℝ))).withDensity fun t ↦ ENNReal.ofReal (lamS t)))
    (hNI : IsPoissonRandomMeasure P NI
      ((volume.restrict (Ioi (0 : ℝ))).withDensity fun t ↦ ENNReal.ofReal (lamI t)))
    (hindep : IndepFun NS NI P)
    (hlamS_meas : Measurable lamS) (hlamS_nonneg : ∀ t, 0 ≤ lamS t)
    (hlamI_meas : Measurable lamI) (hlamI_nonneg : ∀ t, 0 ≤ lamI t)
    {αS αI η T y : ℝ} (hy : 0 < y)
    (hΛI_nonneg : 0 ≤ ΛI (y ^ (αS / αI)))
    (hΛI_eq :
      ((volume.restrict (Ioi (0 : ℝ))).withDensity fun t ↦ ENNReal.ofReal (lamI t))
        (Ioc (0 : ℝ) (y ^ (αS / αI))) = ENNReal.ofReal (ΛI (y ^ (αS / αI))))
    (hintI : IntegrableOn (fun t : ℝ ↦ min |y ^ αS * t ^ (-αI)| 1 * lamI t)
      (Ioi (y ^ (αS / αI))))
    (hintS : IntegrableOn (fun t : ℝ ↦ min |y ^ αS * t ^ (-αS)| 1 * lamS t) (Ioi y))
    (hint_ω : Integrable (fun ω : ℝ ↦ tierCoverageIntegrand αS αI ΛS ΛI lamS lamI η T y ω))
    (hX_pos : ∀ᵐ u ∂P, 0 <
      (interferenceFunctional αI ((NI u).restrict (Ioi (y ^ (αS / αI)))) +
        interferenceFunctional αS ((NS u).restrict (Ioi y)) + η) * y ^ αS)
    (hX_ne : ∀ᵐ u ∂P,
      (interferenceFunctional αI ((NI u).restrict (Ioi (y ^ (αS / αI)))) +
        interferenceFunctional αS ((NS u).restrict (Ioi y)) + η) * y ^ αS ≠ 1 / T) :
    (∫ ω : ℝ, tierCoverageIntegrand αS αI ΛS ΛI lamS lamI η T y ω).re =
      P.real {u |
        (interferenceFunctional αI ((NI u).restrict (Ioi (y ^ (αS / αI)))) +
          interferenceFunctional αS ((NS u).restrict (Ioi y)) + η) * y ^ αS < 1 / T} *
        P.real {u | NI u (Ioc (0 : ℝ) (y ^ (αS / αI))) = 0} *
        nearestPointDensity (ΛS y) (lamS y) := by
  have := hNS.isProbabilityMeasure
  let a : ℝ := y ^ (αS / αI)
  let X : Ω → ℝ := fun u ↦
    (interferenceFunctional αI ((NI u).restrict (Ioi a)) +
      interferenceFunctional αS ((NS u).restrict (Ioi y)) + η) * y ^ αS
  have hresI_meas : Measurable (fun u : Ω ↦ (NI u).restrict (Ioi a)) :=
    (Measure.measurable_of_measurable_coe _ fun s hs ↦ by
      simpa [Measure.restrict_apply hs] using
        Measure.measurable_coe (hs.inter measurableSet_Ioi)).comp hNI.measurable
  have hresS_meas : Measurable (fun u : Ω ↦ (NS u).restrict (Ioi y)) :=
    (Measure.measurable_of_measurable_coe _ fun s hs ↦ by
      simpa [Measure.restrict_apply hs] using
        Measure.measurable_coe (hs.inter measurableSet_Ioi)).comp hNS.measurable
  have hX_meas : Measurable X := by
    have h1 : Measurable (fun u : Ω ↦ interferenceFunctional αI ((NI u).restrict (Ioi a))) :=
      ((by fun_prop : Measurable fun t : ℝ ↦ t ^ (-αI)).stronglyMeasurable.integral_kernel
        (κ := ⟨fun u : Ω ↦ (NI u).restrict (Ioi a), hresI_meas⟩)).measurable
    have h2 : Measurable (fun u : Ω ↦ interferenceFunctional αS ((NS u).restrict (Ioi y))) :=
      ((by fun_prop : Measurable fun t : ℝ ↦ t ^ (-αS)).stronglyMeasurable.integral_kernel
        (κ := ⟨fun u : Ω ↦ (NS u).restrict (Ioi y), hresS_meas⟩)).measurable
    dsimp [X]
    fun_prop
  have hvoid := void_prob_Ioc_eq_expNeg hNI hΛI_nonneg hΛI_eq
  have hvoid_real : P.real {u | NI u (Ioc (0 : ℝ) a) = 0} = Real.exp (-ΛI a) := by
    unfold Measure.real
    rw [hvoid, ENNReal.toReal_ofReal (Real.exp_nonneg _)]
  have hgp := tendsto_integral_gilPelaezKernel_charFun P hX_meas (1 / T) hX_pos hX_ne
  let c : ℂ := ((Real.exp (-ΛI a) : ℝ) : ℂ) * ((nearestPointDensity (ΛS y) (lamS y) : ℝ) : ℂ)
  have hgp_mul := hgp.mul_const c
  have htrunc : Tendsto
      (fun R : ℝ ↦ ∫ ω in (-R)..R, tierCoverageIntegrand αS αI ΛS ΛI lamS lamI η T y ω)
      atTop (𝓝 ((∫ ω : ℝ, tierCoverageIntegrand αS αI ΛS ΛI lamS lamI η T y ω))) :=
    intervalIntegral_tendsto_integral hint_ω tendsto_neg_atTop_atBot tendsto_id
  have hcongr : (fun R : ℝ ↦
      (∫ ω in (-R)..R,
        gilPelaezKernel (1 / T) ω * ∫ u, Complex.exp (Complex.I * (ω : ℂ) * (X u : ℂ)) ∂P) * c) =
      fun R : ℝ ↦ ∫ ω in (-R)..R, tierCoverageIntegrand αS αI ΛS ΛI lamS lamI η T y ω := by
    ext R
    rw [← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun ω _ ↦ ?_
    rw [condCharFunInvSinr_eq_expectation hNS hNI hindep hlamS_meas hlamS_nonneg hlamI_meas
      hlamI_nonneg hy hintI hintS ω, tierCoverageIntegrand_eq_product]
    dsimp [c]
    ring
  rw [hcongr] at hgp_mul
  have heq := tendsto_nhds_unique htrunc hgp_mul
  have hre_eq := congrArg Complex.re heq
  dsimp [c] at hre_eq
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re] at hre_eq
  change (∫ ω : ℝ, tierCoverageIntegrand αS αI ΛS ΛI lamS lamI η T y ω).re =
    P.real {u | X u < 1 / T} * P.real {u | NI u (Ioc (0 : ℝ) a) = 0} *
      nearestPointDensity (ΛS y) (lamS y)
  rw [hvoid_real, hre_eq]
  ring


/-- Any real random variable `X` whose characteristic function `ω ↦ 𝔼[exp(i ω X)]` is Lebesgue
integrable on `ℝ` is atomless (`∀ᵐ u ∂P, X u ≠ b` for every `b : ℝ`). -/
theorem ae_ne_of_integrable_charFun {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → ℝ} (hX_meas : Measurable X)
    (b : ℝ)
    (hint : Integrable fun ω : ℝ ↦ ∫ u, Complex.exp (Complex.I * (ω : ℂ) * (X u : ℂ)) ∂P) :
    ∀ᵐ u ∂P, X u ≠ b := by
  let φ : ℝ → ℂ := fun ω ↦ ∫ u, Complex.exp (Complex.I * (ω : ℂ) * (X u : ℂ)) ∂P
  let avg : ℕ → ℝ := fun n ↦
    ((((2 * ((n : ℝ) + 1))⁻¹ : ℝ) : ℂ) *
      ∫ ω in (-((n : ℝ) + 1))..((n : ℝ) + 1),
        Complex.exp (-Complex.I * (ω : ℂ) * (b : ℂ)) * φ ω).re
  have hden_top : Tendsto (fun n : ℕ ↦ 2 * ((n : ℝ) + 1)) atTop atTop :=
    ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds).const_mul_atTop
      (by norm_num : (0 : ℝ) < 2)
  have havg_zero : Tendsto avg atTop (𝓝 0) := by
    refine squeeze_zero_norm
      (a := fun n : ℕ ↦ (∫ ω : ℝ, ‖φ ω‖) / (2 * ((n : ℝ) + 1))) (fun n ↦ ?_)
      ((tendsto_const_nhds (x := ∫ ω : ℝ, ‖φ ω‖)).div_atTop hden_top)
    dsimp [avg]
    set R : ℝ := (n : ℝ) + 1
    have hR_pos : 0 < R := by positivity
    calc |((((2 * R)⁻¹ : ℝ) : ℂ) *
            ∫ ω in (-R)..R, Complex.exp (-Complex.I * (ω : ℂ) * (b : ℂ)) * φ ω).re|
        ≤ ‖(((2 * R)⁻¹ : ℝ) : ℂ) *
            ∫ ω in (-R)..R, Complex.exp (-Complex.I * (ω : ℂ) * (b : ℂ)) * φ ω‖ :=
          Complex.abs_re_le_norm _
      _ = (2 * R)⁻¹ *
            ‖∫ ω in (-R)..R, Complex.exp (-Complex.I * (ω : ℂ) * (b : ℂ)) * φ ω‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      _ ≤ (2 * R)⁻¹ * ∫ ω : ℝ, ‖φ ω‖ := by
          gcongr
          rw [intervalIntegral.integral_of_le (by linarith)]
          calc ‖∫ ω in Ioc (-R) R, Complex.exp (-Complex.I * (ω : ℂ) * (b : ℂ)) * φ ω‖
              ≤ ∫ ω in Ioc (-R) R, ‖Complex.exp (-Complex.I * (ω : ℂ) * (b : ℂ)) * φ ω‖ :=
                norm_integral_le_integral_norm _
            _ = ∫ ω in Ioc (-R) R, ‖φ ω‖ := by
                refine setIntegral_congr_fun measurableSet_Ioc fun ω _ ↦ ?_
                rw [norm_mul]
                have hre : (-Complex.I * (ω : ℂ) * (b : ℂ)).re = 0 := by simp
                rw [Complex.norm_exp, hre, Real.exp_zero, one_mul]
            _ ≤ ∫ ω : ℝ, ‖φ ω‖ :=
                setIntegral_le_integral hint.norm (ae_of_all _ fun _ ↦ norm_nonneg _)
      _ = (∫ ω : ℝ, ‖φ ω‖) / (2 * ((n : ℝ) + 1)) := by ring
  have havg_eq (n : ℕ) :
      avg n = ∫ u, Real.sinc ((X u - b) * ((n : ℝ) + 1)) ∂P := by
    set R : ℝ := (n : ℝ) + 1
    have hR_pos : 0 < R := by positivity
    have hpull : (fun ω : ℝ ↦ Complex.exp (-Complex.I * (ω : ℂ) * (b : ℂ)) * φ ω) =
        fun ω : ℝ ↦ ∫ u, Complex.exp (Complex.I * (ω : ℂ) * (((X u - b : ℝ) : ℂ))) ∂P := by
      ext ω
      dsimp [φ]
      rw [← MeasureTheory.integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
      dsimp only
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hint_prod : Integrable
        (fun p : ℝ × Ω ↦ Complex.exp (Complex.I * (p.1 : ℂ) * (((X p.2 - b : ℝ) : ℂ))))
        ((volume.restrict (Ioc (-R) R)).prod P) := by
      have : Fact (volume (Ioc (-R) R) < ∞) := ⟨measure_Ioc_lt_top⟩
      refine Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) 1
        (ae_of_all _ fun p ↦ ?_)
      have hre : (Complex.I * (p.1 : ℂ) * (((X p.2 - b : ℝ) : ℂ))).re = 0 := by simp
      rw [Complex.norm_exp, hre, Real.exp_zero]
    have hinner (d : ℝ) :
        ((2 * R)⁻¹ : ℝ) * (∫ ω in Ioc (-R) R,
          Complex.exp (Complex.I * (ω : ℂ) * (d : ℂ))).re = Real.sinc (d * R) := by
      have hint_d : IntegrableOn
          (fun ω : ℝ ↦ Complex.exp (Complex.I * (ω : ℂ) * (d : ℂ))) (Ioc (-R) R) volume :=
        Continuous.integrableOn_Ioc (by fun_prop)
      have hre_pull : (∫ ω in Ioc (-R) R,
          Complex.exp (Complex.I * (ω : ℂ) * (d : ℂ))).re =
          ∫ ω in (-R)..R, Real.cos (d * ω) := by
        have hclm := (Complex.reCLM.integral_comp_comm hint_d).symm
        change (∫ ω in Ioc (-R) R,
            Complex.exp (Complex.I * (ω : ℂ) * (d : ℂ))).re =
          ∫ ω in Ioc (-R) R, (Complex.exp (Complex.I * (ω : ℂ) * (d : ℂ))).re at hclm
        rw [hclm, ← intervalIntegral.integral_of_le (by linarith)]
        refine intervalIntegral.integral_congr fun ω _ ↦ ?_
        have he := Complex.exp_mul_I ((d * ω : ℝ) : ℂ)
        have hmul : Complex.I * (ω : ℂ) * (d : ℂ) = ((d * ω : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [hmul, he, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im]
        ring
      rw [hre_pull]
      by_cases hd : d = 0
      · subst hd
        simp only [zero_mul, Real.cos_zero, Real.sinc_zero, intervalIntegral.integral_const,
          sub_neg_eq_add, smul_eq_mul, mul_one]
        field_simp [hR_pos.ne']
        ring
      · have hdR : d * R ≠ 0 := mul_ne_zero hd hR_pos.ne'
        have hderiv : ∀ ω ∈ uIcc (-R) R,
            HasDerivAt (fun t : ℝ ↦ Real.sin (d * t) / d) (Real.cos (d * ω)) ω := by
          intro ω _
          have h1 : HasDerivAt (fun t : ℝ ↦ Real.sin (d * t) / d)
              (Real.cos (d * ω) * (d * 1) / d) ω :=
            (((hasDerivAt_id ω).const_mul d).sin).div_const d
          exact h1.congr_deriv (by rw [mul_one, mul_div_cancel_right₀ _ hd])
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          (Continuous.intervalIntegrable (by fun_prop) (-R) R),
          Real.sinc_of_ne_zero hdR]
        simp only [mul_neg, Real.sin_neg]
        field_simp [hd, hR_pos.ne']
        ring
    let gu : Ω → ℂ := fun u ↦ (((2 * R)⁻¹ : ℝ) : ℂ) *
      ∫ ω in Ioc (-R) R, Complex.exp (Complex.I * (ω : ℂ) * (((X u - b : ℝ) : ℂ)))
    have hgu_int : Integrable gu P :=
      hint_prod.integral_prod_right.const_mul (((2 * R)⁻¹ : ℝ) : ℂ)
    dsimp [avg]
    rw [hpull, intervalIntegral.integral_of_le (by linarith),
      MeasureTheory.integral_integral_swap hint_prod,
      ← MeasureTheory.integral_const_mul]
    have hclm_u := (Complex.reCLM.integral_comp_comm hgu_int).symm
    change (∫ u, gu u ∂P).re = ∫ u, (gu u).re ∂P at hclm_u
    rw [hclm_u]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    dsimp [gu]
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact hinner (X u - b)
  have havg_prob : Tendsto avg atTop (𝓝 (P.real {u | X u = b})) := by
    have hlim : Tendsto
        (fun n : ℕ ↦ ∫ u, Real.sinc ((X u - b) * ((n : ℝ) + 1)) ∂P)
        atTop (𝓝 (∫ u, ({u | X u = b}.indicator (fun _ ↦ (1 : ℝ)) u) ∂P)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun n ↦ (Real.continuous_sinc.measurable.comp
          ((hX_meas.sub measurable_const).mul measurable_const)).aestronglyMeasurable)
        (integrable_const 1)
        (fun n ↦ ae_of_all _ fun u ↦ by
          rw [Real.norm_eq_abs]
          exact Real.abs_sinc_le_one _)
        (ae_of_all _ fun u ↦ ?_)
      by_cases heq : X u = b
      · simp [heq]
      · simp only [mem_ofPred_eq, heq, not_false_eq_true, indicator_of_notMem]
        have hd : X u - b ≠ 0 := sub_ne_zero.mpr heq
        have hden_u : Tendsto (fun n : ℕ ↦ |X u - b| * ((n : ℝ) + 1)) atTop atTop :=
          ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds).const_mul_atTop
            (abs_pos.mpr hd)
        refine squeeze_zero_norm
          (a := fun n : ℕ ↦ (1 : ℝ) / (|X u - b| * ((n : ℝ) + 1))) (fun n ↦ ?_)
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hden_u)
        have hR_pos : 0 < (n : ℝ) + 1 := by positivity
        have hprod_ne : (X u - b) * ((n : ℝ) + 1) ≠ 0 := mul_ne_zero hd hR_pos.ne'
        rw [Real.norm_eq_abs, Real.sinc_of_ne_zero hprod_ne, abs_div, abs_mul,
          abs_of_pos hR_pos]
        exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)
    have hind : (∫ u, ({u | X u = b}.indicator (fun _ ↦ (1 : ℝ)) u) ∂P) =
        P.real {u | X u = b} := by
      rw [integral_indicator_const 1 (measurableSet_eq_fun hX_meas measurable_const),
        smul_eq_mul, mul_one]
    rw [hind] at hlim
    exact hlim.congr fun n ↦ (havg_eq n).symm
  have hreal_zero : P.real {u | X u = b} = 0 := tendsto_nhds_unique havg_prob havg_zero
  have hm_zero : P {u | X u = b} = 0 := by
    by_contra hne
    exact (ENNReal.toReal_pos hne (measure_ne_top P _)).ne' hreal_zero
  rw [ae_iff]
  simpa only [compl_ofPred, not_ne_iff] using hm_zero

/-- Integrability of `condCharFunInvSinr` in `ω` implies integrability of
`tierCoverageIntegrand` in `ω`. -/
theorem integrable_tierCoverageIntegrand_of_integrable_condCharFun
    {αS αI : ℝ} {ΛS ΛI lamS lamI : ℝ → ℝ} {η T y : ℝ}
    (hint : Integrable fun ω : ℝ ↦ condCharFunInvSinr αS αI lamS lamI η y ω) :
    Integrable fun ω : ℝ ↦ tierCoverageIntegrand αS αI ΛS ΛI lamS lamI η T y ω := by
  let c : ℂ := ((Real.exp (-ΛI (y ^ (αS / αI))) : ℝ) : ℂ) *
    ((nearestPointDensity (ΛS y) (lamS y) : ℝ) : ℂ)
  have heq : (fun ω : ℝ ↦ tierCoverageIntegrand αS αI ΛS ΛI lamS lamI η T y ω) =
      fun ω ↦ gilPelaezKernel (1 / T) ω *
        (condCharFunInvSinr αS αI lamS lamI η y ω * c) := by
    ext ω
    dsimp [c]
    rw [tierCoverageIntegrand_eq_product]
    ring
  rw [heq]
  have hc_int : Integrable (fun ω : ℝ ↦ condCharFunInvSinr αS αI lamS lamI η y ω * c) volume :=
    hint.mul_const c
  refine (hc_int.norm.const_mul (|1 / T| / (2 * Real.pi))).mono'
    (((continuous_gilPelaezKernel (1 / T)).aestronglyMeasurable).mul hc_int.1)
    (ae_of_all _ fun ω ↦ ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (norm_gilPelaezKernel_le (1 / T) ω) (norm_nonneg _)

/-- Analytical double-integral expression (`p_c^NL(λ, T)` or `p_c^L(λ, T)`) from Eqs. (11)–(12)
for serving tier `S` and interfering tier `I`. -/
@[expose] def tierCoverageIntegral (αS αI : ℝ) (ΛS ΛI lamS lamI : ℝ → ℝ) (η T : ℝ) : ℝ :=
  ∫ y in Ioi (0 : ℝ), (∫ ω : ℝ, tierCoverageIntegrand αS αI ΛS ΛI lamS lamI η T y ω).re

/-- Defining equation for `tierCoverageIntegral`. -/
theorem tierCoverageIntegral_def (αS αI : ℝ) (ΛS ΛI lamS lamI : ℝ → ℝ) (η T : ℝ) :
    tierCoverageIntegral αS αI ΛS ΛI lamS lamI η T =
      ∫ y in Ioi (0 : ℝ), (∫ ω : ℝ, tierCoverageIntegrand αS αI ΛS ΛI lamS lamI η T y ω).re :=
  rfl

/-- Downlink SINR experienced when associated with the strongest-received-power BS in serving
displaced 1D point process `μS` at `yS = nearestPointDistance μS`, summing inter-cell interference
over all BSs of the other tier `μI` on `(0, ∞)` and all non-serving BSs `μS` on `(0, ∞) \ {yS}`
(Eq. (6)). -/
@[expose] def tierSinr (αS αI η : ℝ) (μS μI : Measure ℝ) : ℝ :=
  let yS := nearestPointDistance μS
  yS ^ (-αS) /
    (interferenceFunctional αI (μI.restrict (Ioi (0 : ℝ))) +
      interferenceFunctional αS (μS.restrict (Ioi (0 : ℝ) \ {yS})) + η)

/-- Defining equation for `tierSinr`. -/
theorem tierSinr_def (αS αI η : ℝ) (μS μI : Measure ℝ) :
    tierSinr αS αI η μS μI =
      (nearestPointDistance μS) ^ (-αS) /
        (interferenceFunctional αI (μI.restrict (Ioi (0 : ℝ))) +
          interferenceFunctional αS (μS.restrict (Ioi (0 : ℝ) \ {nearestPointDistance μS})) +
          η) :=
  rfl

/-- Nonnegativity of `tierSinr` whenever the thermal noise power `η` is nonnegative. -/
theorem tierSinr_nonneg {αS αI η : ℝ} (hη : 0 ≤ η) (μS μI : Measure ℝ) :
    0 ≤ tierSinr αS αI η μS μI := by
  rw [tierSinr_def]
  have hy : 0 ≤ nearestPointDistance μS := nearestPointDistance_nonneg μS
  have hiI : 0 ≤ interferenceFunctional αI (μI.restrict (Ioi (0 : ℝ))) :=
    integral_nonneg_of_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
      Real.rpow_nonneg (mem_Ioi.mp ht).le (-αI))
  have hiS : 0 ≤ interferenceFunctional αS
      (μS.restrict (Ioi (0 : ℝ) \ {nearestPointDistance μS})) :=
    integral_nonneg_of_ae (ae_restrict_of_forall_mem
      (measurableSet_Ioi.diff (measurableSet_singleton _)) fun t ht ↦
        Real.rpow_nonneg (mem_Ioi.mp ht.1).le (-αS))
  exact div_nonneg (Real.rpow_nonneg hy (-αS)) (by linarith)

/-- Joint Giry measurability of `tierSinr αS αI η` on `Measure ℝ × Measure ℝ`. -/
theorem measurable_tierSinr (αS αI η : ℝ) :
    Measurable fun p : Measure ℝ × Measure ℝ ↦ tierSinr αS αI η p.1 p.2 := by
  have hresI : Measurable fun p : Measure ℝ × Measure ℝ ↦ p.2.restrict (Ioi (0 : ℝ)) :=
    (Measure.measurable_of_measurable_coe _ fun s hs ↦ by
      simpa [Measure.restrict_apply hs] using
        Measure.measurable_coe (hs.inter measurableSet_Ioi)).comp measurable_snd
  have hresS : Measurable fun p : Measure ℝ × Measure ℝ ↦
      p.1.restrict (Ioi (0 : ℝ) \ {nearestPointDistance p.1}) := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have heq : (fun p : Measure ℝ × Measure ℝ ↦
        (p.1.restrict (Ioi (0 : ℝ) \ {nearestPointDistance p.1})) s) =
        (fun q : ℝ × Measure ℝ ↦ q.2 ((s ∩ Ioi (0 : ℝ)) \ {q.1})) ∘
          fun p : Measure ℝ × Measure ℝ ↦ (nearestPointDistance p.1, p.1) := by
      ext p
      simp [Measure.restrict_apply hs, inter_sdiff_assoc]
    rw [heq]
    exact (Measure.measurable_apply_sdiff_singleton (hs.inter measurableSet_Ioi)).comp
      ((measurable_nearestPointDistance.comp measurable_fst).prodMk measurable_fst)
  have hI : Measurable fun p : Measure ℝ × Measure ℝ ↦
      interferenceFunctional αI (p.2.restrict (Ioi (0 : ℝ))) :=
    ((by fun_prop : Measurable fun t : ℝ ↦ t ^ (-αI)).stronglyMeasurable.integral_kernel
      (κ := ⟨_, hresI⟩)).measurable
  have hS : Measurable fun p : Measure ℝ × Measure ℝ ↦
      interferenceFunctional αS (p.1.restrict (Ioi (0 : ℝ) \ {nearestPointDistance p.1})) :=
    ((by fun_prop : Measurable fun t : ℝ ↦ t ^ (-αS)).stronglyMeasurable.integral_kernel
      (κ := ⟨_, hresS⟩)).measurable
  have hnum : Measurable fun p : Measure ℝ × Measure ℝ ↦ (nearestPointDistance p.1) ^ (-αS) :=
    (by fun_prop : Measurable fun x : ℝ ↦ x ^ (-αS)).comp
      (measurable_nearestPointDistance.comp measurable_fst)
  exact hnum.div ((hI.add hS).add measurable_const)

/-- Random downlink network SINR on `(Ω, P)` induced by displaced NLOS and LOS point processes
`NNL` and `NL` under strongest-received-power cell association (Eqs. (6)–(8)). -/
@[expose] def networkSinr {Ω : Type*} (αNL αL η : ℝ)
    (NNL NL : Ω → Measure ℝ) (u : Ω) : ℝ :=
  if (nearestPointDistance (NL u)) ^ (-αL) ≤ (nearestPointDistance (NNL u)) ^ (-αNL) then
    tierSinr αNL αL η (NNL u) (NL u)
  else
    tierSinr αL αNL η (NL u) (NNL u)

/-- Defining equation for `networkSinr`. -/
theorem networkSinr_def {Ω : Type*} (αNL αL η : ℝ)
    (NNL NL : Ω → Measure ℝ) (u : Ω) :
    networkSinr αNL αL η NNL NL u =
      if (nearestPointDistance (NL u)) ^ (-αL) ≤ (nearestPointDistance (NNL u)) ^ (-αNL) then
        tierSinr αNL αL η (NNL u) (NL u)
      else
        tierSinr αL αNL η (NL u) (NNL u) :=
  rfl

/-- Nonnegativity of `networkSinr` for nonnegative noise power `η ≥ 0`. -/
theorem networkSinr_nonneg {Ω : Type*} {αNL αL η : ℝ} (hη : 0 ≤ η)
    (NNL NL : Ω → Measure ℝ) (u : Ω) :
    0 ≤ networkSinr αNL αL η NNL NL u := by
  rw [networkSinr_def]
  split_ifs <;> exact tierSinr_nonneg hη _ _

/-- Measurability of `networkSinr` whenever `NNL` and `NL` are measurable random measures. -/
theorem measurable_networkSinr {Ω : Type*} [MeasurableSpace Ω] (αNL αL η : ℝ)
    {NNL NL : Ω → Measure ℝ} (hNNL : Measurable NNL) (hNL : Measurable NL) :
    Measurable (networkSinr αNL αL η NNL NL) := by
  intro s hs
  have hle : MeasurableSet {u | (nearestPointDistance (NL u)) ^ (-αL) ≤
      (nearestPointDistance (NNL u)) ^ (-αNL)} :=
    measurableSet_le
      ((by fun_prop : Measurable fun x : ℝ ↦ x ^ (-αL)).comp
        (measurable_nearestPointDistance.comp hNL))
      ((by fun_prop : Measurable fun x : ℝ ↦ x ^ (-αNL)).comp
        (measurable_nearestPointDistance.comp hNNL))
  have ht1 : MeasurableSet ((fun u ↦ tierSinr αNL αL η (NNL u) (NL u)) ⁻¹' s) :=
    ((measurable_tierSinr αNL αL η).comp (hNNL.prodMk hNL)) hs
  have ht2 : MeasurableSet ((fun u ↦ tierSinr αL αNL η (NL u) (NNL u)) ⁻¹' s) :=
    ((measurable_tierSinr αL αNL η).comp (hNL.prodMk hNNL)) hs
  have hpre : networkSinr αNL αL η NNL NL ⁻¹' s =
      ({u | (nearestPointDistance (NL u)) ^ (-αL) ≤
          (nearestPointDistance (NNL u)) ^ (-αNL)} ∩
        (fun u ↦ tierSinr αNL αL η (NNL u) (NL u)) ⁻¹' s) ∪
      ({u | (nearestPointDistance (NL u)) ^ (-αL) ≤
          (nearestPointDistance (NNL u)) ^ (-αNL)}ᶜ ∩
        (fun u ↦ tierSinr αL αNL η (NL u) (NNL u)) ⁻¹' s) := by
    ext u
    simp only [mem_preimage, networkSinr_def, mem_union, mem_inter_iff, mem_compl_iff,
      mem_ofPred_eq]
    by_cases h : (nearestPointDistance (NL u)) ^ (-αL) ≤
        (nearestPointDistance (NNL u)) ^ (-αNL) <;> simp [h]
  rw [hpre]
  exact (hle.inter ht1).union (hle.compl.inter ht2)

end Papers.arxiv_1702_04936
