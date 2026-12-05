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

public import Papers.arxiv_1707_05857.Distributions

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Affine
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.PDF

/-!
# Random Variate Generation and Scale-Mixture Laws for ESEP, ESGT, and ESt

This module formalizes in Lean with standard axioms the random-variate generation algorithms and
scale-mixture distributional representations from `arXiv:1707.05857v1` (Sections 2.3 and 5):

1. **Epsilon-skew exponential power ($\mathrm{ESEP}$) transformation**: from independent
   $G \sim \Gamma(\alpha^{-1}, 1)$ and $U \sim \mathrm{Uniform}(0, 1)$, the piecewise-scaled
   transformation $\theta + \sigma \cdot i_\varepsilon(U) \cdot G^{\alpha^{-1}}$ has law
   `esepMeasure θ σ ε α`, with explicit specializations to $\mathrm{ESN}$ ($\alpha = 2$, Case I)
   and $\mathrm{ESL}$ ($\alpha = 1$, Case II).
2. **Scale-mixture transformation for $\mathrm{ESGT}$ and $\mathrm{ESt}$**: from independent
   $Y_0 \sim \mathrm{ESEP}(0, \sigma, \varepsilon, \alpha)$ and $Z \sim \Gamma(q, 1)$,
   $\theta + Y_0 Z^{-\alpha^{-1}} q^{\alpha^{-1}}$ (equivalently
   $\theta + Y_0 (Z / q)^{-\alpha^{-1}}$) has law `esgtMeasure θ σ ε α q`. Specializing to
   $\alpha = 2, q = \nu / 2$ yields both the general-location centered representation
   $\theta + (Y - \theta) Z^{-1/2} (\nu / 2)^{1/2} \sim \mathrm{ESt}(\theta, \sigma, \varepsilon,
   \nu)$ for $Y \sim \mathrm{ESEP}(\theta, \sigma, \varepsilon, 2)$ and the zero-location
   simulation formula $Y Z^{-1/2} (\nu / 2)^{1/2} \sim \mathrm{ESt}(0, \sigma, \varepsilon, \nu)$
   (Case III).
3. **Uncentered Step 6 expectation discrepancy**: when $\theta \ne 0$ and $\nu > 1$ (in particular
   $\nu = 3$), multiplying $Y \sim \mathrm{ESEP}(\theta, \sigma, 0, 2)$ directly by
   $Z^{-1/2} (\nu / 2)^{1/2}$ scales the location parameter by
   $\sqrt{\nu / 2}\,\Gamma((\nu - 1)/2)/\Gamma(\nu / 2) > 1$, so the uncentered product does not
   follow `estMeasure θ σ 0 ν`.

## Main declarations

* `Papers.arxiv_1707_05857.esepSignFactor`, `esepSampleTransform`: asymmetric uniform-threshold
  sign-scale factor and $\mathrm{ESEP}$ random-variate generator.
* `Papers.arxiv_1707_05857.hasLaw_esepSampleTransform`, `hasLaw_esnSampleTransform`,
  `hasLaw_eslSampleTransform`: pushforward and `HasLaw` proofs for $\mathrm{ESEP}$, $\mathrm{ESN}$,
  and $\mathrm{ESL}$.
* `Papers.arxiv_1707_05857.esgtScaleMixtureTransform`, `hasLaw_esgt_of_esep_gamma`,
  `hasLaw_esgtScaleMixtureTransform`, `hasLaw_est_of_esn_gamma`, `hasLaw_est_zero_of_esn_gamma`:
  scale-mixture laws for $\mathrm{ESGT}$ and $\mathrm{ESt}$.
* `Papers.arxiv_1707_05857.counterexample_est_uncentered_scale_mixture_mean`: proof that the
  uncentered Step 6 product shifts the mean away from $\theta$ whenever $\theta \ne 0$ and
  $\nu > 2$.

## Source correspondence

* Section 2.3, line 185: scale-mixture representation of $\mathrm{ESGT}$ from $\mathrm{ESEP}$ and
  Gamma random variables.
* Section 5, lines 550–578: Case I ($\mathrm{ESN}$), Case II ($\mathrm{ESL}$), and Case III
  ($\mathrm{ESt}$) simulation algorithms via $\Gamma(\alpha^{-1}, 1)$, $\mathrm{Uniform}(0, 1)$,
  and $\Gamma(\nu / 2, 1)$.

## Formalization notes

* In Section 5, lines 574–576, Step 4 writes $y = \theta + \sigma i g^{1/2}$ and Step 6 writes
  $x = y z^{-1/2} (\nu / 2)^{1/2}$. In Case III (line 555), $\theta = 0$, where this formula gives
  `estMeasure 0 σ ε ν` (`hasLaw_est_zero_of_esn_gamma`). For nonzero $\theta$, multiplying $y$
  before adding $\theta$ rescales the location shift by $z^{-1/2}(\nu / 2)^{1/2}$, changing the
  expectation to $\theta \sqrt{\nu / 2}\,\Gamma((\nu - 1)/2)/\Gamma(\nu / 2) \ne \theta$
  (`counterexample_est_uncentered_scale_mixture_mean`); the general-location transform centers
  before scaling (`hasLaw_est_of_esn_gamma`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

namespace Papers.arxiv_1707_05857

/-! ### Part 1: ESEP random variate transformation from Gamma and Uniform laws -/

/-- Asymmetric sign-scale factor $i_\varepsilon(u)$ equal to $\sqrt{2}(1 - \varepsilon)$ when
$u < (1 - \varepsilon) / 2$ and $-\sqrt{2}(1 + \varepsilon)$ otherwise. -/
def esepSignFactor (ε u : ℝ) : ℝ :=
  if u < (1 - ε) / 2 then √2 * (1 - ε) else -√2 * (1 + ε)

/-- Unfolding identity for `esepSignFactor`. -/
theorem esepSignFactor_def (ε u : ℝ) :
    esepSignFactor ε u = if u < (1 - ε) / 2 then √2 * (1 - ε) else -√2 * (1 + ε) :=
  rfl

/-- Below the threshold $(1 - \varepsilon) / 2$, `esepSignFactor` equals
$\sqrt{2}(1 - \varepsilon)$. -/
@[simp, grind =]
theorem esepSignFactor_of_lt {ε u : ℝ} (hu : u < (1 - ε) / 2) :
    esepSignFactor ε u = √2 * (1 - ε) := by
  rw [esepSignFactor, ite_eq_left hu]

/-- At or above $(1 - \varepsilon) / 2$, `esepSignFactor` equals $-\sqrt{2}(1 + \varepsilon)$. -/
@[simp, grind =]
theorem esepSignFactor_of_ge {ε u : ℝ} (hu : (1 - ε) / 2 ≤ u) :
    esepSignFactor ε u = -√2 * (1 + ε) := by
  rw [esepSignFactor, ite_eq_right (not_lt.mpr hu)]

/-- Measurability of `esepSignFactor` in its uniform input `u`. -/
@[fun_prop]
theorem measurable_esepSignFactor (ε : ℝ) : Measurable (esepSignFactor ε) := by
  unfold esepSignFactor
  exact Measurable.ite measurableSet_Iio measurable_const measurable_const

/-- Random-variate transformation $\theta + \sigma \cdot i_\varepsilon(u) \cdot g^{\alpha^{-1}}$
mapping a $\Gamma(\alpha^{-1}, 1)$ variate $g$ and an independent $\mathrm{Uniform}(0, 1)$ variate
$u$ to an $\mathrm{ESEP}(\theta, \sigma, \varepsilon, \alpha)$ variate. -/
def esepSampleTransform (θ σ ε α g u : ℝ) : ℝ :=
  θ + σ * esepSignFactor ε u * g ^ α⁻¹

/-- Unfolding identity for `esepSampleTransform`. -/
theorem esepSampleTransform_def (θ σ ε α g u : ℝ) :
    esepSampleTransform θ σ ε α g u = θ + σ * esepSignFactor ε u * g ^ α⁻¹ :=
  rfl

/-- Joint measurability of `esepSampleTransform` on $\mathbb{R} \times \mathbb{R}$. -/
@[fun_prop]
theorem measurable_esepSampleTransform_uncurry (θ σ ε α : ℝ) :
    Measurable fun z : ℝ × ℝ ↦ esepSampleTransform θ σ ε α z.1 z.2 := by
  unfold esepSampleTransform
  have h1 : Measurable fun z : ℝ × ℝ ↦ esepSignFactor ε z.2 :=
    (measurable_esepSignFactor ε).comp measurable_snd
  have h2 : Measurable fun z : ℝ × ℝ ↦ z.1 ^ α⁻¹ :=
    measurable_fst.pow_const α⁻¹
  exact measurable_const.add ((measurable_const.mul h1).mul h2)

/-- Positive half-line power density $\frac{\alpha}{\Gamma(\alpha^{-1})} y^{\alpha - 0} \dots$:
specifically $\frac{\alpha}{\Gamma(\alpha^{-1})} \exp(-y^\alpha)$ on $(0, \infty)$ and $0$
elsewhere, arising as the pushforward of $\Gamma(\alpha^{-1}, 1)$ under $g \mapsto g^{\alpha^{-1}}$.
-/
private def halfPowerPDFReal (α y : ℝ) : ℝ :=
  if 0 < y then α / Real.Gamma α⁻¹ * Real.exp (-(y ^ α)) else 0

private theorem halfPowerPDFReal_nonneg {α : ℝ} (hα : 0 < α) (y : ℝ) :
    0 ≤ halfPowerPDFReal α y := by
  unfold halfPowerPDFReal
  split_ifs
  · have hG : 0 < Real.Gamma α⁻¹ := Real.Gamma_pos_of_pos (inv_pos.mpr hα)
    positivity
  · exact le_rfl

@[fun_prop]
private theorem measurable_halfPowerPDFReal (α : ℝ) : Measurable (halfPowerPDFReal α) := by
  unfold halfPowerPDFReal
  exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const

/-- Pushing `gammaMeasure α⁻¹ 1` forward along $g \mapsto g^{\alpha^{-1}}$ produces the positive
half-line exponential-power law with real density `halfPowerPDFReal α`. -/
private theorem map_rpow_inv_gammaMeasure {α : ℝ} (hα : 0 < α) :
    (gammaMeasure α⁻¹ 1).map (fun g : ℝ ↦ g ^ α⁻¹) =
      volume.withDensity (fun y ↦ ENNReal.ofReal (halfPowerPDFReal α y)) := by
  let φ : ℝ → ℝ := fun g ↦ g ^ α⁻¹
  let φ' : ℝ → ℝ := fun g ↦ α⁻¹ * g ^ (α⁻¹ - 1)
  let f : ℝ → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (halfPowerPDFReal α y)
  have hα_inv : 0 < α⁻¹ := inv_pos.mpr hα
  have hderiv : ∀ g ∈ Ioi (0 : ℝ), HasDerivWithinAt φ (φ' g) (Ioi 0) g := fun g (hg : 0 < g) ↦
    (Real.hasDerivAt_rpow_const (p := α⁻¹) (Or.inl hg.ne')).hasDerivWithinAt
  have hinj : InjOn φ (Ioi (0 : ℝ)) := by
    intro g₁ (hg₁ : 0 < g₁) g₂ (hg₂ : 0 < g₂) hfg
    calc
      g₁ = (g₁ ^ α⁻¹) ^ α := by
        rw [← Real.rpow_mul hg₁.le, inv_mul_cancel₀ hα.ne', Real.rpow_one]
      _ = (g₂ ^ α⁻¹) ^ α := congrArg (fun u : ℝ ↦ u ^ α) hfg
      _ = g₂ := by
        rw [← Real.rpow_mul hg₂.le, inv_mul_cancel₀ hα.ne', Real.rpow_one]
  have himg : φ '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext y
    simp only [mem_image, mem_Ioi]
    refine ⟨?_, fun hy ↦ ⟨y ^ α, Real.rpow_pos_of_pos hy α, ?_⟩⟩
    · rintro ⟨g, hg, rfl⟩
      exact Real.rpow_pos_of_pos hg α⁻¹
    · dsimp only [φ]
      rw [← Real.rpow_mul hy.le, mul_inv_cancel₀ hα.ne', Real.rpow_one]
  have hcongr : ∀ᵐ g ∂volume.restrict (Ioi (0 : ℝ)),
      gammaPDF α⁻¹ 1 g = ENNReal.ofReal |φ' g| * f (φ g) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with g (hg : 0 < g)
    have hφg : 0 < φ g := Real.rpow_pos_of_pos hg α⁻¹
    have hφ'_pos : 0 < φ' g := by dsimp [φ']; positivity
    have hpow : (φ g) ^ α = g := by
      dsimp only [φ]
      rw [← Real.rpow_mul hg.le, inv_mul_cancel₀ hα.ne', Real.rpow_one]
    rw [gammaPDF_of_nonneg hg.le]
    dsimp only [f, halfPowerPDFReal]
    rw [ite_eq_left hφg, abs_of_pos hφ'_pos, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    dsimp only [φ']
    rw [hpow, Real.one_rpow, one_mul]
    have hG : Real.Gamma α⁻¹ ≠ 0 := (Real.Gamma_pos_of_pos hα_inv).ne'
    field_simp
  have h1 : (gammaMeasure α⁻¹ 1).map φ = (volume.restrict (Ioi (0 : ℝ))).withDensity f := by
    rw [TauCeti.Probability.gammaMeasure_eq_withDensity_restrict_Ioi,
      withDensity_congr_ae hcongr,
      TauCeti.MeasureTheory.map_withDensity_abs_deriv_mul measurableSet_Ioi hderiv hinj, himg]
  rw [h1, ← withDensity_indicator measurableSet_Ioi]
  refine withDensity_congr_ae (.of_forall fun y ↦ ?_)
  by_cases hy : 0 < y
  · simp [f, halfPowerPDFReal, hy]
  · simp [f, halfPowerPDFReal, hy]

/-- Evaluation of `uniformMeasure 0 1` on the binary threshold event induced by `esepSignFactor`. -/
private theorem uniformMeasure_esepSignFactor_preimage {ε : ℝ} (hε : ε ∈ Ioo (-1) 1)
    {x_pos x_neg : ℝ} {s : Set ℝ} :
    TauCeti.Probability.uniformMeasure 0 1
        {u : ℝ | (if u < (1 - ε) / 2 then x_pos else x_neg) ∈ s} =
      ENNReal.ofReal ((1 - ε) / 2) * s.indicator 1 x_pos +
        ENNReal.ofReal ((1 + ε) / 2) * s.indicator 1 x_neg := by
  set p : ℝ := (1 - ε) / 2
  have hp0 : 0 ≤ p := by dsimp [p]; linarith [hε.2]
  have hp1 : p ≤ 1 := by dsimp [p]; linarith [hε.1]
  have hIio : TauCeti.Probability.uniformMeasure 0 1 (Iio p) = ENNReal.ofReal p := by
    simpa [sub_zero, div_one] using TauCeti.Probability.uniformMeasure_Iio zero_lt_one hp1
  have hIci : TauCeti.Probability.uniformMeasure 0 1 (Ici p) = ENNReal.ofReal ((1 + ε) / 2) := by
    rw [TauCeti.Probability.uniformMeasure_Ici zero_lt_one hp0]
    congr 1
    dsimp [p]
    ring
  by_cases hpos : x_pos ∈ s <;> by_cases hneg : x_neg ∈ s
  · have hset : {u : ℝ | (if u < p then x_pos else x_neg) ∈ s} = univ := by
      ext u; by_cases hu : u < p <;> simp [hu, hpos, hneg]
    rw [hset]
    simp only [measure_univ, Set.indicator_of_mem hpos, Set.indicator_of_mem hneg,
      Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_add hp0 (by linarith [hε.1])]
    dsimp [p]
    ring_nf
    exact ENNReal.ofReal_one.symm
  · have hset : {u : ℝ | (if u < p then x_pos else x_neg) ∈ s} = Iio p := by
      ext u; by_cases hu : u < p <;> simp [hu, hpos, hneg]
    rw [hset]
    simp only [hIio, Set.indicator_of_mem hpos, Set.indicator_of_notMem hneg,
      Pi.one_apply, mul_one, mul_zero, add_zero]
  · have hset : {u : ℝ | (if u < p then x_pos else x_neg) ∈ s} = Ici p := by
      ext u
      by_cases hu : u < p
      · have hnot : ¬ p ≤ u := not_le.mpr hu
        simp [hu, hnot, hpos]
      · have hle : p ≤ u := not_lt.mp hu
        simp [hu, hle, hneg]
    rw [hset]
    simp only [hIci, Set.indicator_of_notMem hpos, Set.indicator_of_mem hneg,
      Pi.one_apply, mul_zero, mul_one, zero_add]
  · have hset : {u : ℝ | (if u < p then x_pos else x_neg) ∈ s} = ∅ := by
      ext u; by_cases hu : u < p <;> simp [hu, hpos, hneg]
    rw [hset]
    simp only [measure_empty, Set.indicator_of_notMem hpos, Set.indicator_of_notMem hneg,
      mul_zero, add_zero]

/-- **Measure-level ESEP sampling identity**: pushing the product measure
`(gammaMeasure α⁻¹ 1).prod (uniformMeasure 0 1)` forward under `esepSampleTransform θ σ ε α` gives
`esepMeasure θ σ ε α`. -/
theorem map_esepSampleTransform_gamma_uniform {θ σ ε α : ℝ} (hσ : 0 < σ)
    (hε : ε ∈ Ioo (-1) 1) (hα : 0 < α) :
    ((gammaMeasure α⁻¹ 1).prod (TauCeti.Probability.uniformMeasure 0 1)).map
        (fun z : ℝ × ℝ ↦ esepSampleTransform θ σ ε α z.1 z.2) =
      esepMeasure θ σ ε α := by
  let μ := gammaMeasure α⁻¹ 1
  let ν := TauCeti.Probability.uniformMeasure 0 1
  let f : ℝ → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (halfPowerPDFReal α y)
  let b_pos : ℝ := σ * (√2 * (1 - ε))
  let b_neg : ℝ := σ * (-√2 * (1 + ε))
  have h1mε : 0 < 1 - ε := by linarith [hε.2]
  have h1pε : 0 < 1 + ε := by linarith [hε.1]
  have hb_pos : 0 < b_pos := by dsimp [b_pos]; positivity
  have hb_neg : b_neg < 0 := by
    dsimp [b_neg]
    nlinarith [Real.sqrt_pos.mpr two_pos, hσ, h1pε]
  let T : ℝ × ℝ → ℝ := fun z ↦ esepSampleTransform θ σ ε α z.1 z.2
  have hT_meas : Measurable T := measurable_esepSampleTransform_uncurry θ σ ε α
  let x_pos : ℝ → ℝ := fun y ↦ θ + b_pos * y
  let x_neg : ℝ → ℝ := fun y ↦ θ + b_neg * y
  let η : Measure ℝ := μ.map (fun g : ℝ ↦ g ^ α⁻¹)
  have hη : η = volume.withDensity f := map_rpow_inv_gammaMeasure hα
  have hsplit : ((μ.prod ν).map T) =
      ENNReal.ofReal ((1 - ε) / 2) • (η.map x_pos) +
        ENNReal.ofReal ((1 + ε) / 2) • (η.map x_neg) := by
    ext s hs
    have hpre : MeasurableSet (T ⁻¹' s) := hT_meas hs
    rw [Measure.map_apply hT_meas hs, Measure.prod_apply hpre]
    have hsec : ∀ g : ℝ, ν (Prod.mk g ⁻¹' (T ⁻¹' s)) =
        ENNReal.ofReal ((1 - ε) / 2) * s.indicator 1 (x_pos (g ^ α⁻¹)) +
          ENNReal.ofReal ((1 + ε) / 2) * s.indicator 1 (x_neg (g ^ α⁻¹)) := by
      intro g
      have hset_eq : Prod.mk g ⁻¹' (T ⁻¹' s) =
          {u : ℝ | (if u < (1 - ε) / 2 then x_pos (g ^ α⁻¹) else x_neg (g ^ α⁻¹)) ∈ s} := by
        ext u
        simp only [mem_preimage, mem_ofPred_eq, T, esepSampleTransform, esepSignFactor,
          x_pos, x_neg, b_pos, b_neg]
        split_ifs with hu <;> rfl
      rw [hset_eq]
      exact uniformMeasure_esepSignFactor_preimage hε
    simp_rw [hsec]
    have hpow_meas : Measurable fun g : ℝ ↦ g ^ α⁻¹ := measurable_id.pow_const α⁻¹
    have hxpos_meas : Measurable x_pos := by fun_prop
    have hxneg_meas : Measurable x_neg := by fun_prop
    have hm1 : Measurable fun g : ℝ ↦ s.indicator (1 : ℝ → ℝ≥0∞) (x_pos (g ^ α⁻¹)) :=
      (measurable_one.indicator hs).comp (hxpos_meas.comp hpow_meas)
    have hm2 : Measurable fun g : ℝ ↦ s.indicator (1 : ℝ → ℝ≥0∞) (x_neg (g ^ α⁻¹)) :=
      (measurable_one.indicator hs).comp (hxneg_meas.comp hpow_meas)
    rw [lintegral_add_left (hm1.const_mul _), lintegral_const_mul _ hm1, lintegral_const_mul _ hm2]
    have hi1 : (∫⁻ g, s.indicator 1 (x_pos (g ^ α⁻¹)) ∂μ) = (η.map x_pos) s := by
      dsimp only [η]
      rw [Measure.map_apply hxpos_meas hs, Measure.map_apply hpow_meas (hxpos_meas hs),
        ← one_mul (μ _), ← lintegral_indicator_const (hpow_meas (hxpos_meas hs))]
      rfl
    have hi2 : (∫⁻ g, s.indicator 1 (x_neg (g ^ α⁻¹)) ∂μ) = (η.map x_neg) s := by
      dsimp only [η]
      rw [Measure.map_apply hxneg_meas hs, Measure.map_apply hpow_meas (hxneg_meas hs),
        ← one_mul (μ _), ← lintegral_indicator_const (hpow_meas (hxneg_meas hs))]
      rfl
    rw [hi1, hi2]
    simp
  rw [hsplit, hη,
    TauCeti.Probability.map_affine_withDensity_volume f hb_pos.ne',
    TauCeti.Probability.map_affine_withDensity_volume f hb_neg.ne]
  have hf_meas : Measurable f := (measurable_halfPowerPDFReal α).ennreal_ofReal
  have hd_pos_meas : Measurable (TauCeti.Probability.affineDensity θ b_pos f) :=
    TauCeti.Probability.measurable_affineDensity hf_meas θ b_pos
  rw [← withDensity_smul' _ _ ENNReal.ofReal_ne_top,
    ← withDensity_smul' _ _ ENNReal.ofReal_ne_top,
    ← withDensity_add_left (hd_pos_meas.const_smul _), esepMeasure_def]
  refine withDensity_congr_ae ?_
  filter_upwards [(volume : Measure ℝ).ae_ne θ] with x hx
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, TauCeti.Probability.affineDensity_apply,
    f, esepPDF_def, halfPowerPDFReal]
  rcases hx.lt_or_gt with hlt | hgt
  · have hq_pos : (x - θ) / b_pos < 0 := div_neg_of_neg_of_pos (sub_neg.mpr hlt) hb_pos
    have hq_neg_eq : (x - θ) / b_neg = (θ - x) / (√2 * (1 + ε) * σ) := by
      dsimp [b_neg]; field_simp; ring
    have habs_neg : |b_neg|⁻¹ = (√2 * (1 + ε) * σ)⁻¹ := by
      rw [abs_of_neg hb_neg]; dsimp [b_neg]; ring_nf
    simp only [hq_pos.not_gt, ↓reduceIte, ENNReal.ofReal_zero, mul_zero, zero_add,
      habs_neg, hq_neg_eq, esepPDFReal_of_lt hσ hε hα hlt]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hpos_neg : 0 < (θ - x) / (√2 * (1 + ε) * σ) := by
      have : 0 < θ - x := sub_pos.mpr hlt
      positivity
    simp only [hpos_neg, ↓reduceIte]
    have hG : Real.Gamma α⁻¹ ≠ 0 := (Real.Gamma_pos_of_pos (inv_pos.mpr hα)).ne'
    field_simp
  · have hq_neg : (x - θ) / b_neg < 0 := div_neg_of_pos_of_neg (sub_pos.mpr hgt) hb_neg
    have hq_pos_eq : (x - θ) / b_pos = (x - θ) / (√2 * (1 - ε) * σ) := by
      dsimp [b_pos]; ring
    have habs_pos : |b_pos|⁻¹ = (√2 * (1 - ε) * σ)⁻¹ := by
      rw [abs_of_pos hb_pos]; dsimp [b_pos]; ring_nf
    simp only [hq_neg.not_gt, ↓reduceIte, ENNReal.ofReal_zero, mul_zero, add_zero,
      habs_pos, hq_pos_eq, esepPDFReal_of_ge hσ hε hα hgt.le]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hpos_pos : 0 < (x - θ) / (√2 * (1 - ε) * σ) := by
      have : 0 < x - θ := sub_pos.mpr hgt
      positivity
    simp only [hpos_pos, ↓reduceIte]
    have hG : Real.Gamma α⁻¹ ≠ 0 := (Real.Gamma_pos_of_pos (inv_pos.mpr hα)).ne'
    field_simp

/-- **ESEP random-variate generation theorem**: if $G \sim \Gamma(\alpha^{-1}, 1)$ and
$U \sim \mathrm{Uniform}(0, 1)$ are independent on $(\Omega, P)$ and $\sigma > 0$,
$\varepsilon \in (-1, 1)$, $\alpha > 0$, then `esepSampleTransform θ σ ε α (G ω) (U ω)` has law
`esepMeasure θ σ ε α`. -/
theorem hasLaw_esepSampleTransform {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {G U : Ω → ℝ}
    {θ σ ε α : ℝ} (hσ : 0 < σ) (hε : ε ∈ Ioo (-1) 1) (hα : 0 < α)
    (hGU : IndepFun G U P)
    (hG : HasLaw G (gammaMeasure α⁻¹ 1) P)
    (hU : HasLaw U (TauCeti.Probability.uniformMeasure 0 1) P) :
    HasLaw (fun ω ↦ esepSampleTransform θ σ ε α (G ω) (U ω)) (esepMeasure θ σ ε α) P := by
  let _ : IsProbabilityMeasure P := hU.isProbabilityMeasure
  have hpair : HasLaw (fun ω ↦ (G ω, U ω))
      ((gammaMeasure α⁻¹ 1).prod (TauCeti.Probability.uniformMeasure 0 1)) P :=
    hGU.hasLaw_prod hG hU
  have htrans : HasLaw (fun z : ℝ × ℝ ↦ esepSampleTransform θ σ ε α z.1 z.2)
      (esepMeasure θ σ ε α)
      ((gammaMeasure α⁻¹ 1).prod (TauCeti.Probability.uniformMeasure 0 1)) :=
    ⟨(measurable_esepSampleTransform_uncurry θ σ ε α).aemeasurable,
      map_esepSampleTransform_gamma_uniform hσ hε hα⟩
  exact htrans.fun_comp hpair

/-- **Case I ($\mathrm{ESN}$, $\alpha = 2$) random-variate generation**: if
$G \sim \Gamma(1/2, 1)$ and $U \sim \mathrm{Uniform}(0, 1)$ are independent, then
$\theta + \sigma \cdot i_\varepsilon(U) \cdot G^{1/2}$ has law `esepMeasure θ σ ε 2`. -/
theorem hasLaw_esnSampleTransform {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {G U : Ω → ℝ}
    {θ σ ε : ℝ} (hσ : 0 < σ) (hε : ε ∈ Ioo (-1) 1)
    (hGU : IndepFun G U P)
    (hG : HasLaw G (gammaMeasure (1 / 2) 1) P)
    (hU : HasLaw U (TauCeti.Probability.uniformMeasure 0 1) P) :
    HasLaw (fun ω ↦ θ + σ * esepSignFactor ε (U ω) * (G ω) ^ ((1 / 2 : ℝ)))
      (esepMeasure θ σ ε 2) P := by
  have hG' : HasLaw G (gammaMeasure (2 : ℝ)⁻¹ 1) P := by
    simpa only [one_div] using hG
  simpa only [esepSampleTransform, one_div] using
    hasLaw_esepSampleTransform (θ := θ) hσ hε two_pos hGU hG' hU

/-- **Case II ($\mathrm{ESL}$, $\alpha = 1$) random-variate generation**: if
$G \sim \Gamma(1, 1)$ and $U \sim \mathrm{Uniform}(0, 1)$ are independent, then
$\theta + \sigma \cdot i_\varepsilon(U) \cdot G$ has law `esepMeasure θ σ ε 1`. -/
theorem hasLaw_eslSampleTransform {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {G U : Ω → ℝ}
    {θ σ ε : ℝ} (hσ : 0 < σ) (hε : ε ∈ Ioo (-1) 1)
    (hGU : IndepFun G U P)
    (hG : HasLaw G (gammaMeasure 1 1) P)
    (hU : HasLaw U (TauCeti.Probability.uniformMeasure 0 1) P) :
    HasLaw (fun ω ↦ θ + σ * esepSignFactor ε (U ω) * G ω) (esepMeasure θ σ ε 1) P := by
  have hG' : HasLaw G (gammaMeasure (1 : ℝ)⁻¹ 1) P := by
    simpa only [inv_one] using hG
  have hraw := hasLaw_esepSampleTransform (θ := θ) hσ hε one_pos hGU hG' hU
  have hGpos : ∀ᵐ ω ∂P, 0 < G ω :=
    ae_of_ae_map (p := fun z ↦ 0 < z) hG.aemeasurable
      (by rw [hG.map_eq]; exact TauCeti.Probability.ae_pos_gammaMeasure 1 1)
  refine hraw.congr ?_
  filter_upwards [hGpos] with ω _
  simp [esepSampleTransform]

/-! ### Part 2: Positive affine invariance of ESEP and ESGT / ESt scale-mixture laws -/

/-- Positive affine transformations $x \mapsto a + c x$ ($c > 0$) preserve the $\mathrm{ESEP}$
family by shifting $\theta \mapsto a + c\theta$ and scaling $\sigma \mapsto c\sigma$. -/
theorem map_affine_pos_esepMeasure (a : ℝ) {c : ℝ} (hc : 0 < c) (θ σ ε α : ℝ) :
    (esepMeasure θ σ ε α).map (fun x : ℝ ↦ a + c * x) =
      esepMeasure (a + c * θ) (c * σ) ε α := by
  by_cases hval : 0 < σ ∧ ε ∈ Ioo (-1) 1 ∧ 0 < α
  · rcases hval with ⟨hσ, hε, hα⟩
    rw [esepMeasure_def, esepMeasure_def,
      TauCeti.Probability.map_affine_withDensity_volume _ hc.ne']
    refine withDensity_congr_ae (.of_forall fun y ↦ ?_)
    rw [TauCeti.Probability.affineDensity_apply, esepPDF_def, esepPDF_def,
      abs_of_pos hc, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hcσ : 0 < c * σ := mul_pos hc hσ
    rw [esepPDFReal_of_valid hσ hε hα, esepPDFReal_of_valid hcσ hε hα]
    have hsub : (y - a) / c - θ = c⁻¹ * (y - (a + c * θ)) := by field_simp; ring
    have hskew : skewScaleFactor ε ((y - a) / c - θ) =
        skewScaleFactor ε (y - (a + c * θ)) := by
      rw [hsub, skewScaleFactor_mul_pos (inv_pos.mpr hc)]
    have harg : |(y - a) / c - θ| / (√2 * skewScaleFactor ε ((y - a) / c - θ) * σ) =
        |y - (a + c * θ)| / (√2 * skewScaleFactor ε (y - (a + c * θ)) * (c * σ)) := by
      rw [hskew, hsub, abs_mul, abs_of_pos (inv_pos.mpr hc)]
      field_simp
    rw [harg]
    have hG : Real.Gamma α⁻¹ ≠ 0 := (Real.Gamma_pos_of_pos (inv_pos.mpr hα)).ne'
    field_simp
  · have hval' : ¬ (0 < c * σ ∧ ε ∈ Ioo (-1) 1 ∧ 0 < α) := by
      rintro ⟨hcσ, hε, hα⟩
      exact hval ⟨pos_of_mul_pos_right hcσ hc.le, hε, hα⟩
    rw [esepMeasure_of_not_valid hval, Measure.map_zero, esepMeasure_of_not_valid hval']

/-- General scale-mixture transformation $\theta + y_0 (z / q)^{-\alpha^{-1}}$ mapping a centered
$\mathrm{ESEP}(0, \sigma, \varepsilon, \alpha)$ variate $y_0$ and an independent $\Gamma(q, 1)$
variate $z$ to $\mathrm{ESGT}(\theta, \sigma, \varepsilon, \alpha, q)$. -/
def esgtScaleMixtureTransform (θ y₀ z α q : ℝ) : ℝ :=
  θ + y₀ * (z / q) ^ (-α⁻¹)

/-- Unfolding identity for `esgtScaleMixtureTransform`. -/
theorem esgtScaleMixtureTransform_def (θ y₀ z α q : ℝ) :
    esgtScaleMixtureTransform θ y₀ z α q = θ + y₀ * (z / q) ^ (-α⁻¹) :=
  rfl

/-- For positive $z, q > 0$, `esgtScaleMixtureTransform` factors as
$\theta + y_0 z^{-\alpha^{-1}} q^{\alpha^{-1}}$. -/
theorem esgtScaleMixtureTransform_eq_mul_rpow {θ y₀ z α q : ℝ} (hz : 0 < z) (hq : 0 < q) :
    esgtScaleMixtureTransform θ y₀ z α q = θ + y₀ * z ^ (-α⁻¹) * q ^ α⁻¹ := by
  rw [esgtScaleMixtureTransform, div_eq_mul_inv, Real.mul_rpow hz.le (inv_nonneg.mpr hq.le),
    Real.inv_rpow hq.le, Real.rpow_neg hq.le, inv_inv, mul_assoc]

/-- Pointwise Gamma-mixture integral identity recovering `esgtPDFReal` by integrating the scaled
$\mathrm{ESEP}$ kernel against `gammaPDFReal q 1` over $(0, \infty)$. -/
private theorem lintegral_gamma_mul_scaled_esepPDF_eq_esgtPDF {θ σ ε α q : ℝ} (hσ : 0 < σ)
    (hε : ε ∈ Ioo (-1) 1) (hα : 0 < α) (hq : 0 < q) (x : ℝ) :
    (∫⁻ z in Ioi (0 : ℝ),
        ENNReal.ofReal (gammaPDFReal q 1 z *
          esepPDFReal θ (z ^ (-α⁻¹) * q ^ α⁻¹ * σ) ε α x)) =
      esgtPDF θ σ ε α q x := by
  let s_fac := skewScaleFactor ε (x - θ)
  have hs_pos : 0 < s_fac := skewScaleFactor_pos hε (x - θ)
  let A : ℝ := |x - θ| ^ α / ((2 : ℝ) ^ (α / 2) * s_fac ^ α * q * σ ^ α)
  have hA_nonneg : 0 ≤ A := by dsimp [A]; positivity
  have h1A_pos : 0 < 1 + A := by linarith
  let K : ℝ := α / (2 * √2 * Real.Gamma α⁻¹ * Real.Gamma q * q ^ α⁻¹ * σ)
  have hK_pos : 0 < K := by
    have hG1 := Real.Gamma_pos_of_pos (inv_pos.mpr hα)
    have hGq := Real.Gamma_pos_of_pos hq
    dsimp [K]; positivity
  have hcongr_real : EqOn
      (fun z : ℝ ↦ gammaPDFReal q 1 z * esepPDFReal θ (z ^ (-α⁻¹) * q ^ α⁻¹ * σ) ε α x)
      (fun z : ℝ ↦ K * (z ^ (q + α⁻¹ - 1) * Real.exp (-(1 + A) * z))) (Ioi 0) := by
    intro z (hz : 0 < z)
    dsimp only
    have hc : 0 < z ^ (-α⁻¹) * q ^ α⁻¹ * σ := by positivity
    rw [TauCeti.Probability.gammaPDFReal_of_nonneg hz.le,
      esepPDFReal_of_valid hc hε hα x]
    have hzinv : (z ^ (-α⁻¹))⁻¹ = z ^ α⁻¹ := by
      rw [Real.rpow_neg hz.le, inv_inv]
    have hzpow_combine : z ^ (q - 1) * z ^ α⁻¹ = z ^ (q + α⁻¹ - 1) := by
      rw [← Real.rpow_add hz]; congr 1; ring
    have hexp_arg : -(|x - θ| / (√2 * s_fac * (z ^ (-α⁻¹) * q ^ α⁻¹ * σ))) ^ α = -(A * z) := by
      have hden_pos : 0 < √2 * s_fac * (z ^ (-α⁻¹) * q ^ α⁻¹ * σ) := by positivity
      rw [Real.div_rpow (abs_nonneg _) hden_pos.le]
      have hden_pow : (√2 * s_fac * (z ^ (-α⁻¹) * q ^ α⁻¹ * σ)) ^ α =
          (2 : ℝ) ^ (α / 2) * s_fac ^ α * q * σ ^ α * z⁻¹ := by
        rw [Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) hs_pos.le,
          Real.mul_rpow (by positivity) hσ.le,
          Real.mul_rpow (by positivity) (by positivity),
          Real.sqrt_eq_rpow, ← Real.rpow_mul two_pos.le,
          ← Real.rpow_mul hz.le, ← Real.rpow_mul hq.le]
        have e1 : (1 : ℝ) / 2 * α = α / 2 := by ring
        have e2 : -α⁻¹ * α = -1 := by field_simp
        have e3 : α⁻¹ * α = 1 := inv_mul_cancel₀ hα.ne'
        rw [e1, e2, e3, Real.rpow_one, Real.rpow_neg_one]
        ring
      rw [hden_pow, div_eq_mul_inv, mul_inv, inv_inv, ← mul_assoc, ← div_eq_mul_inv]
    dsimp only [s_fac] at hexp_arg
    rw [Real.one_rpow, one_mul, hexp_arg]
    have hexp_sum : Real.exp (-z) * Real.exp (-(A * z)) = Real.exp (-(1 + A) * z) := by
      rw [← Real.exp_add]; congr 1; ring
    have hG1 : Real.Gamma α⁻¹ ≠ 0 := (Real.Gamma_pos_of_pos (inv_pos.mpr hα)).ne'
    have hGq : Real.Gamma q ≠ 0 := (Real.Gamma_pos_of_pos hq).ne'
    have hzp_ne : z ^ (-α⁻¹) ≠ 0 := (Real.rpow_pos_of_pos hz _).ne'
    have hqp_ne : q ^ α⁻¹ ≠ 0 := (Real.rpow_pos_of_pos hq _).ne'
    calc
      1 / Real.Gamma q * z ^ (q - 1) * Real.exp (-z) *
          (α / (2 * √2 * (z ^ (-α⁻¹) * q ^ α⁻¹ * σ) * Real.Gamma α⁻¹) * Real.exp (-(A * z)))
          = (α / (2 * √2 * Real.Gamma α⁻¹ * Real.Gamma q * q ^ α⁻¹ * σ)) *
              ((z ^ (-α⁻¹))⁻¹ * z ^ (q - 1)) * (Real.exp (-z) * Real.exp (-(A * z))) := by
            field_simp
      _ = K * (z ^ (q + α⁻¹ - 1) * Real.exp (-(1 + A) * z)) := by
            rw [hzinv, mul_comm (z ^ α⁻¹), hzpow_combine, hexp_sum]
            dsimp only [K]
            ring
  have hcongr_enn : ∀ᵐ z ∂volume.restrict (Ioi (0 : ℝ)),
      ENNReal.ofReal (gammaPDFReal q 1 z * esepPDFReal θ (z ^ (-α⁻¹) * q ^ α⁻¹ * σ) ε α x) =
        ENNReal.ofReal (K * (z ^ (q + α⁻¹ - 1) * Real.exp (-(1 + A) * z))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    exact congrArg ENNReal.ofReal (hcongr_real hz)
  have hm_gt : -1 < q + α⁻¹ - 1 := by
    have := inv_pos.mpr hα; linarith
  have hint0 : IntegrableOn (fun z : ℝ ↦ z ^ (q + α⁻¹ - 1) * Real.exp (-(1 + A) * z)) (Ioi 0) := by
    simpa only [Real.rpow_one] using
      integrableOn_rpow_mul_exp_neg_mul_rpow_Ioi h1A_pos hm_gt one_pos
  have hint : IntegrableOn (fun z : ℝ ↦ K * (z ^ (q + α⁻¹ - 1) * Real.exp (-(1 + A) * z)))
      (Ioi 0) :=
    hint0.const_mul K
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun z : ℝ ↦ K * (z ^ (q + α⁻¹ - 1) * Real.exp (-(1 + A) * z)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z (hz : 0 < z)
    positivity
  rw [lintegral_congr_ae hcongr_enn, ← ofReal_integral_eq_lintegral_ofReal hint hnn,
    integral_const_mul]
  have heval := integral_rpow_mul_exp_neg_mul_rpow_Ioi (β := 1 + A) (m := q + α⁻¹ - 1) (n := 1)
    h1A_pos hm_gt one_pos
  simp only [Real.rpow_one, sub_add_cancel, div_one, one_mul] at heval
  rw [heval, esgtPDF_def, esgtPDFReal_of_valid hσ hε hα hq x]
  congr 1
  have hB : ProbabilityTheory.beta α⁻¹ q =
      Real.Gamma α⁻¹ * Real.Gamma q / Real.Gamma (q + α⁻¹) := by
    rw [ProbabilityTheory.beta, add_comm α⁻¹ q]
  have hexp_eq : -((α * q + 1) / α) = -(q + α⁻¹) := by field_simp
  have h1A_pow : ((1 + A) ^ (q + α⁻¹))⁻¹ = (1 + A) ^ (-(q + α⁻¹)) := by
    rw [Real.rpow_neg h1A_pos.le]
  have hGsum : Real.Gamma (q + α⁻¹) ≠ 0 :=
    (Real.Gamma_pos_of_pos (add_pos hq (inv_pos.mpr hα))).ne'
  have hG1 : Real.Gamma α⁻¹ ≠ 0 := (Real.Gamma_pos_of_pos (inv_pos.mpr hα)).ne'
  have hGq : Real.Gamma q ≠ 0 := (Real.Gamma_pos_of_pos hq).ne'
  dsimp only [K, A, s_fac] at h1A_pow ⊢
  rw [hexp_eq, ← h1A_pow, hB, div_eq_mul_inv (Real.Gamma (q + α⁻¹))]
  field_simp

/-- **Measure-level ESGT scale-mixture identity**: pushing `(esepMeasure 0 σ ε α).prod
(gammaMeasure q 1)` forward under `(y₀, z) ↦ θ + y₀ z^{-α⁻¹} q^{α⁻¹}` yields
`esgtMeasure θ σ ε α q`. -/
theorem map_scaleMixture_esep_gamma {θ σ ε α q : ℝ} (hσ : 0 < σ) (hε : ε ∈ Ioo (-1) 1)
    (hα : 0 < α) (hq : 0 < q) :
    ((esepMeasure 0 σ ε α).prod (gammaMeasure q 1)).map
        (fun w : ℝ × ℝ ↦ θ + w.1 * w.2 ^ (-α⁻¹) * q ^ α⁻¹) =
      esgtMeasure θ σ ε α q := by
  let μ := esepMeasure 0 σ ε α
  let γ := gammaMeasure q 1
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_esepMeasure hσ hε hα
  let _ : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure hq one_pos
  let S : ℝ × ℝ → ℝ := fun w ↦ θ + w.1 * w.2 ^ (-α⁻¹) * q ^ α⁻¹
  let S_swap : ℝ × ℝ → ℝ := fun w ↦ θ + w.2 * w.1 ^ (-α⁻¹) * q ^ α⁻¹
  have hS_meas : Measurable S := by
    unfold S
    exact measurable_const.add
      ((measurable_fst.mul (measurable_snd.pow_const (-α⁻¹))).mul measurable_const)
  have hS_swap_meas : Measurable S_swap := by
    unfold S_swap
    exact measurable_const.add
      ((measurable_snd.mul (measurable_fst.pow_const (-α⁻¹))).mul measurable_const)
  have hswap : (μ.prod γ).map S = (γ.prod μ).map S_swap := by
    rw [← Measure.prod_swap, Measure.map_map hS_meas measurable_swap]
    rfl
  rw [hswap]
  ext s hs
  rw [Measure.map_apply hS_swap_meas hs, Measure.prod_apply (hS_swap_meas hs)]
  dsimp only [γ]
  have hslice_meas : Measurable (fun z : ℝ ↦ μ (Prod.mk z ⁻¹' (S_swap ⁻¹' s))) := by
    have heq : (fun z : ℝ ↦ μ (Prod.mk z ⁻¹' (S_swap ⁻¹' s))) =
        fun z : ℝ ↦ ∫⁻ y : ℝ, (S_swap ⁻¹' s).indicator (1 : ℝ × ℝ → ℝ≥0∞) (z, y) ∂μ := by
      ext z
      symm
      exact lintegral_indicator_one ((measurable_const.prodMk measurable_id) (hS_swap_meas hs))
    rw [heq]
    exact (measurable_one.indicator (hS_swap_meas hs)).lintegral_prod_right'
  rw [TauCeti.Probability.gammaMeasure_eq_withDensity_restrict_Ioi,
    lintegral_withDensity_eq_lintegral_mul _ (TauCeti.Probability.measurable_gammaPDF q 1)
      hslice_meas]
  have hslice : ∀ z ∈ Ioi (0 : ℝ),
      gammaPDF q 1 z * μ (Prod.mk z ⁻¹' (S_swap ⁻¹' s)) =
        ∫⁻ x in s, ENNReal.ofReal (gammaPDFReal q 1 z *
          esepPDFReal θ (z ^ (-α⁻¹) * q ^ α⁻¹ * σ) ε α x) := by
    intro z (hz : 0 < z)
    let cz : ℝ := z ^ (-α⁻¹) * q ^ α⁻¹
    have hcz : 0 < cz := by dsimp [cz]; positivity
    have hfun : (fun y₀ : ℝ ↦ S_swap (z, y₀)) = fun y₀ : ℝ ↦ θ + cz * y₀ := by
      ext y₀; dsimp [S_swap, cz]; ring
    have hpre_eq : Prod.mk z ⁻¹' (S_swap ⁻¹' s) = (fun y₀ : ℝ ↦ S_swap (z, y₀)) ⁻¹' s := rfl
    have hmap_z : μ.map (fun y₀ : ℝ ↦ θ + cz * y₀) = esepMeasure θ (cz * σ) ε α := by
      simpa [mul_zero, add_zero] using map_affine_pos_esepMeasure θ hcz 0 σ ε α
    rw [hpre_eq, hfun, ← Measure.map_apply (by fun_prop) hs, hmap_z, esepMeasure_def,
      withDensity_apply _ hs, ← lintegral_const_mul _ (measurable_esepPDF _ _ _ _)]
    refine setLIntegral_congr_fun hs fun x _ ↦ ?_
    rw [gammaPDF_of_nonneg hz.le, esepPDF_def, ← ENNReal.ofReal_mul (by positivity)]
    simp only [gammaPDFReal, hz.le, ↓reduceIte]
    rfl
  have hae_slice : ∀ᵐ z ∂volume.restrict (Ioi (0 : ℝ)),
      (gammaPDF q 1 * fun z ↦ μ (Prod.mk z ⁻¹' (S_swap ⁻¹' s))) z =
        ∫⁻ x in s, ENNReal.ofReal (gammaPDFReal q 1 z *
          esepPDFReal θ (z ^ (-α⁻¹) * q ^ α⁻¹ * σ) ε α x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    exact hslice z hz
  have hjoint_meas : AEMeasurable
      (fun p : ℝ × ℝ ↦ ENNReal.ofReal (gammaPDFReal q 1 p.1 *
        esepPDFReal θ (p.1 ^ (-α⁻¹) * q ^ α⁻¹ * σ) ε α p.2))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict s)) := by
    refine Measurable.aemeasurable (Measurable.ennreal_ofReal ?_)
    refine ((measurable_gammaPDFReal q 1).comp measurable_fst).mul ?_
    simp only [esepPDFReal_def]
    refine Measurable.ite (measurableSet_preimage
      (((measurable_fst.pow_const (-α⁻¹)).mul measurable_const).mul measurable_const)
      (measurableSet_Ioi.inter (MeasurableSet.const (ε ∈ Ioo (-1) 1 ∧ 0 < α)))) ?_ measurable_const
    refine Measurable.ite (isOpen_lt continuous_snd continuous_const).measurableSet ?_ ?_ <;>
      fun_prop
  rw [lintegral_congr_ae hae_slice, lintegral_lintegral_swap hjoint_meas, esgtMeasure_def,
    withDensity_apply _ hs]
  refine setLIntegral_congr_fun hs fun x _ ↦ ?_
  exact lintegral_gamma_mul_scaled_esepPDF_eq_esgtPDF hσ hε hα hq x

/-- **ESGT scale-mixture random-variate theorem** (product-power form): if
$Y_0 \sim \mathrm{ESEP}(0, \sigma, \varepsilon, \alpha)$ and $Z \sim \Gamma(q, 1)$ are independent
with $\sigma > 0$, $\varepsilon \in (-1, 1)$, $\alpha > 0$, and $q > 0$, then
$\theta + Y_0 Z^{-\alpha^{-1}} q^{\alpha^{-1}}$ has law `esgtMeasure θ σ ε α q`. -/
theorem hasLaw_esgt_of_esep_gamma {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y₀ Z : Ω → ℝ}
    (θ : ℝ) {σ ε α q : ℝ} (hσ : 0 < σ) (hε : ε ∈ Ioo (-1) 1) (hα : 0 < α) (hq : 0 < q)
    (hYZ : IndepFun Y₀ Z P)
    (hY₀ : HasLaw Y₀ (esepMeasure 0 σ ε α) P)
    (hZ : HasLaw Z (gammaMeasure q 1) P) :
    HasLaw (fun ω ↦ θ + Y₀ ω * (Z ω) ^ (-α⁻¹) * q ^ α⁻¹) (esgtMeasure θ σ ε α q) P := by
  let _ : IsProbabilityMeasure (gammaMeasure q 1) := isProbabilityMeasure_gammaMeasure hq one_pos
  let _ : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  have hpair : HasLaw (fun ω ↦ (Y₀ ω, Z ω))
      ((esepMeasure 0 σ ε α).prod (gammaMeasure q 1)) P :=
    hYZ.hasLaw_prod hY₀ hZ
  have htrans : HasLaw (fun w : ℝ × ℝ ↦ θ + w.1 * w.2 ^ (-α⁻¹) * q ^ α⁻¹)
      (esgtMeasure θ σ ε α q)
      ((esepMeasure 0 σ ε α).prod (gammaMeasure q 1)) := by
    refine ⟨?_, map_scaleMixture_esep_gamma hσ hε hα hq⟩
    exact (measurable_const.add
      ((measurable_fst.mul (measurable_snd.pow_const (-α⁻¹))).mul measurable_const)).aemeasurable
  exact htrans.fun_comp hpair

/-- **ESGT scale-mixture random-variate theorem** (`esgtScaleMixtureTransform` ratio-power form):
under the hypotheses of `hasLaw_esgt_of_esep_gamma`,
`esgtScaleMixtureTransform θ (Y₀ ω) (Z ω) α q` has law `esgtMeasure θ σ ε α q`. -/
theorem hasLaw_esgtScaleMixtureTransform {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₀ Z : Ω → ℝ} (θ : ℝ) {σ ε α q : ℝ} (hσ : 0 < σ) (hε : ε ∈ Ioo (-1) 1) (hα : 0 < α)
    (hq : 0 < q) (hYZ : IndepFun Y₀ Z P)
    (hY₀ : HasLaw Y₀ (esepMeasure 0 σ ε α) P)
    (hZ : HasLaw Z (gammaMeasure q 1) P) :
    HasLaw (fun ω ↦ esgtScaleMixtureTransform θ (Y₀ ω) (Z ω) α q)
      (esgtMeasure θ σ ε α q) P := by
  have hprod := hasLaw_esgt_of_esep_gamma θ hσ hε hα hq hYZ hY₀ hZ
  have hZpos : ∀ᵐ ω ∂P, 0 < Z ω :=
    (hZ.ae_iff (measurable_const.lt measurable_id)).mpr
      (TauCeti.Probability.ae_pos_gammaMeasure q 1)
  refine hprod.congr ?_
  filter_upwards [hZpos] with ω hω
  exact esgtScaleMixtureTransform_eq_mul_rpow hω hq

/-- **General-location $\mathrm{ESt}$ scale-mixture theorem**: if
$Y \sim \mathrm{ESEP}(\theta, \sigma, \varepsilon, 2)$ and $Z \sim \Gamma(\nu / 2, 1)$ are
independent with $\sigma > 0$, $\varepsilon \in (-1, 1)$, and $\nu > 0$, then the centered
scale-mixture $\theta + (Y - \theta) Z^{-1/2} (\nu / 2)^{1/2}$ has law `estMeasure θ σ ε ν`. -/
theorem hasLaw_est_of_esn_gamma {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y Z : Ω → ℝ}
    {θ σ ε ν : ℝ} (hσ : 0 < σ) (hε : ε ∈ Ioo (-1) 1) (hν : 0 < ν)
    (hYZ : IndepFun Y Z P)
    (hY : HasLaw Y (esepMeasure θ σ ε 2) P)
    (hZ : HasLaw Z (gammaMeasure (ν / 2) 1) P) :
    HasLaw (fun ω ↦ θ + (Y ω - θ) * (Z ω) ^ (-(1 / 2 : ℝ)) * (ν / 2) ^ ((1 / 2 : ℝ)))
      (estMeasure θ σ ε ν) P := by
  have hshift_map : (esepMeasure θ σ ε 2).map (fun y : ℝ ↦ -θ + 1 * y) =
      esepMeasure 0 σ ε 2 := by
    simpa using map_affine_pos_esepMeasure (-θ) one_pos θ σ ε 2
  have hshift : HasLaw (fun y : ℝ ↦ y - θ) (esepMeasure 0 σ ε 2) (esepMeasure θ σ ε 2) := by
    refine ⟨(measurable_id.sub measurable_const).aemeasurable, ?_⟩
    convert hshift_map using 2
    ext y; ring
  have hY₀ : HasLaw (fun ω ↦ Y ω - θ) (esepMeasure 0 σ ε 2) P := hshift.fun_comp hY
  have hYZ₀ : IndepFun (fun ω ↦ Y ω - θ) Z P :=
    hYZ.comp (measurable_id.sub measurable_const) measurable_id
  rw [estMeasure_eq_esgtMeasure]
  simpa only [one_div] using
    hasLaw_esgt_of_esep_gamma θ hσ hε two_pos (half_pos hν) hYZ₀ hY₀ hZ

/-- **Case III ($\theta = 0$) $\mathrm{ESt}$ simulation theorem**: if
$Y \sim \mathrm{ESEP}(0, \sigma, \varepsilon, 2)$ and $Z \sim \Gamma(\nu / 2, 1)$ are independent
with $\sigma > 0$, $\varepsilon \in (-1, 1)$, and $\nu > 0$, then
$Y Z^{-1/2} (\nu / 2)^{1/2}$ has law `estMeasure 0 σ ε ν`. -/
theorem hasLaw_est_zero_of_esn_gamma {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y Z : Ω → ℝ}
    {σ ε ν : ℝ} (hσ : 0 < σ) (hε : ε ∈ Ioo (-1) 1) (hν : 0 < ν)
    (hYZ : IndepFun Y Z P)
    (hY : HasLaw Y (esepMeasure 0 σ ε 2) P)
    (hZ : HasLaw Z (gammaMeasure (ν / 2) 1) P) :
    HasLaw (fun ω ↦ Y ω * (Z ω) ^ (-(1 / 2 : ℝ)) * (ν / 2) ^ ((1 / 2 : ℝ)))
      (estMeasure 0 σ ε ν) P := by
  simpa only [sub_zero, zero_add] using hasLaw_est_of_esn_gamma hσ hε hν hYZ hY hZ

/-! ### Part 3: Uncentered Step 6 expectation discrepancy for nonzero location -/

/-- Strict inequality $\sqrt{\nu / 2}\,\Gamma((\nu - 1)/2)/\Gamma(\nu / 2) > 1$ for every
$\nu > 1$, proved via the strict Jensen/variance gap $\mathbb{E}[\sqrt{W}]^2 \le \mathbb{E}[W] =
(\nu - 1)/2 < \nu / 2$ under $W \sim \Gamma((\nu - 1)/2, 1)$. -/
theorem one_lt_sqrt_half_mul_gamma_div_gamma {ν : ℝ} (hν : 1 < ν) :
    1 < √(ν / 2) * Real.Gamma ((ν - 1) / 2) / Real.Gamma (ν / 2) := by
  let a : ℝ := (ν - 1) / 2
  have ha : 0 < a := by dsimp [a]; linarith
  have hν_half : 0 < ν / 2 := by linarith
  let γa := gammaMeasure a 1
  let _ : IsProbabilityMeasure γa := isProbabilityMeasure_gammaMeasure ha one_pos
  have hint_half : Integrable (fun w : ℝ ↦ w ^ ((1 / 2 : ℝ))) γa :=
    (TauCeti.Probability.integrable_rpow_gammaMeasure_iff ha one_pos (1 / 2)).mpr (by linarith)
  have hint_id : Integrable (fun w : ℝ ↦ w) γa := by
    simpa using TauCeti.Probability.integrable_pow_gammaMeasure ha one_pos 1
  have hmean_half : (∫ w : ℝ, w ^ ((1 / 2 : ℝ)) ∂γa) =
      Real.Gamma (ν / 2) / Real.Gamma ((ν - 1) / 2) := by
    rw [TauCeti.Probability.integral_rpow_gammaMeasure ha one_pos (by linarith : -a < 1 / 2),
      Real.one_rpow, one_mul]
    congr 2
    dsimp [a]; ring
  have hmean_id : (∫ w : ℝ, w ∂γa) = a := by
    simpa using TauCeti.Probability.integral_id_gammaMeasure ha one_pos
  let m : ℝ := ∫ w : ℝ, w ^ ((1 / 2 : ℝ)) ∂γa
  have hsq_ae : (fun w : ℝ ↦ (w ^ ((1 / 2 : ℝ)) - m) ^ 2) =ᵐ[γa]
      fun w : ℝ ↦ w - 2 * m * w ^ ((1 / 2 : ℝ)) + m ^ 2 := by
    filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure a 1] with w (hw : 0 < w)
    have hw2 : (w ^ ((1 / 2 : ℝ))) ^ (2 : ℕ) = w := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hw.le]; norm_num
    calc
      (w ^ ((1 / 2 : ℝ)) - m) ^ 2
          = (w ^ ((1 / 2 : ℝ))) ^ (2 : ℕ) - 2 * m * w ^ ((1 / 2 : ℝ)) + m ^ 2 := by ring
      _ = w - 2 * m * w ^ ((1 / 2 : ℝ)) + m ^ 2 := by rw [hw2]
  have hnonneg : 0 ≤ ∫ w : ℝ, (w ^ ((1 / 2 : ℝ)) - m) ^ 2 ∂γa :=
    integral_nonneg fun _ ↦ sq_nonneg _
  rw [integral_congr_ae hsq_ae] at hnonneg
  have h1 : (∫ w : ℝ, (w - 2 * m * w ^ ((1 / 2 : ℝ)) + m ^ 2) ∂γa) =
      (∫ w : ℝ, (w - 2 * m * w ^ ((1 / 2 : ℝ))) ∂γa) + ∫ _ : ℝ, m ^ 2 ∂γa :=
    integral_add (hint_id.sub (hint_half.const_mul (2 * m))) (integrable_const (m ^ 2))
  have h2 : (∫ w : ℝ, (w - 2 * m * w ^ ((1 / 2 : ℝ))) ∂γa) =
      (∫ w : ℝ, w ∂γa) - ∫ w : ℝ, 2 * m * w ^ ((1 / 2 : ℝ)) ∂γa :=
    integral_sub hint_id (hint_half.const_mul (2 * m))
  rw [h1, h2, integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul,
    hmean_id] at hnonneg
  have hm_sq_le : m ^ 2 ≤ a := by dsimp [m] at hnonneg ⊢; nlinarith
  have hm_sq_lt : m ^ 2 < ν / 2 := by dsimp [a] at hm_sq_le; linarith
  have hG1 : 0 < Real.Gamma ((ν - 1) / 2) := Real.Gamma_pos_of_pos ha
  have hG2 : 0 < Real.Gamma (ν / 2) := Real.Gamma_pos_of_pos hν_half
  have hm_pos : 0 < m := by dsimp [m]; rw [hmean_half]; positivity
  have hm_lt : m < √(ν / 2) := by
    rw [← Real.sqrt_sq hm_pos.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hm_sq_lt
  dsimp [m] at hm_lt
  rw [hmean_half, div_lt_iff₀ hG1] at hm_lt
  rw [one_lt_div hG2]
  linarith

/-- Symmetric `estMeasure θ σ 0 ν` has expectation $\theta$ whenever $\sigma > 0$ and $\nu > 1$. -/
theorem integral_id_estMeasure_zero_skew {θ σ ν : ℝ} (hσ : 0 < σ) (hν : 1 < ν) :
    ∫ x : ℝ, x ∂estMeasure θ σ 0 ν = θ := by
  have hν_pos : 0 < ν := by linarith
  have hε0 : (0 : ℝ) ∈ Ioo (-1) 1 := by norm_num
  let _ : IsProbabilityMeasure (estMeasure θ σ 0 ν) :=
    isProbabilityMeasure_estMeasure hσ hε0 hν_pos
  have hint_abs : Integrable (fun x : ℝ ↦ |x - θ| ^ (1 : ℝ)) (estMeasure θ σ 0 ν) := by
    rw [estMeasure_eq_esgtMeasure]
    exact integrable_abs_sub_rpow_esgtMeasure hσ hε0 two_pos (half_pos hν_pos)
      (by norm_num) (by linarith)
  have hint_sub : Integrable (fun x : ℝ ↦ x - θ) (estMeasure θ σ 0 ν) := by
    refine Integrable.mono' hint_abs (measurable_id.sub measurable_const).aestronglyMeasurable ?_
    exact ae_of_all _ fun x ↦ by simp [Real.rpow_one]
  have hsub0 : ∫ x : ℝ, (x - θ) ∂estMeasure θ σ 0 ν = 0 := by
    have h := integral_sub_pow_estMeasure (θ := θ) hσ hε0 hν_pos (r := 1) (by exact_mod_cast hν)
    simpa using h
  have hdecomp : (fun x : ℝ ↦ x) = fun x : ℝ ↦ (x - θ) + θ := by ext x; ring
  rw [hdecomp, integral_add hint_sub (integrable_const θ), hsub0, integral_const, probReal_univ,
    smul_eq_mul, one_mul, zero_add]

/-- Symmetric `esepMeasure θ σ 0 2` has expectation $\theta$ whenever $\sigma > 0$. -/
theorem integral_id_esepMeasure_zero_two {θ σ : ℝ} (hσ : 0 < σ) :
    ∫ x : ℝ, x ∂esepMeasure θ σ 0 2 = θ := by
  have hε0 : (0 : ℝ) ∈ Ioo (-1) 1 := by norm_num
  let _ : IsProbabilityMeasure (esepMeasure θ σ 0 2) :=
    isProbabilityMeasure_esepMeasure hσ hε0 two_pos
  have hint_abs : Integrable (fun x : ℝ ↦ |x - θ| ^ (1 : ℝ)) (esepMeasure θ σ 0 2) :=
    integrable_abs_sub_rpow_esepMeasure hσ hε0 two_pos (by norm_num)
  have hint_sub : Integrable (fun x : ℝ ↦ x - θ) (esepMeasure θ σ 0 2) := by
    refine Integrable.mono' hint_abs (measurable_id.sub measurable_const).aestronglyMeasurable ?_
    exact ae_of_all _ fun x ↦ by simp [Real.rpow_one]
  have hsub0 : ∫ x : ℝ, (x - θ) ∂esepMeasure θ σ 0 2 = 0 := by
    have h := integral_sub_pow_esepMeasure (θ := θ) hσ hε0 two_pos 1
    simpa using h
  have hdecomp : (fun x : ℝ ↦ x) = fun x : ℝ ↦ (x - θ) + θ := by ext x; ring
  rw [hdecomp, integral_add hint_sub (integrable_const θ), hsub0, integral_const, probReal_univ,
    smul_eq_mul, one_mul, zero_add]

/-- **Uncentered Step 6 expectation discrepancy**: when $\theta \ne 0$, $\sigma > 0$, and $\nu > 2$
(for instance $\theta = 1, \sigma = 1, \varepsilon = 0, \nu = 3$), for any independent
$Y \sim \mathrm{ESEP}(\theta, \sigma, 0, 2)$ and $Z \sim \Gamma(\nu / 2, 1)$ on $(\Omega, P)$, the
uncentered product $Y Z^{-1/2} (\nu / 2)^{1/2}$ has expectation
$\theta \sqrt{\nu / 2}\,\Gamma((\nu - 1)/2)/\Gamma(\nu / 2) \ne \theta$, whereas
`estMeasure θ σ 0 ν` has expectation $\theta$; consequently the uncentered product does not have
law `estMeasure θ σ 0 ν`. -/
theorem counterexample_est_uncentered_scale_mixture_mean {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y Z : Ω → ℝ} {θ σ ν : ℝ} (hθ : θ ≠ 0) (hσ : 0 < σ) (hν : 2 < ν)
    (hYZ : IndepFun Y Z P)
    (hY : HasLaw Y (esepMeasure θ σ 0 2) P)
    (hZ : HasLaw Z (gammaMeasure (ν / 2) 1) P) :
    (∫ ω, Y ω * (Z ω) ^ (-(1 / 2 : ℝ)) * (ν / 2) ^ ((1 / 2 : ℝ)) ∂P) =
        θ * √(ν / 2) * Real.Gamma ((ν - 1) / 2) / Real.Gamma (ν / 2) ∧
      θ * √(ν / 2) * Real.Gamma ((ν - 1) / 2) / Real.Gamma (ν / 2) ≠ θ ∧
      (∫ x, x ∂estMeasure θ σ 0 ν) = θ ∧
      ¬ HasLaw (fun ω ↦ Y ω * (Z ω) ^ (-(1 / 2 : ℝ)) * (ν / 2) ^ ((1 / 2 : ℝ)))
          (estMeasure θ σ 0 ν) P := by
  have hν1 : 1 < ν := by linarith
  have hν_half : 0 < ν / 2 := by linarith
  let S : ℝ → ℝ := fun z ↦ z ^ (-(1 / 2 : ℝ)) * (ν / 2) ^ ((1 / 2 : ℝ))
  have hS_meas : Measurable S := (measurable_id.pow_const _).mul measurable_const
  have hind_YS : IndepFun Y (S ∘ Z) P := hYZ.comp measurable_id hS_meas
  have hEY : (∫ ω, Y ω ∂P) = θ := by
    rw [hY.integral_eq, integral_id_esepMeasure_zero_two hσ]
  have hES : (∫ ω, (S ∘ Z) ω ∂P) =
      √(ν / 2) * Real.Gamma ((ν - 1) / 2) / Real.Gamma (ν / 2) := by
    rw [hZ.integral_comp hS_meas.aestronglyMeasurable]
    dsimp only [S]
    rw [integral_mul_const,
      TauCeti.Probability.integral_rpow_gammaMeasure hν_half one_pos
        (by linarith : -(ν / 2) < -(1 / 2 : ℝ)),
      Real.one_rpow, one_mul, ← Real.sqrt_eq_rpow]
    have harg : ν / 2 + -(1 / 2 : ℝ) = (ν - 1) / 2 := by ring
    rw [harg]
    ring
  have hprod_mean : (∫ ω, Y ω * (Z ω) ^ (-(1 / 2 : ℝ)) * (ν / 2) ^ ((1 / 2 : ℝ)) ∂P) =
      θ * √(ν / 2) * Real.Gamma ((ν - 1) / 2) / Real.Gamma (ν / 2) := by
    have hassoc : (fun ω ↦ Y ω * (Z ω) ^ (-(1 / 2 : ℝ)) * (ν / 2) ^ ((1 / 2 : ℝ))) =
        fun ω ↦ Y ω * (S ∘ Z) ω := by
      ext ω; dsimp [S]; ring
    rw [hassoc,
      hind_YS.integral_fun_mul_eq_mul_integral hY.aemeasurable.aestronglyMeasurable
        (hS_meas.comp_aemeasurable hZ.aemeasurable).aestronglyMeasurable,
      hEY, hES]
    ring
  have hgt1 : 1 < √(ν / 2) * Real.Gamma ((ν - 1) / 2) / Real.Gamma (ν / 2) :=
    one_lt_sqrt_half_mul_gamma_div_gamma hν1
  have hne : θ * √(ν / 2) * Real.Gamma ((ν - 1) / 2) / Real.Gamma (ν / 2) ≠ θ := by
    intro heq
    have h1 : θ * (√(ν / 2) * Real.Gamma ((ν - 1) / 2) / Real.Gamma (ν / 2) - 1) = 0 := by
      calc
        θ * (√(ν / 2) * Real.Gamma ((ν - 1) / 2) / Real.Gamma (ν / 2) - 1)
            = θ * √(ν / 2) * Real.Gamma ((ν - 1) / 2) / Real.Gamma (ν / 2) - θ := by ring
        _ = 0 := sub_eq_zero.mpr heq
    rcases mul_eq_zero.mp h1 with hθ0 | hfac0
    · exact hθ hθ0
    · linarith
  have hest_mean : (∫ x, x ∂estMeasure θ σ 0 ν) = θ :=
    integral_id_estMeasure_zero_skew hσ hν1
  refine ⟨hprod_mean, hne, hest_mean, fun hLaw ↦ ?_⟩
  have hEq : (∫ ω, Y ω * (Z ω) ^ (-(1 / 2 : ℝ)) * (ν / 2) ^ ((1 / 2 : ℝ)) ∂P) =
      ∫ x, x ∂estMeasure θ σ 0 ν := hLaw.integral_eq
  rw [hprod_mean, hest_mean] at hEq
  exact hne hEq

/-- Concrete inhabited probability-space witness at $\theta = 1, \sigma = 1, \varepsilon = 0,
\nu = 3$ demonstrating that all hypotheses of `counterexample_est_uncentered_scale_mixture_mean`
are jointly satisfied and the uncentered product fails `estMeasure 1 1 0 3`. -/
theorem exists_uncentered_est_scale_mixture_counterexample :
    ∃ (P : Measure (ℝ × ℝ)),
      IsProbabilityMeasure P ∧
      IndepFun Prod.fst Prod.snd P ∧
      HasLaw Prod.fst (esepMeasure 1 1 0 2) P ∧
      HasLaw Prod.snd (gammaMeasure (3 / 2) 1) P ∧
      ¬ HasLaw (fun ω : ℝ × ℝ ↦ ω.1 * ω.2 ^ (-(1 / 2 : ℝ)) * (3 / 2 : ℝ) ^ ((1 / 2 : ℝ)))
          (estMeasure 1 1 0 3) P := by
  let μ := esepMeasure 1 1 0 2
  let γ := gammaMeasure (3 / 2) 1
  have hε0 : (0 : ℝ) ∈ Ioo (-1) 1 := by norm_num
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_esepMeasure one_pos hε0 two_pos
  let _ : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure (by norm_num) one_pos
  let P : Measure (ℝ × ℝ) := μ.prod γ
  have hY : HasLaw Prod.fst μ P := ⟨measurable_fst.aemeasurable, by simp [P, Measure.map_fst_prod]⟩
  have hZ : HasLaw Prod.snd γ P := ⟨measurable_snd.aemeasurable, by simp [P, Measure.map_snd_prod]⟩
  have hYZ : IndepFun Prod.fst Prod.snd P :=
    (indepFun_iff_hasLaw_prodMk_prod hY hZ).mpr HasLaw.id
  have hnot := (counterexample_est_uncentered_scale_mixture_mean
    (θ := 1) (σ := 1) (ν := 3) one_ne_zero one_pos (by norm_num) hYZ hY hZ).2.2.2
  exact ⟨P, inferInstance, hYZ, hY, hZ, hnot⟩

end Papers.arxiv_1707_05857
