module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ugo Bindini, "Marginals with finite repulsive cost", arXiv:1702.06301v5 (2017-02-21; Can. J. Math.
72 (2020), 373-391, DOI 10.4153/S0008414X18000664), https://arxiv.org/abs/1702.06301v5. Original
paper copyright (c) 2017 Ugo Bindini, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Papers.arxiv_1702_06301.Basic

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Sharpness of the Concentration Threshold `μ(ρ) < 1 / N`

This module formalizes Section 3 ("The condition (4) is sharp") of Ugo Bindini, *Marginals with
finite repulsive cost* (`arXiv:1702.06301v5`).

Given any repulsive modulus `ω`, dimension `d ≥ 1`, and particle count `N ≥ 2`, we construct a
radial probability density on `B(0, 1) \ {0} ⊆ ℝ^d` proportional to `ω'(‖x‖) / ‖x‖^{d-1}`, form the
marginal probability measure

`ρ = N⁻¹ δ_0 + ((N - 1) / N) ρ_rad`

with concentration `μ(ρ) = 1 / N`, and prove that every multi-marginal transport plan with
marginals `ρ` has infinite repulsive cost.

## Main declarations

* `sharpnessNormConst`: the spherical normalization constant `k = d · vol(B(0, 1)) · ω(1)`.
* `sharpnessRadialDensity`, `sharpnessRadialMeasure`: the normalized radial density on
  `B(0, 1) \ {0}` and its associated probability measure `ρ_rad`.
* `sharpnessMarginal`: the marginal `ρ = N⁻¹ δ_0 + ((N - 1) / N) ρ_rad` with
  `concentration (sharpnessMarginal N d ω) = (N : ℝ≥0∞)⁻¹`.
* `measure_exists_coord_eq_zero_of_lintegral_repulsiveCost_lt_top`,
  `measure_iUnion_hyperplane_zero_eq_one`, `measure_eq_sum_restrict_hyperplane_zero`: Lemma 3.1
  showing that any finite-cost symmetric coupling with marginals `ρ` avoids the diagonal and
  concentrates on the coordinate hyperplanes `{x_j = 0}`.
* `sharpnessSliceMeasure`, `eq_smul_sum_insertCoordMeasure_sharpnessSliceMeasure`,
  `restrict_map_eval_zero_sharpnessSliceMeasure`: hyperplane disintegration
  `P = N⁻¹ ∑_j Q ⊗_j δ_0` and identification of the one-particle marginal of `Q` on `{0}ᶜ`.
* `symMultiTransportCost_sharpnessMarginal_eq_top`, `multiTransportCost_sharpnessMarginal_eq_top`,
  `exists_marginal_concentration_eq_inv_multiTransportCost_eq_top`: sharpness theorems showing
  `C(ρ) = ∞` at `μ(ρ) = 1 / N`.

## Source correspondence

`arXiv:1702.06301v5`, Section 3 ("The condition (4) is sharp"):

* Normalization constant `k`: `sharpnessNormConst`, `sharpnessNormConst_pos`.
* Marginal construction (Equation (6)): `sharpnessRadialDensity`,
  `sharpnessRadialMeasure`, `sharpnessMarginal`, `concentration_sharpnessMarginal`.
* Lemma 3.1: `measure_exists_coord_eq_zero_of_lintegral_repulsiveCost_lt_top`,
  `measure_iUnion_hyperplane_zero_eq_one`, `measure_eq_sum_restrict_hyperplane_zero`.
* Hyperplane disintegration and radial divergence contradiction:
  `sharpnessSliceMeasure`, `eq_smul_sum_insertCoordMeasure_sharpnessSliceMeasure`,
  `restrict_map_eval_zero_sharpnessSliceMeasure`,
  `lintegral_repulsiveCost_eq_top_of_sharpnessMarginal`,
  `symMultiTransportCost_sharpnessMarginal_eq_top`,
  `multiTransportCost_sharpnessMarginal_eq_top`,
  `exists_marginal_concentration_eq_inv_multiTransportCost_eq_top`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology intervalIntegral

namespace Papers.arxiv_1702_06301

/-! ### Normalization constant, radial probability measure, and marginal `ρ` -/

/-- The normalization constant `k = d · volume.real (Metric.ball 0 1) · ω 1` for the radial
density on `B(0, 1) \ {0} ⊆ EuclideanSpace ℝ (Fin d)`. -/
def sharpnessNormConst (d : ℕ) (ω : ℝ → ℝ) : ℝ :=
  (d : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) * ω 1

theorem sharpnessNormConst_def (d : ℕ) (ω : ℝ → ℝ) :
    sharpnessNormConst d ω =
      (d : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) * ω 1 :=
  rfl

private lemma dim_mul_measureReal_unitBall_pos (d : ℕ) [NeZero d] :
    0 < (d : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  have hd : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  have hball_pos : 0 < volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self zero_lt_one⟩
  have hball_real : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    ENNReal.toReal_pos hball_pos.ne' measure_ball_lt_top.ne
  exact mul_pos hd hball_real

/-- For `d ≥ 1` (`[NeZero d]`) and a repulsive modulus `ω`, `sharpnessNormConst d ω` is strictly
positive. -/
theorem sharpnessNormConst_pos (d : ℕ) [NeZero d] {ω : ℝ → ℝ} (hω : IsRepulsiveModulus ω) :
    0 < sharpnessNormConst d ω :=
  mul_pos (dim_mul_measureReal_unitBall_pos d) (hω.pos_of_pos zero_lt_one)

namespace IsRepulsiveModulus

/-- The derivative of a repulsive modulus is non-negative at every `r > 0`. -/
theorem deriv_nonneg_of_pos {ω : ℝ → ℝ} (hω : IsRepulsiveModulus ω) {r : ℝ} (hr : 0 < r) :
    0 ≤ deriv ω r := by
  rw [← derivWithin_of_isOpen isOpen_Ioi hr]
  exact (hω.2.1.monotoneOn.mono Ioi_subset_Ici_self).derivWithin_nonneg

/-- The derivative `deriv ω` is Lebesgue integrable on `(0, 1)`. -/
theorem integrableOn_deriv_Ioo {ω : ℝ → ℝ} (hω : IsRepulsiveModulus ω) :
    IntegrableOn (deriv ω) (Ioo (0 : ℝ) 1) volume := by
  rw [← integrableOn_Ioc_iff_integrableOn_Ioo]
  refine intervalIntegral.integrableOn_deriv_of_nonneg (hω.continuousOn_Icc (le_refl 0))
    (fun r hr ↦ ?_) (fun r hr ↦ hω.deriv_nonneg_of_pos hr.1)
  exact ((hω.2.2.1 r hr.1).differentiableAt (Ioi_mem_nhds hr.1)).hasDerivAt

/-- By the Fundamental Theorem of Calculus, `∫ r in Ioo 0 1, deriv ω r = ω 1`. -/
theorem integral_deriv_Ioo_eq {ω : ℝ → ℝ} (hω : IsRepulsiveModulus ω) :
    ∫ r in Ioo (0 : ℝ) 1, deriv ω r = ω 1 := by
  have hint : IntervalIntegrable (deriv ω) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one,
      integrableOn_Ioc_iff_integrableOn_Ioo]
    exact hω.integrableOn_deriv_Ioo
  have hftc : ∫ r in (0 : ℝ)..1, deriv ω r = ω 1 - ω 0 := by
    refine intervalIntegral.integral_deriv_eq_sub_uIoo ?_ (fun r hr ↦ ?_) hint
    · simpa only [uIcc_of_le zero_le_one] using hω.continuousOn_Icc (le_refl 0)
    · rw [uIoo_of_le zero_le_one] at hr
      exact (hω.2.2.1 r hr.1).differentiableAt (Ioi_mem_nhds hr.1)
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one, hftc,
    hω.2.2.2, sub_zero]

end IsRepulsiveModulus

/-- The radial density `ω'(‖x‖) / (k · ‖x‖^{d - 1})` supported on `B(0, 1) \ {0}`. -/
def sharpnessRadialDensity (d : ℕ) (ω : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 \ {0}).indicator
    (fun y ↦ ENNReal.ofReal (deriv ω ‖y‖ / (sharpnessNormConst d ω * ‖y‖ ^ (d - 1)))) x

theorem sharpnessRadialDensity_def (d : ℕ) (ω : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    sharpnessRadialDensity d ω x =
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 \ {0}).indicator
        (fun y ↦ ENNReal.ofReal (deriv ω ‖y‖ / (sharpnessNormConst d ω * ‖y‖ ^ (d - 1)))) x :=
  rfl

/-- The radial density `sharpnessRadialDensity d ω` is Borel measurable. -/
theorem measurable_sharpnessRadialDensity (d : ℕ) (ω : ℝ → ℝ) :
    Measurable (sharpnessRadialDensity d ω) := by
  have hset : MeasurableSet (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 \ {0}) :=
    measurableSet_ball.diff (measurableSet_singleton 0)
  have hval : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (deriv ω ‖x‖ / (sharpnessNormConst d ω * ‖x‖ ^ (d - 1)))) := by
    refine ENNReal.measurable_ofReal.comp (Measurable.div ?_ ?_)
    · exact (measurable_deriv ω).comp continuous_norm.measurable
    · exact measurable_const.mul (continuous_norm.measurable.pow_const (d - 1))
  exact hval.indicator hset

/-- The normalized radial probability measure on `EuclideanSpace ℝ (Fin d)` with density
`sharpnessRadialDensity d ω` with respect to Lebesgue measure. -/
def sharpnessRadialMeasure (d : ℕ) (ω : ℝ → ℝ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  volume.withDensity (sharpnessRadialDensity d ω)

theorem sharpnessRadialMeasure_def (d : ℕ) (ω : ℝ → ℝ) :
    sharpnessRadialMeasure d ω = volume.withDensity (sharpnessRadialDensity d ω) :=
  rfl

private lemma nontrivial_euclideanSpace_of_neZero (d : ℕ) [NeZero d] :
    Nontrivial (EuclideanSpace ℝ (Fin d)) := by
  have : Nonempty (Fin d) := ⟨⟨0, NeZero.pos d⟩⟩
  infer_instance

/-- Every singleton has zero mass under `sharpnessRadialMeasure d ω`. -/
theorem sharpnessRadialMeasure_singleton (d : ℕ) [NeZero d] (ω : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    sharpnessRadialMeasure d ω {x} = 0 := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_of_neZero d
  rw [sharpnessRadialMeasure_def, withDensity_apply _ (measurableSet_singleton x)]
  exact setLIntegral_measure_zero {x} _ (measure_singleton x)

private def sharpnessRadialProfile (d : ℕ) (ω : ℝ → ℝ) (r : ℝ) : ℝ :=
  deriv ω r / (sharpnessNormConst d ω * r ^ (d - 1))

private lemma sharpnessRadialProfile_nonneg (d : ℕ) [NeZero d] {ω : ℝ → ℝ}
    (hω : IsRepulsiveModulus ω) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    0 ≤ sharpnessRadialProfile d ω r := by
  have hk : 0 < sharpnessNormConst d ω := sharpnessNormConst_pos d hω
  have hpow : 0 < r ^ (d - 1) := pow_pos hr.1 (d - 1)
  exact div_nonneg (hω.deriv_nonneg_of_pos hr.1) (mul_pos hk hpow).le

private lemma sharpnessRadialDensity_eq_ofReal_indicator (d : ℕ) (ω : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    sharpnessRadialDensity d ω x =
      ENNReal.ofReal ((Ioo (0 : ℝ) 1).indicator (sharpnessRadialProfile d ω) ‖x‖) := by
  have hmem : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 \ {0} ↔ ‖x‖ ∈ Ioo (0 : ℝ) 1 := by
    simp [Metric.mem_ball, dist_zero_right, norm_pos_iff, and_comm]
  rw [sharpnessRadialDensity_def]
  by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 \ {0}
  · have hxr : ‖x‖ ∈ Ioo (0 : ℝ) 1 := hmem.mp hx
    simp [indicator_of_mem hx, indicator_of_mem hxr, sharpnessRadialProfile]
  · have hxr : ‖x‖ ∉ Ioo (0 : ℝ) 1 := fun h ↦ hx (hmem.mpr h)
    simp [indicator_of_notMem hx, indicator_of_notMem hxr]

private lemma integrable_indicator_sharpnessRadialProfile (d : ℕ) [NeZero d] {ω : ℝ → ℝ}
    (hω : IsRepulsiveModulus ω) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      (Ioo (0 : ℝ) 1).indicator (sharpnessRadialProfile d ω) ‖x‖) volume := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_of_neZero d
  have hfinrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  rw [integrable_fun_norm_addHaar volume, hfinrank]
  have hint_prod : IntegrableOn (fun y : ℝ ↦ (sharpnessNormConst d ω)⁻¹ * deriv ω y)
      (Ioo (0 : ℝ) 1) volume :=
    hω.integrableOn_deriv_Ioo.const_mul (sharpnessNormConst d ω)⁻¹
  have hint_ind : Integrable ((Ioo (0 : ℝ) 1).indicator
      (fun y : ℝ ↦ (sharpnessNormConst d ω)⁻¹ * deriv ω y)) volume :=
    (integrable_indicator_iff measurableSet_Ioo).mpr hint_prod
  refine hint_ind.integrableOn.congr_fun (fun y hy ↦ ?_) measurableSet_Ioi
  by_cases hy1 : y < 1
  · have hy_mem : y ∈ Ioo (0 : ℝ) 1 := ⟨hy, hy1⟩
    have hy_ne : y ≠ 0 := ne_of_gt hy
    simp only [indicator_of_mem hy_mem, sharpnessRadialProfile, smul_eq_mul]
    field_simp [hy_ne]
  · have hy_nmem : y ∉ Ioo (0 : ℝ) 1 := fun h ↦ hy1 h.2
    simp [indicator_of_notMem hy_nmem]

/-- The radial measure `sharpnessRadialMeasure d ω` is a probability measure. -/
theorem sharpnessRadialMeasure_univ (d : ℕ) [NeZero d] {ω : ℝ → ℝ} (hω : IsRepulsiveModulus ω) :
    sharpnessRadialMeasure d ω Set.univ = 1 := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_of_neZero d
  have hfinrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  rw [sharpnessRadialMeasure_def, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ (α := EuclideanSpace ℝ (Fin d))]
  simp_rw [sharpnessRadialDensity_eq_ofReal_indicator d ω]
  have hint := integrable_indicator_sharpnessRadialProfile d hω
  rw [← ofReal_integral_eq_lintegral_ofReal (μ := volume) hint]
  · have hpolar := integral_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin d)))
      ((Ioo (0 : ℝ) 1).indicator (sharpnessRadialProfile d ω))
    rw [hfinrank] at hpolar
    have hrad : ∫ y in Ioi (0 : ℝ), y ^ (d - 1) •
        (Ioo (0 : ℝ) 1).indicator (sharpnessRadialProfile d ω) y =
        (sharpnessNormConst d ω)⁻¹ * ω 1 := by
      have hcongr : Set.EqOn
          (fun y : ℝ ↦ y ^ (d - 1) • (Ioo (0 : ℝ) 1).indicator (sharpnessRadialProfile d ω) y)
          ((Ioo (0 : ℝ) 1).indicator (fun y : ℝ ↦ (sharpnessNormConst d ω)⁻¹ * deriv ω y))
          (Ioi (0 : ℝ)) := by
        intro y hy
        by_cases hy1 : y < 1
        · have hy_mem : y ∈ Ioo (0 : ℝ) 1 := ⟨hy, hy1⟩
          have hy_ne : y ≠ 0 := ne_of_gt hy
          simp only [indicator_of_mem hy_mem, sharpnessRadialProfile, smul_eq_mul]
          field_simp [hy_ne]
        · have hy_nmem : y ∉ Ioo (0 : ℝ) 1 := fun h ↦ hy1 h.2
          simp [indicator_of_notMem hy_nmem]
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
        integral_indicator measurableSet_Ioo,
        Measure.restrict_restrict measurableSet_Ioo,
        inter_eq_left.mpr Ioo_subset_Ioi_self,
        integral_const_mul, hω.integral_deriv_Ioo_eq]
    have hk_ne : sharpnessNormConst d ω ≠ 0 := (sharpnessNormConst_pos d hω).ne'
    have hω1_ne : ω 1 ≠ 0 := (hω.pos_of_pos zero_lt_one).ne'
    have hdball_ne : (d : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≠ 0 :=
      (dim_mul_measureReal_unitBall_pos d).ne'
    have hval : ∫ x : EuclideanSpace ℝ (Fin d),
        (Ioo (0 : ℝ) 1).indicator (sharpnessRadialProfile d ω) ‖x‖ = 1 := by
      rw [hpolar, hrad, nsmul_eq_mul, smul_eq_mul, sharpnessNormConst_def]
      field_simp [hk_ne, hω1_ne]
      exact div_self hdball_ne
    rw [hval, ENNReal.ofReal_one]
  · filter_upwards with x
    by_cases hx : ‖x‖ ∈ Ioo (0 : ℝ) 1
    · rw [indicator_of_mem hx]
      exact sharpnessRadialProfile_nonneg d hω hx
    · simp [indicator_of_notMem hx]

/-- `IsProbabilityMeasure` witness for `sharpnessRadialMeasure d ω`. -/
theorem isProbabilityMeasure_sharpnessRadialMeasure (d : ℕ) [NeZero d] {ω : ℝ → ℝ}
    (hω : IsRepulsiveModulus ω) :
    IsProbabilityMeasure (sharpnessRadialMeasure d ω) where
  measure_univ := sharpnessRadialMeasure_univ d hω

/-- The sharpness marginal `ρ = N⁻¹ δ_0 + ((N - 1) / N) ρ_rad` on `EuclideanSpace ℝ (Fin d)`. -/
def sharpnessMarginal (N d : ℕ) (ω : ℝ → ℝ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (N : ℝ≥0∞)⁻¹ • Measure.dirac 0 +
    (((N - 1 : ℕ) : ℝ≥0∞) * (N : ℝ≥0∞)⁻¹) • sharpnessRadialMeasure d ω

theorem sharpnessMarginal_def (N d : ℕ) (ω : ℝ → ℝ) :
    sharpnessMarginal N d ω =
      (N : ℝ≥0∞)⁻¹ • Measure.dirac 0 +
        (((N - 1 : ℕ) : ℝ≥0∞) * (N : ℝ≥0∞)⁻¹) • sharpnessRadialMeasure d ω :=
  rfl

/-- For `N ≥ 2`, `d ≥ 1` (`[NeZero d]`), and a repulsive modulus `ω`, `sharpnessMarginal N d ω` is
a probability measure. -/
theorem sharpnessMarginal_univ {N d : ℕ} (hN : 2 ≤ N) [NeZero d] {ω : ℝ → ℝ}
    (hω : IsRepulsiveModulus ω) :
    sharpnessMarginal N d ω Set.univ = 1 := by
  rw [sharpnessMarginal_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.dirac_apply_of_mem (mem_univ 0), sharpnessRadialMeasure_univ d hω, mul_one, mul_one,
    ← one_add_mul]
  have hsum : (1 : ℝ≥0∞) + ((N - 1 : ℕ) : ℝ≥0∞) = (N : ℝ≥0∞) := by
    rw [add_comm]
    exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N)
  have hN0 : (N : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hNtop : (N : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top N
  rw [hsum, ENNReal.mul_inv_cancel hN0 hNtop]

/-- `IsProbabilityMeasure` witness for `sharpnessMarginal N d ω`. -/
theorem isProbabilityMeasure_sharpnessMarginal {N d : ℕ} (hN : 2 ≤ N) [NeZero d] {ω : ℝ → ℝ}
    (hω : IsRepulsiveModulus ω) :
    IsProbabilityMeasure (sharpnessMarginal N d ω) where
  measure_univ := sharpnessMarginal_univ hN hω

/-- The singleton `{0}` has mass `N⁻¹` under `sharpnessMarginal N d ω`. -/
@[simp]
theorem sharpnessMarginal_singleton_zero (N d : ℕ) [NeZero d] (ω : ℝ → ℝ) :
    sharpnessMarginal N d ω {0} = (N : ℝ≥0∞)⁻¹ := by
  rw [sharpnessMarginal_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.dirac_apply_of_mem (mem_singleton 0), sharpnessRadialMeasure_singleton d ω 0,
    mul_one, mul_zero, add_zero]

/-- Every singleton `{x}` with `x ≠ 0` has zero mass under `sharpnessMarginal N d ω`. -/
theorem sharpnessMarginal_singleton_of_ne_zero (N d : ℕ) [NeZero d] (ω : ℝ → ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    sharpnessMarginal N d ω {x} = 0 := by
  rw [sharpnessMarginal_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.dirac_apply' 0 (measurableSet_singleton x), indicator_of_notMem (by simp [hx.symm]),
    sharpnessRadialMeasure_singleton d ω x, mul_zero, mul_zero, add_zero]

/-- The concentration `μ(ρ)` of `sharpnessMarginal N d ω` equals `N⁻¹`. -/
theorem concentration_sharpnessMarginal (N d : ℕ) [NeZero d] (ω : ℝ → ℝ) :
    concentration (sharpnessMarginal N d ω) = (N : ℝ≥0∞)⁻¹ := by
  refine le_antisymm ?_ ?_
  · refine concentration_le_iff.mpr fun x ↦ ?_
    by_cases hx : x = 0
    · subst hx
      simp
    · rw [sharpnessMarginal_singleton_of_ne_zero N d ω hx]
      exact bot_le
  · rw [← sharpnessMarginal_singleton_zero N d ω]
    exact le_concentration (sharpnessMarginal N d ω) 0

/-! ### Lemma 3.1: concentration on the coordinate hyperplanes `{x_j = 0}` -/

/-- Lemma 3.1(i): if `P` has finite repulsive cost, then the collision
set `{x | ∃ i ≠ j, x i = x j}` has `P`-measure zero. -/
theorem measure_exists_coord_eq_zero_of_lintegral_repulsiveCost_lt_top {N d : ℕ} {ω : ℝ → ℝ}
    (hω : IsRepulsiveModulus ω) {P : Measure (Fin N → EuclideanSpace ℝ (Fin d))}
    (hcost : ∫⁻ x, repulsiveCost ω x ∂P < ⊤) :
    P {x | ∃ i j : Fin N, i ≠ j ∧ x i = x j} = 0 := by
  have hae : ∀ᵐ x ∂P, repulsiveCost ω x < ⊤ :=
    ae_lt_top (measurable_repulsiveCost hω) hcost.ne
  rw [ae_iff] at hae
  refine measure_mono_null (fun x hx ↦ ?_) hae
  rcases hx with ⟨i, j, hij, hxeq⟩
  simp [repulsiveCost_eq_top_of_eq hω hij hxeq]

private lemma measure_biUnion_hyperplane_zero {N d : ℕ}
    {P : Measure (Fin N → EuclideanSpace ℝ (Fin d))}
    (hinter : ∀ i j : Fin N, i ≠ j → P ({x | x i = 0} ∩ {x | x j = 0}) = 0)
    (s : Finset (Fin N)) :
    P (⋃ j ∈ s, {x | x j = 0}) = ∑ j ∈ s, P {x | x j = 0} := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
      have hmeas : MeasurableSet (⋃ j ∈ s, {x : Fin N → EuclideanSpace ℝ (Fin d) | x j = 0}) :=
        Finset.measurableSet_biUnion s fun j _ ↦
          (measurable_pi_apply j) (measurableSet_singleton 0)
      have hdisj : P ({x | x a = 0} ∩ ⋃ j ∈ s, {x | x j = 0}) = 0 := by
        rw [inter_iUnion₂]
        refine (measure_biUnion_null_iff s.countable_toSet).mpr fun j hj ↦ ?_
        exact hinter a j fun h_eq ↦ ha (h_eq ▸ hj)
      have hun := measure_union_add_inter {x : Fin N → EuclideanSpace ℝ (Fin d) | x a = 0} hmeas
        (μ := P)
      rw [hdisj, add_zero, ih] at hun
      exact hun

/-- Lemma 3.1(ii): any finite-cost coupling `P` with marginals
`sharpnessMarginal N d ω` concentrates full mass on `⋃ j, {x | x j = 0}`. -/
theorem measure_iUnion_hyperplane_zero_eq_one {N d : ℕ} (hN : 2 ≤ N) [NeZero d] {ω : ℝ → ℝ}
    (hω : IsRepulsiveModulus ω) {P : Measure (Fin N → EuclideanSpace ℝ (Fin d))}
    (hP : TauCeti.Measure.IsMultiCoupling P (fun _ ↦ sharpnessMarginal N d ω))
    (hcost : ∫⁻ x, repulsiveCost ω x ∂P < ⊤) :
    P (⋃ j : Fin N, {x | x j = 0}) = 1 := by
  have hdiag : P {x | ∃ i j : Fin N, i ≠ j ∧ x i = x j} = 0 :=
    measure_exists_coord_eq_zero_of_lintegral_repulsiveCost_lt_top hω hcost
  have hinter : ∀ i j : Fin N, i ≠ j → P ({x | x i = 0} ∩ {x | x j = 0}) = 0 := by
    intro i j hij
    refine measure_mono_null (fun x hx ↦ ?_) hdiag
    exact ⟨i, j, hij, hx.1.trans hx.2.symm⟩
  have hcoord : ∀ j : Fin N, P {x | x j = 0} = (N : ℝ≥0∞)⁻¹ := by
    intro j
    have heq : P {x | x j = 0} = (P.map (Function.eval j)) {0} := by
      rw [Measure.map_apply (measurable_pi_apply j) (measurableSet_singleton 0)]
      rfl
    rw [heq, hP.marginal_eq j, sharpnessMarginal_singleton_zero]
  have hunion : (⋃ j : Fin N, {x : Fin N → EuclideanSpace ℝ (Fin d) | x j = 0}) =
      ⋃ j ∈ (Finset.univ : Finset (Fin N)), {x | x j = 0} := by
    simp
  rw [hunion, measure_biUnion_hyperplane_zero hinter]
  simp only [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hN0 : (N : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hNtop : (N : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top N
  exact ENNReal.mul_inv_cancel hN0 hNtop

/-- Decomposition `P = ∑ j, P|_{x_j = 0}` following from Lemma 3.1. -/
theorem measure_eq_sum_restrict_hyperplane_zero {N d : ℕ} (hN : 2 ≤ N) [NeZero d] {ω : ℝ → ℝ}
    (hω : IsRepulsiveModulus ω) {P : Measure (Fin N → EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure P]
    (hP : TauCeti.Measure.IsMultiCoupling P (fun _ ↦ sharpnessMarginal N d ω))
    (hcost : ∫⁻ x, repulsiveCost ω x ∂P < ⊤) :
    P = ∑ j : Fin N, P.restrict {x | x j = 0} := by
  classical
  have hunion_one : P (⋃ j : Fin N, {x | x j = 0}) = 1 :=
    measure_iUnion_hyperplane_zero_eq_one hN hω hP hcost
  have hunion_meas :
      MeasurableSet (⋃ j : Fin N, {x : Fin N → EuclideanSpace ℝ (Fin d) | x j = 0}) :=
    MeasurableSet.iUnion fun j ↦ (measurable_pi_apply j) (measurableSet_singleton 0)
  have hcompl_null : P (⋃ j : Fin N, {x | x j = 0})ᶜ = 0 := by
    rw [prob_compl_eq_zero_iff hunion_meas]
    exact hunion_one
  have hdiag : P {x | ∃ i j : Fin N, i ≠ j ∧ x i = x j} = 0 :=
    measure_exists_coord_eq_zero_of_lintegral_repulsiveCost_lt_top hω hcost
  ext A hA
  have hA_eq : P A = P (A ∩ ⋃ j : Fin N, {x | x j = 0}) := by
    rw [← measure_inter_add_sdiff A hunion_meas, Set.sdiff_eq,
      measure_mono_null inter_subset_right hcompl_null, add_zero]
  have hsum_apply : (∑ j : Fin N, P.restrict {x | x j = 0}) A =
      ∑ j : Fin N, P.restrict {x | x j = 0} A := by
    induction (Finset.univ : Finset (Fin N)) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  rw [hA_eq, hsum_apply, inter_iUnion]
  have hinterA : ∀ i j : Fin N, i ≠ j →
      P ((A ∩ {x | x i = 0}) ∩ (A ∩ {x | x j = 0})) = 0 := by
    intro i j hij
    refine measure_mono_null (fun x hx ↦ ?_) hdiag
    exact ⟨i, j, hij, hx.1.2.trans hx.2.2.symm⟩
  have hbi : (⋃ j : Fin N, A ∩ {x : Fin N → EuclideanSpace ℝ (Fin d) | x j = 0}) =
      ⋃ j ∈ (Finset.univ : Finset (Fin N)), A ∩ {x | x j = 0} := by
    simp
  rw [hbi]
  have hind : P (⋃ j ∈ (Finset.univ : Finset (Fin N)), A ∩ {x | x j = 0}) =
      ∑ j ∈ (Finset.univ : Finset (Fin N)), P (A ∩ {x | x j = 0}) := by
    induction (Finset.univ : Finset (Fin N)) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
        have hmeas_s : MeasurableSet
            (⋃ j ∈ s, A ∩ {x : Fin N → EuclideanSpace ℝ (Fin d) | x j = 0}) :=
          Finset.measurableSet_biUnion s fun j _ ↦
            hA.inter ((measurable_pi_apply j) (measurableSet_singleton 0))
        have hdisj : P ((A ∩ {x | x a = 0}) ∩
            ⋃ j ∈ s, A ∩ {x | x j = 0}) = 0 := by
          rw [inter_iUnion₂]
          refine (measure_biUnion_null_iff s.countable_toSet).mpr fun j hj ↦ ?_
          exact hinterA a j fun h_eq ↦ ha (h_eq ▸ hj)
        have hun := measure_union_add_inter
          (A ∩ {x : Fin N → EuclideanSpace ℝ (Fin d) | x a = 0}) hmeas_s (μ := P)
        rw [hdisj, add_zero, ih] at hun
        exact hun
  rw [hind]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Measure.restrict_apply hA]

/-! ### Hyperplane disintegration `P = N⁻¹ ∑_j Q ⊗_j δ_0` -/

/-- The sub-probability slice `Q₀ = (P|_{x_0 = 0}) ∘ (Fin.removeNth 0)⁻¹` on `Fin M → ℝ^d`. -/
def sharpnessSliceSubMeasure {M d : ℕ}
    (P : Measure (Fin (M + 1) → EuclideanSpace ℝ (Fin d))) :
    Measure (Fin M → EuclideanSpace ℝ (Fin d)) :=
  (P.restrict {x | x 0 = 0}).map (Fin.removeNth 0)

theorem sharpnessSliceSubMeasure_def {M d : ℕ}
    (P : Measure (Fin (M + 1) → EuclideanSpace ℝ (Fin d))) :
    sharpnessSliceSubMeasure P = (P.restrict {x | x 0 = 0}).map (Fin.removeNth 0) :=
  rfl

/-- The normalized hyperplane slice `Q = (M + 1) • Q₀` on `Fin M → ℝ^d`. -/
def sharpnessSliceMeasure {M d : ℕ}
    (P : Measure (Fin (M + 1) → EuclideanSpace ℝ (Fin d))) :
    Measure (Fin M → EuclideanSpace ℝ (Fin d)) :=
  ((M + 1 : ℕ) : ℝ≥0∞) • sharpnessSliceSubMeasure P

theorem sharpnessSliceMeasure_def {M d : ℕ}
    (P : Measure (Fin (M + 1) → EuclideanSpace ℝ (Fin d))) :
    sharpnessSliceMeasure P = ((M + 1 : ℕ) : ℝ≥0∞) • sharpnessSliceSubMeasure P :=
  rfl

private lemma measurable_removeNth {M : ℕ} {X : Type*} [MeasurableSpace X] (j : Fin (M + 1)) :
    Measurable (Fin.removeNth (α := fun _ ↦ X) j) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (j.succAbove i)

private lemma measurable_insertNth' {M : ℕ} {X : Type*} [MeasurableSpace X] (j : Fin (M + 1)) :
    Measurable (fun p : (Fin M → X) × X ↦ Fin.insertNth (α := fun _ ↦ X) j p.2 p.1) := by
  refine measurable_pi_iff.mpr fun k ↦ ?_
  by_cases hk : k = j
  · subst hk
    simpa using measurable_snd
  · rcases Fin.exists_succAbove_eq hk with ⟨i, rfl⟩
    simp only [Fin.insertNth_apply_succAbove]
    exact (measurable_pi_apply i).comp measurable_fst

/-- `sharpnessSliceMeasure P` is a probability measure whenever `P` has `0`-th marginal
`sharpnessMarginal (M + 1) d ω`. -/
theorem sharpnessSliceMeasure_univ {M d : ℕ} [NeZero d] {ω : ℝ → ℝ}
    {P : Measure (Fin (M + 1) → EuclideanSpace ℝ (Fin d))}
    (hP : TauCeti.Measure.IsMultiCoupling P (fun _ ↦ sharpnessMarginal (M + 1) d ω)) :
    sharpnessSliceMeasure P Set.univ = 1 := by
  rw [sharpnessSliceMeasure_def, sharpnessSliceSubMeasure_def, smul_apply, smul_eq_mul,
    Measure.map_apply (measurable_removeNth 0) MeasurableSet.univ, Set.preimage_univ,
    Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
  have h0 : P {x | x 0 = 0} = ((M + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
    have heq : P {x | x 0 = 0} = (P.map (Function.eval 0)) {0} := by
      rw [Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton 0)]
      rfl
    rw [heq, hP.marginal_eq 0, sharpnessMarginal_singleton_zero]
  rw [h0]
  have hN0 : ((M + 1 : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero M)
  have hNtop : ((M + 1 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top (M + 1)
  exact ENNReal.mul_inv_cancel hN0 hNtop

/-- `IsProbabilityMeasure` witness for `sharpnessSliceMeasure P`. -/
theorem isProbabilityMeasure_sharpnessSliceMeasure {M d : ℕ} [NeZero d] {ω : ℝ → ℝ}
    {P : Measure (Fin (M + 1) → EuclideanSpace ℝ (Fin d))}
    (hP : TauCeti.Measure.IsMultiCoupling P (fun _ ↦ sharpnessMarginal (M + 1) d ω)) :
    IsProbabilityMeasure (sharpnessSliceMeasure P) where
  measure_univ := sharpnessSliceMeasure_univ hP

private def liftPermZero {M : ℕ} (σ : Equiv.Perm (Fin M)) : Equiv.Perm (Fin (M + 1)) where
  toFun := Fin.cases 0 (fun i ↦ Fin.succ (σ i))
  invFun := Fin.cases 0 (fun i ↦ Fin.succ (σ.symm i))
  left_inv k := by
    refine Fin.cases ?_ (fun i ↦ ?_) k <;> simp
  right_inv k := by
    refine Fin.cases ?_ (fun i ↦ ?_) k <;> simp

private lemma measurable_perm {K : ℕ} {X : Type*} [MeasurableSpace X]
    (σ : Equiv.Perm (Fin K)) :
    Measurable (fun (x : Fin K → X) (i : Fin K) ↦ x (σ i)) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (σ i)

/-- If `P` is symmetric, then `sharpnessSliceMeasure P` is symmetric. -/
theorem isSymmetricMeasure_sharpnessSliceMeasure {M d : ℕ}
    {P : Measure (Fin (M + 1) → EuclideanSpace ℝ (Fin d))} (hsym : IsSymmetricMeasure P) :
    IsSymmetricMeasure (sharpnessSliceMeasure P) := by
  intro σ
  rw [sharpnessSliceMeasure_def, Measure.map_smul]
  · congr 1
    let τ : Equiv.Perm (Fin (M + 1)) := liftPermZero σ
    have hτ0 : τ 0 = 0 := rfl
    have hpre : (fun (x : Fin (M + 1) → EuclideanSpace ℝ (Fin d)) (k : Fin (M + 1)) ↦ x (τ k)) ⁻¹'
        {x | x 0 = 0} = {x | x 0 = 0} := by
      ext x
      simp [hτ0]
    have hrest : (P.restrict {x | x 0 = 0}).map (fun x k ↦ x (τ k)) = P.restrict {x | x 0 = 0} := by
      ext s hs
      calc
        (P.restrict {x | x 0 = 0}).map (fun x k ↦ x (τ k)) s
            = P (((fun x k ↦ x (τ k)) ⁻¹' s) ∩ {x | x 0 = 0}) := by
                rw [Measure.map_apply (measurable_perm τ) hs,
                  Measure.restrict_apply ((measurable_perm τ) hs)]
        _ = P (((fun x k ↦ x (τ k)) ⁻¹' s) ∩ ((fun x k ↦ x (τ k)) ⁻¹' {x | x 0 = 0})) := by
                rw [hpre]
        _ = P ((fun x k ↦ x (τ k)) ⁻¹' (s ∩ {x | x 0 = 0})) := by
                rw [← Set.preimage_inter]
        _ = (P.map (fun x k ↦ x (τ k))) (s ∩ {x | x 0 = 0}) := by
                have hma : (P.map (fun x k ↦ x (τ k))) (s ∩ {x | x 0 = 0}) =
                    P ((fun x k ↦ x (τ k)) ⁻¹' (s ∩ {x | x 0 = 0})) :=
                  Measure.map_apply (measurable_perm τ)
                    (hs.inter ((measurable_pi_apply 0) (measurableSet_singleton 0)))
                exact hma.symm
        _ = P.restrict {x | x 0 = 0} s := by
                rw [hsym τ, Measure.restrict_apply hs]
    have hcomp :
        ((fun (y : Fin M → EuclideanSpace ℝ (Fin d)) (i : Fin M) ↦ y (σ i)) ∘
          Fin.removeNth 0) =
        (Fin.removeNth 0 ∘ (fun (x : Fin (M + 1) → EuclideanSpace ℝ (Fin d)) (k : Fin (M + 1)) ↦
          x (τ k))) := by
      ext x i
      simp [Fin.removeNth_apply, τ, liftPermZero]
    rw [sharpnessSliceSubMeasure_def,
      Measure.map_map (measurable_perm σ) (measurable_removeNth 0),
      hcomp, ← Measure.map_map (measurable_removeNth 0) (measurable_perm τ), hrest]
  · exact (measurable_perm σ).aemeasurable

private lemma swap_succAbove_ne_zero {M : ℕ} (j : Fin (M + 1)) (i : Fin M) :
    Equiv.swap 0 j (j.succAbove i) ≠ 0 := by
  intro h
  exact Fin.succAbove_ne j i
    ((Equiv.swap 0 j).injective (h.trans (Equiv.swap_apply_right (0 : Fin (M + 1)) j).symm))

private def swapSuccAbove {M : ℕ} (j : Fin (M + 1)) (i : Fin M) : Fin M :=
  Classical.choose (Fin.exists_succAbove_eq (swap_succAbove_ne_zero j i))

private lemma succAbove_swapSuccAbove {M : ℕ} (j : Fin (M + 1)) (i : Fin M) :
    (0 : Fin (M + 1)).succAbove (swapSuccAbove j i) = Equiv.swap 0 j (j.succAbove i) :=
  Classical.choose_spec (Fin.exists_succAbove_eq (swap_succAbove_ne_zero j i))

private def swapPerm {M : ℕ} (j : Fin (M + 1)) : Equiv.Perm (Fin M) :=
  Equiv.ofBijective (swapSuccAbove j) <|
    (Function.Injective.bijective_of_finite fun i₁ i₂ heq ↦ by
      have h12 : Equiv.swap 0 j (j.succAbove i₁) = Equiv.swap 0 j (j.succAbove i₂) := by
        rw [← succAbove_swapSuccAbove, ← succAbove_swapSuccAbove, heq]
      exact Fin.succAbove_right_injective ((Equiv.swap 0 j).injective h12))

private lemma insertNth_zero_comp_swap {M : ℕ} {X : Type*} (j : Fin (M + 1)) (z : X)
    (y : Fin M → X) :
    (fun k ↦ Fin.insertNth (α := fun _ ↦ X) 0 z y (Equiv.swap 0 j k)) =
      Fin.insertNth (α := fun _ ↦ X) j z (fun i ↦ y (swapPerm j i)) := by
  ext k
  by_cases hk : k = j
  · subst hk
    simp
  · rcases Fin.exists_succAbove_eq hk with ⟨i, rfl⟩
    rw [Fin.insertNth_apply_succAbove, ← succAbove_swapSuccAbove,
      Fin.insertNth_apply_succAbove]
    rfl

/-- Hyperplane disintegration `P = (M + 1)⁻¹ • ∑ j, insertCoordMeasure Q j (dirac 0)`. -/
theorem eq_smul_sum_insertCoordMeasure_sharpnessSliceMeasure {M d : ℕ} (hM : 1 ≤ M) [NeZero d]
    {ω : ℝ → ℝ} (hω : IsRepulsiveModulus ω)
    {P : Measure (Fin (M + 1) → EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P]
    (hsym : IsSymmetricMeasure P)
    (hP : TauCeti.Measure.IsMultiCoupling P (fun _ ↦ sharpnessMarginal (M + 1) d ω))
    (hcost : ∫⁻ x, repulsiveCost ω x ∂P < ⊤) :
    P = ((M + 1 : ℕ) : ℝ≥0∞)⁻¹ •
      ∑ j : Fin (M + 1), insertCoordMeasure (sharpnessSliceMeasure P) j (Measure.dirac 0) := by
  have hQ_sym : IsSymmetricMeasure (sharpnessSliceMeasure P) :=
    isSymmetricMeasure_sharpnessSliceMeasure hsym
  have hQ₀_fin : IsFiniteMeasure (sharpnessSliceSubMeasure P) :=
    Measure.isFiniteMeasure_map _ _
  have hQ₀_sym : IsSymmetricMeasure (sharpnessSliceSubMeasure P) := by
    intro σ
    rw [sharpnessSliceSubMeasure_def]
    have hq := hQ_sym σ
    rw [sharpnessSliceMeasure_def, Measure.map_smul] at hq
    · have hN0 : ((M + 1 : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero M)
      have hNtop : ((M + 1 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top (M + 1)
      ext s hs
      have hval := congrArg (fun μ ↦ μ s) hq
      simp only [smul_apply, smul_eq_mul] at hval
      exact (ENNReal.mul_right_inj hN0 hNtop).mp hval
    · exact (measurable_perm σ).aemeasurable
  have h0 : insertCoordMeasure (sharpnessSliceSubMeasure P) 0 (Measure.dirac 0) =
      P.restrict {x | x 0 = 0} := by
    have hpair_meas :
        Measurable (fun y : Fin M → EuclideanSpace ℝ (Fin d) ↦
          (y, (0 : EuclideanSpace ℝ (Fin d)))) :=
      measurable_id.prodMk measurable_const
    have hcomp_meas :
        Measurable (fun x : Fin (M + 1) → EuclideanSpace ℝ (Fin d) ↦
          Fin.insertNth (α := fun _ ↦ EuclideanSpace ℝ (Fin d)) 0
            (0 : EuclideanSpace ℝ (Fin d)) (Fin.removeNth 0 x)) :=
      (measurable_insertNth' 0).comp ((measurable_removeNth 0).prodMk measurable_const)
    have hcomp_eq :
        (((fun p : (Fin M → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
          Fin.insertNth (α := fun _ ↦ EuclideanSpace ℝ (Fin d)) 0 p.2 p.1) ∘
          (fun y : Fin M → EuclideanSpace ℝ (Fin d) ↦ (y, (0 : EuclideanSpace ℝ (Fin d))))) ∘
          Fin.removeNth 0) =
        (fun x : Fin (M + 1) → EuclideanSpace ℝ (Fin d) ↦
          Fin.insertNth (α := fun _ ↦ EuclideanSpace ℝ (Fin d)) 0
            (0 : EuclideanSpace ℝ (Fin d)) (Fin.removeNth 0 x)) := rfl
    ext s hs
    rw [insertCoordMeasure_def, Measure.prod_dirac,
      Measure.map_map (measurable_insertNth' 0) hpair_meas,
      sharpnessSliceSubMeasure_def,
      Measure.map_map ((measurable_insertNth' 0).comp hpair_meas) (measurable_removeNth 0),
      hcomp_eq, Measure.map_apply hcomp_meas hs,
      Measure.restrict_apply (hcomp_meas hs), Measure.restrict_apply hs]
    congr 1
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq]
    refine ⟨fun ⟨hx1, hx2⟩ ↦ ⟨?_, hx2⟩, fun ⟨hx1, hx2⟩ ↦ ⟨?_, hx2⟩⟩
    · have hrec :
          Fin.insertNth (α := fun _ ↦ EuclideanSpace ℝ (Fin d)) 0 0 (Fin.removeNth 0 x) = x := by
        rw [← hx2]
        exact Fin.insertNth_self_removeNth 0 x
      rwa [hrec] at hx1
    · have hrec :
          Fin.insertNth (α := fun _ ↦ EuclideanSpace ℝ (Fin d)) 0 0 (Fin.removeNth 0 x) = x := by
        rw [← hx2]
        exact Fin.insertNth_self_removeNth 0 x
      rwa [hrec]
  have hj : ∀ j : Fin (M + 1),
      insertCoordMeasure (sharpnessSliceSubMeasure P) j (Measure.dirac 0) =
        P.restrict {x | x j = 0} := by
    intro j
    let τ : Equiv.Perm (Fin (M + 1)) := Equiv.swap 0 j
    have hmap_lhs :
        (insertCoordMeasure (sharpnessSliceSubMeasure P) 0 (Measure.dirac 0)).map
          (fun x k ↦ x (τ k)) =
        insertCoordMeasure (sharpnessSliceSubMeasure P) j (Measure.dirac 0) := by
      set π := swapPerm j
      have hcomp :
          ((fun (x : Fin (M + 1) → EuclideanSpace ℝ (Fin d)) (k : Fin (M + 1)) ↦ x (τ k)) ∘
            (fun p : (Fin M → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
              Fin.insertNth (α := fun _ ↦ EuclideanSpace ℝ (Fin d)) 0 p.2 p.1)) =
          (fun p : (Fin M → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
            Fin.insertNth (α := fun _ ↦ EuclideanSpace ℝ (Fin d)) j p.2 p.1) ∘
            Prod.map (fun (y : Fin M → EuclideanSpace ℝ (Fin d)) (i : Fin M) ↦ y (π i)) id := by
        funext ⟨y, z⟩
        exact insertNth_zero_comp_swap j z y
      have hprod_map :
          ((sharpnessSliceSubMeasure P).prod
            (Measure.dirac (0 : EuclideanSpace ℝ (Fin d)))).map
            (Prod.map (fun (y : Fin M → EuclideanSpace ℝ (Fin d)) (i : Fin M) ↦ y (π i)) id) =
          ((sharpnessSliceSubMeasure P).map
            (fun (y : Fin M → EuclideanSpace ℝ (Fin d)) (i : Fin M) ↦ y (π i))).prod
            (Measure.dirac (0 : EuclideanSpace ℝ (Fin d))) := by
        have hfin : IsFiniteMeasure ((sharpnessSliceSubMeasure P).map (fun y i ↦ y (π i))) :=
          Measure.isFiniteMeasure_map _ _
        refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
        have hpre : Prod.map (fun (y : Fin M → EuclideanSpace ℝ (Fin d)) (i : Fin M) ↦ y (π i))
            id ⁻¹' (s ×ˢ t) =
            ((fun (y : Fin M → EuclideanSpace ℝ (Fin d)) (i : Fin M) ↦ y (π i)) ⁻¹' s) ×ˢ t := by
          ext ⟨y, z⟩
          simp
        rw [Measure.map_apply ((measurable_perm π).prodMap measurable_id) (hs.prod ht),
          hpre, Measure.prod_prod, Measure.map_apply (measurable_perm π) hs]
      rw [insertCoordMeasure_def, Measure.map_map (measurable_perm τ) (measurable_insertNth' 0),
        hcomp, ← Measure.map_map (measurable_insertNth' j)
          ((measurable_perm π).prodMap measurable_id)]
      congr 1
      exact hprod_map.trans (by rw [hQ₀_sym π])
    have hmap_rhs :
        (P.restrict {x | x 0 = 0}).map (fun x k ↦ x (τ k)) = P.restrict {x | x j = 0} := by
      have hpre :
          (fun (x : Fin (M + 1) → EuclideanSpace ℝ (Fin d)) (k : Fin (M + 1)) ↦ x (τ k)) ⁻¹'
            {x | x j = 0} = {x | x 0 = 0} := by
        ext x
        simp [τ]
      ext s hs
      calc
        (P.restrict {x | x 0 = 0}).map (fun x k ↦ x (τ k)) s
            = P (((fun x k ↦ x (τ k)) ⁻¹' s) ∩ {x | x 0 = 0}) := by
                rw [Measure.map_apply (measurable_perm τ) hs,
                  Measure.restrict_apply ((measurable_perm τ) hs)]
        _ = P (((fun x k ↦ x (τ k)) ⁻¹' s) ∩ ((fun x k ↦ x (τ k)) ⁻¹' {x | x j = 0})) := by
                rw [← hpre]
        _ = P ((fun x k ↦ x (τ k)) ⁻¹' (s ∩ {x | x j = 0})) := by
                rw [← Set.preimage_inter]
        _ = (P.map (fun x k ↦ x (τ k))) (s ∩ {x | x j = 0}) := by
                have hma : (P.map (fun x k ↦ x (τ k))) (s ∩ {x | x j = 0}) =
                    P ((fun x k ↦ x (τ k)) ⁻¹' (s ∩ {x | x j = 0})) :=
                  Measure.map_apply (measurable_perm τ)
                    (hs.inter ((measurable_pi_apply j) (measurableSet_singleton 0)))
                exact hma.symm
        _ = P.restrict {x | x j = 0} s := by
                rw [hsym τ, Measure.restrict_apply hs]
    rw [← hmap_lhs, h0, hmap_rhs]
  have hsmul_prod : ∀ j : Fin (M + 1),
      insertCoordMeasure (sharpnessSliceMeasure P) j (Measure.dirac 0) =
        ((M + 1 : ℕ) : ℝ≥0∞) •
          insertCoordMeasure (sharpnessSliceSubMeasure P) j (Measure.dirac 0) := by
    intro j
    have hsp :
        (((M + 1 : ℕ) : ℝ≥0∞) • sharpnessSliceSubMeasure P).prod
          (Measure.dirac (0 : EuclideanSpace ℝ (Fin d))) =
        ((M + 1 : ℕ) : ℝ≥0∞) •
          ((sharpnessSliceSubMeasure P).prod (Measure.dirac (0 : EuclideanSpace ℝ (Fin d)))) := by
      ext s hs
      rw [Measure.prod_apply hs, lintegral_smul_measure, smul_apply, smul_eq_mul,
        Measure.prod_apply hs]
      simp only [smul_eq_mul]
    rw [sharpnessSliceMeasure_def, insertCoordMeasure_def, insertCoordMeasure_def, hsp,
      Measure.map_smul]
    exact (measurable_insertNth' j).aemeasurable
  have hsum :
      ∑ j : Fin (M + 1), insertCoordMeasure (sharpnessSliceMeasure P) j (Measure.dirac 0) =
        ((M + 1 : ℕ) : ℝ≥0∞) • ∑ j : Fin (M + 1), P.restrict {x | x j = 0} := by
    have hterm : ∀ j : Fin (M + 1),
        insertCoordMeasure (sharpnessSliceMeasure P) j (Measure.dirac 0) =
          ((M + 1 : ℕ) : ℝ≥0∞) • P.restrict {x | x j = 0} := fun j ↦ by
      rw [hsmul_prod j, hj j]
    simp_rw [hterm, ← Finset.smul_sum]
  have hP_sum : P = ∑ j : Fin (M + 1), P.restrict {x | x j = 0} :=
    measure_eq_sum_restrict_hyperplane_zero (by omega : 2 ≤ M + 1) hω hP hcost
  have hN0 : ((M + 1 : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero M)
  have hNtop : ((M + 1 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top (M + 1)
  rw [hsum, smul_smul, ENNReal.inv_mul_cancel hN0 hNtop, one_smul, ← hP_sum]

/-- On `{0}ᶜ`, the one-coordinate marginal of `sharpnessSliceMeasure P` agrees with
`sharpnessRadialMeasure d ω`. -/
theorem restrict_map_eval_zero_sharpnessSliceMeasure {M d : ℕ} (hM : 1 ≤ M) [NeZero d]
    {ω : ℝ → ℝ} (hω : IsRepulsiveModulus ω)
    {P : Measure (Fin (M + 1) → EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P]
    (hsym : IsSymmetricMeasure P)
    (hP : TauCeti.Measure.IsMultiCoupling P (fun _ ↦ sharpnessMarginal (M + 1) d ω))
    (hcost : ∫⁻ x, repulsiveCost ω x ∂P < ⊤) :
    ((sharpnessSliceMeasure P).map (Function.eval ⟨0, by omega⟩)).restrict ({0}ᶜ) =
      (sharpnessRadialMeasure d ω).restrict ({0}ᶜ) := by
  have : NeZero M := ⟨by omega⟩
  rw [show (⟨0, by omega⟩ : Fin M) = 0 from rfl]
  let Q := sharpnessSliceMeasure P
  have : IsProbabilityMeasure Q := isProbabilityMeasure_sharpnessSliceMeasure hP
  have hQ_sym : IsSymmetricMeasure Q := isSymmetricMeasure_sharpnessSliceMeasure hsym
  have hdis := eq_smul_sum_insertCoordMeasure_sharpnessSliceMeasure hM hω hsym hP hcost
  have hm0 : sharpnessMarginal (M + 1) d ω = P.map (Function.eval 0) :=
    (hP.marginal_eq 0).symm
  rw [hdis, Measure.map_smul] at hm0
  swap
  · exact (measurable_pi_apply 0).aemeasurable
  have hmap_sum :
      (∑ j : Fin (M + 1), insertCoordMeasure Q j (Measure.dirac 0)).map (Function.eval 0) =
        ∑ j : Fin (M + 1), (insertCoordMeasure Q j (Measure.dirac 0)).map (Function.eval 0) := by
    refine Finset.induction_on Finset.univ (by simp) fun a s ha ih ↦ ?_
    rw [Finset.sum_insert ha, Measure.map_add _ _ (measurable_pi_apply 0), ih,
      Finset.sum_insert ha]
  rw [hmap_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (M + 1)))] at hm0
  have hterm0 : (insertCoordMeasure Q 0 (Measure.dirac 0)).map (Function.eval 0) =
      Measure.dirac 0 := by
    rw [map_eval_insertCoordMeasure_same, measure_univ, one_smul]
  have hterm_ne : ∀ j ∈ (Finset.univ.erase (0 : Fin (M + 1))),
      (insertCoordMeasure Q j (Measure.dirac 0)).map (Function.eval 0) =
        Q.map (Function.eval 0) := by
    intro j hj
    have hj0 : (0 : Fin (M + 1)) ≠ j := (Finset.ne_of_mem_erase hj).symm
    rcases Fin.exists_succAbove_eq hj0 with ⟨i, hi⟩
    rw [← hi, map_eval_insertCoordMeasure_succAbove, measure_univ, one_smul,
      hQ_sym.map_eval_eq i 0]
  rw [hterm0, Finset.sum_congr rfl hterm_ne, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
    Nat.add_sub_cancel] at hm0
  have hm0_rest := congrArg (fun μ ↦ μ.restrict ({0}ᶜ)) hm0
  have hdirac_rest : (Measure.dirac (0 : EuclideanSpace ℝ (Fin d))).restrict ({0}ᶜ) = 0 := by
    rw [Measure.restrict_eq_zero]
    simp
  rw [sharpnessMarginal_def, Nat.add_sub_cancel, Measure.restrict_add, Measure.restrict_smul,
    Measure.restrict_smul, hdirac_rest, Measure.restrict_smul, Measure.restrict_add,
    Measure.restrict_smul, hdirac_rest, ← Nat.cast_smul_eq_nsmul ℝ≥0∞ M] at hm0_rest
  simp only [smul_zero, zero_add, smul_smul, mul_comm] at hm0_rest
  let c : ℝ≥0∞ := (M : ℝ≥0∞) * ((M + 1 : ℕ) : ℝ≥0∞)⁻¹
  have hc0 : c ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (by omega))
      (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))
  have hctop : c ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top M)
      (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero M)))
  have hcancel := congrArg (fun μ ↦ c⁻¹ • μ) hm0_rest
  simp only [c, smul_smul, ENNReal.inv_mul_cancel hc0 hctop, one_smul] at hcancel
  exact hcancel.symm

/-! ### Radial log-integral divergence and sharpness theorems -/

namespace IsRepulsiveModulus

/-- For every `ε > 0`, `deriv ω / ω` is integrable on `(ε, 1)`. -/
theorem integrableOn_deriv_div_self_Ioo {ω : ℝ → ℝ} (hω : IsRepulsiveModulus ω) {ε : ℝ}
    (hε0 : 0 < ε) :
    IntegrableOn (fun r ↦ deriv ω r / ω r) (Ioo ε 1) volume := by
  have hcont : ContinuousOn (fun r ↦ Real.log (ω r)) (Icc ε 1) := by
    refine ContinuousOn.log (hω.continuousOn_Icc (le_of_lt hε0)) fun r hr ↦ ?_
    exact (hω.pos_of_pos (lt_of_lt_of_le hε0 hr.1)).ne'
  have hderiv : ∀ r ∈ Ioo ε 1, HasDerivAt (fun t ↦ Real.log (ω t)) (deriv ω r / ω r) r := by
    intro r hr
    have hr_pos : 0 < r := lt_trans hε0 hr.1
    have hd : HasDerivAt ω (deriv ω r) r :=
      ((hω.2.2.1 r hr_pos).differentiableAt (Ioi_mem_nhds hr_pos)).hasDerivAt
    simpa only [div_eq_inv_mul] using hd.log (hω.pos_of_pos hr_pos).ne'
  rw [← integrableOn_Ioc_iff_integrableOn_Ioo]
  exact intervalIntegral.integrableOn_deriv_of_nonneg hcont hderiv
    (fun r hr ↦ div_nonneg (hω.deriv_nonneg_of_pos (lt_trans hε0 hr.1))
      (hω.pos_of_pos (lt_trans hε0 hr.1)).le)

/-- For every `ε ∈ (0, 1)`, `∫ r in Ioo ε 1, deriv ω r / ω r = Real.log (ω 1) - Real.log (ω ε)`. -/
theorem integral_deriv_div_self_Ioo_eq_sub_log {ω : ℝ → ℝ} (hω : IsRepulsiveModulus ω) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∫ r in Ioo ε 1, deriv ω r / ω r = Real.log (ω 1) - Real.log (ω ε) := by
  have hle : ε ≤ 1 := le_of_lt hε1
  have hcont : ContinuousOn (fun r ↦ Real.log (ω r)) (Icc ε 1) := by
    refine ContinuousOn.log (hω.continuousOn_Icc (le_of_lt hε0)) fun r hr ↦ ?_
    exact (hω.pos_of_pos (lt_of_lt_of_le hε0 hr.1)).ne'
  have hderiv : ∀ r ∈ Ioo ε 1, HasDerivAt (fun t ↦ Real.log (ω t)) (deriv ω r / ω r) r := by
    intro r hr
    have hr_pos : 0 < r := lt_trans hε0 hr.1
    have hd : HasDerivAt ω (deriv ω r) r :=
      ((hω.2.2.1 r hr_pos).differentiableAt (Ioi_mem_nhds hr_pos)).hasDerivAt
    simpa only [div_eq_inv_mul] using hd.log (hω.pos_of_pos hr_pos).ne'
  have hint : IntervalIntegrable (fun r ↦ deriv ω r / ω r) volume ε 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle,
      integrableOn_Ioc_iff_integrableOn_Ioo]
    exact hω.integrableOn_deriv_div_self_Ioo hε0
  have hftc : ∫ r in ε..1, deriv ω r / ω r = Real.log (ω 1) - Real.log (ω ε) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle hcont hderiv hint
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hle, hftc]

/-- The radial log-derivative integral `∫⁻ r in Ioo 0 1, ENNReal.ofReal (deriv ω r / ω r)`
diverges to `⊤`. -/
theorem lintegral_deriv_div_self_Ioo_eq_top {ω : ℝ → ℝ} (hω : IsRepulsiveModulus ω) :
    ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (deriv ω r / ω r) = ⊤ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun C ↦ ?_
  have htend_seq : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun n ↦ div_pos zero_lt_one (by positivity)⟩
    have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    simpa [one_div] using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop h1
  have htend_ω : Tendsto ω (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : Tendsto ω (𝓝[Ici (0 : ℝ)] 0) (𝓝 0) := by
        have hc0 : ContinuousWithinAt ω (Ici (0 : ℝ)) 0 := hω.1 0 self_mem_Ici
        rwa [ContinuousWithinAt, hω.2.2.2] at hc0
      exact hc.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact hω.pos_of_pos hr
  have htend_log : Tendsto (fun n : ℕ ↦ Real.log (ω ((1 : ℝ) / ((n : ℝ) + 2)))) atTop atBot :=
    Real.tendsto_log_nhdsGT_zero.comp (htend_ω.comp htend_seq)
  have htend_neg :
      Tendsto (fun n : ℕ ↦ -Real.log (ω ((1 : ℝ) / ((n : ℝ) + 2)))) atTop atTop :=
    Filter.tendsto_neg_atBot_atTop.comp htend_log
  have htend_diff :
      Tendsto (fun n : ℕ ↦ Real.log (ω 1) - Real.log (ω ((1 : ℝ) / ((n : ℝ) + 2))))
        atTop atTop := by
    simpa only [sub_eq_add_neg] using
      (tendsto_const_nhds (x := Real.log (ω 1))).add_atTop htend_neg
  rcases (Filter.tendsto_atTop.mp htend_diff (C : ℝ)).exists with ⟨n, hn⟩
  let ε : ℝ := (1 : ℝ) / ((n : ℝ) + 2)
  have hε0 : 0 < ε := div_pos zero_lt_one (by positivity)
  have hε1 : ε < 1 := by
    dsimp [ε]
    rw [div_lt_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hint := hω.integrableOn_deriv_div_self_Ioo hε0
  have hftc := hω.integral_deriv_div_self_Ioo_eq_sub_log hε0 hε1
  have hnonneg : ∀ᵐ r ∂volume.restrict (Ioo ε 1), 0 ≤ deriv ω r / ω r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact div_nonneg (hω.deriv_nonneg_of_pos (lt_trans hε0 hr.1))
      (hω.pos_of_pos (lt_trans hε0 hr.1)).le
  calc
    (C : ℝ≥0∞) = ENNReal.ofReal (C : ℝ) := ENNReal.ofReal_coe_nnreal.symm
    _ ≤ ENNReal.ofReal (Real.log (ω 1) - Real.log (ω ε)) := ENNReal.ofReal_le_ofReal hn
    _ = ENNReal.ofReal (∫ r in Ioo ε 1, deriv ω r / ω r) := by rw [hftc]
    _ = ∫⁻ r in Ioo ε 1, ENNReal.ofReal (deriv ω r / ω r) :=
        ofReal_integral_eq_lintegral_ofReal hint hnonneg
    _ ≤ ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (deriv ω r / ω r) :=
        lintegral_mono_set (Ioo_subset_Ioo_left hε0.le)

end IsRepulsiveModulus

/-- The expected radial potential `∫⁻ x, (ENNReal.ofReal (ω ‖x‖))⁻¹ ∂(sharpnessRadialMeasure d ω)`
is infinite. -/
theorem lintegral_inv_ofReal_norm_sharpnessRadialMeasure_eq_top (d : ℕ) [NeZero d] {ω : ℝ → ℝ}
    (hω : IsRepulsiveModulus ω) :
    ∫⁻ x, (ENNReal.ofReal (ω ‖x‖))⁻¹ ∂(sharpnessRadialMeasure d ω) = ⊤ := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_of_neZero d
  have hfinrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  have hnorm_meas : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ (ENNReal.ofReal (ω ‖x‖))⁻¹) := by
    have hcont_sub : Continuous (fun r : Set.Ici (0 : ℝ) ↦ ENNReal.ofReal (ω r)) :=
      ENNReal.continuous_ofReal.comp hω.1.domRestrict
    have hcont_norm : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦
        (⟨‖x‖, norm_nonneg x⟩ : Set.Ici (0 : ℝ))) :=
      Continuous.subtype_mk continuous_norm _
    exact (hcont_sub.comp hcont_norm).measurable.inv
  rw [sharpnessRadialMeasure_def,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_sharpnessRadialDensity d ω) hnorm_meas]
  refine ENNReal.eq_top_of_forall_nnreal_le fun C ↦ ?_
  have htend_seq : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun n ↦ div_pos zero_lt_one (by positivity)⟩
    have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    simpa [one_div] using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop h1
  have htend_ω : Tendsto ω (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : Tendsto ω (𝓝[Ici (0 : ℝ)] 0) (𝓝 0) := by
        have hc0 : ContinuousWithinAt ω (Ici (0 : ℝ)) 0 := hω.1 0 self_mem_Ici
        rwa [ContinuousWithinAt, hω.2.2.2] at hc0
      exact hc.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact hω.pos_of_pos hr
  have htend_log : Tendsto (fun n : ℕ ↦ Real.log (ω ((1 : ℝ) / ((n : ℝ) + 2)))) atTop atBot :=
    Real.tendsto_log_nhdsGT_zero.comp (htend_ω.comp htend_seq)
  have htend_neg :
      Tendsto (fun n : ℕ ↦ -Real.log (ω ((1 : ℝ) / ((n : ℝ) + 2)))) atTop atTop :=
    Filter.tendsto_neg_atBot_atTop.comp htend_log
  have htend_scaled :
      Tendsto (fun n : ℕ ↦ (ω 1)⁻¹ *
        (Real.log (ω 1) - Real.log (ω ((1 : ℝ) / ((n : ℝ) + 2))))) atTop atTop := by
    have hdiff :
        Tendsto (fun n : ℕ ↦ Real.log (ω 1) - Real.log (ω ((1 : ℝ) / ((n : ℝ) + 2))))
          atTop atTop := by
      simpa only [sub_eq_add_neg] using
        (tendsto_const_nhds (x := Real.log (ω 1))).add_atTop htend_neg
    exact Filter.Tendsto.const_mul_atTop (inv_pos.mpr (hω.pos_of_pos zero_lt_one)) hdiff
  rcases (Filter.tendsto_atTop.mp htend_scaled (C : ℝ)).exists with ⟨n, hn⟩
  let ε : ℝ := (1 : ℝ) / ((n : ℝ) + 2)
  have hε0 : 0 < ε := div_pos zero_lt_one (by positivity)
  have hε1 : ε < 1 := by
    dsimp [ε]
    rw [div_lt_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  let gε : ℝ → ℝ :=
    (Ioo ε 1).indicator (fun r ↦ (deriv ω r / ω r) / (sharpnessNormConst d ω * r ^ (d - 1)))
  have hgε_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ gε ‖x‖) volume := by
    rw [integrable_fun_norm_addHaar volume, hfinrank]
    have hint_prod : IntegrableOn (fun y : ℝ ↦ (sharpnessNormConst d ω)⁻¹ * (deriv ω y / ω y))
        (Ioo ε 1) volume :=
      (hω.integrableOn_deriv_div_self_Ioo hε0).const_mul (sharpnessNormConst d ω)⁻¹
    have hint_ind : Integrable ((Ioo ε 1).indicator
        (fun y : ℝ ↦ (sharpnessNormConst d ω)⁻¹ * (deriv ω y / ω y))) volume :=
      (integrable_indicator_iff measurableSet_Ioo).mpr hint_prod
    refine hint_ind.integrableOn.congr_fun (fun y hy ↦ ?_) measurableSet_Ioi
    by_cases hym : y ∈ Ioo ε 1
    · have hy_ne : y ≠ 0 := ne_of_gt hy
      simp only [gε, indicator_of_mem hym, smul_eq_mul]
      field_simp [hy_ne]
    · simp [gε, indicator_of_notMem hym]
  have hgε_nonneg : ∀ x : EuclideanSpace ℝ (Fin d), 0 ≤ gε ‖x‖ := by
    intro x
    by_cases hxm : ‖x‖ ∈ Ioo ε 1
    · simp only [gε, indicator_of_mem hxm]
      have hx0 : 0 < ‖x‖ := lt_trans hε0 hxm.1
      exact div_nonneg (div_nonneg (hω.deriv_nonneg_of_pos hx0) (hω.pos_of_pos hx0).le)
        (mul_pos (sharpnessNormConst_pos d hω) (pow_pos hx0 (d - 1))).le
    · simp only [gε, indicator_of_notMem hxm, le_refl]
  have hgε_le : ∀ x : EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal (gε ‖x‖) ≤ sharpnessRadialDensity d ω x * (ENNReal.ofReal (ω ‖x‖))⁻¹ := by
    intro x
    by_cases hxm : ‖x‖ ∈ Ioo ε 1
    · have hx0 : 0 < ‖x‖ := lt_trans hε0 hxm.1
      have hx_ne : x ≠ 0 := norm_pos_iff.mp hx0
      have hx_ball : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 \ {0} := by
        simp [Metric.mem_ball, dist_zero_right, hx_ne, hxm.2]
      have hω_pos : 0 < ω ‖x‖ := hω.pos_of_pos hx0
      simp only [sharpnessRadialDensity_def, indicator_of_mem hx_ball]
      rw [← ENNReal.ofReal_inv_of_pos hω_pos,
        ← ENNReal.ofReal_mul (div_nonneg (hω.deriv_nonneg_of_pos hx0)
          (mul_pos (sharpnessNormConst_pos d hω) (pow_pos hx0 (d - 1))).le)]
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [gε, indicator_of_mem hxm]
      ring_nf
      exact le_refl _
    · simp [gε, indicator_of_notMem hxm]
  have hgε_eval : ∫ x : EuclideanSpace ℝ (Fin d), gε ‖x‖ =
      (ω 1)⁻¹ * (Real.log (ω 1) - Real.log (ω ε)) := by
    rw [integral_fun_norm_addHaar volume gε, hfinrank]
    have hcongr : Set.EqOn (fun y : ℝ ↦ y ^ (d - 1) • gε y)
        ((Ioo ε 1).indicator (fun y : ℝ ↦ (sharpnessNormConst d ω)⁻¹ * (deriv ω y / ω y)))
        (Ioi (0 : ℝ)) := by
      intro y hy
      by_cases hym : y ∈ Ioo ε 1
      · have hy_ne : y ≠ 0 := ne_of_gt hy
        simp only [gε, indicator_of_mem hym, smul_eq_mul]
        field_simp [hy_ne]
      · simp [gε, indicator_of_notMem hym]
    have hinter_eq : Ioo ε 1 ∩ Ioi (0 : ℝ) = Ioo ε 1 :=
      inter_eq_left.mpr ((Ioo_subset_Ioo_left hε0.le).trans Ioo_subset_Ioi_self)
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
      integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo, hinter_eq,
      integral_const_mul, hω.integral_deriv_div_self_Ioo_eq_sub_log hε0 hε1]
    have hk_ne : sharpnessNormConst d ω ≠ 0 := (sharpnessNormConst_pos d hω).ne'
    have hω1_ne : ω 1 ≠ 0 := (hω.pos_of_pos zero_lt_one).ne'
    have hdball_ne : (d : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≠ 0 :=
      (dim_mul_measureReal_unitBall_pos d).ne'
    rw [nsmul_eq_mul, smul_eq_mul, sharpnessNormConst_def]
    field_simp [hk_ne, hω1_ne]
    exact mul_div_cancel_left₀ _ hdball_ne
  calc
    (C : ℝ≥0∞) = ENNReal.ofReal (C : ℝ) := ENNReal.ofReal_coe_nnreal.symm
    _ ≤ ENNReal.ofReal ((ω 1)⁻¹ * (Real.log (ω 1) - Real.log (ω ε))) := ENNReal.ofReal_le_ofReal hn
    _ = ENNReal.ofReal (∫ x, gε ‖x‖) := by rw [hgε_eval]
    _ = ∫⁻ x, ENNReal.ofReal (gε ‖x‖) :=
        ofReal_integral_eq_lintegral_ofReal hgε_int (Eventually.of_forall hgε_nonneg)
    _ ≤ ∫⁻ x, sharpnessRadialDensity d ω x * (ENNReal.ofReal (ω ‖x‖))⁻¹ :=
        lintegral_mono hgε_le

private lemma single_le_repulsiveCost {N d : ℕ} (ω : ℝ → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) {i j : Fin N} (hij : i < j) :
    (ENNReal.ofReal (ω (dist (x i) (x j))))⁻¹ ≤ repulsiveCost ω x := by
  have hmem : (i, j) ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
  rw [repulsiveCost_def, ← Finset.add_sum_erase _ _ hmem]
  exact le_self_add

/-- Every symmetric probability measure `P` on `Fin N → EuclideanSpace ℝ (Fin d)` (`N ≥ 2`, `d ≥ 1`)
with marginals `sharpnessMarginal N d ω` has infinite repulsive cost. -/
theorem lintegral_repulsiveCost_eq_top_of_sharpnessMarginal {N d : ℕ} (hN : 2 ≤ N) [NeZero d]
    {ω : ℝ → ℝ} (hω : IsRepulsiveModulus ω)
    {P : Measure (Fin N → EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P]
    (hsym : IsSymmetricMeasure P)
    (hP : TauCeti.Measure.IsMultiCoupling P (fun _ ↦ sharpnessMarginal N d ω)) :
    ∫⁻ x, repulsiveCost ω x ∂P = ⊤ := by
  by_contra hne
  have hcost : ∫⁻ x, repulsiveCost ω x ∂P < ⊤ := lt_top_iff_ne_top.mpr hne
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have hM : 1 ≤ M := by omega
  have : NeZero M := ⟨by omega⟩
  let Q := sharpnessSliceMeasure P
  have hdis := eq_smul_sum_insertCoordMeasure_sharpnessSliceMeasure hM hω hsym hP hcost
  have hmarg := restrict_map_eval_zero_sharpnessSliceMeasure hM hω hsym hP hcost
  rw [show (⟨0, by omega⟩ : Fin M) = 0 from rfl] at hmarg
  let i₀ : Fin (M + 1) := 0
  let i₁ : Fin (M + 1) := ⟨1, by omega⟩
  have hi_lt : i₀ < i₁ := Nat.zero_lt_one
  have hpair_le : ∀ x : Fin (M + 1) → EuclideanSpace ℝ (Fin d),
      (ENNReal.ofReal (ω (dist (x i₀) (x i₁))))⁻¹ ≤ repulsiveCost ω x :=
    fun x ↦ single_le_repulsiveCost ω x hi_lt
  have hterm0_le : insertCoordMeasure Q i₀ (Measure.dirac 0) ≤
      ∑ j : Fin (M + 1), insertCoordMeasure Q j (Measure.dirac 0) := by
    refine Measure.le_iff.mpr fun s _ ↦ ?_
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), add_apply]
    exact le_self_add
  have hf_meas : Measurable (fun x : Fin (M + 1) → EuclideanSpace ℝ (Fin d) ↦
      (ENNReal.ofReal (ω (dist (x i₀) (x i₁))))⁻¹) := by
    have hcont_sub : Continuous (fun r : Set.Ici (0 : ℝ) ↦ ENNReal.ofReal (ω r)) :=
      ENNReal.continuous_ofReal.comp hω.1.domRestrict
    have hcont_dist : Continuous (fun x : Fin (M + 1) → EuclideanSpace ℝ (Fin d) ↦
        (⟨dist (x i₀) (x i₁), dist_nonneg⟩ : Set.Ici (0 : ℝ))) :=
      Continuous.subtype_mk ((continuous_apply i₀).dist (continuous_apply i₁)) _
    exact (hcont_sub.comp hcont_dist).measurable.inv
  have hrad_meas : Measurable (fun u : EuclideanSpace ℝ (Fin d) ↦
      (ENNReal.ofReal (ω ‖u‖))⁻¹) := by
    have hcont_sub : Continuous (fun r : Set.Ici (0 : ℝ) ↦ ENNReal.ofReal (ω r)) :=
      ENNReal.continuous_ofReal.comp hω.1.domRestrict
    have hcont_norm : Continuous (fun u : EuclideanSpace ℝ (Fin d) ↦
        (⟨‖u‖, norm_nonneg u⟩ : Set.Ici (0 : ℝ))) :=
      Continuous.subtype_mk continuous_norm _
    exact (hcont_sub.comp hcont_norm).measurable.inv
  have hinner :
      ∫⁻ x, (ENNReal.ofReal (ω (dist (x i₀) (x i₁))))⁻¹ ∂
        (insertCoordMeasure Q i₀ (Measure.dirac 0)) = ⊤ := by
    rw [lintegral_insertCoordMeasure Q i₀ (Measure.dirac 0) hf_meas]
    have hi₁_eq : i₁ = (0 : Fin M).succ := rfl
    have hdirac : ∀ y : Fin M → EuclideanSpace ℝ (Fin d),
        ∫⁻ z, (ENNReal.ofReal (ω (dist (Fin.insertNth (α := fun _ ↦ EuclideanSpace ℝ (Fin d))
          i₀ z y i₀) (Fin.insertNth (α := fun _ ↦ EuclideanSpace ℝ (Fin d)) i₀ z y i₁))))⁻¹ ∂
            (Measure.dirac 0) =
          (ENNReal.ofReal (ω ‖y 0‖))⁻¹ := by
      intro y
      rw [lintegral_dirac]
      simp only [i₀, hi₁_eq, Fin.insertNth_zero, Fin.cons_zero, Fin.cons_succ, cast_eq,
        dist_zero_left]
    simp_rw [hdirac]
    rw [← lintegral_map hrad_meas (measurable_pi_apply 0)]
    have hrad_compl :
        ∫⁻ u in ({(0 : EuclideanSpace ℝ (Fin d))}ᶜ), (ENNReal.ofReal (ω ‖u‖))⁻¹ ∂
          (sharpnessRadialMeasure d ω) =
        ∫⁻ u, (ENNReal.ofReal (ω ‖u‖))⁻¹ ∂(sharpnessRadialMeasure d ω) := by
      have hsplit := lintegral_add_compl
        (fun u : EuclideanSpace ℝ (Fin d) ↦ (ENNReal.ofReal (ω ‖u‖))⁻¹)
        (measurableSet_singleton (0 : EuclideanSpace ℝ (Fin d)))
        (μ := sharpnessRadialMeasure d ω)
      rw [setLIntegral_measure_zero {0} _ (sharpnessRadialMeasure_singleton d ω 0),
        zero_add] at hsplit
      exact hsplit
    rw [eq_top_iff]
    calc
      (⊤ : ℝ≥0∞) = ∫⁻ u, (ENNReal.ofReal (ω ‖u‖))⁻¹ ∂(sharpnessRadialMeasure d ω) :=
          (lintegral_inv_ofReal_norm_sharpnessRadialMeasure_eq_top d hω).symm
      _ = ∫⁻ u in ({(0 : EuclideanSpace ℝ (Fin d))}ᶜ), (ENNReal.ofReal (ω ‖u‖))⁻¹ ∂
            (sharpnessRadialMeasure d ω) := hrad_compl.symm
      _ = ∫⁻ u in ({(0 : EuclideanSpace ℝ (Fin d))}ᶜ), (ENNReal.ofReal (ω ‖u‖))⁻¹ ∂
            (Q.map (Function.eval 0)) := by rw [hmarg]
      _ ≤ ∫⁻ u, (ENNReal.ofReal (ω ‖u‖))⁻¹ ∂(Q.map (Function.eval 0)) :=
          setLIntegral_le_lintegral _ _
  have htot : ∫⁻ x, repulsiveCost ω x ∂P = ⊤ := by
    rw [eq_top_iff]
    calc
      (⊤ : ℝ≥0∞) = ((M + 1 : ℕ) : ℝ≥0∞)⁻¹ *
          ∫⁻ x, (ENNReal.ofReal (ω (dist (x i₀) (x i₁))))⁻¹ ∂
            (insertCoordMeasure Q i₀ (Measure.dirac 0)) := by
          rw [hinner, ENNReal.mul_top (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))]
      _ ≤ ((M + 1 : ℕ) : ℝ≥0∞)⁻¹ *
          ∫⁻ x, (ENNReal.ofReal (ω (dist (x i₀) (x i₁))))⁻¹ ∂
            (∑ j : Fin (M + 1), insertCoordMeasure Q j (Measure.dirac 0)) := by
          gcongr
      _ ≤ ((M + 1 : ℕ) : ℝ≥0∞)⁻¹ *
          ∫⁻ x, repulsiveCost ω x ∂
            (∑ j : Fin (M + 1), insertCoordMeasure Q j (Measure.dirac 0)) := by
          gcongr with x
          exact hpair_le x
      _ = ∫⁻ x, repulsiveCost ω x ∂P := by
          rw [hdis, lintegral_smul_measure, smul_eq_mul]
  exact hne htot

/-- The symmetric multi-marginal repulsive transport cost of `sharpnessMarginal N d ω` is
infinite for `N ≥ 2` and `d ≥ 1`. -/
theorem symMultiTransportCost_sharpnessMarginal_eq_top {N d : ℕ} (hN : 2 ≤ N) [NeZero d]
    {ω : ℝ → ℝ} (hω : IsRepulsiveModulus ω) :
    symMultiTransportCost (repulsiveCost (N := N) ω) (sharpnessMarginal N d ω) = ⊤ := by
  rw [symMultiTransportCost_def]
  simp only [iInf_eq_top]
  intro P hP hcoupl hsym
  exact lintegral_repulsiveCost_eq_top_of_sharpnessMarginal hN hω hsym hcoupl

/-- The unconstrained multi-marginal repulsive transport cost of `sharpnessMarginal N d ω` is
infinite for `N ≥ 2` and `d ≥ 1`. -/
theorem multiTransportCost_sharpnessMarginal_eq_top {N d : ℕ} (hN : 2 ≤ N) [NeZero d]
    {ω : ℝ → ℝ} (hω : IsRepulsiveModulus ω) :
    multiTransportCost (repulsiveCost (N := N) ω) (sharpnessMarginal N d ω) = ⊤ := by
  rw [← symMultiTransportCost_eq_multiTransportCost (by omega : 1 ≤ N)
    (measurable_repulsiveCost hω) (fun σ x ↦ repulsiveCost_perm ω x σ) _]
  exact symMultiTransportCost_sharpnessMarginal_eq_top hN hω

/-- Sharpness of the concentration bound `μ(ρ) < 1 / N`: for every `N ≥ 2`, `d ≥ 1`, and
repulsive modulus `ω`, there exists a probability measure `ρ` on `ℝ^d` with `concentration ρ = N⁻¹`
whose multi-marginal repulsive transport cost is `⊤`. -/
theorem exists_marginal_concentration_eq_inv_multiTransportCost_eq_top {N d : ℕ} (hN : 2 ≤ N)
    [NeZero d] {ω : ℝ → ℝ} (hω : IsRepulsiveModulus ω) :
    ∃ ρ : Measure (EuclideanSpace ℝ (Fin d)),
      IsProbabilityMeasure ρ ∧
        concentration ρ = (N : ℝ≥0∞)⁻¹ ∧
        multiTransportCost (repulsiveCost (N := N) ω) ρ = ⊤ :=
  ⟨sharpnessMarginal N d ω, isProbabilityMeasure_sharpnessMarginal hN hω,
    concentration_sharpnessMarginal N d ω, multiTransportCost_sharpnessMarginal_eq_top hN hω⟩

end Papers.arxiv_1702_06301
