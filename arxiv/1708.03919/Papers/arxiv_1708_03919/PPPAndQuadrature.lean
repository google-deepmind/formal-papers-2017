module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zahra Mobini, Mohammadali Mohammadi, Himal
   A. Suraweera, Zhiguo Ding, "Full-duplex Multi-Antenna Relay Assisted Cooperative
   Non-Orthogonal Multiple Access", arXiv:1708.03919 (v1), https://arxiv.org/abs/1708.03919.
   Original paper copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1708_03919.SpatialModel
public import Mathlib.Probability.ConditionalProbability
public import TauCeti.Probability.PointProcess.Poisson.Basic
import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Poisson Point Process Nearest-User Distributions and Gauss-Chebyshev Quadrature

This module formalizes the homogeneous 2D Poisson point process (PPP) conditional nearest-user
distance distributions, induced radial probability measures, and Gauss-Chebyshev numerical
quadrature convergence used in Sections III–IV of `arXiv:1708.03919v1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1708_03919.ppp_nearestNear_cond_cdf`,
  `Papers.arxiv_1708_03919.ppp_nearestFar_cond_cdf`,
  `Papers.arxiv_1708_03919.nearestNearRadialMeasure`,
  `Papers.arxiv_1708_03919.nearestFarRadialMeasure`: conditional PPP void-probability derivations
  and induced radial probability measures.
* `Papers.arxiv_1708_03919.nearUserDisc_nonempty_pos`,
  `Papers.arxiv_1708_03919.isProbabilityMeasure_cond_nearUserDisc`,
  `Papers.arxiv_1708_03919.farUserRing_nonempty_pos`,
  `Papers.arxiv_1708_03919.isProbabilityMeasure_cond_farUserRing`,
  `Papers.arxiv_1708_03919.eq_nearestNearRadialMeasure_of_cdf`,
  `Papers.arxiv_1708_03919.eq_nearestFarRadialMeasure_of_cdf`,
  `Papers.arxiv_1708_03919.hasLaw_nearestNearRadialMeasure_of_cond_cdf`,
  `Papers.arxiv_1708_03919.hasLaw_nearestFarRadialMeasure_of_cond_cdf`: conditional probability
  spaces, CDF uniqueness, and PPP-to-radial-measure `HasLaw` bridges.
* `Papers.arxiv_1708_03919.chebyshevNode`, `Papers.arxiv_1708_03919.nearChebyshevRadius`,
  `Papers.arxiv_1708_03919.farChebyshevRadius`,
  `Papers.arxiv_1708_03919.tendsto_gaussChebyshevQuadrature`: Gauss-Chebyshev nodes, mapped
  radial nodes, and convergence of Gauss-Chebyshev quadrature on $[-1, 1]$.

## Source correspondence

* Section III-A & III-B (lines 525–627): Gauss-Chebyshev nodes (`chebyshevNode`,
  `nearChebyshevRadius`).
* Section IV-A & IV-B (lines 670–752): conditional nearest-user PPP CDFs and radial measures
  (`ppp_nearestNear_cond_cdf`, `ppp_nearestFar_cond_cdf`, `nearestNearRadialMeasure`,
  `nearestFarRadialMeasure`, `farChebyshevRadius`, `tendsto_gaussChebyshevQuadrature`).
-/

public section

namespace Papers.arxiv_1708_03919

open MeasureTheory Filter Topology
open scoped ENNReal Real

/-! ### Section 3: Homogeneous 2D PPP Nearest-User Conditional CDFs and Radial Measures -/

private theorem ppp_cond_nonempty_toReal {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {Φ : Ω → Measure X} {Λ : Measure X}
    (hΦ : TauCeti.Probability.IsPoissonRandomMeasure P Φ Λ)
    {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : A ⊆ B)
    (hΛA : Λ A ≠ ∞) (hΛB : Λ B ≠ ∞) :
    ((ProbabilityTheory.cond P {ω | Φ ω B ≠ 0}) {ω | Φ ω A ≠ 0}).toReal =
      (1 - Real.exp (-(Λ A).toReal)) / (1 - Real.exp (-(Λ B).toReal)) := by
  have : IsProbabilityMeasure P := hΦ.isProbabilityMeasure
  have hB_meas : MeasurableSet {ω | Φ ω B ≠ 0} :=
    (measurableSet_singleton (0 : ℝ≥0∞)).compl.preimage
      ((Measure.measurable_coe hB).comp hΦ.measurable)
  have hsub : {ω | Φ ω A ≠ 0} ⊆ {ω | Φ ω B ≠ 0} := fun ω hω h0 ↦
    hω (le_antisymm (h0 ▸ measure_mono hAB) zero_le)
  rw [ProbabilityTheory.cond_apply hB_meas, Set.inter_eq_right.mpr hsub,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ← div_eq_inv_mul]
  have hprob : ∀ {S : Set X}, MeasurableSet S → Λ S ≠ ∞ →
      (P {ω | Φ ω S ≠ 0}).toReal = 1 - Real.exp (-(Λ S).toReal) := by
    intro S hS hΛS
    have hS0 : MeasurableSet {ω | Φ ω S = 0} :=
      (measurableSet_singleton (0 : ℝ≥0∞)).preimage
        ((Measure.measurable_coe hS).comp hΦ.measurable)
    have hcompl : {ω | Φ ω S ≠ 0} = {ω | Φ ω S = 0}ᶜ := rfl
    rw [hcompl, prob_compl_eq_one_sub hS0,
      show P {ω | Φ ω S = 0} = P.voidProb Φ S from (Measure.voidProb_def P Φ S).symm,
      hΦ.voidProb_eq hS]
    have hexp : (ENNReal.expNeg (Λ S) : ℝ≥0∞) = ENNReal.ofReal (Real.exp (-(Λ S).toReal)) := by
      rw [← ENNReal.coe_toNNReal hΛS, ENNReal.expNeg_coe, ENNReal.ofReal]
      rfl
    have hle : (ENNReal.expNeg (Λ S) : ℝ≥0∞) ≤ 1 := by
      rw [hexp]
      exact ENNReal.ofReal_le_one.mpr
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ENNReal.toReal_nonneg))
    rw [ENNReal.toReal_sub_of_le hle ENNReal.one_ne_top, ENNReal.toReal_one, hexp,
      ENNReal.toReal_ofReal (Real.exp_pos _).le]
  rw [hprob hA hΛA, hprob hB hΛB]

/-- Conditional CDF of the nearest near-user distance in a homogeneous 2D PPP conditioned on
at least one user lying in $D_n$. -/
theorem ppp_nearestNear_cond_cdf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Φ : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {lam_n R₁ r : ℝ}
    (hΦ : TauCeti.Probability.IsPoissonRandomMeasure P Φ
      (ENNReal.ofReal lam_n • (volume : Measure (EuclideanSpace ℝ (Fin 2)))))
    (hlam : 0 < lam_n) (hR₁ : 0 < R₁) (hr0 : 0 ≤ r) (hr : r ≤ R₁) :
    ((ProbabilityTheory.cond P {ω | Φ ω (nearUserDisc R₁) ≠ 0})
      {ω | Φ ω (nearUserDisc r) ≠ 0}).toReal = nearestNearRadialCDF lam_n R₁ r := by
  have hAr : MeasurableSet (nearUserDisc r) := by
    rw [nearUserDisc_def]; exact measurableSet_closedBall
  have hAR : MeasurableSet (nearUserDisc R₁) := by
    rw [nearUserDisc_def]; exact measurableSet_closedBall
  have hsub : nearUserDisc r ⊆ nearUserDisc R₁ := by
    rw [nearUserDisc_def, nearUserDisc_def]; exact Metric.closedBall_subset_closedBall hr
  have hval : ∀ {s : ℝ}, 0 ≤ s →
      (ENNReal.ofReal lam_n • (volume : Measure (EuclideanSpace ℝ (Fin 2)))) (nearUserDisc s) =
        ENNReal.ofReal (Real.pi * lam_n * s ^ 2) := fun {s} hs ↦ by
    rw [smul_apply, smul_eq_mul, volume_nearUserDisc hs, ← ENNReal.ofReal_mul hlam.le]
    congr 1; ring
  have hΛr : (ENNReal.ofReal lam_n • (volume : Measure (EuclideanSpace ℝ (Fin 2))))
      (nearUserDisc r) ≠ ∞ := by rw [hval hr0]; exact ENNReal.ofReal_ne_top
  have hΛR : (ENNReal.ofReal lam_n • (volume : Measure (EuclideanSpace ℝ (Fin 2))))
      (nearUserDisc R₁) ≠ ∞ := by rw [hval hR₁.le]; exact ENNReal.ofReal_ne_top
  rw [ppp_cond_nonempty_toReal hΦ hAr hAR hsub hΛr hΛR, hval hr0, hval hR₁.le,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity),
    nearestNearRadialCDF_def]
  congr 2 <;> ring_nf

/-- Conditional CDF of the nearest far-user distance in a homogeneous 2D PPP conditioned on
at least one user lying in $D_f$. -/
theorem ppp_nearestFar_cond_cdf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Φ : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {lam_f R₂ R₃ r : ℝ}
    (hΦ : TauCeti.Probability.IsPoissonRandomMeasure P Φ
      (ENNReal.ofReal lam_f • (volume : Measure (EuclideanSpace ℝ (Fin 2)))))
    (hlam : 0 < lam_f) (hR₂ : 0 ≤ R₂) (hR : R₂ < R₃) (hr2 : R₂ ≤ r) (hr3 : r ≤ R₃) :
    ((ProbabilityTheory.cond P {ω | Φ ω (farUserRing R₂ R₃) ≠ 0})
      {ω | Φ ω (farUserRing R₂ r) ≠ 0}).toReal = nearestFarRadialCDF lam_f R₂ R₃ r := by
  have hAr := measurableSet_farUserRing R₂ r
  have hAR := measurableSet_farUserRing R₂ R₃
  have hsub : farUserRing R₂ r ⊆ farUserRing R₂ R₃ := fun x hx ↦ by
    rw [mem_farUserRing_iff] at hx ⊢; exact ⟨hx.1, le_trans hx.2 hr3⟩
  have hval : ∀ {s : ℝ}, R₂ ≤ s →
      (ENNReal.ofReal lam_f • (volume : Measure (EuclideanSpace ℝ (Fin 2)))) (farUserRing R₂ s) =
        ENNReal.ofReal (Real.pi * lam_f * (s ^ 2 - R₂ ^ 2)) := fun {s} hs ↦ by
    rw [smul_apply, smul_eq_mul, volume_farUserRing hR₂ hs, ← ENNReal.ofReal_mul hlam.le]
    congr 1; ring
  have hΛr : (ENNReal.ofReal lam_f • (volume : Measure (EuclideanSpace ℝ (Fin 2))))
      (farUserRing R₂ r) ≠ ∞ := by rw [hval hr2]; exact ENNReal.ofReal_ne_top
  have hΛR : (ENNReal.ofReal lam_f • (volume : Measure (EuclideanSpace ℝ (Fin 2))))
      (farUserRing R₂ R₃) ≠ ∞ := by rw [hval hR.le]; exact ENNReal.ofReal_ne_top
  have hdiff_r : 0 ≤ r ^ 2 - R₂ ^ 2 := by nlinarith
  have hdiff_R : 0 ≤ R₃ ^ 2 - R₂ ^ 2 := by nlinarith
  rw [ppp_cond_nonempty_toReal hΦ hAr hAR hsub hΛr hΛR, hval hr2, hval hR.le,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity),
    nearestFarRadialCDF_def]
  congr 2 <;> ring_nf

/-- Radial probability measure on $[0, R_1]$ induced by `nearestNearRadialPDF`. -/
noncomputable def nearestNearRadialMeasure (lam_n R₁ : ℝ) : Measure ℝ :=
  (volume.restrict (Set.Icc 0 R₁)).withDensity
    (fun r ↦ ENNReal.ofReal (nearestNearRadialPDF lam_n R₁ r))

theorem nearestNearRadialMeasure_def (lam_n R₁ : ℝ) :
    nearestNearRadialMeasure lam_n R₁ =
      (volume.restrict (Set.Icc 0 R₁)).withDensity
        (fun r ↦ ENNReal.ofReal (nearestNearRadialPDF lam_n R₁ r)) := by rfl

/-- `nearestNearRadialMeasure lam_n R₁` is a probability measure for $\lambda_n > 0$ and
$R_1 > 0$. -/
theorem isProbabilityMeasure_nearestNearRadialMeasure {lam_n R₁ : ℝ}
    (hlam : 0 < lam_n) (hR₁ : 0 < R₁) :
    IsProbabilityMeasure (nearestNearRadialMeasure lam_n R₁) := by
  constructor
  rw [nearestNearRadialMeasure_def, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  have hcont : Continuous (fun r ↦ nearestNearRadialPDF lam_n R₁ r) := by
    simp_rw [nearestNearRadialPDF_def]; fun_prop
  have hint : IntegrableOn (nearestNearRadialPDF lam_n R₁) (Set.Icc 0 R₁) volume :=
    hcont.integrableOn_Icc
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Icc fun r hr ↦
      nearestNearRadialPDF_nonneg hlam hR₁ hr.1),
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hR₁.le,
    integral_nearestNearRadialPDF hlam hR₁, ENNReal.ofReal_one]

/-- Almost every radius under `nearestNearRadialMeasure lam_n R₁` lies strictly in $(0, R_1)$. -/
theorem ae_mem_Ioo_nearestNearRadialMeasure (lam_n R₁ : ℝ) :
    ∀ᵐ r ∂nearestNearRadialMeasure lam_n R₁, 0 < r ∧ r < R₁ := by
  rw [nearestNearRadialMeasure_def]
  refine (withDensity_absolutelyContinuous _ _).ae_le ?_
  change ∀ᵐ r ∂volume.restrict (Set.Icc (0 : ℝ) R₁), 0 < r ∧ r < R₁
  rw [ae_restrict_iff' measurableSet_Icc]
  have h0 : ∀ᵐ r ∂(volume : Measure ℝ), r ∉ ({0, R₁} : Set ℝ) := by
    rw [ae_iff]
    simp only [not_not]
    exact (Set.toFinite ({0, R₁} : Set ℝ)).measure_zero volume
  filter_upwards [h0] with r hr hmem
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hr
  exact ⟨lt_of_le_of_ne hmem.1 (Ne.symm hr.1), lt_of_le_of_ne hmem.2 hr.2⟩

/-- Expectation under `nearestNearRadialMeasure lam_n R₁` reduces to an interval integral against
`nearestNearRadialPDF`. -/
theorem integral_nearestNearRadialMeasure_eq {lam_n R₁ : ℝ} (hlam : 0 < lam_n) (hR₁ : 0 < R₁)
    (g : ℝ → ℝ) :
    ∫ r, g r ∂nearestNearRadialMeasure lam_n R₁ =
      ∫ r in (0 : ℝ)..R₁, nearestNearRadialPDF lam_n R₁ r * g r := by
  have hmeas : Measurable (fun r ↦ ENNReal.ofReal (nearestNearRadialPDF lam_n R₁ r)) := by
    simp_rw [nearestNearRadialPDF_def]; fun_prop
  rw [nearestNearRadialMeasure_def,
    integral_withDensity_eq_integral_toReal_smul hmeas (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hcongr : ∀ r ∈ Set.Icc (0 : ℝ) R₁,
      (ENNReal.ofReal (nearestNearRadialPDF lam_n R₁ r)).toReal • g r =
        nearestNearRadialPDF lam_n R₁ r * g r := fun r hr ↦ by
    rw [smul_eq_mul, ENNReal.toReal_ofReal (nearestNearRadialPDF_nonneg hlam hR₁ hr.1)]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Icc hcongr,
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hR₁.le]

/-- CDF of `nearestNearRadialMeasure lam_n R₁` on $[0, R_1]$ equals `nearestNearRadialCDF`. -/
theorem measureReal_Iic_nearestNearRadialMeasure {lam_n R₁ r : ℝ}
    (hlam : 0 < lam_n) (hR₁ : 0 < R₁) (hr0 : 0 ≤ r) (hr : r ≤ R₁) :
    (nearestNearRadialMeasure lam_n R₁).real (Set.Iic r) = nearestNearRadialCDF lam_n R₁ r := by
  rw [Measure.real_def, nearestNearRadialMeasure_def, withDensity_apply _ measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic]
  have hinter : Set.Iic r ∩ Set.Icc (0 : ℝ) R₁ = Set.Icc 0 r := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
    exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, le_trans h2 hr⟩⟩
  rw [hinter]
  have hcont : Continuous (fun t ↦ nearestNearRadialPDF lam_n R₁ t) := by
    simp_rw [nearestNearRadialPDF_def]; fun_prop
  rw [← ofReal_integral_eq_lintegral_ofReal hcont.integrableOn_Icc
    (ae_restrict_of_forall_mem measurableSet_Icc fun x hx ↦
      nearestNearRadialPDF_nonneg hlam hR₁ hx.1),
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hr0,
    integral_nearestNearRadialPDF_Icc, ENNReal.toReal_ofReal]
  rw [nearestNearRadialCDF_def]
  have hnum : 0 ≤ 1 - Real.exp (-Real.pi * lam_n * r ^ 2) := by
    rw [sub_nonneg, Real.exp_le_one_iff]
    have : 0 ≤ Real.pi * lam_n * r ^ 2 := by positivity
    linarith
  have hden : 0 < 1 - Real.exp (-Real.pi * lam_n * R₁ ^ 2) := by
    rw [sub_pos, Real.exp_lt_one_iff]
    have : 0 < Real.pi * lam_n * R₁ ^ 2 := by positivity
    linarith
  exact div_nonneg hnum hden.le

/-- Radial probability measure on $[R_2, R_3]$ induced by `nearestFarRadialPDF`. -/
noncomputable def nearestFarRadialMeasure (lam_f R₂ R₃ : ℝ) : Measure ℝ :=
  (volume.restrict (Set.Icc R₂ R₃)).withDensity
    (fun r ↦ ENNReal.ofReal (nearestFarRadialPDF lam_f R₂ R₃ r))

theorem nearestFarRadialMeasure_def (lam_f R₂ R₃ : ℝ) :
    nearestFarRadialMeasure lam_f R₂ R₃ =
      (volume.restrict (Set.Icc R₂ R₃)).withDensity
        (fun r ↦ ENNReal.ofReal (nearestFarRadialPDF lam_f R₂ R₃ r)) := by rfl

/-- `nearestFarRadialMeasure lam_f R₂ R₃` is a probability measure for $\lambda_f > 0$ and
$0 \le R_2 < R_3$. -/
theorem isProbabilityMeasure_nearestFarRadialMeasure {lam_f R₂ R₃ : ℝ}
    (hlam : 0 < lam_f) (hR₂ : 0 ≤ R₂) (hR : R₂ < R₃) :
    IsProbabilityMeasure (nearestFarRadialMeasure lam_f R₂ R₃) := by
  constructor
  rw [nearestFarRadialMeasure_def, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  have hcont : Continuous (fun r ↦ nearestFarRadialPDF lam_f R₂ R₃ r) := by
    simp_rw [nearestFarRadialPDF_def]; fun_prop
  rw [← ofReal_integral_eq_lintegral_ofReal hcont.integrableOn_Icc
    (ae_restrict_of_forall_mem measurableSet_Icc fun r hr ↦
      nearestFarRadialPDF_nonneg hlam hR₂ hR (le_trans hR₂ hr.1)),
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hR.le,
    integral_nearestFarRadialPDF hlam hR₂ hR, ENNReal.ofReal_one]

/-- Almost every radius under `nearestFarRadialMeasure lam_f R₂ R₃` lies strictly in
$(R_2, R_3)$. -/
theorem ae_mem_Ioo_nearestFarRadialMeasure (lam_f R₂ R₃ : ℝ) :
    ∀ᵐ r ∂nearestFarRadialMeasure lam_f R₂ R₃, R₂ < r ∧ r < R₃ := by
  rw [nearestFarRadialMeasure_def]
  refine (withDensity_absolutelyContinuous _ _).ae_le ?_
  change ∀ᵐ r ∂volume.restrict (Set.Icc R₂ R₃), R₂ < r ∧ r < R₃
  rw [ae_restrict_iff' measurableSet_Icc]
  have h0 : ∀ᵐ r ∂(volume : Measure ℝ), r ∉ ({R₂, R₃} : Set ℝ) := by
    rw [ae_iff]
    simp only [not_not]
    exact (Set.toFinite ({R₂, R₃} : Set ℝ)).measure_zero volume
  filter_upwards [h0] with r hr hmem
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hr
  exact ⟨lt_of_le_of_ne hmem.1 (Ne.symm hr.1), lt_of_le_of_ne hmem.2 hr.2⟩

/-- Expectation under `nearestFarRadialMeasure lam_f R₂ R₃` reduces to an interval integral
against `nearestFarRadialPDF`. -/
theorem integral_nearestFarRadialMeasure_eq {lam_f R₂ R₃ : ℝ}
    (hlam : 0 < lam_f) (hR₂ : 0 ≤ R₂) (hR : R₂ < R₃) (g : ℝ → ℝ) :
    ∫ r, g r ∂nearestFarRadialMeasure lam_f R₂ R₃ =
      ∫ r in R₂..R₃, nearestFarRadialPDF lam_f R₂ R₃ r * g r := by
  have hmeas : Measurable (fun r ↦ ENNReal.ofReal (nearestFarRadialPDF lam_f R₂ R₃ r)) := by
    simp_rw [nearestFarRadialPDF_def]; fun_prop
  rw [nearestFarRadialMeasure_def,
    integral_withDensity_eq_integral_toReal_smul hmeas (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hcongr : ∀ r ∈ Set.Icc R₂ R₃,
      (ENNReal.ofReal (nearestFarRadialPDF lam_f R₂ R₃ r)).toReal • g r =
        nearestFarRadialPDF lam_f R₂ R₃ r * g r := fun r hr ↦ by
    rw [smul_eq_mul,
      ENNReal.toReal_ofReal (nearestFarRadialPDF_nonneg hlam hR₂ hR (le_trans hR₂ hr.1))]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Icc hcongr,
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hR.le]

/-- CDF of `nearestFarRadialMeasure lam_f R₂ R₃` on $[R_2, R_3]$ equals `nearestFarRadialCDF`. -/
theorem measureReal_Iic_nearestFarRadialMeasure {lam_f R₂ R₃ r : ℝ}
    (hlam : 0 < lam_f) (hR₂ : 0 ≤ R₂) (hR : R₂ < R₃) (hr2 : R₂ ≤ r) (hr3 : r ≤ R₃) :
    (nearestFarRadialMeasure lam_f R₂ R₃).real (Set.Iic r) = nearestFarRadialCDF lam_f R₂ R₃ r := by
  rw [Measure.real_def, nearestFarRadialMeasure_def, withDensity_apply _ measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic]
  have hinter : Set.Iic r ∩ Set.Icc R₂ R₃ = Set.Icc R₂ r := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
    exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, le_trans h2 hr3⟩⟩
  rw [hinter]
  have hcont : Continuous (fun t ↦ nearestFarRadialPDF lam_f R₂ R₃ t) := by
    simp_rw [nearestFarRadialPDF_def]; fun_prop
  rw [← ofReal_integral_eq_lintegral_ofReal hcont.integrableOn_Icc
    (ae_restrict_of_forall_mem measurableSet_Icc fun x hx ↦
      nearestFarRadialPDF_nonneg hlam hR₂ hR (le_trans hR₂ hx.1)),
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hr2,
    integral_nearestFarRadialPDF_Icc, ENNReal.toReal_ofReal]
  rw [nearestFarRadialCDF_def]
  have hnum : 0 ≤ 1 - Real.exp (-Real.pi * lam_f * (r ^ 2 - R₂ ^ 2)) := by
    rw [sub_nonneg, Real.exp_le_one_iff]
    have h1 : 0 ≤ r ^ 2 - R₂ ^ 2 := by nlinarith
    have h2 : 0 ≤ Real.pi * lam_f * (r ^ 2 - R₂ ^ 2) := by positivity
    linarith
  have hden : 0 < 1 - Real.exp (-Real.pi * lam_f * (R₃ ^ 2 - R₂ ^ 2)) := by
    rw [sub_pos, Real.exp_lt_one_iff]
    have h1 : 0 < R₃ ^ 2 - R₂ ^ 2 := by nlinarith
    have h2 : 0 < Real.pi * lam_f * (R₃ ^ 2 - R₂ ^ 2) := by positivity
    linarith
  exact div_nonneg hnum hden.le

private theorem ppp_nonempty_pos {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {Φ : Ω → Measure X} {Λ : Measure X}
    (hΦ : TauCeti.Probability.IsPoissonRandomMeasure P Φ Λ)
    {S : Set X} (hS : MeasurableSet S) (hΛ_pos : 0 < Λ S) (hΛ_top : Λ S ≠ ∞) :
    0 < P {ω | Φ ω S ≠ 0} := by
  have : IsProbabilityMeasure P := hΦ.isProbabilityMeasure
  have hS0 : MeasurableSet {ω | Φ ω S = 0} :=
    (measurableSet_singleton (0 : ℝ≥0∞)).preimage ((Measure.measurable_coe hS).comp hΦ.measurable)
  have hcompl : {ω | Φ ω S ≠ 0} = {ω | Φ ω S = 0}ᶜ := rfl
  rw [hcompl, prob_compl_eq_one_sub hS0,
    show P {ω | Φ ω S = 0} = P.voidProb Φ S from (Measure.voidProb_def P Φ S).symm,
    hΦ.voidProb_eq hS]
  have hexp : (ENNReal.expNeg (Λ S) : ℝ≥0∞) = ENNReal.ofReal (Real.exp (-(Λ S).toReal)) := by
    rw [← ENNReal.coe_toNNReal hΛ_top, ENNReal.expNeg_coe, ENNReal.ofReal]
    rfl
  have hlt : (ENNReal.expNeg (Λ S) : ℝ≥0∞) < 1 := by
    rw [hexp, ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one, Real.exp_lt_one_iff]
    have hpos : 0 < (Λ S).toReal := ENNReal.toReal_pos hΛ_pos.ne' hΛ_top
    linarith
  exact tsub_pos_of_lt hlt

/-- Under a homogeneous 2D PPP with intensity $\lambda_n > 0$ on $D_n$ ($R_1 > 0$), the event
that at least one point lies in $D_n$ has strictly positive probability. -/
theorem nearUserDisc_nonempty_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Φ : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {lam_n R₁ : ℝ}
    (hΦ : TauCeti.Probability.IsPoissonRandomMeasure P Φ
      (ENNReal.ofReal lam_n • (volume : Measure (EuclideanSpace ℝ (Fin 2)))))
    (hlam : 0 < lam_n) (hR₁ : 0 < R₁) :
    0 < P {ω | Φ ω (nearUserDisc R₁) ≠ 0} := by
  have hAR : MeasurableSet (nearUserDisc R₁) := by
    rw [nearUserDisc_def]; exact measurableSet_closedBall
  have hval :
      (ENNReal.ofReal lam_n • (volume : Measure (EuclideanSpace ℝ (Fin 2)))) (nearUserDisc R₁) =
        ENNReal.ofReal (Real.pi * lam_n * R₁ ^ 2) := by
    rw [smul_apply, smul_eq_mul, volume_nearUserDisc hR₁.le, ← ENNReal.ofReal_mul hlam.le]
    congr 1; ring
  have hpos : 0 < Real.pi * lam_n * R₁ ^ 2 := by positivity
  exact ppp_nonempty_pos hΦ hAR (by rw [hval]; exact ENNReal.ofReal_pos.mpr hpos)
    (by rw [hval]; exact ENNReal.ofReal_ne_top)

/-- Conditioning a homogeneous 2D PPP ($\lambda_n > 0$) on having at least one user in $D_n$
($R_1 > 0$) yields a probability measure. -/
theorem isProbabilityMeasure_cond_nearUserDisc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Φ : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {lam_n R₁ : ℝ}
    (hΦ : TauCeti.Probability.IsPoissonRandomMeasure P Φ
      (ENNReal.ofReal lam_n • (volume : Measure (EuclideanSpace ℝ (Fin 2)))))
    (hlam : 0 < lam_n) (hR₁ : 0 < R₁) :
    IsProbabilityMeasure (ProbabilityTheory.cond P {ω | Φ ω (nearUserDisc R₁) ≠ 0}) :=
  have : IsProbabilityMeasure P := hΦ.isProbabilityMeasure
  ProbabilityTheory.cond_isProbabilityMeasure (nearUserDisc_nonempty_pos hΦ hlam hR₁).ne'

/-- Under a homogeneous 2D PPP with intensity $\lambda_f > 0$ on $D_f$ ($0 \le R_2 < R_3$), the
event that at least one point lies in $D_f$ has strictly positive probability. -/
theorem farUserRing_nonempty_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Φ : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {lam_f R₂ R₃ : ℝ}
    (hΦ : TauCeti.Probability.IsPoissonRandomMeasure P Φ
      (ENNReal.ofReal lam_f • (volume : Measure (EuclideanSpace ℝ (Fin 2)))))
    (hlam : 0 < lam_f) (hR₂ : 0 ≤ R₂) (hR : R₂ < R₃) :
    0 < P {ω | Φ ω (farUserRing R₂ R₃) ≠ 0} := by
  have hAR := measurableSet_farUserRing R₂ R₃
  have hval :
      (ENNReal.ofReal lam_f • (volume : Measure (EuclideanSpace ℝ (Fin 2))))
          (farUserRing R₂ R₃) =
        ENNReal.ofReal (Real.pi * lam_f * (R₃ ^ 2 - R₂ ^ 2)) := by
    rw [smul_apply, smul_eq_mul, volume_farUserRing hR₂ hR.le, ← ENNReal.ofReal_mul hlam.le]
    congr 1; ring
  have hdiff : 0 < R₃ ^ 2 - R₂ ^ 2 := by nlinarith
  have hpos : 0 < Real.pi * lam_f * (R₃ ^ 2 - R₂ ^ 2) := by positivity
  exact ppp_nonempty_pos hΦ hAR (by rw [hval]; exact ENNReal.ofReal_pos.mpr hpos)
    (by rw [hval]; exact ENNReal.ofReal_ne_top)

/-- Conditioning a homogeneous 2D PPP ($\lambda_f > 0$) on having at least one user in $D_f$
($0 \le R_2 < R_3$) yields a probability measure. -/
theorem isProbabilityMeasure_cond_farUserRing {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Φ : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {lam_f R₂ R₃ : ℝ}
    (hΦ : TauCeti.Probability.IsPoissonRandomMeasure P Φ
      (ENNReal.ofReal lam_f • (volume : Measure (EuclideanSpace ℝ (Fin 2)))))
    (hlam : 0 < lam_f) (hR₂ : 0 ≤ R₂) (hR : R₂ < R₃) :
    IsProbabilityMeasure (ProbabilityTheory.cond P {ω | Φ ω (farUserRing R₂ R₃) ≠ 0}) :=
  have : IsProbabilityMeasure P := hΦ.isProbabilityMeasure
  ProbabilityTheory.cond_isProbabilityMeasure (farUserRing_nonempty_pos hΦ hlam hR₂ hR).ne'

private theorem eq_of_cdf_Icc {a b : ℝ} {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ r ∂μ, a ≤ r ∧ r ≤ b) (hν : ∀ᵐ r ∂ν, a ≤ r ∧ r ≤ b)
    (hIcc : ∀ r, a ≤ r → r ≤ b → μ.real (Set.Iic r) = ν.real (Set.Iic r)) :
    μ = ν := by
  refine Measure.ext_of_Iic μ ν fun r ↦ ?_
  rcases lt_or_ge r a with hlt | hge
  · have hsub : Set.Iic r ⊆ {x | ¬ (a ≤ x ∧ x ≤ b)} := fun x hx hax ↦
      not_lt_of_ge hax.1 (lt_of_le_of_lt hx hlt)
    rw [measure_mono_null hsub (ae_iff.mp hμ), measure_mono_null hsub (ae_iff.mp hν)]
  · rcases le_or_gt r b with hle | hgt
    · exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _) (measure_ne_top ν _)).mp
        (hIcc r hge hle)
    · have hsub : (Set.Iic r)ᶜ ⊆ {x | ¬ (a ≤ x ∧ x ≤ b)} := fun x hx hax ↦
        hx (le_trans hax.2 hgt.le)
      have hμc : μ (Set.Iic r)ᶜ = 0 := measure_mono_null hsub (ae_iff.mp hμ)
      have hνc : ν (Set.Iic r)ᶜ = 0 := measure_mono_null hsub (ae_iff.mp hν)
      have hprob_eq_one : ∀ (ρ : Measure ℝ) [IsProbabilityMeasure ρ],
          ρ (Set.Iic r)ᶜ = 0 → ρ (Set.Iic r) = 1 := fun ρ _ hρc ↦ by
        rw [← compl_compl (Set.Iic r), prob_compl_eq_one_sub measurableSet_Iic.compl, hρc,
          tsub_zero]
      rw [hprob_eq_one μ hμc, hprob_eq_one ν hνc]

/-- Any probability measure supported on $[0, R_1]$ whose CDF on $[0, R_1]$ equals
`nearestNearRadialCDF lam_n R₁` coincides with `nearestNearRadialMeasure lam_n R₁`. -/
theorem eq_nearestNearRadialMeasure_of_cdf {lam_n R₁ : ℝ} (hlam : 0 < lam_n) (hR₁ : 0 < R₁)
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : ∀ᵐ r ∂μ, 0 ≤ r ∧ r ≤ R₁)
    (hcdf : ∀ r, 0 ≤ r → r ≤ R₁ → μ.real (Set.Iic r) = nearestNearRadialCDF lam_n R₁ r) :
    μ = nearestNearRadialMeasure lam_n R₁ := by
  have : IsProbabilityMeasure (nearestNearRadialMeasure lam_n R₁) :=
    isProbabilityMeasure_nearestNearRadialMeasure hlam hR₁
  have hν : ∀ᵐ r ∂nearestNearRadialMeasure lam_n R₁, 0 ≤ r ∧ r ≤ R₁ :=
    (ae_mem_Ioo_nearestNearRadialMeasure lam_n R₁).mono fun _ hr ↦ ⟨hr.1.le, hr.2.le⟩
  refine eq_of_cdf_Icc hsupp hν fun r hr0 hr ↦ ?_
  rw [hcdf r hr0 hr, measureReal_Iic_nearestNearRadialMeasure hlam hR₁ hr0 hr]

/-- Any probability measure supported on $[R_2, R_3]$ whose CDF on $[R_2, R_3]$ equals
`nearestFarRadialCDF lam_f R₂ R₃` coincides with `nearestFarRadialMeasure lam_f R₂ R₃`. -/
theorem eq_nearestFarRadialMeasure_of_cdf {lam_f R₂ R₃ : ℝ} (hlam : 0 < lam_f) (hR₂ : 0 ≤ R₂)
    (hR : R₂ < R₃) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : ∀ᵐ r ∂μ, R₂ ≤ r ∧ r ≤ R₃)
    (hcdf : ∀ r, R₂ ≤ r → r ≤ R₃ → μ.real (Set.Iic r) = nearestFarRadialCDF lam_f R₂ R₃ r) :
    μ = nearestFarRadialMeasure lam_f R₂ R₃ := by
  have : IsProbabilityMeasure (nearestFarRadialMeasure lam_f R₂ R₃) :=
    isProbabilityMeasure_nearestFarRadialMeasure hlam hR₂ hR
  have hν : ∀ᵐ r ∂nearestFarRadialMeasure lam_f R₂ R₃, R₂ ≤ r ∧ r ≤ R₃ :=
    (ae_mem_Ioo_nearestFarRadialMeasure lam_f R₂ R₃).mono fun _ hr ↦ ⟨hr.1.le, hr.2.le⟩
  refine eq_of_cdf_Icc hsupp hν fun r hr2 hr3 ↦ ?_
  rw [hcdf r hr2 hr3, measureReal_Iic_nearestFarRadialMeasure hlam hR₂ hR hr2 hr3]

/-- Conditional distribution bridge for the nearest near-user distance: any random variable whose
conditional sub-level events match the PPP disc-emptiness complements has law
`nearestNearRadialMeasure lam_n R₁`. -/
theorem hasLaw_nearestNearRadialMeasure_of_cond_cdf {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Φ : Ω → Measure (EuclideanSpace ℝ (Fin 2))}
    {r_rv : Ω → ℝ} {lam_n R₁ : ℝ}
    (hΦ : TauCeti.Probability.IsPoissonRandomMeasure P Φ
      (ENNReal.ofReal lam_n • (volume : Measure (EuclideanSpace ℝ (Fin 2)))))
    (hlam : 0 < lam_n) (hR₁ : 0 < R₁)
    (hr_meas : AEMeasurable r_rv (ProbabilityTheory.cond P {ω | Φ ω (nearUserDisc R₁) ≠ 0}))
    (hr_supp : ∀ᵐ ω ∂(ProbabilityTheory.cond P {ω | Φ ω (nearUserDisc R₁) ≠ 0}),
      0 ≤ r_rv ω ∧ r_rv ω ≤ R₁)
    (hr_cdf : ∀ r, 0 ≤ r → r ≤ R₁ →
      {ω | r_rv ω ≤ r} ∩ {ω | Φ ω (nearUserDisc R₁) ≠ 0} =ᵐ[P]
        {ω | Φ ω (nearUserDisc r) ≠ 0}) :
    ProbabilityTheory.HasLaw r_rv (nearestNearRadialMeasure lam_n R₁)
      (ProbabilityTheory.cond P {ω | Φ ω (nearUserDisc R₁) ≠ 0}) := by
  have hcond_prob :
      IsProbabilityMeasure (ProbabilityTheory.cond P {ω | Φ ω (nearUserDisc R₁) ≠ 0}) :=
    isProbabilityMeasure_cond_nearUserDisc hΦ hlam hR₁
  have hmap_prob : IsProbabilityMeasure
      (Measure.map r_rv (ProbabilityTheory.cond P {ω | Φ ω (nearUserDisc R₁) ≠ 0})) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hr_meas MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  refine ProbabilityTheory.HasLaw.mk hr_meas ?_
  refine eq_nearestNearRadialMeasure_of_cdf hlam hR₁ ?_ ?_
  · exact (ae_map_iff hr_meas measurableSet_Icc).mpr hr_supp
  · intro r hr0 hr
    have hAR : MeasurableSet (nearUserDisc R₁) := by
      rw [nearUserDisc_def]; exact measurableSet_closedBall
    have hE_meas : MeasurableSet {ω | Φ ω (nearUserDisc R₁) ≠ 0} :=
      (measurableSet_singleton (0 : ℝ≥0∞)).compl.preimage
        ((Measure.measurable_coe hAR).comp hΦ.measurable)
    have hsub : {ω | Φ ω (nearUserDisc r) ≠ 0} ⊆ {ω | Φ ω (nearUserDisc R₁) ≠ 0} := by
      have hdisc : nearUserDisc r ⊆ nearUserDisc R₁ := by
        rw [nearUserDisc_def, nearUserDisc_def]
        exact Metric.closedBall_subset_closedBall hr
      exact fun ω hω h0 ↦ hω (le_antisymm (h0 ▸ measure_mono hdisc) zero_le)
    rw [Measure.real_def, Measure.map_apply_of_aemeasurable hr_meas measurableSet_Iic]
    change ((ProbabilityTheory.cond P {ω | Φ ω (nearUserDisc R₁) ≠ 0})
      {ω | r_rv ω ≤ r}).toReal = nearestNearRadialCDF lam_n R₁ r
    rw [ProbabilityTheory.cond_apply hE_meas, Set.inter_comm,
      measure_congr (hr_cdf r hr0 hr), ← Set.inter_eq_right.mpr hsub,
      ← ProbabilityTheory.cond_apply hE_meas]
    exact ppp_nearestNear_cond_cdf hΦ hlam hR₁ hr0 hr

/-- Conditional distribution bridge for the nearest far-user distance: any random variable whose
conditional sub-level events match the PPP annulus-emptiness complements has law
`nearestFarRadialMeasure lam_f R₂ R₃`. -/
theorem hasLaw_nearestFarRadialMeasure_of_cond_cdf {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Φ : Ω → Measure (EuclideanSpace ℝ (Fin 2))}
    {r_rv : Ω → ℝ} {lam_f R₂ R₃ : ℝ}
    (hΦ : TauCeti.Probability.IsPoissonRandomMeasure P Φ
      (ENNReal.ofReal lam_f • (volume : Measure (EuclideanSpace ℝ (Fin 2)))))
    (hlam : 0 < lam_f) (hR₂ : 0 ≤ R₂) (hR : R₂ < R₃)
    (hr_meas : AEMeasurable r_rv (ProbabilityTheory.cond P {ω | Φ ω (farUserRing R₂ R₃) ≠ 0}))
    (hr_supp : ∀ᵐ ω ∂(ProbabilityTheory.cond P {ω | Φ ω (farUserRing R₂ R₃) ≠ 0}),
      R₂ ≤ r_rv ω ∧ r_rv ω ≤ R₃)
    (hr_cdf : ∀ r, R₂ ≤ r → r ≤ R₃ →
      {ω | r_rv ω ≤ r} ∩ {ω | Φ ω (farUserRing R₂ R₃) ≠ 0} =ᵐ[P]
        {ω | Φ ω (farUserRing R₂ r) ≠ 0}) :
    ProbabilityTheory.HasLaw r_rv (nearestFarRadialMeasure lam_f R₂ R₃)
      (ProbabilityTheory.cond P {ω | Φ ω (farUserRing R₂ R₃) ≠ 0}) := by
  have hcond_prob :
      IsProbabilityMeasure (ProbabilityTheory.cond P {ω | Φ ω (farUserRing R₂ R₃) ≠ 0}) :=
    isProbabilityMeasure_cond_farUserRing hΦ hlam hR₂ hR
  have hmap_prob : IsProbabilityMeasure
      (Measure.map r_rv (ProbabilityTheory.cond P {ω | Φ ω (farUserRing R₂ R₃) ≠ 0})) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hr_meas MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  refine ProbabilityTheory.HasLaw.mk hr_meas ?_
  refine eq_nearestFarRadialMeasure_of_cdf hlam hR₂ hR ?_ ?_
  · exact (ae_map_iff hr_meas measurableSet_Icc).mpr hr_supp
  · intro r hr2 hr3
    have hE_meas : MeasurableSet {ω | Φ ω (farUserRing R₂ R₃) ≠ 0} :=
      (measurableSet_singleton (0 : ℝ≥0∞)).compl.preimage
        ((Measure.measurable_coe (measurableSet_farUserRing R₂ R₃)).comp hΦ.measurable)
    have hsub : {ω | Φ ω (farUserRing R₂ r) ≠ 0} ⊆ {ω | Φ ω (farUserRing R₂ R₃) ≠ 0} := by
      have hring : farUserRing R₂ r ⊆ farUserRing R₂ R₃ := fun x hx ↦ by
        rw [mem_farUserRing_iff] at hx ⊢
        exact ⟨hx.1, le_trans hx.2 hr3⟩
      exact fun ω hω h0 ↦ hω (le_antisymm (h0 ▸ measure_mono hring) zero_le)
    rw [Measure.real_def, Measure.map_apply_of_aemeasurable hr_meas measurableSet_Iic]
    change ((ProbabilityTheory.cond P {ω | Φ ω (farUserRing R₂ R₃) ≠ 0})
      {ω | r_rv ω ≤ r}).toReal = nearestFarRadialCDF lam_f R₂ R₃ r
    rw [ProbabilityTheory.cond_apply hE_meas, Set.inter_comm,
      measure_congr (hr_cdf r hr2 hr3), ← Set.inter_eq_right.mpr hsub,
      ← ProbabilityTheory.cond_apply hE_meas]
    exact ppp_nearestFar_cond_cdf hΦ hlam hR₂ hR hr2 hr3

/-! ### Section 4: Gauss-Chebyshev Nodes and Quadrature Convergence -/

/-- $m$-th Gauss-Chebyshev quadrature node $\phi_m = \cos\left(\frac{2m - 1}{2M}\pi\right)$ on
$[-1, 1]$. -/
noncomputable def chebyshevNode (M m : ℕ) : ℝ :=
  Real.cos ((2 * (m : ℝ) - 1) / (2 * (M : ℝ)) * Real.pi)

theorem chebyshevNode_def (M m : ℕ) :
    chebyshevNode M m = Real.cos ((2 * (m : ℝ) - 1) / (2 * (M : ℝ)) * Real.pi) := by rfl

/-- Mapped Gauss-Chebyshev radial node $c_m = (\phi_m + 1) R_1 / 2$ on $[0, R_1]$. -/
noncomputable def nearChebyshevRadius (R₁ : ℝ) (M m : ℕ) : ℝ :=
  (chebyshevNode M m + 1) * (R₁ / 2)

theorem nearChebyshevRadius_def (R₁ : ℝ) (M m : ℕ) :
    nearChebyshevRadius R₁ M m = (chebyshevNode M m + 1) * (R₁ / 2) := by rfl

/-- Mapped Gauss-Chebyshev radial node $s_m = \frac{R_3 - R_2}{2}(\phi_m + 1) + R_2$ on
$[R_2, R_3]$. -/
noncomputable def farChebyshevRadius (R₂ R₃ : ℝ) (M m : ℕ) : ℝ :=
  (R₃ - R₂) / 2 * (chebyshevNode M m + 1) + R₂

theorem farChebyshevRadius_def (R₂ R₃ : ℝ) (M m : ℕ) :
    farChebyshevRadius R₂ R₃ M m = (R₃ - R₂) / 2 * (chebyshevNode M m + 1) + R₂ := by rfl

/-- Every Chebyshev node lies in $[-1, 1]$. -/
theorem chebyshevNode_bounds (M m : ℕ) : -1 ≤ chebyshevNode M m ∧ chebyshevNode M m ≤ 1 :=
  ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩

/-- Every mapped near-user Chebyshev radius lies in $[0, R_1]$ for $R_1 \ge 0$. -/
theorem nearChebyshevRadius_bounds {R₁ : ℝ} (hR₁ : 0 ≤ R₁) (M m : ℕ) :
    0 ≤ nearChebyshevRadius R₁ M m ∧ nearChebyshevRadius R₁ M m ≤ R₁ := by
  unfold nearChebyshevRadius
  obtain ⟨hlo, hhi⟩ := chebyshevNode_bounds M m
  constructor <;> nlinarith

/-- Every mapped far-user Chebyshev radius lies in $[R_2, R_3]$ for $R_2 \le R_3$. -/
theorem farChebyshevRadius_bounds {R₂ R₃ : ℝ} (hR : R₂ ≤ R₃) (M m : ℕ) :
    R₂ ≤ farChebyshevRadius R₂ R₃ M m ∧ farChebyshevRadius R₂ R₃ M m ≤ R₃ := by
  unfold farChebyshevRadius
  obtain ⟨hlo, hhi⟩ := chebyshevNode_bounds M m
  constructor <;> nlinarith

private theorem chebyshevAngle_mem_Ioo {M m : ℕ} (hm1 : 1 ≤ m) (hmM : m ≤ M) :
    0 < (2 * (m : ℝ) - 1) / (2 * (M : ℝ)) * Real.pi ∧
      (2 * (m : ℝ) - 1) / (2 * (M : ℝ)) * Real.pi < Real.pi := by
  have hm1' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hmM' : (m : ℝ) ≤ (M : ℝ) := by exact_mod_cast hmM
  have hMpos : (0 : ℝ) < (M : ℝ) := by linarith
  have hnum_pos : 0 < 2 * (m : ℝ) - 1 := by linarith
  have hden_pos : 0 < 2 * (M : ℝ) := by linarith
  have hlt1 : (2 * (m : ℝ) - 1) / (2 * (M : ℝ)) < 1 := by
    rw [div_lt_one hden_pos]; linarith
  exact ⟨by positivity, by nlinarith [Real.pi_pos]⟩

/-- For $1 \le m \le M$, the $m$-th Gauss-Chebyshev node lies strictly in $(-1, 1)$. -/
theorem chebyshevNode_strict_bounds {M m : ℕ} (hm1 : 1 ≤ m) (hmM : m ≤ M) :
    -1 < chebyshevNode M m ∧ chebyshevNode M m < 1 := by
  unfold chebyshevNode
  obtain ⟨h0, hpi⟩ := chebyshevAngle_mem_Ioo hm1 hmM
  refine ⟨?_, ?_⟩
  · calc
      -1 = Real.cos Real.pi := Real.cos_pi.symm
      _ < Real.cos ((2 * (m : ℝ) - 1) / (2 * (M : ℝ)) * Real.pi) :=
        Real.strictAntiOn_cos ⟨h0.le, hpi.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hpi
  · calc
      Real.cos ((2 * (m : ℝ) - 1) / (2 * (M : ℝ)) * Real.pi) < Real.cos 0 :=
        Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨h0.le, hpi.le⟩ h0
      _ = 1 := Real.cos_zero

/-- For $1 \le m \le M$, the Gauss-Chebyshev weight $\sqrt{1 - \phi_m^2}$ is strictly positive. -/
theorem chebyshevWeight_pos {M m : ℕ} (hm1 : 1 ≤ m) (hmM : m ≤ M) :
    0 < Real.sqrt (1 - chebyshevNode M m ^ 2) := by
  obtain ⟨hlo, hhi⟩ := chebyshevNode_strict_bounds hm1 hmM
  exact Real.sqrt_pos.mpr (by nlinarith)

/-- For $R_1 > 0$ and $1 \le m \le M$, the mapped near-user Chebyshev radius lies strictly in
$(0, R_1)$. -/
theorem nearChebyshevRadius_strict_bounds {R₁ : ℝ} (hR₁ : 0 < R₁) {M m : ℕ}
    (hm1 : 1 ≤ m) (hmM : m ≤ M) :
    0 < nearChebyshevRadius R₁ M m ∧ nearChebyshevRadius R₁ M m < R₁ := by
  unfold nearChebyshevRadius
  obtain ⟨hlo, hhi⟩ := chebyshevNode_strict_bounds hm1 hmM
  constructor <;> nlinarith

/-- For $R_2 < R_3$ and $1 \le m \le M$, the mapped far-user Chebyshev radius lies strictly in
$(R_2, R_3)$. -/
theorem farChebyshevRadius_strict_bounds {R₂ R₃ : ℝ} (hR : R₂ < R₃) {M m : ℕ}
    (hm1 : 1 ≤ m) (hmM : m ≤ M) :
    R₂ < farChebyshevRadius R₂ R₃ M m ∧ farChebyshevRadius R₂ R₃ M m < R₃ := by
  unfold farChebyshevRadius
  obtain ⟨hlo, hhi⟩ := chebyshevNode_strict_bounds hm1 hmM
  constructor <;> nlinarith

/-- Convergence of Gauss-Chebyshev quadrature: for any function $h$ continuous on $[-1, 1]$,
$\frac{\pi}{M} \sum_{m=1}^M \sqrt{1 - \phi_m^2}\, h(\phi_m) \to \int_{-1}^{1} h(\phi)\, d\phi$
as $M \to \infty$. -/
theorem tendsto_gaussChebyshevQuadrature {h : ℝ → ℝ} (hh : ContinuousOn h (Set.Icc (-1) 1)) :
    Filter.Tendsto
      (fun M : ℕ ↦ (Real.pi / (M : ℝ)) *
        ∑ m ∈ Finset.Icc 1 M, Real.sqrt (1 - chebyshevNode M m ^ 2) * h (chebyshevNode M m))
      Filter.atTop (nhds (∫ φ in (-1 : ℝ)..1, h φ)) := by
  -- Step 1: Change of variables φ = cos θ on [0, π].
  set f : ℝ → ℝ := fun θ ↦ h (Real.cos θ) * Real.sin θ with hf_def
  have hcos_maps : Set.MapsTo Real.cos (Set.Icc 0 Real.pi) (Set.Icc (-1) 1) := fun θ _ ↦
    ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
  have hf_cont : ContinuousOn f (Set.Icc 0 Real.pi) :=
    (hh.comp Real.continuous_cos.continuousOn hcos_maps).mul Real.continuous_sin.continuousOn
  have hsub : ∫ φ in (-1 : ℝ)..1, h φ = ∫ θ in (0 : ℝ)..Real.pi, f θ := by
    have hcos_cont : ContinuousOn Real.cos (Set.uIcc 0 Real.pi) :=
      Real.continuous_cos.continuousOn
    have hderiv : ∀ θ ∈ Set.Ioo (min (0 : ℝ) Real.pi) (max 0 Real.pi),
        HasDerivWithinAt Real.cos (-Real.sin θ) (Set.Ioi θ) θ := fun θ _ ↦
      (Real.hasDerivAt_cos θ).hasDerivWithinAt
    have hsin_cont : ContinuousOn (fun θ ↦ -Real.sin θ) (Set.uIcc 0 Real.pi) :=
      Real.continuous_sin.neg.continuousOn
    have hh_img : ContinuousOn h (Real.cos '' Set.uIcc 0 Real.pi) := by
      refine hh.mono ?_
      rintro _ ⟨θ, _, rfl⟩
      exact ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
    have hcomp := intervalIntegral.integral_comp_mul_deriv'' hcos_cont hderiv hsin_cont hh_img
    rw [Real.cos_zero, Real.cos_pi, intervalIntegral.integral_symm (-1) 1] at hcomp
    have hneg : ∫ θ in (0 : ℝ)..Real.pi, (h ∘ Real.cos) θ * -Real.sin θ =
        -(∫ θ in (0 : ℝ)..Real.pi, f θ) := by
      simp_rw [Function.comp_apply, mul_neg, intervalIntegral.integral_neg, hf_def]
    linarith
  rw [hsub, Metric.tendsto_atTop]
  intro ε hε
  -- Step 2: Uniform continuity of f on compact [0, π].
  have huc : UniformContinuousOn f (Set.Icc 0 Real.pi) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hf_cont
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hδ_bound⟩ := huc (ε / (2 * Real.pi)) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.pi / δ)
  refine ⟨max N 1, fun M hM ↦ ?_⟩
  have hM1 : 1 ≤ M := le_trans (le_max_right N 1) hM
  have hMN : N ≤ M := le_trans (le_max_left N 1) hM
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hM1)
  have hstep_lt : Real.pi / (M : ℝ) < δ := by
    have h1 : Real.pi / δ < (M : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hMN)
    rw [div_lt_iff₀ hMpos]
    exact (div_lt_iff₀ hδ).mp h1 |> fun h ↦ by linarith
  -- Step 3: Rewrite quadrature sum as a midpoint Riemann sum of f on [0, π].
  have hsum_eq : (Real.pi / (M : ℝ)) *
      ∑ m ∈ Finset.Icc 1 M, Real.sqrt (1 - chebyshevNode M m ^ 2) * h (chebyshevNode M m) =
      ∑ m ∈ Finset.Icc 1 M,
        ∫ _ in (((m : ℝ) - 1) / (M : ℝ) * Real.pi)..((m : ℝ) / (M : ℝ) * Real.pi),
          f ((2 * (m : ℝ) - 1) / (2 * (M : ℝ)) * Real.pi) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_Icc] at hm
    obtain ⟨h0, hpi⟩ := chebyshevAngle_mem_Ioo hm.1 hm.2
    have hsin_nn : 0 ≤ Real.sin ((2 * (m : ℝ) - 1) / (2 * (M : ℝ)) * Real.pi) :=
      Real.sin_nonneg_of_nonneg_of_le_pi h0.le hpi.le
    have hsqrt : Real.sqrt (1 - chebyshevNode M m ^ 2) =
        Real.sin ((2 * (m : ℝ) - 1) / (2 * (M : ℝ)) * Real.pi) := by
      unfold chebyshevNode
      rw [← Real.sin_sq, Real.sqrt_sq hsin_nn]
    rw [intervalIntegral.integral_const, smul_eq_mul, hsqrt, hf_def, chebyshevNode_def]
    have hlen : (m : ℝ) / (M : ℝ) * Real.pi - ((m : ℝ) - 1) / (M : ℝ) * Real.pi =
        Real.pi / (M : ℝ) := by field_simp; ring
    rw [hlen]; ring
  -- Step 4: Split ∫_0^π f into M equal subintervals.
  have hsplit : ∫ θ in (0 : ℝ)..Real.pi, f θ =
      ∑ m ∈ Finset.Icc 1 M,
        ∫ θ in (((m : ℝ) - 1) / (M : ℝ) * Real.pi)..((m : ℝ) / (M : ℝ) * Real.pi), f θ := by
    have hpts : ∀ k : ℕ, k ≤ M →
        ((k : ℝ) / (M : ℝ) * Real.pi) ∈ Set.Icc (0 : ℝ) Real.pi := fun k hk ↦ by
      have hk' : (k : ℝ) ≤ (M : ℝ) := by exact_mod_cast hk
      refine ⟨by positivity, ?_⟩
      have : (k : ℝ) / (M : ℝ) ≤ 1 := (div_le_one hMpos).mpr hk'
      nlinarith [Real.pi_pos]
    have hrec : ∀ k : ℕ, k ≤ M →
        ∫ θ in (0 : ℝ)..((k : ℝ) / (M : ℝ) * Real.pi), f θ =
          ∑ m ∈ Finset.Icc 1 k,
            ∫ θ in (((m : ℝ) - 1) / (M : ℝ) * Real.pi)..((m : ℝ) / (M : ℝ) * Real.pi), f θ := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnotmem : k + 1 ∉ Finset.Icc 1 k := by simp
        rw [hIcc, Finset.sum_insert hnotmem, ← ih (Nat.le_of_succ_le hk), add_comm]
        have hint1 : IntervalIntegrable f volume 0 ((k : ℝ) / (M : ℝ) * Real.pi) :=
          (hf_cont.mono (Set.uIcc_subset_Icc ⟨le_rfl, Real.pi_pos.le⟩
            (hpts k (Nat.le_of_succ_le hk)))).intervalIntegrable
        have hint2 : IntervalIntegrable f volume ((k : ℝ) / (M : ℝ) * Real.pi)
            (((k + 1 : ℕ) : ℝ) / (M : ℝ) * Real.pi) :=
          (hf_cont.mono (Set.uIcc_subset_Icc (hpts k (Nat.le_of_succ_le hk))
            (hpts (k + 1) hk))).intervalIntegrable
        have hcast : (((k + 1 : ℕ) : ℝ) - 1) = (k : ℝ) := by push_cast; ring
        rw [Nat.add_comm 1 k, hcast]
        exact (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm.trans
          (add_comm _ _)
    have hM_end : (M : ℝ) / (M : ℝ) * Real.pi = Real.pi := by
      rw [div_self hMpos.ne', one_mul]
    simpa only [hM_end] using hrec M le_rfl
  -- Step 5: Bound the difference on each subinterval using uniform continuity.
  rw [Real.dist_eq, hsum_eq, hsplit, ← Finset.sum_sub_distrib]
  have hnorm_le : |∑ m ∈ Finset.Icc 1 M,
      ((∫ _ in (((m : ℝ) - 1) / (M : ℝ) * Real.pi)..((m : ℝ) / (M : ℝ) * Real.pi),
          f ((2 * (m : ℝ) - 1) / (2 * (M : ℝ)) * Real.pi)) -
       (∫ θ in (((m : ℝ) - 1) / (M : ℝ) * Real.pi)..((m : ℝ) / (M : ℝ) * Real.pi), f θ))| ≤
      Real.pi * (ε / (2 * Real.pi)) := by
    calc
      |∑ m ∈ Finset.Icc 1 M, _| ≤
          ∑ m ∈ Finset.Icc 1 M,
            |(∫ _ in (((m : ℝ) - 1) / (M : ℝ) * Real.pi)..((m : ℝ) / (M : ℝ) * Real.pi),
                f ((2 * (m : ℝ) - 1) / (2 * (M : ℝ)) * Real.pi)) -
             (∫ θ in (((m : ℝ) - 1) / (M : ℝ) * Real.pi)..((m : ℝ) / (M : ℝ) * Real.pi), f θ)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _m ∈ Finset.Icc 1 M, (ε / (2 * Real.pi)) * (Real.pi / (M : ℝ)) := by
        refine Finset.sum_le_sum fun m hm ↦ ?_
        rw [Finset.mem_Icc] at hm
        set a := ((m : ℝ) - 1) / (M : ℝ) * Real.pi
        set b := (m : ℝ) / (M : ℝ) * Real.pi
        set c := (2 * (m : ℝ) - 1) / (2 * (M : ℝ)) * Real.pi
        have hab : a ≤ b := by
          have : ((m : ℝ) - 1) / (M : ℝ) ≤ (m : ℝ) / (M : ℝ) :=
            div_le_div_of_nonneg_right (by linarith) hMpos.le
          exact mul_le_mul_of_nonneg_right this Real.pi_pos.le
        have hba : b - a = Real.pi / (M : ℝ) := by simp only [a, b]; field_simp; ring
        have ha_mem : a ∈ Set.Icc (0 : ℝ) Real.pi := by
          have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm.1
          have hmM : (m : ℝ) ≤ (M : ℝ) := by exact_mod_cast hm.2
          refine ⟨by positivity, ?_⟩
          have : ((m : ℝ) - 1) / (M : ℝ) ≤ 1 := (div_le_one hMpos).mpr (by linarith)
          nlinarith [Real.pi_pos]
        have hb_mem : b ∈ Set.Icc (0 : ℝ) Real.pi := by
          have hmM : (m : ℝ) ≤ (M : ℝ) := by exact_mod_cast hm.2
          refine ⟨by positivity, ?_⟩
          have : (m : ℝ) / (M : ℝ) ≤ 1 := (div_le_one hMpos).mpr hmM
          nlinarith [Real.pi_pos]
        have hc_mem : c ∈ Set.Icc (0 : ℝ) Real.pi := by
          obtain ⟨h0, hpi⟩ := chebyshevAngle_mem_Ioo hm.1 hm.2
          exact ⟨h0.le, hpi.le⟩
        have hint_f : IntervalIntegrable f volume a b :=
          (hf_cont.mono (Set.uIcc_subset_Icc ha_mem hb_mem)).intervalIntegrable
        rw [← intervalIntegral.integral_sub intervalIntegrable_const hint_f]
        have hbound : ∀ θ ∈ Set.Ioc a b, ‖f c - f θ‖ ≤ ε / (2 * Real.pi) := fun θ hθ ↦ by
          have hθ_mem : θ ∈ Set.Icc (0 : ℝ) Real.pi :=
            ⟨le_trans ha_mem.1 hθ.1.le, le_trans hθ.2 hb_mem.2⟩
          have hdist : dist c θ < δ := by
            rw [Real.dist_eq]
            have hc_mid : c = (a + b) / 2 := by simp only [a, b, c]; field_simp; ring
            have hlt : |c - θ| ≤ b - a := by
              rw [abs_le]; constructor <;> linarith [hθ.1, hθ.2, hc_mid]
            exact lt_of_le_of_lt (hba ▸ hlt) hstep_lt
          have hfd := hδ_bound c hc_mem θ hθ_mem hdist
          rw [Real.dist_eq] at hfd
          exact le_of_lt (by simpa [Real.norm_eq_abs] using hfd)
        have hle := intervalIntegral.norm_integral_le_of_norm_le_const
          (f := fun θ ↦ f c - f θ) (C := ε / (2 * Real.pi)) (a := a) (b := b)
          fun θ hθ ↦ hbound θ (by rwa [Set.uIoc_of_le hab] at hθ)
        rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab), hba] at hle
        exact hle
      _ = Real.pi * (ε / (2 * Real.pi)) := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        field_simp [hMpos.ne']
  have hlt_eps : Real.pi * (ε / (2 * Real.pi)) < ε := by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have heq : Real.pi * (ε / (2 * Real.pi)) = ε / 2 := by field_simp
    linarith
  exact lt_of_le_of_lt hnorm_le hlt_eps

end Papers.arxiv_1708_03919
