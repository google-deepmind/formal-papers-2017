module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Sheikh, Alexandre Graell i Amat,
   Gianluigi Liva, "Achievable Information Rates for Coded Modulation with Hard Decision
   Decoding for Coherent Fiber-Optic Systems", arXiv:1705.07011 (v1),
   https://arxiv.org/abs/1705.07011, DOI: https://doi.org/10.1109/JLT.2017.2766978. Original
   paper copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.InformationTheory.Hamming
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Complex AWGN Channel, QAM Constellations, and Symbol-Wise Detection/Decoding Models

Formalization of the memoryless complex additive white Gaussian noise (AWGN) channel, normalized
square quadrature amplitude modulation (QAM) constellations, and the three symbol-wise coded
modulation detection and decoding architectures:

1. **Symbol-wise soft decision decoding (SDD-SW)**: maximum-likelihood decoding directly over the
   continuous complex AWGN transition densities.
2. **Symbol-wise hard-detection channel-aware decoding (HdChaD-SW)**: symbol-by-symbol maximum-
   likelihood hard detection partitioning $\mathbb{C}$ into measurable Voronoi decision regions,
   inducing an $M$-ary discrete memoryless channel (DMC) whose transition probabilities are used
   by the outer decoder.
3. **Symbol-wise standard hard decision decoding (HDD-SW)**: symbol-by-symbol hard detection
   followed by minimum Hamming-distance decoding, together with the universal upper bound
   $\delta \le (M - 1) / M$ on the uncoded symbol error probability under uniform input.

## Main declarations

- `awgnDensity`, `awgnSNR`, `awgnSNROfEnergy`, `codeRate`, `informationBits`,
  `spectralEfficiency`, `awgnDensity_nonneg`, `awgnDensity_pos`, `measurable_awgnDensity`,
  `integrable_awgnDensity`, `integral_awgnDensity_eq_one`.
- `avgSymbolEnergy`, `awgnSNR_eq_of_avgSymbolEnergy_one`, `pamCoord`, `squareQAMPoint`,
  `squareQAMEmbedding`, `avgSymbolEnergy_squareQAMEmbedding`, `qam16Constellation`,
  `qam64Constellation`, `qam256Constellation`, `card_qam16`, `card_qam64`, `card_qam256`.
- `blockAWGNLikelihood`, `IsMLSoftDecoder`, `exists_isMLSoftDecoder`,
  `isMLSoftDecoder_iff_minEuclidean`.
- `mlHardDetector`, `mlHardDetector_norm_sq_le`, `awgnDensity_le_mlHardDetector`,
  `voronoiCell`, `measurableSet_voronoiCell`, `pairwise_disjoint_voronoiCell`,
  `iUnion_voronoiCell_eq_univ`, `hardDecisionDMC`, `blockDMCLikelihood`, `IsMLHdChaDecoder`,
  `exists_isMLHdChaDecoder`.
- `IsMinHammingDecoder`, `exists_isMinHammingDecoder`, `hammingDist_eq_card_filter`,
  `symbolErrorProb`, `symbolErrorProb_nonneg`, `symbolErrorProb_le_one`,
  `symbolErrorProb_hardDecisionDMC_le`.

## Source correspondence

In `CMH_finalversion_v02_arxive.tex` (`arXiv:1705.07011v1`, compiled under
`\mathtoolsset{showonlyrefs}`):
- Section II (lines 176–181; unnumbered AWGN density display): `awgnDensity`, `awgnSNR`,
  `awgnSNROfEnergy`, `codeRate`, `informationBits`, `spectralEfficiency`, `avgSymbolEnergy`,
  `awgnSNR_eq_of_avgSymbolEnergy_one`, `integrable_awgnDensity`, `integral_awgnDensity_eq_one`.
- Section II-A (lines 184–191; unnumbered SDD-SW ML decoding display): `blockAWGNLikelihood`,
  `IsMLSoftDecoder`, `exists_isMLSoftDecoder`, `isMLSoftDecoder_iff_minEuclidean`.
- Section II-B (lines 193–212; unnumbered hard-detection display and Equations (1)–(2)):
  `mlHardDetector`, `mlHardDetector_norm_sq_le`, `awgnDensity_le_mlHardDetector`, `voronoiCell`,
  `measurableSet_voronoiCell`, `hardDecisionDMC`, `blockDMCLikelihood`, `IsMLHdChaDecoder`,
  `exists_isMLHdChaDecoder`.
- Section II-C (lines 213–226; unnumbered HDD-SW displays): `IsMinHammingDecoder`,
  `exists_isMinHammingDecoder`, `hammingDist_eq_card_filter`.
- Section III-C, Footnote 2: `symbolErrorProb`, `symbolErrorProb_nonneg`,
  `symbolErrorProb_le_one`, `symbolErrorProb_hardDecisionDMC_le`.
- Section V-A: `pamCoord`, `squareQAMPoint`, `squareQAMEmbedding`,
  `avgSymbolEnergy_squareQAMEmbedding`, `qam16Constellation`, `qam64Constellation`,
  `qam256Constellation`, `card_qam16`, `card_qam64`, `card_qam256`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory Set

namespace Papers.arxiv_1705_07011

/-! ### Complex AWGN Channel Density and Signal-to-Noise Ratio -/

section ComplexAWGN

/-- Transition probability density $p_{Y|X}(y \mid x) = (2\pi\sigma^2)^{-1}
\exp(-|y - x|^2 / (2\sigma^2))$ of the memoryless complex AWGN channel with noise variance
$\sigma^2$. -/
def awgnDensity (σ : ℝ) (x y : ℂ) : ℝ :=
  (2 * Real.pi * σ ^ 2)⁻¹ * Real.exp (-(‖y - x‖ ^ 2) / (2 * σ ^ 2))

/-- Definitional unfolding of `awgnDensity`. -/
lemma awgnDensity_def (σ : ℝ) (x y : ℂ) :
    awgnDensity σ x y = (2 * Real.pi * σ ^ 2)⁻¹ * Real.exp (-(‖y - x‖ ^ 2) / (2 * σ ^ 2)) := rfl

/-- Signal-to-noise ratio $\mathrm{SNR} = 1 / (2\sigma^2)$ of a unit-energy complex AWGN
channel with per-dimension noise variance $\sigma^2$. -/
def awgnSNR (σ : ℝ) : ℝ :=
  1 / (2 * σ ^ 2)

/-- Definitional unfolding of `awgnSNR`. -/
lemma awgnSNR_def (σ : ℝ) : awgnSNR σ = 1 / (2 * σ ^ 2) := rfl

/-- `awgnSNR σ` is always nonnegative. -/
theorem awgnSNR_nonneg (σ : ℝ) : 0 ≤ awgnSNR σ := by
  rw [awgnSNR_def]; positivity

/-- `awgnSNR σ` is strictly positive whenever `0 < σ`. -/
theorem awgnSNR_pos {σ : ℝ} (hσ : 0 < σ) : 0 < awgnSNR σ := by
  rw [awgnSNR_def]; positivity

/-- Signal-to-noise ratio $\mathrm{SNR} = E_{\mathrm{s}} / N_{\mathrm{0}} =
E_{\mathrm{s}} / (2\sigma^2)$ as a function of average symbol energy `Es` and per-dimension
AWGN noise variance $\sigma^2 = N_{\mathrm{0}} / 2$. -/
def awgnSNROfEnergy (Es σ : ℝ) : ℝ :=
  Es / (2 * σ ^ 2)

/-- Definitional unfolding of `awgnSNROfEnergy`. -/
lemma awgnSNROfEnergy_def (Es σ : ℝ) :
    awgnSNROfEnergy Es σ = Es / (2 * σ ^ 2) := rfl

/-- Code rate $R = K / N$ of an $(N, K)$ block code (Section II). -/
def codeRate (K N : ℕ) : ℝ :=
  (K : ℝ) / (N : ℝ)

/-- Definitional unfolding of `codeRate`. -/
lemma codeRate_def (K N : ℕ) : codeRate K N = (K : ℝ) / (N : ℝ) := rfl

/-- Nonnegativity of `codeRate K N`. -/
theorem codeRate_nonneg (K N : ℕ) : 0 ≤ codeRate K N := by
  rw [codeRate_def]; positivity

/-- Upper bound `codeRate K N ≤ 1` when `K ≤ N`. -/
theorem codeRate_le_one {K N : ℕ} (hKN : K ≤ N) : codeRate K N ≤ 1 := by
  rw [codeRate_def]
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · exact (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN))).mpr (Nat.cast_le.mpr hKN)

/-- Information bit length $k = K \log_2 M$ for $K$ symbols over an $M$-ary constellation
(Section II). -/
def informationBits (K M : ℕ) : ℝ :=
  (K : ℝ) * Real.logb 2 (M : ℝ)

/-- Definitional unfolding of `informationBits`. -/
lemma informationBits_def (K M : ℕ) :
    informationBits K M = (K : ℝ) * Real.logb 2 (M : ℝ) := rfl

/-- Spectral efficiency $R \log_2 M = (K / N) \log_2 M$ in bits per channel use (Section II). -/
def spectralEfficiency (K N M : ℕ) : ℝ :=
  codeRate K N * Real.logb 2 (M : ℝ)

/-- Definitional unfolding of `spectralEfficiency`. -/
lemma spectralEfficiency_def (K N M : ℕ) :
    spectralEfficiency K N M = codeRate K N * Real.logb 2 (M : ℝ) := rfl

/-- Relation between `spectralEfficiency`, `informationBits`, and block length `N`:
`spectralEfficiency K N M = informationBits K M / N`. -/
theorem spectralEfficiency_eq_informationBits_div (K N M : ℕ) :
    spectralEfficiency K N M = informationBits K M / (N : ℝ) := by
  rw [spectralEfficiency_def, codeRate_def, informationBits_def, div_mul_eq_mul_div]

/-- Nonnegativity of `spectralEfficiency K N M` when `1 ≤ M`. -/
theorem spectralEfficiency_nonneg (K N : ℕ) {M : ℕ} (hM : 1 ≤ M) :
    0 ≤ spectralEfficiency K N M := by
  rw [spectralEfficiency_def]
  refine mul_nonneg (codeRate_nonneg K N) ?_
  exact Real.logb_nonneg (by norm_num) (by exact_mod_cast hM)

/-- Symmetry of the complex AWGN transition density in `x` and `y`. -/
theorem awgnDensity_symm (σ : ℝ) (x y : ℂ) : awgnDensity σ x y = awgnDensity σ y x := by
  simp only [awgnDensity_def, norm_sub_rev]

/-- Translation invariance of the complex AWGN transition density. -/
@[simp, grind =]
theorem awgnDensity_translate (σ : ℝ) (x y z : ℂ) :
    awgnDensity σ (x + z) (y + z) = awgnDensity σ x y := by
  simp only [awgnDensity_def, add_sub_add_right_eq_sub]

/-- Nonnegativity of `awgnDensity σ x y`. -/
theorem awgnDensity_nonneg (σ : ℝ) (x y : ℂ) : 0 ≤ awgnDensity σ x y := by
  rw [awgnDensity_def]
  have hpi : 0 ≤ 2 * Real.pi * σ ^ 2 := by positivity
  exact mul_nonneg (inv_nonneg.mpr hpi) (Real.exp_nonneg _)

/-- Strict positivity of `awgnDensity σ x y` for `0 < σ`. -/
theorem awgnDensity_pos {σ : ℝ} (hσ : 0 < σ) (x y : ℂ) : 0 < awgnDensity σ x y := by
  rw [awgnDensity_def]
  have hpi : 0 < 2 * Real.pi * σ ^ 2 := by positivity
  exact mul_pos (inv_pos.mpr hpi) (Real.exp_pos _)

/-- Continuity of `y ↦ awgnDensity σ x y` on `ℂ`. -/
theorem continuous_awgnDensity (σ : ℝ) (x : ℂ) : Continuous (awgnDensity σ x) := by
  unfold awgnDensity
  fun_prop

/-- Borel measurability of `y ↦ awgnDensity σ x y` on `ℂ`. -/
theorem measurable_awgnDensity (σ : ℝ) (x : ℂ) : Measurable (awgnDensity σ x) :=
  (continuous_awgnDensity σ x).measurable

private def gaussian1D (σ μ t : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (-(2 * σ ^ 2)⁻¹ * (t - μ) ^ 2)

private lemma awgnDensity_eq_mul_gaussian1D (σ : ℝ) (x y : ℂ) :
    awgnDensity σ x y = gaussian1D σ x.re y.re * gaussian1D σ x.im y.im := by
  rw [awgnDensity_def, gaussian1D, gaussian1D]
  have hnorm : ‖y - x‖ ^ 2 = (y.re - x.re) ^ 2 + (y.im - x.im) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    ring
  have hpi_nn : 0 ≤ 2 * Real.pi * σ ^ 2 := by positivity
  have hsqrt : (2 * Real.pi * σ ^ 2)⁻¹ =
      (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ * (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hpi_nn]
  have hexp : Real.exp (-(‖y - x‖ ^ 2) / (2 * σ ^ 2)) =
      Real.exp (-(2 * σ ^ 2)⁻¹ * (y.re - x.re) ^ 2) *
        Real.exp (-(2 * σ ^ 2)⁻¹ * (y.im - x.im) ^ 2) := by
    rw [← Real.exp_add, hnorm]
    congr 1
    ring
  rw [hsqrt, hexp]
  ring

private lemma integrable_gaussian1D {σ : ℝ} (hσ : 0 < σ) (μ : ℝ) :
    Integrable (gaussian1D σ μ) := by
  unfold gaussian1D
  have hb : 0 < (2 * σ ^ 2)⁻¹ := by positivity
  exact ((integrable_exp_neg_mul_sq hb).comp_sub_right μ).const_mul _

private lemma integral_gaussian1D_eq_one {σ : ℝ} (hσ : 0 < σ) (μ : ℝ) :
    ∫ t : ℝ, gaussian1D σ μ t = 1 := by
  unfold gaussian1D
  have hb : 0 < (2 * σ ^ 2)⁻¹ := by positivity
  have hpi : 0 < 2 * Real.pi * σ ^ 2 := by positivity
  rw [integral_const_mul, integral_sub_right_eq_self (fun t ↦ Real.exp (-(2 * σ ^ 2)⁻¹ * t ^ 2)) μ,
    integral_gaussian (2 * σ ^ 2)⁻¹]
  have hdiv : Real.pi / (2 * σ ^ 2)⁻¹ = 2 * Real.pi * σ ^ 2 := by field_simp
  rw [hdiv, inv_mul_cancel₀ (Real.sqrt_pos.mpr hpi).ne']

/-- For `0 < σ`, `y ↦ awgnDensity σ x y` is Bochner-integrable with respect to Lebesgue measure
on `ℂ`. -/
theorem integrable_awgnDensity {σ : ℝ} (hσ : 0 < σ) (x : ℂ) :
    Integrable (awgnDensity σ x) := by
  have hprod : Integrable (fun p : ℝ × ℝ ↦ gaussian1D σ x.re p.1 * gaussian1D σ x.im p.2) :=
    (integrable_gaussian1D hσ x.re).mul_prod (integrable_gaussian1D hσ x.im)
  have hcomp := (Complex.volume_preserving_equiv_real_prod.integrable_comp_emb
    Complex.measurableEquivRealProd.measurableEmbedding).mpr hprod
  convert hcomp using 1
  ext y
  exact awgnDensity_eq_mul_gaussian1D σ x y

/-- For `0 < σ`, the complex AWGN transition density integrates to `1` over `ℂ`:
$\int_{\mathbb{C}} p_{Y|X}(y \mid x) \, \mathrm{d}y = 1$. -/
theorem integral_awgnDensity_eq_one {σ : ℝ} (hσ : 0 < σ) (x : ℂ) :
    ∫ y : ℂ, awgnDensity σ x y = 1 := by
  have hcongr : (∫ y : ℂ, awgnDensity σ x y) =
      ∫ y : ℂ, (fun p : ℝ × ℝ ↦ gaussian1D σ x.re p.1 * gaussian1D σ x.im p.2)
        (Complex.measurableEquivRealProd y) :=
    integral_congr_ae (Filter.Eventually.of_forall fun y ↦ awgnDensity_eq_mul_gaussian1D σ x y)
  rw [hcongr, Complex.volume_preserving_equiv_real_prod.integral_comp'
    (fun p : ℝ × ℝ ↦ gaussian1D σ x.re p.1 * gaussian1D σ x.im p.2),
    Measure.volume_eq_prod, integral_prod_mul, integral_gaussian1D_eq_one hσ x.re,
    integral_gaussian1D_eq_one hσ x.im, mul_one]

end ComplexAWGN

/-! ### Complex Constellations and Normalized Square $M$-QAM -/

section Constellations

/-- Average symbol energy $E_{\mathrm{s}} = |\mathcal{X}|^{-1} \sum_{x \in \mathcal{X}} |x|^2$
of an injective complex constellation `constellation : X ↪ ℂ`. -/
def avgSymbolEnergy {X : Type*} [Fintype X] (constellation : X ↪ ℂ) : ℝ :=
  (Fintype.card X : ℝ)⁻¹ * ∑ x : X, ‖constellation x‖ ^ 2

/-- Definitional unfolding of `avgSymbolEnergy`. -/
lemma avgSymbolEnergy_def {X : Type*} [Fintype X] (constellation : X ↪ ℂ) :
    avgSymbolEnergy constellation = (Fintype.card X : ℝ)⁻¹ * ∑ x : X, ‖constellation x‖ ^ 2 := rfl

/-- Average symbol energy is always nonnegative. -/
theorem avgSymbolEnergy_nonneg {X : Type*} [Fintype X] (constellation : X ↪ ℂ) :
    0 ≤ avgSymbolEnergy constellation := by
  rw [avgSymbolEnergy_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- For a unit-energy complex constellation (`avgSymbolEnergy constellation = 1`), the
energy-parameterized SNR reduces to `awgnSNR σ = 1 / (2 * σ ^ 2)` (Section II). -/
theorem awgnSNR_eq_of_avgSymbolEnergy_one {X : Type*} [Fintype X] (constellation : X ↪ ℂ)
    (hE : avgSymbolEnergy constellation = 1) (σ : ℝ) :
    awgnSNROfEnergy (avgSymbolEnergy constellation) σ = awgnSNR σ := by
  rw [awgnSNROfEnergy_def, awgnSNR_def, hE]

/-- Normalized $2^k$-PAM coordinate $(2 i + 1 - 2^k) / \sqrt{2(4^k - 1)/3}$ for
`i : Fin (2 ^ k)`. -/
def pamCoord (k : ℕ) (i : Fin (2 ^ k)) : ℝ :=
  (2 * (i : ℝ) + 1 - (2 ^ k : ℝ)) / Real.sqrt (2 * ((4 : ℝ) ^ k - 1) / 3)

/-- Definitional unfolding of `pamCoord`. -/
lemma pamCoord_def (k : ℕ) (i : Fin (2 ^ k)) :
    pamCoord k i = (2 * (i : ℝ) + 1 - (2 ^ k : ℝ)) / Real.sqrt (2 * ((4 : ℝ) ^ k - 1) / 3) := rfl

/-- Complex constellation point of normalized square $4^k$-QAM indexed by
`p : Fin (2 ^ k) × Fin (2 ^ k)`. -/
def squareQAMPoint (k : ℕ) (p : Fin (2 ^ k) × Fin (2 ^ k)) : ℂ :=
  ⟨pamCoord k p.1, pamCoord k p.2⟩

/-- Definitional unfolding of `squareQAMPoint`. -/
lemma squareQAMPoint_def (k : ℕ) (p : Fin (2 ^ k) × Fin (2 ^ k)) :
    squareQAMPoint k p = ⟨pamCoord k p.1, pamCoord k p.2⟩ := rfl

/-- Real part of `squareQAMPoint k p`. -/
@[simp, grind =]
lemma squareQAMPoint_re (k : ℕ) (p : Fin (2 ^ k) × Fin (2 ^ k)) :
    (squareQAMPoint k p).re = pamCoord k p.1 := rfl

/-- Imaginary part of `squareQAMPoint k p`. -/
@[simp, grind =]
lemma squareQAMPoint_im (k : ℕ) (p : Fin (2 ^ k) × Fin (2 ^ k)) :
    (squareQAMPoint k p).im = pamCoord k p.2 := rfl

/-- `squareQAMPoint k` is injective for every `k : ℕ`. -/
theorem squareQAMPoint_injective (k : ℕ) : Function.Injective (squareQAMPoint k) := by
  rcases eq_or_ne k 0 with rfl | hk
  · rintro ⟨⟨i₁, hi₁⟩, ⟨j₁, hj₁⟩⟩ ⟨⟨i₂, hi₂⟩, ⟨j₂, hj₂⟩⟩ _
    simp only [Nat.pow_zero, Nat.lt_one_iff] at hi₁ hi₂ hj₁ hj₂
    subst hi₁ hi₂ hj₁ hj₂
    rfl
  · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
    have h4 : (4 : ℝ) ≤ (4 : ℝ) ^ k := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) hk1
    have hrad : 0 < 2 * ((4 : ℝ) ^ k - 1) / 3 := by linarith
    have hscale_ne : Real.sqrt (2 * ((4 : ℝ) ^ k - 1) / 3) ≠ 0 :=
      (Real.sqrt_pos.mpr hrad).ne'
    have hpam_inj : Function.Injective (pamCoord k) := by
      intro i j hij
      rw [pamCoord_def, pamCoord_def, div_eq_div_iff hscale_ne hscale_ne] at hij
      have hcast : (i : ℝ) = (j : ℝ) := by linarith [mul_right_cancel₀ hscale_ne hij]
      exact Fin.ext (Nat.cast_injective hcast)
    intro p q hpq
    ext
    · exact Fin.ext_iff.mp (hpam_inj (congrArg Complex.re hpq))
    · exact Fin.ext_iff.mp (hpam_inj (congrArg Complex.im hpq))

/-- Normalized square $4^k$-QAM constellation as an embedding
`Fin (2 ^ k) × Fin (2 ^ k) ↪ ℂ`. -/
def squareQAMEmbedding (k : ℕ) : Fin (2 ^ k) × Fin (2 ^ k) ↪ ℂ :=
  ⟨squareQAMPoint k, squareQAMPoint_injective k⟩

/-- Definitional unfolding of `squareQAMEmbedding`. -/
lemma squareQAMEmbedding_def (k : ℕ) :
    squareQAMEmbedding k = ⟨squareQAMPoint k, squareQAMPoint_injective k⟩ := rfl

/-- Pointwise evaluation of `squareQAMEmbedding k`. -/
@[simp, grind =]
lemma squareQAMEmbedding_apply (k : ℕ) (p : Fin (2 ^ k) × Fin (2 ^ k)) :
    squareQAMEmbedding k p = squareQAMPoint k p := rfl

/-- Cardinality of the square $4^k$-QAM symbol alphabet equals $4^k$. -/
theorem card_squareQAMSymbol (k : ℕ) :
    Fintype.card (Fin (2 ^ k) × Fin (2 ^ k)) = 4 ^ k := by
  rw [Fintype.card_prod, Fintype.card_fin, ← sq, ← pow_mul, mul_comm, pow_mul]
  norm_num

private lemma sum_centered_linear (L : ℕ) :
    (∑ i : Fin L, (2 * (i : ℝ) + 1 - (L : ℝ))) = 0 := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Fin.sum_univ_castSucc]
    have hshift : (∑ i : Fin L, (2 * ((i.castSucc : Fin (L + 1)) : ℝ) + 1 - ((L + 1 : ℕ) : ℝ))) =
        (∑ i : Fin L, (2 * (i : ℝ) + 1 - (L : ℝ))) - (L : ℝ) := by
      have hterm : ∀ i : Fin L,
          (2 * ((i.castSucc : Fin (L + 1)) : ℝ) + 1 - ((L + 1 : ℕ) : ℝ)) =
            (2 * (i : ℝ) + 1 - (L : ℝ)) - 1 := fun i ↦ by
        simp [Nat.cast_add]; ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
    rw [hshift, ih]
    simp [Nat.cast_add]
    ring

private lemma sum_centered_sq (L : ℕ) :
    (∑ i : Fin L, (2 * (i : ℝ) + 1 - (L : ℝ)) ^ 2) = (L : ℝ) * ((L : ℝ) ^ 2 - 1) / 3 := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Fin.sum_univ_castSucc]
    have hshift :
        (∑ i : Fin L, (2 * ((i.castSucc : Fin (L + 1)) : ℝ) + 1 - ((L + 1 : ℕ) : ℝ)) ^ 2) =
          (∑ i : Fin L, (2 * (i : ℝ) + 1 - (L : ℝ)) ^ 2) -
            2 * (∑ i : Fin L, (2 * (i : ℝ) + 1 - (L : ℝ))) + (L : ℝ) := by
      calc ∑ i : Fin L, (2 * ((i.castSucc : Fin (L + 1)) : ℝ) + 1 - ((L + 1 : ℕ) : ℝ)) ^ 2
          = ∑ i : Fin L,
              ((2 * (i : ℝ) + 1 - (L : ℝ)) ^ 2 - 2 * (2 * (i : ℝ) + 1 - (L : ℝ)) + 1) :=
            Finset.sum_congr rfl fun i _ ↦ by simp [Nat.cast_add]; ring
        _ = (∑ i : Fin L, (2 * (i : ℝ) + 1 - (L : ℝ)) ^ 2) -
              2 * (∑ i : Fin L, (2 * (i : ℝ) + 1 - (L : ℝ))) + (L : ℝ) := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
              Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [hshift, ih, sum_centered_linear L]
    simp only [Nat.cast_add, Nat.cast_one, Fin.val_last]
    ring

/-- For every `1 ≤ k`, the normalized square $4^k$-QAM constellation has unit average symbol
energy: `avgSymbolEnergy (squareQAMEmbedding k) = 1`. -/
theorem avgSymbolEnergy_squareQAMEmbedding {k : ℕ} (hk : 1 ≤ k) :
    avgSymbolEnergy (squareQAMEmbedding k) = 1 := by
  have h4 : (4 : ℝ) ≤ (4 : ℝ) ^ k := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) hk
  have hrad : 0 < 2 * ((4 : ℝ) ^ k - 1) / 3 := by linarith
  have h4_ne : (4 : ℝ) ^ k ≠ 0 := by positivity
  have hden_ne : (4 : ℝ) ^ k - 1 ≠ 0 := by linarith
  have h2k_sq : ((2 ^ k : ℕ) : ℝ) ^ 2 = (4 : ℝ) ^ k := by
    push_cast
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have hsq_k : (∑ i : Fin (2 ^ k), (2 * (i : ℝ) + 1 - (2 ^ k : ℝ)) ^ 2) =
      ((2 ^ k : ℕ) : ℝ) * ((4 : ℝ) ^ k - 1) / 3 := by
    have h := sum_centered_sq (2 ^ k)
    have hpow : ((2 : ℝ) ^ k) ^ 2 = (4 : ℝ) ^ k := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    push_cast at h ⊢
    rw [h, hpow]
  have hpam_sum : (∑ i : Fin (2 ^ k), pamCoord k i ^ 2) =
      ((2 ^ k : ℕ) : ℝ) * ((4 : ℝ) ^ k - 1) / (2 * ((4 : ℝ) ^ k - 1)) := by
    simp only [pamCoord_def, div_pow, Real.sq_sqrt hrad.le, ← Finset.sum_div]
    rw [hsq_k]
    field_simp
  have hnorm_sum : (∑ p : Fin (2 ^ k) × Fin (2 ^ k), ‖squareQAMEmbedding k p‖ ^ 2) =
      (4 : ℝ) ^ k := by
    have hterm : ∀ p : Fin (2 ^ k) × Fin (2 ^ k),
        ‖squareQAMEmbedding k p‖ ^ 2 = pamCoord k p.1 ^ 2 + pamCoord k p.2 ^ 2 := fun p ↦ by
      rw [squareQAMEmbedding_apply, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
        squareQAMPoint_re, squareQAMPoint_im, sq, sq]
    simp_rw [hterm, Fintype.sum_prod_type, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hpam_sum]
    rw [← Finset.mul_sum, hpam_sum]
    calc ((2 ^ k : ℕ) : ℝ) * (((2 ^ k : ℕ) : ℝ) * ((4 : ℝ) ^ k - 1) / (2 * ((4 : ℝ) ^ k - 1))) +
          ((2 ^ k : ℕ) : ℝ) * (((2 ^ k : ℕ) : ℝ) * ((4 : ℝ) ^ k - 1) / (2 * ((4 : ℝ) ^ k - 1)))
        = ((2 ^ k : ℕ) : ℝ) ^ 2 * ((4 : ℝ) ^ k - 1) / ((4 : ℝ) ^ k - 1) := by
          field_simp; ring
      _ = (4 : ℝ) ^ k := by
          rw [h2k_sq, mul_div_cancel_right₀ _ hden_ne]
  rw [avgSymbolEnergy_def, card_squareQAMSymbol, hnorm_sum, Nat.cast_pow, Nat.cast_ofNat,
    inv_mul_cancel₀ h4_ne]

/-- Normalized square $16$-QAM constellation ($k = 2$, $M = 16$). -/
def qam16Constellation : Fin (2 ^ 2) × Fin (2 ^ 2) ↪ ℂ := squareQAMEmbedding 2

/-- Normalized square $64$-QAM constellation ($k = 3$, $M = 64$). -/
def qam64Constellation : Fin (2 ^ 3) × Fin (2 ^ 3) ↪ ℂ := squareQAMEmbedding 3

/-- Normalized square $256$-QAM constellation ($k = 4$, $M = 256$). -/
def qam256Constellation : Fin (2 ^ 4) × Fin (2 ^ 4) ↪ ℂ := squareQAMEmbedding 4

/-- `qam16Constellation` has $16$ points. -/
theorem card_qam16 : Fintype.card (Fin (2 ^ 2) × Fin (2 ^ 2)) = 16 := by
  rw [card_squareQAMSymbol]; norm_num

/-- `qam64Constellation` has $64$ points. -/
theorem card_qam64 : Fintype.card (Fin (2 ^ 3) × Fin (2 ^ 3)) = 64 := by
  rw [card_squareQAMSymbol]; norm_num

/-- `qam256Constellation` has $256$ points. -/
theorem card_qam256 : Fintype.card (Fin (2 ^ 4) × Fin (2 ^ 4)) = 256 := by
  rw [card_squareQAMSymbol]; norm_num

/-- `qam16Constellation` has unit average symbol energy. -/
theorem avgSymbolEnergy_qam16 : avgSymbolEnergy qam16Constellation = 1 :=
  avgSymbolEnergy_squareQAMEmbedding (by decide)

/-- `qam64Constellation` has unit average symbol energy. -/
theorem avgSymbolEnergy_qam64 : avgSymbolEnergy qam64Constellation = 1 :=
  avgSymbolEnergy_squareQAMEmbedding (by decide)

/-- `qam256Constellation` has unit average symbol energy. -/
theorem avgSymbolEnergy_qam256 : avgSymbolEnergy qam256Constellation = 1 :=
  avgSymbolEnergy_squareQAMEmbedding (by decide)

end Constellations

/-! ### Symbol-Wise Soft Decision Decoding (SDD-SW) -/

section SoftDecisionDecoding

variable {X : Type*} {N : ℕ}

/-- Block transition likelihood $\prod_{i=1}^{N} p_{Y|X}(y_i \mid x_i)$ of a length-$N$ symbol
word `x : Fin N → X` given received complex vector `y : Fin N → ℂ`. -/
def blockAWGNLikelihood (σ : ℝ) (constellation : X ↪ ℂ) (y : Fin N → ℂ) (x : Fin N → X) : ℝ :=
  ∏ i : Fin N, awgnDensity σ (constellation (x i)) (y i)

/-- Definitional unfolding of `blockAWGNLikelihood`. -/
lemma blockAWGNLikelihood_def (σ : ℝ) (constellation : X ↪ ℂ) (y : Fin N → ℂ)
    (x : Fin N → X) :
    blockAWGNLikelihood σ constellation y x =
      ∏ i : Fin N, awgnDensity σ (constellation (x i)) (y i) := rfl

/-- Nonnegativity of `blockAWGNLikelihood`. -/
theorem blockAWGNLikelihood_nonneg (σ : ℝ) (constellation : X ↪ ℂ) (y : Fin N → ℂ)
    (x : Fin N → X) : 0 ≤ blockAWGNLikelihood σ constellation y x :=
  Finset.prod_nonneg fun i _ ↦ awgnDensity_nonneg σ (constellation (x i)) (y i)

/-- Strict positivity of `blockAWGNLikelihood` when `0 < σ`. -/
theorem blockAWGNLikelihood_pos {σ : ℝ} (hσ : 0 < σ) (constellation : X ↪ ℂ) (y : Fin N → ℂ)
    (x : Fin N → X) : 0 < blockAWGNLikelihood σ constellation y x :=
  Finset.prod_pos fun i _ ↦ awgnDensity_pos hσ (constellation (x i)) (y i)

/-- Predicate characterizing a symbol-wise maximum-likelihood soft decision decoder (SDD-SW)
for a length-$N$ codebook `C : Set (Fin N → X)`. -/
def IsMLSoftDecoder (σ : ℝ) (constellation : X ↪ ℂ) (C : Set (Fin N → X))
    (dec : (Fin N → ℂ) → Fin N → X) : Prop :=
  ∀ y : Fin N → ℂ, dec y ∈ C ∧
    ∀ c ∈ C, blockAWGNLikelihood σ constellation y c ≤ blockAWGNLikelihood σ constellation y (dec y)

/-- Definitional unfolding of `IsMLSoftDecoder`. -/
lemma isMLSoftDecoder_def (σ : ℝ) (constellation : X ↪ ℂ) (C : Set (Fin N → X))
    (dec : (Fin N → ℂ) → Fin N → X) :
    IsMLSoftDecoder σ constellation C dec ↔
      ∀ y : Fin N → ℂ, dec y ∈ C ∧
        ∀ c ∈ C, blockAWGNLikelihood σ constellation y c ≤
          blockAWGNLikelihood σ constellation y (dec y) := Iff.rfl

/-- Every nonempty block code `C` on a finite alphabet `X` admits a symbol-wise maximum-likelihood
soft decision decoder. -/
theorem exists_isMLSoftDecoder [Finite X] (σ : ℝ) (constellation : X ↪ ℂ) {C : Set (Fin N → X)}
    (hC : C.Nonempty) : ∃ dec : (Fin N → ℂ) → Fin N → X, IsMLSoftDecoder σ constellation C dec := by
  classical
  let _ := Fintype.ofFinite X
  have hfin : C.toFinset.Nonempty := Set.toFinset_nonempty.mpr hC
  refine ⟨fun y ↦ Classical.choose (Finset.exists_max_image C.toFinset
    (blockAWGNLikelihood σ constellation y) hfin), fun y ↦ ?_⟩
  have hspec := Classical.choose_spec (Finset.exists_max_image C.toFinset
    (blockAWGNLikelihood σ constellation y) hfin)
  exact ⟨Set.mem_toFinset.mp hspec.1, fun c hc ↦ hspec.2 c (Set.mem_toFinset.mpr hc)⟩

/-- On the AWGN channel with `0 < σ`, `IsMLSoftDecoder` is equivalent to minimum squared
Euclidean distance decoding over `C`. -/
theorem isMLSoftDecoder_iff_minEuclidean {σ : ℝ} (hσ : 0 < σ) (constellation : X ↪ ℂ)
    (C : Set (Fin N → X)) (dec : (Fin N → ℂ) → Fin N → X) :
    IsMLSoftDecoder σ constellation C dec ↔
      ∀ y : Fin N → ℂ, dec y ∈ C ∧
        ∀ c ∈ C, ∑ i : Fin N, ‖y i - constellation (dec y i)‖ ^ 2 ≤
          ∑ i : Fin N, ‖y i - constellation (c i)‖ ^ 2 := by
  have hpi_pos : 0 < (2 * Real.pi * σ ^ 2)⁻¹ := by positivity
  have h2s_pos : 0 < 2 * σ ^ 2 := by positivity
  have hprod : ∀ (y : Fin N → ℂ) (x : Fin N → X),
      blockAWGNLikelihood σ constellation y x =
        ((2 * Real.pi * σ ^ 2)⁻¹) ^ N *
          Real.exp (-(∑ i : Fin N, ‖y i - constellation (x i)‖ ^ 2) / (2 * σ ^ 2)) := by
    intro y x
    rw [blockAWGNLikelihood_def]
    simp only [awgnDensity_def]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.exp_sum, ← Finset.sum_div, ← Finset.sum_neg_distrib]
  refine forall_congr' fun y ↦ and_congr_right fun _ ↦ forall₂_congr fun c _ ↦ ?_
  rw [hprod y c, hprod y (dec y), mul_le_mul_iff_right₀ (pow_pos hpi_pos N), Real.exp_le_exp,
    div_le_div_iff_of_pos_right h2s_pos, neg_le_neg_iff]

end SoftDecisionDecoding

/-! ### Symbol-Wise Hard Detection, Voronoi Partition, and Induced DMC (HdChaD-SW) -/

section HardDetectionDMC

section VoronoiAndDMC

variable {X : Type*} [Fintype X] [Nonempty X]

/-- Symbol-wise maximum-likelihood hard detector
$\hat{x} = \mathrm{arg\,max}_{x \in \mathcal{X}} p_{Y|X}(y \mid x)$, choosing the minimum-distance
constellation symbol with deterministic tie-breaking. -/
def mlHardDetector (constellation : X ↪ ℂ) (y : ℂ) : X :=
  let _ : LinearOrder X := LinearOrder.lift' (Fintype.equivFin X) (Fintype.equivFin X).injective
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty fun x : X ↦ ‖y - constellation x‖ ^ 2
  (Finset.univ.filter fun x : X ↦ ‖y - constellation x‖ ^ 2 = m).min' (by
    obtain ⟨x₀, _, hx₀⟩ :=
      Finset.exists_min_image Finset.univ (fun x : X ↦ ‖y - constellation x‖ ^ 2)
        Finset.univ_nonempty
    refine ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ x₀, le_antisymm ?_
      (Finset.inf'_le _ (Finset.mem_univ x₀))⟩⟩
    exact (Finset.le_inf'_iff _ _).mpr fun x _ ↦ hx₀ x (Finset.mem_univ x))

/-- Definitional unfolding of `mlHardDetector`. -/
lemma mlHardDetector_def (constellation : X ↪ ℂ) (y : ℂ) :
    mlHardDetector constellation y =
      let _ : LinearOrder X := LinearOrder.lift' (Fintype.equivFin X) (Fintype.equivFin X).injective
      let m : ℝ := Finset.univ.inf' Finset.univ_nonempty fun x : X ↦ ‖y - constellation x‖ ^ 2
      (Finset.univ.filter fun x : X ↦ ‖y - constellation x‖ ^ 2 = m).min' (by
        obtain ⟨x₀, _, hx₀⟩ :=
          Finset.exists_min_image Finset.univ (fun x : X ↦ ‖y - constellation x‖ ^ 2)
            Finset.univ_nonempty
        refine ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ x₀, le_antisymm ?_
          (Finset.inf'_le _ (Finset.mem_univ x₀))⟩⟩
        exact (Finset.le_inf'_iff _ _).mpr fun x _ ↦ hx₀ x (Finset.mem_univ x)) := rfl

/-- The symbol chosen by `mlHardDetector` minimizes squared Euclidean distance to `y`. -/
theorem mlHardDetector_norm_sq_le (constellation : X ↪ ℂ) (y : ℂ) (x : X) :
    ‖y - constellation (mlHardDetector constellation y)‖ ^ 2 ≤ ‖y - constellation x‖ ^ 2 := by
  let _ : LinearOrder X := LinearOrder.lift' (Fintype.equivFin X) (Fintype.equivFin X).injective
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty fun z : X ↦ ‖y - constellation z‖ ^ 2
  have hmem := Finset.min'_mem
    (Finset.univ.filter fun z : X ↦ ‖y - constellation z‖ ^ 2 = m) (by
      obtain ⟨x₀, _, hx₀⟩ :=
        Finset.exists_min_image Finset.univ (fun z : X ↦ ‖y - constellation z‖ ^ 2)
          Finset.univ_nonempty
      refine ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ x₀, le_antisymm ?_
        (Finset.inf'_le _ (Finset.mem_univ x₀))⟩⟩
      exact (Finset.le_inf'_iff _ _).mpr fun z _ ↦ hx₀ z (Finset.mem_univ z))
  have heq : ‖y - constellation (mlHardDetector constellation y)‖ ^ 2 = m :=
    (Finset.mem_filter.mp hmem).2
  exact heq.trans_le (Finset.inf'_le _ (Finset.mem_univ x))

/-- For any `0 < σ`, the symbol chosen by `mlHardDetector` maximizes the complex AWGN
transition density `awgnDensity σ (constellation ·) y`. -/
theorem awgnDensity_le_mlHardDetector {σ : ℝ} (hσ : 0 < σ) (constellation : X ↪ ℂ) (y : ℂ)
    (x : X) :
    awgnDensity σ (constellation x) y ≤
      awgnDensity σ (constellation (mlHardDetector constellation y)) y := by
  rw [awgnDensity_def, awgnDensity_def]
  have hpi : 0 ≤ (2 * Real.pi * σ ^ 2)⁻¹ := by positivity
  have h2s : 0 < 2 * σ ^ 2 := by positivity
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hpi
  exact div_le_div_of_nonneg_right (neg_le_neg (mlHardDetector_norm_sq_le constellation y x))
    h2s.le

private lemma mlHardDetector_eq_iff_order (constellation : X ↪ ℂ) (y : ℂ) (xHat : X) :
    mlHardDetector constellation y = xHat ↔
      (∀ x : X, ‖y - constellation xHat‖ ^ 2 ≤ ‖y - constellation x‖ ^ 2) ∧
      (∀ x : X,
        @LT.lt X (LinearOrder.lift' (Fintype.equivFin X) (Fintype.equivFin X).injective).toLT
          x xHat → ‖y - constellation xHat‖ ^ 2 < ‖y - constellation x‖ ^ 2) := by
  let _ : LinearOrder X := LinearOrder.lift' (Fintype.equivFin X) (Fintype.equivFin X).injective
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty fun z : X ↦ ‖y - constellation z‖ ^ 2
  let S : Finset X := Finset.univ.filter fun z : X ↦ ‖y - constellation z‖ ^ 2 = m
  have hS_ne : S.Nonempty := by
    obtain ⟨x₀, _, hx₀⟩ :=
      Finset.exists_min_image Finset.univ (fun z : X ↦ ‖y - constellation z‖ ^ 2)
        Finset.univ_nonempty
    refine ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ x₀, le_antisymm ?_
      (Finset.inf'_le _ (Finset.mem_univ x₀))⟩⟩
    exact (Finset.le_inf'_iff _ _).mpr fun z _ ↦ hx₀ z (Finset.mem_univ z)
  have hdet : mlHardDetector constellation y = S.min' hS_ne := by
    dsimp only [mlHardDetector]
  rw [hdet]
  refine ⟨fun h ↦ ?_, fun ⟨hle, hlt⟩ ↦ ?_⟩
  · subst h
    refine ⟨mlHardDetector_norm_sq_le constellation y, fun x hx ↦ ?_⟩
    by_contra! hle_x
    have hx_min : ‖y - constellation x‖ ^ 2 = m :=
      le_antisymm (hle_x.trans (Finset.mem_filter.mp (Finset.min'_mem S hS_ne)).2.le)
        (Finset.inf'_le _ (Finset.mem_univ x))
    have hx_mem : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx_min⟩
    exact not_lt_of_ge (Finset.min'_le S x hx_mem) hx
  · have hxHat_min : ‖y - constellation xHat‖ ^ 2 = m :=
      le_antisymm ((Finset.le_inf'_iff _ _).mpr fun z _ ↦ hle z)
        (Finset.inf'_le _ (Finset.mem_univ xHat))
    have hxHat_mem : xHat ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ xHat, hxHat_min⟩
    refine le_antisymm (Finset.min'_le S xHat hxHat_mem) ?_
    by_contra! hlt_min
    have h1 := hlt (S.min' hS_ne) hlt_min
    have h2 := mlHardDetector_norm_sq_le constellation y xHat
    rw [hdet] at h2
    linarith

/-- Voronoi decision region $V_{\hat{x}} = \{y \in \mathbb{C} \mid \hat{x}(y) = \hat{x}\}$
assigned to constellation symbol `xHat : X` by `mlHardDetector`. -/
def voronoiCell (constellation : X ↪ ℂ) (xHat : X) : Set ℂ :=
  {y : ℂ | mlHardDetector constellation y = xHat}

/-- Definitional unfolding of `voronoiCell`. -/
lemma voronoiCell_def (constellation : X ↪ ℂ) (xHat : X) :
    voronoiCell constellation xHat = {y : ℂ | mlHardDetector constellation y = xHat} := rfl

/-- Membership characterization of `voronoiCell`. -/
@[simp, grind =]
lemma mem_voronoiCell_iff (constellation : X ↪ ℂ) (xHat : X) (y : ℂ) :
    y ∈ voronoiCell constellation xHat ↔ mlHardDetector constellation y = xHat := Iff.rfl

/-- Every Voronoi decision cell `voronoiCell constellation xHat` is Borel measurable in `ℂ`. -/
theorem measurableSet_voronoiCell (constellation : X ↪ ℂ) (xHat : X) :
    MeasurableSet (voronoiCell constellation xHat) := by
  let _ : LinearOrder X := LinearOrder.lift' (Fintype.equivFin X) (Fintype.equivFin X).injective
  have heq : voronoiCell constellation xHat =
      (⋂ x : X, {y : ℂ | ‖y - constellation xHat‖ ^ 2 ≤ ‖y - constellation x‖ ^ 2}) ∩
      (⋂ x : X, ⋂ (_ : x < xHat),
        {y : ℂ | ‖y - constellation xHat‖ ^ 2 < ‖y - constellation x‖ ^ 2}) := by
    ext y
    simp only [mem_voronoiCell_iff, mlHardDetector_eq_iff_order, Set.mem_inter_iff,
      Set.mem_iInter, Set.mem_ofPred_eq]
  rw [heq]
  refine (MeasurableSet.iInter fun x ↦ ?_).inter (MeasurableSet.iInter fun x ↦
    MeasurableSet.iInter fun _ ↦ ?_)
  · exact (isClosed_le (by fun_prop) (by fun_prop)).measurableSet
  · exact (isOpen_lt (by fun_prop) (by fun_prop)).measurableSet

/-- Distinct Voronoi decision cells are pairwise disjoint. -/
theorem pairwise_disjoint_voronoiCell (constellation : X ↪ ℂ) :
    Pairwise (Function.onFun Disjoint (voronoiCell constellation)) := by
  intro x₁ x₂ hne
  rw [Function.onFun_apply, Set.disjoint_left]
  intro y hy₁ hy₂
  exact hne (hy₁.symm.trans hy₂)

/-- The Voronoi decision cells cover all of `ℂ`. -/
@[simp, grind =]
theorem iUnion_voronoiCell_eq_univ (constellation : X ↪ ℂ) :
    (⋃ xHat : X, voronoiCell constellation xHat) = Set.univ := by
  ext y
  simp only [Set.mem_iUnion, mem_voronoiCell_iff, Set.mem_univ, iff_true]
  exact ⟨mlHardDetector constellation y, rfl⟩

/-- Summing set integrals of `awgnDensity σ z` over all Voronoi cells recovers the full integral
`∫ y : ℂ, awgnDensity σ z y = 1`. -/
theorem sum_setIntegral_voronoiCell_awgnDensity {σ : ℝ} (hσ : 0 < σ) (constellation : X ↪ ℂ)
    (z : ℂ) :
    (∑ xHat : X, ∫ y in voronoiCell constellation xHat, awgnDensity σ z y) = 1 := by
  have hint_ind : ∀ xHat ∈ (Finset.univ : Finset X),
      Integrable ((voronoiCell constellation xHat).indicator (awgnDensity σ z)) :=
    fun xHat _ ↦ (integrable_awgnDensity hσ z).indicator
      (measurableSet_voronoiCell constellation xHat)
  simp_rw [← integral_indicator (measurableSet_voronoiCell constellation _)]
  rw [← integral_finsetSum Finset.univ hint_ind]
  have hsum_fn : (fun y : ℂ ↦ ∑ xHat : X,
      (voronoiCell constellation xHat).indicator (awgnDensity σ z) y) = awgnDensity σ z := by
    ext y
    rw [Finset.sum_eq_single (mlHardDetector constellation y)]
    · simp
    · intro xHat _ hxHat
      simp [hxHat.symm]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  rw [hsum_fn, integral_awgnDensity_eq_one hσ z]

/-- Each Voronoi cell transition probability is at most `1`. -/
theorem setIntegral_voronoiCell_awgnDensity_le_one {σ : ℝ} (hσ : 0 < σ) (constellation : X ↪ ℂ)
    (z : ℂ) (xHat : X) :
    (∫ y in voronoiCell constellation xHat, awgnDensity σ z y) ≤ 1 := by
  calc ∫ y in voronoiCell constellation xHat, awgnDensity σ z y
      ≤ ∫ y : ℂ, awgnDensity σ z y :=
        setIntegral_le_integral (integrable_awgnDensity hσ z)
          (Filter.Eventually.of_forall (awgnDensity_nonneg σ z))
    _ = 1 := integral_awgnDensity_eq_one hσ z

/-- Induced $M$-ary discrete memoryless channel $P_{\hat{X}|X}(\hat{x} \mid x) =
\int_{V_{\hat{x}}} p_{Y|X}(y \mid x) \, \mathrm{d}y$ obtained by symbol-wise maximum-likelihood
hard detection over the complex AWGN channel. -/
def hardDecisionDMC (constellation : X ↪ ℂ) (σ : ℝ) (hσ : 0 < σ) :
    InformationTheory.DiscreteChannel X X :=
  fun x ↦ PMF.ofFintype
    (fun xHat : X ↦ ENNReal.ofReal (∫ y in voronoiCell constellation xHat,
      awgnDensity σ (constellation x) y))
    (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun xHat _ ↦ setIntegral_nonneg
        (measurableSet_voronoiCell constellation xHat)
        fun y _ ↦ awgnDensity_nonneg σ (constellation x) y,
        sum_setIntegral_voronoiCell_awgnDensity hσ constellation (constellation x),
        ENNReal.ofReal_one])

/-- Definitional unfolding of `hardDecisionDMC`. -/
lemma hardDecisionDMC_def (constellation : X ↪ ℂ) (σ : ℝ) (hσ : 0 < σ) (x : X) :
    hardDecisionDMC constellation σ hσ x = PMF.ofFintype
      (fun xHat : X ↦ ENNReal.ofReal (∫ y in voronoiCell constellation xHat,
        awgnDensity σ (constellation x) y))
      (by
        rw [← ENNReal.ofReal_sum_of_nonneg fun xHat _ ↦ setIntegral_nonneg
          (measurableSet_voronoiCell constellation xHat)
          fun y _ ↦ awgnDensity_nonneg σ (constellation x) y,
          sum_setIntegral_voronoiCell_awgnDensity hσ constellation (constellation x),
          ENNReal.ofReal_one]) := rfl

/-- Pointwise transition probability of `hardDecisionDMC`. -/
@[grind =]
theorem hardDecisionDMC_apply (constellation : X ↪ ℂ) (σ : ℝ) (hσ : 0 < σ) (x xHat : X) :
    hardDecisionDMC constellation σ hσ x xHat =
      ENNReal.ofReal (∫ y in voronoiCell constellation xHat,
        awgnDensity σ (constellation x) y) := rfl

/-- Real-valued transition probability `(hardDecisionDMC constellation σ hσ x xHat).toReal`. -/
@[simp, grind =]
theorem toReal_hardDecisionDMC_apply (constellation : X ↪ ℂ) (σ : ℝ) (hσ : 0 < σ) (x xHat : X) :
    (hardDecisionDMC constellation σ hσ x xHat).toReal =
      ∫ y in voronoiCell constellation xHat, awgnDensity σ (constellation x) y :=
  ENNReal.toReal_ofReal (setIntegral_nonneg (measurableSet_voronoiCell constellation xHat)
    fun y _ ↦ awgnDensity_nonneg σ (constellation x) y)

end VoronoiAndDMC

section HdChaDecoder

variable {X : Type*} {N : ℕ}

/-- Block transition likelihood $\prod_{i=1}^{N} W(\hat{x}_i \mid x_i)$ of a length-$N$ input
word `x : Fin N → X` given hard-detected output word `y : Fin N → Y` over a discrete
memoryless channel `W : InformationTheory.DiscreteChannel X Y`. -/
def blockDMCLikelihood {Y : Type*} (W : InformationTheory.DiscreteChannel X Y) (y : Fin N → Y)
    (x : Fin N → X) : ℝ :=
  ∏ i : Fin N, (W (x i) (y i)).toReal

/-- Definitional unfolding of `blockDMCLikelihood`. -/
lemma blockDMCLikelihood_def {Y : Type*} (W : InformationTheory.DiscreteChannel X Y)
    (y : Fin N → Y) (x : Fin N → X) :
    blockDMCLikelihood W y x = ∏ i : Fin N, (W (x i) (y i)).toReal := rfl

/-- Nonnegativity of `blockDMCLikelihood`. -/
theorem blockDMCLikelihood_nonneg {Y : Type*} (W : InformationTheory.DiscreteChannel X Y)
    (y : Fin N → Y) (x : Fin N → X) : 0 ≤ blockDMCLikelihood W y x :=
  Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg

/-- `blockDMCLikelihood` agrees with `(InformationTheory.dmcExtend N W x y).toReal`. -/
theorem blockDMCLikelihood_eq_toReal_dmcExtend {Y : Type*}
    (W : InformationTheory.DiscreteChannel X Y) (y : Fin N → Y) (x : Fin N → X) :
    blockDMCLikelihood W y x = (InformationTheory.dmcExtend N W x y).toReal := by
  rw [blockDMCLikelihood_def, InformationTheory.dmcExtend_apply, PMF.pi_apply,
    ENNReal.toReal_prod]

/-- Predicate characterizing a symbol-wise hard-detection channel-aware (HdChaD-SW) decoder,
which maximizes the induced DMC block likelihood over `C : Set (Fin N → X)`. -/
def IsMLHdChaDecoder (W : InformationTheory.DiscreteChannel X X) (C : Set (Fin N → X))
    (dec : (Fin N → X) → Fin N → X) : Prop :=
  ∀ xHat : Fin N → X, dec xHat ∈ C ∧
    ∀ c ∈ C, blockDMCLikelihood W xHat c ≤ blockDMCLikelihood W xHat (dec xHat)

/-- Definitional unfolding of `IsMLHdChaDecoder`. -/
lemma isMLHdChaDecoder_def (W : InformationTheory.DiscreteChannel X X) (C : Set (Fin N → X))
    (dec : (Fin N → X) → Fin N → X) :
    IsMLHdChaDecoder W C dec ↔
      ∀ xHat : Fin N → X, dec xHat ∈ C ∧
        ∀ c ∈ C, blockDMCLikelihood W xHat c ≤ blockDMCLikelihood W xHat (dec xHat) := Iff.rfl

/-- Every nonempty block code `C` on a finite alphabet `X` admits a symbol-wise HdChaD-SW
decoder. -/
theorem exists_isMLHdChaDecoder [Finite X] (W : InformationTheory.DiscreteChannel X X)
    {C : Set (Fin N → X)} (hC : C.Nonempty) :
    ∃ dec : (Fin N → X) → Fin N → X, IsMLHdChaDecoder W C dec := by
  classical
  let _ := Fintype.ofFinite X
  have hfin : C.toFinset.Nonempty := Set.toFinset_nonempty.mpr hC
  refine ⟨fun xHat ↦ Classical.choose (Finset.exists_max_image C.toFinset
    (blockDMCLikelihood W xHat) hfin), fun xHat ↦ ?_⟩
  have hspec := Classical.choose_spec (Finset.exists_max_image C.toFinset
    (blockDMCLikelihood W xHat) hfin)
  exact ⟨Set.mem_toFinset.mp hspec.1, fun c hc ↦ hspec.2 c (Set.mem_toFinset.mpr hc)⟩

end HdChaDecoder

end HardDetectionDMC

/-! ### Symbol-Wise Standard Hard Decision Decoding (HDD-SW) and Error Probability Bound -/

section HardDecisionDecoding

section MinHamming

variable {X : Type*} {N : ℕ}

/-- Predicate characterizing a symbol-wise standard hard decision decoder (HDD-SW), which
minimizes Hamming distance $d_{\mathrm{H}}(\hat{\mathbf{x}}, \mathbf{c})$ over
`C : Set (Fin N → X)`. -/
def IsMinHammingDecoder [DecidableEq X] (C : Set (Fin N → X))
    (dec : (Fin N → X) → Fin N → X) : Prop :=
  ∀ xHat : Fin N → X, dec xHat ∈ C ∧
    ∀ c ∈ C, hammingDist xHat (dec xHat) ≤ hammingDist xHat c

/-- Definitional unfolding of `IsMinHammingDecoder`. -/
lemma isMinHammingDecoder_def [DecidableEq X] (C : Set (Fin N → X))
    (dec : (Fin N → X) → Fin N → X) :
    IsMinHammingDecoder C dec ↔
      ∀ xHat : Fin N → X, dec xHat ∈ C ∧
        ∀ c ∈ C, hammingDist xHat (dec xHat) ≤ hammingDist xHat c := Iff.rfl

/-- Every nonempty block code `C` on a finite alphabet `X` admits a minimum Hamming-distance
decoder. -/
theorem exists_isMinHammingDecoder [Finite X] [DecidableEq X] {C : Set (Fin N → X)}
    (hC : C.Nonempty) :
    ∃ dec : (Fin N → X) → Fin N → X, IsMinHammingDecoder C dec := by
  classical
  let _ := Fintype.ofFinite X
  have hfin : C.toFinset.Nonempty := Set.toFinset_nonempty.mpr hC
  refine ⟨fun xHat ↦ Classical.choose (Finset.exists_min_image C.toFinset
    (hammingDist xHat) hfin), fun xHat ↦ ?_⟩
  have hspec := Classical.choose_spec (Finset.exists_min_image C.toFinset
    (hammingDist xHat) hfin)
  exact ⟨Set.mem_toFinset.mp hspec.1, fun c hc ↦ hspec.2 c (Set.mem_toFinset.mpr hc)⟩

/-- Explicit filter-cardinality characterization matching Section II-C:
`hammingDist xHat c = (Finset.univ.filter fun i : Fin N ↦ xHat i ≠ c i).card`. -/
theorem hammingDist_eq_card_filter [DecidableEq X] (xHat c : Fin N → X) :
    hammingDist xHat c = (Finset.univ.filter fun i : Fin N ↦ xHat i ≠ c i).card :=
  rfl

end MinHamming

section ErrorProbability

variable {X : Type*} [Fintype X]

/-- Uncoded symbol error probability $\delta = \Pr\{\hat{X} \neq X\} = 1 - |\mathcal{X}|^{-1}
\sum_{x \in \mathcal{X}} W(x \mid x)$ under uniform input over `X`. -/
def symbolErrorProb (W : InformationTheory.DiscreteChannel X X) : ℝ :=
  1 - (Fintype.card X : ℝ)⁻¹ * ∑ x : X, (W x x).toReal

/-- Definitional unfolding of `symbolErrorProb`. -/
lemma symbolErrorProb_def (W : InformationTheory.DiscreteChannel X X) :
    symbolErrorProb W = 1 - (Fintype.card X : ℝ)⁻¹ * ∑ x : X, (W x x).toReal := rfl

/-- `symbolErrorProb W` is always nonnegative. -/
theorem symbolErrorProb_nonneg (W : InformationTheory.DiscreteChannel X X) :
    0 ≤ symbolErrorProb W := by
  rw [symbolErrorProb_def, sub_nonneg]
  have hsum : (∑ x : X, (W x x).toReal) ≤ (Fintype.card X : ℝ) := by
    calc ∑ x : X, (W x x).toReal
        ≤ ∑ _x : X, (1 : ℝ) := Finset.sum_le_sum fun x _ ↦
          ENNReal.toReal_mono ENNReal.one_ne_top ((W x).coe_le_one x)
      _ = (Fintype.card X : ℝ) := by simp
  calc (Fintype.card X : ℝ)⁻¹ * ∑ x : X, (W x x).toReal
      ≤ (Fintype.card X : ℝ)⁻¹ * (Fintype.card X : ℝ) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ ≤ 1 := inv_mul_le_one

/-- `symbolErrorProb W` is always at most `1`. -/
theorem symbolErrorProb_le_one (W : InformationTheory.DiscreteChannel X X) :
    symbolErrorProb W ≤ 1 := by
  rw [symbolErrorProb_def]
  have hnn : 0 ≤ (Fintype.card X : ℝ)⁻¹ * ∑ x : X, (W x x).toReal :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
  linarith

/-- For the DMC induced by maximum-likelihood hard detection on the complex AWGN channel, the
uncoded symbol error probability is bounded above by $(M - 1) / M$:
$\delta \le (|\mathcal{X}| - 1) / |\mathcal{X}|$. -/
theorem symbolErrorProb_hardDecisionDMC_le [Nonempty X] (constellation : X ↪ ℂ) (σ : ℝ)
    (hσ : 0 < σ) :
    symbolErrorProb (hardDecisionDMC constellation σ hσ) ≤
      ((Fintype.card X : ℝ) - 1) / (Fintype.card X : ℝ) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hcell_le : ∀ x : X,
      (∫ y in voronoiCell constellation x, awgnDensity σ (constellation x₀) y) ≤
        (hardDecisionDMC constellation σ hσ x x).toReal := by
    intro x
    rw [toReal_hardDecisionDMC_apply]
    refine setIntegral_mono_on (integrable_awgnDensity hσ (constellation x₀)).integrableOn
      (integrable_awgnDensity hσ (constellation x)).integrableOn
      (measurableSet_voronoiCell constellation x) fun y hy ↦ ?_
    rw [mem_voronoiCell_iff] at hy
    calc awgnDensity σ (constellation x₀) y
        ≤ awgnDensity σ (constellation (mlHardDetector constellation y)) y :=
          awgnDensity_le_mlHardDetector hσ constellation y x₀
      _ = awgnDensity σ (constellation x) y := by rw [hy]
  have hdiag_ge_one : 1 ≤ ∑ x : X, (hardDecisionDMC constellation σ hσ x x).toReal := by
    calc (1 : ℝ)
        = ∑ x : X, ∫ y in voronoiCell constellation x, awgnDensity σ (constellation x₀) y :=
          (sum_setIntegral_voronoiCell_awgnDensity hσ constellation (constellation x₀)).symm
      _ ≤ ∑ x : X, (hardDecisionDMC constellation σ hσ x x).toReal :=
          Finset.sum_le_sum fun x _ ↦ hcell_le x
  have hcard_pos : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcard_ne : (Fintype.card X : ℝ) ≠ 0 := hcard_pos.ne'
  rw [symbolErrorProb_def]
  have hinv_le : (Fintype.card X : ℝ)⁻¹ ≤
      (Fintype.card X : ℝ)⁻¹ * ∑ x : X, (hardDecisionDMC constellation σ hσ x x).toReal := by
    simpa using mul_le_mul_of_nonneg_left hdiag_ge_one (inv_nonneg.mpr hcard_pos.le)
  have hsub : ((Fintype.card X : ℝ) - 1) / (Fintype.card X : ℝ) =
      1 - (Fintype.card X : ℝ)⁻¹ := by
    field_simp
  linarith

end ErrorProbability

end HardDecisionDecoding

end Papers.arxiv_1705_07011
