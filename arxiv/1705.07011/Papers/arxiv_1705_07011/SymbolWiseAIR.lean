module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Sheikh, Alexandre Graell i Amat,
   Gianluigi Liva, "Achievable Information Rates for Coded Modulation with Hard Decision
   Decoding for Coherent Fiber-Optic Systems", arXiv:1705.07011 (v7),
   https://arxiv.org/abs/1705.07011, DOI: https://doi.org/10.1109/JLT.2017.2766978. Original
   paper copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCapacity.Mismatched
public import PaperLib.InformationTheory.ChannelCoding.BinarySymmetric
public import Papers.arxiv_1705_07011.BoundedDistanceDecoding
public import Papers.arxiv_1705_07011.ChannelModel

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Achievable Information Rates for Symbol-Wise Decoding under Uniform Input

This module formalizes Section III of `arXiv:1705.07011v7`, covering the
achievable information rates (AIRs) under a uniform input distribution $p_X(x) = 1 / M$ for the
three symbol-wise coded modulation schemes introduced in Section II:

1. **Base-$2$ Binary Entropy (`binaryEntropy2`)**: `InformationTheory.binEntropy2`
   $h_{\mathrm{b}}(\delta) = -\delta \log_2 \delta - (1 - \delta) \log_2 (1 - \delta)$, its
   agreement with `Real.qaryEntropyBase 2`, symmetry, nonnegativity, upper bound
   $h_{\mathrm{b}}(\delta) \le 1$, derivative, and strict concavity on $[0, 1]$.
2. **Symbol-Wise Soft Decision Decoding AIR (`airSDDSW`, Section III-A)**:
   $I_{\mathsf{SDD-SW}} = I(X; Y)$ over the continuous complex AWGN channel with uniform input
   mixture density `awgnMixtureDensity`.
3. **Symbol-Wise Hard-Detection Channel-Aware Decoding AIR (`airHdChaDSW`, Section III-B)**:
   $I_{\mathsf{HdChaD-SW}} = I(X; \hat{X})$ over the hard-decision discrete memoryless channel and
   its explicit double-sum expectation representation.
4. **Symbol-Wise Standard Hard Decision Decoding GMI and Proposition 1 (`hddSWMetric`,
   `blockHDDSWMetric`, `gmiHDDSWObjective`, `gmiHDDSW`, `gmiHDDSWClosedForm`, Section III-C)**:
   * Equivalence between maximizing the block mismatched metric
     $\mathrm{q}(\hat{\mathbf{x}}, \mathbf{x}) = \prod_{i=1}^N \mathrm{q}(\hat{x}_i, x_i)$ and
     minimizing Hamming distance $d_{\mathrm{H}}(\hat{\mathbf{x}}, \mathbf{x})$ if and only if
     $0 < \epsilon < (M - 1) / M$ (full bidirectional characterization in
     `isMaxBlockHDDSWMetric_iff_isMinHammingDecoder_iff`).
   * **Proposition 1**: the generalized mutual information (GMI) for symbol-wise standard hard
     decision decoding equals
     $$I_{\mathsf{HDD-SW}}^{\mathsf{gmi}} = \log_2 M - h_{\mathrm{b}}(\delta) -
       \delta \log_2 (M - 1),$$
     together with every intermediate step of the paper's proof (diagonal/off-diagonal metric power
     ratios, reduction to $\delta = \Pr\{\hat{X} \neq X\}$, likelihood-ratio substitution
     $\Lambda = [\delta / (M - 1)] / (1 - \delta)$ at $\epsilon = \delta$, zero derivative at
     $s = 1$, and global attainment of the supremum over $s > 0$), its exact identification at
     $s = 1$ with `InformationTheory.mismatchedMutualInfo`, and the Fano / mismatched-decoding
     upper bound $I_{\mathsf{HDD-SW}}^{\mathsf{gmi}} \le I_{\mathsf{HdChaD-SW}}$.

## Main declarations

* `Papers.arxiv_1705_07011.binaryEntropy2`,
  `Papers.arxiv_1705_07011.binaryEntropy2_eq_qaryEntropyBase`,
  `Papers.arxiv_1705_07011.binaryEntropy2_eq_neg_mul_logb_sub`,
  `Papers.arxiv_1705_07011.strictConcaveOn_binaryEntropy2`.
* `Papers.arxiv_1705_07011.awgnMixtureDensity`,
  `Papers.arxiv_1705_07011.integral_awgnMixtureDensity_eq_one`,
  `Papers.arxiv_1705_07011.airSDDSW`.
* `Papers.arxiv_1705_07011.airHdChaDSW`,
  `Papers.arxiv_1705_07011.airHdChaDSW_eq_expectation`,
  `Papers.arxiv_1705_07011.awgnAirHdChaDSW`.
* `Papers.arxiv_1705_07011.hddSWMetric`, `Papers.arxiv_1705_07011.blockHDDSWMetric`,
  `Papers.arxiv_1705_07011.blockHDDSWMetric_eq_pow_hammingDist`,
  `Papers.arxiv_1705_07011.blockHDDSWMetric_eq_pow_mul_pow_hammingDist`,
  `Papers.arxiv_1705_07011.hddSWRatio_lt_one_iff`,
  `Papers.arxiv_1705_07011.isMaxBlockHDDSWMetric_iff_isMinHammingDecoder`,
  `Papers.arxiv_1705_07011.isMaxBlockHDDSWMetric_iff_isMinHammingDecoder_iff`.
* `Papers.arxiv_1705_07011.gmiHDDSWObjective`, `Papers.arxiv_1705_07011.gmiHDDSW`,
  `Papers.arxiv_1705_07011.gmiHDDSWClosedForm`, `Papers.arxiv_1705_07011.hddSWLambda`,
  `Papers.arxiv_1705_07011.hddSWMetric_rpow_div_sum_self`,
  `Papers.arxiv_1705_07011.hddSWMetric_rpow_div_sum_ne`,
  `Papers.arxiv_1705_07011.gmiHDDSWObjective_eq_closed`,
  `Papers.arxiv_1705_07011.gmiHDDSWObjective_self_eq_lambda`,
  `Papers.arxiv_1705_07011.hasDerivAt_gmiHDDSWObjective_self_one`,
  `Papers.arxiv_1705_07011.gmiHDDSWObjective_le_closedForm`,
  `Papers.arxiv_1705_07011.gmiHDDSW_self_eq_closedForm`,
  `Papers.arxiv_1705_07011.gmiHDDSW_eq_closedForm`,
  `Papers.arxiv_1705_07011.gmiHDDSWObjective_one_eq_mismatchedMutualInfo`,
  `Papers.arxiv_1705_07011.gmiHDDSWObjective_le_airHdChaDSW`,
  `Papers.arxiv_1705_07011.gmiHDDSWClosedForm_le_airHdChaDSW`.

## Source correspondence

Corresponds to Section III (lines 228–318) of `CMH_finalversion_v02_arxive.tex`
(`arXiv:1705.07011v7`, compiled under `\mathtoolsset{showonlyrefs}`):
* Section III-A (lines 233–240; unnumbered display): `awgnMixtureDensity`, `airSDDSW`.
* Section III-B (lines 242–250; unnumbered display): `airHdChaDSW`, `airHdChaDSW_eq_expectation`,
  `awgnAirHdChaDSW`.
* Section III-C (lines 252–278; Equation (3) and unnumbered displays): `hddSWMetric`,
  `blockHDDSWMetric`, `blockHDDSWMetric_eq_pow_hammingDist`, `hddSWRatio_lt_one_iff`,
  `isMaxBlockHDDSWMetric_iff_isMinHammingDecoder`,
  `isMaxBlockHDDSWMetric_iff_isMinHammingDecoder_iff`, `gmiHDDSWObjective`, `gmiHDDSW`.
* Section III-C, Proposition 1 (Equation (4)) and proof (lines 280–318): `binaryEntropy2`,
  `gmiHDDSWClosedForm`, `hddSWMetric_rpow_div_sum_self`, `hddSWMetric_rpow_div_sum_ne`,
  `gmiHDDSWObjective_eq_closed`, `hddSWLambda`, `gmiHDDSWObjective_self_eq_lambda`,
  `hasDerivAt_gmiHDDSWObjective_self_one`, `gmiHDDSWObjective_le_closedForm`,
  `gmiHDDSW_self_eq_closedForm`, `gmiHDDSW_eq_closedForm`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Finset MeasureTheory Set

namespace Papers.arxiv_1705_07011

/-! ### 1. Base-$2$ Binary Entropy Function $h_{\mathrm{b}}(\delta)$ -/

section BinaryEntropy2

/-- Base-$2$ binary entropy function $h_{\mathrm{b}}(\delta) = -\delta \log_2 \delta -
(1 - \delta) \log_2 (1 - \delta)$ (in bits), delegating to `InformationTheory.binEntropy2`. -/
abbrev binaryEntropy2 : ℝ → ℝ :=
  InformationTheory.binEntropy2

/-- Definitional unfolding of `binaryEntropy2`. -/
theorem binaryEntropy2_def (δ : ℝ) :
    binaryEntropy2 δ = Real.binEntropy δ / Real.log 2 :=
  InformationTheory.binEntropy2_def δ

/-- `binaryEntropy2 δ` equals `Real.qaryEntropyBase 2 δ`. -/
theorem binaryEntropy2_eq_qaryEntropyBase (δ : ℝ) :
    binaryEntropy2 δ = Real.qaryEntropyBase 2 δ := by
  rw [binaryEntropy2_def, Real.qaryEntropyBase_def, Nat.cast_ofNat, Real.qaryEntropy_two]

/-- `binaryEntropy2 δ` equals `Real.binEntropy δ / Real.log 2`. -/
theorem binaryEntropy2_eq_binEntropy_div_log_two (δ : ℝ) :
    binaryEntropy2 δ = Real.binEntropy δ / Real.log 2 :=
  InformationTheory.binEntropy2_def δ

/-- Base-$2$ logarithmic expansion
$h_{\mathrm{b}}(\delta) = -\delta \log_2 \delta - (1 - \delta) \log_2 (1 - \delta)$. -/
theorem binaryEntropy2_eq_neg_mul_logb_sub (δ : ℝ) :
    binaryEntropy2 δ = -δ * Real.logb 2 δ - (1 - δ) * Real.logb 2 (1 - δ) :=
  InformationTheory.binEntropy2_eq_logb δ

/-- `binaryEntropy2 0 = 0`. -/
@[grind =]
theorem binaryEntropy2_zero : binaryEntropy2 0 = 0 :=
  InformationTheory.binEntropy2_zero

/-- `binaryEntropy2 1 = 0`. -/
@[grind =]
theorem binaryEntropy2_one : binaryEntropy2 1 = 0 :=
  InformationTheory.binEntropy2_one

/-- `binaryEntropy2 (1 / 2) = 1`. -/
@[grind =]
theorem binaryEntropy2_half : binaryEntropy2 (1 / 2) = 1 := by
  rw [one_div]
  exact InformationTheory.binEntropy2_two_inv

/-- Symmetry $h_{\mathrm{b}}(1 - \delta) = h_{\mathrm{b}}(\delta)$. -/
@[grind =]
theorem binaryEntropy2_one_sub (δ : ℝ) :
    binaryEntropy2 (1 - δ) = binaryEntropy2 δ :=
  InformationTheory.binEntropy2_one_sub δ

/-- Derivative of `binaryEntropy2` at `δ ≠ 0, 1`. -/
theorem hasDerivAt_binaryEntropy2 {δ : ℝ} (hδ0 : δ ≠ 0) (hδ1 : δ ≠ 1) :
    HasDerivAt binaryEntropy2 (Real.logb 2 ((1 - δ) / δ)) δ :=
  InformationTheory.hasDerivAt_binEntropy2 hδ0 hδ1

/-- Nonnegativity of `binaryEntropy2 δ` on `[0, 1]`. -/
theorem binaryEntropy2_nonneg {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    0 ≤ binaryEntropy2 δ := by
  rw [binaryEntropy2_eq_qaryEntropyBase]
  exact Real.qaryEntropyBase_nonneg 2 hδ0 hδ1

/-- Strict positivity of `binaryEntropy2 δ` on `(0, 1)`. -/
theorem binaryEntropy2_pos {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    0 < binaryEntropy2 δ := by
  rw [binaryEntropy2_eq_qaryEntropyBase]
  exact Real.qaryEntropyBase_pos (by decide) hδ0 hδ1

/-- Upper bound `binaryEntropy2 δ ≤ 1` on `[0, 1]`. -/
theorem binaryEntropy2_le_one {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    binaryEntropy2 δ ≤ 1 := by
  rw [binaryEntropy2_eq_qaryEntropyBase]
  exact Real.qaryEntropyBase_le_one (by decide) hδ0 hδ1

/-- Strict upper bound `binaryEntropy2 δ < 1` on `[0, 1]` whenever `δ ≠ 1 / 2`. -/
theorem binaryEntropy2_lt_one {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hne : δ ≠ 1 / 2) :
    binaryEntropy2 δ < 1 := by
  rw [binaryEntropy2_eq_qaryEntropyBase]
  have hne' : δ ≠ 1 - 1 / (2 : ℝ) := by
    intro h; apply hne; linarith
  exact Real.qaryEntropyBase_lt_one (by decide) hδ0 hδ1 hne'

/-- Continuity of `binaryEntropy2`. -/
@[fun_prop]
theorem continuous_binaryEntropy2 : Continuous binaryEntropy2 := by
  rw [show binaryEntropy2 = Real.qaryEntropyBase 2 from funext binaryEntropy2_eq_qaryEntropyBase]
  exact Real.qaryEntropyBase_continuous 2

/-- Strict concavity of `binaryEntropy2` on `[0, 1]`. -/
theorem strictConcaveOn_binaryEntropy2 :
    StrictConcaveOn ℝ (Set.Icc (0 : ℝ) 1) binaryEntropy2 := by
  rw [show binaryEntropy2 = Real.qaryEntropyBase 2 from funext binaryEntropy2_eq_qaryEntropyBase]
  exact Real.strictConcaveOn_qaryEntropyBase (by decide)

/-- Concavity of `binaryEntropy2` on `[0, 1]`. -/
theorem concaveOn_binaryEntropy2 :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) binaryEntropy2 :=
  strictConcaveOn_binaryEntropy2.concaveOn

end BinaryEntropy2

/-! ### 2. Symbol-Wise Soft Decision Decoding AIR (Section III-A) -/

section SoftDecisionAIR

variable {X : Type*} [Fintype X]

/-- Marginal complex AWGN output density
$p_Y(y) = \frac{1}{M} \sum_{x \in \mathcal{X}} p_{Y|X}(y \mid x)$ under a uniform input
distribution on `constellation : X ↪ ℂ`. -/
def awgnMixtureDensity (σ : ℝ) (constellation : X ↪ ℂ) (y : ℂ) : ℝ :=
  (Fintype.card X : ℝ)⁻¹ * ∑ x : X, awgnDensity σ (constellation x) y

/-- Definitional unfolding of `awgnMixtureDensity`. -/
theorem awgnMixtureDensity_def (σ : ℝ) (constellation : X ↪ ℂ) (y : ℂ) :
    awgnMixtureDensity σ constellation y =
      (Fintype.card X : ℝ)⁻¹ * ∑ x : X, awgnDensity σ (constellation x) y :=
  rfl

/-- Nonnegativity of `awgnMixtureDensity`. -/
theorem awgnMixtureDensity_nonneg (σ : ℝ) (constellation : X ↪ ℂ) (y : ℂ) :
    0 ≤ awgnMixtureDensity σ constellation y :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun x _ ↦ awgnDensity_nonneg σ (constellation x) y)

/-- Strict positivity of `awgnMixtureDensity` for `0 < σ` and `[Nonempty X]`. -/
theorem awgnMixtureDensity_pos [Nonempty X] {σ : ℝ} (hσ : 0 < σ)
    (constellation : X ↪ ℂ) (y : ℂ) :
    0 < awgnMixtureDensity σ constellation y := by
  rw [awgnMixtureDensity_def]
  have hcard : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : 0 < ∑ x : X, awgnDensity σ (constellation x) y :=
    Finset.sum_pos (fun x _ ↦ awgnDensity_pos hσ (constellation x) y) Finset.univ_nonempty
  exact mul_pos (inv_pos.mpr hcard) hsum

/-- Each term `awgnDensity σ (constellation x) y` is bounded by `M * awgnMixtureDensity`. -/
theorem awgnDensity_le_card_mul_awgnMixtureDensity (σ : ℝ) (constellation : X ↪ ℂ)
    (x : X) (y : ℂ) :
    awgnDensity σ (constellation x) y ≤
      (Fintype.card X : ℝ) * awgnMixtureDensity σ constellation y := by
  have _ : Nonempty X := ⟨x⟩
  have hcard : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [awgnMixtureDensity_def, mul_inv_cancel_left₀ hcard]
  exact Finset.single_le_sum (fun x' _ ↦ awgnDensity_nonneg σ (constellation x') y)
    (Finset.mem_univ x)

/-- Bochner integrability of `awgnMixtureDensity σ constellation` for `0 < σ`. -/
theorem integrable_awgnMixtureDensity {σ : ℝ} (hσ : 0 < σ) (constellation : X ↪ ℂ) :
    Integrable (awgnMixtureDensity σ constellation) := by
  unfold awgnMixtureDensity
  exact (integrable_finsetSum Finset.univ fun x _ ↦
    integrable_awgnDensity hσ (constellation x)).const_mul _

/-- For `0 < σ` and `[Nonempty X]`, `awgnMixtureDensity σ constellation` integrates to `1` over
`ℂ`. -/
theorem integral_awgnMixtureDensity_eq_one [Nonempty X] {σ : ℝ} (hσ : 0 < σ)
    (constellation : X ↪ ℂ) :
    ∫ y : ℂ, awgnMixtureDensity σ constellation y = 1 := by
  simp_rw [awgnMixtureDensity_def]
  rw [integral_const_mul,
    integral_finsetSum Finset.univ fun x _ ↦ integrable_awgnDensity hσ (constellation x)]
  simp_rw [integral_awgnDensity_eq_one hσ]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

/-- Achievable information rate $I_{\mathsf{SDD-SW}} = I(X; Y)$ for symbol-wise soft decision
decoding (SDD-SW) under uniform input on `constellation : X ↪ ℂ`:
$$I_{\mathsf{SDD-SW}} = \frac{1}{M} \sum_{x \in \mathcal{X}} \int_{\mathbb{C}}
  p_{Y|X}(y \mid x) \log_2 \left(\frac{p_{Y|X}(y \mid x)}{\frac{1}{M}\sum_{x' \in \mathcal{X}}
  p_{Y|X}(y \mid x')}\right) \, \mathrm{d}y.$$ -/
def airSDDSW (constellation : X ↪ ℂ) (σ : ℝ) : ℝ :=
  (Fintype.card X : ℝ)⁻¹ *
    ∑ x : X, ∫ y : ℂ,
      awgnDensity σ (constellation x) y *
        Real.logb 2 (awgnDensity σ (constellation x) y / awgnMixtureDensity σ constellation y)

/-- Definitional unfolding of `airSDDSW`. -/
theorem airSDDSW_def (constellation : X ↪ ℂ) (σ : ℝ) :
    airSDDSW constellation σ =
      (Fintype.card X : ℝ)⁻¹ *
        ∑ x : X, ∫ y : ℂ,
          awgnDensity σ (constellation x) y *
            Real.logb 2
              (awgnDensity σ (constellation x) y / awgnMixtureDensity σ constellation y) :=
  rfl

end SoftDecisionAIR

/-! ### 3. Symbol-Wise Hard-Detection Channel-Aware Decoding AIR (Section III-B) -/

section HdChaDAIR

variable {X : Type*} [Fintype X] [Nonempty X]

/-- Achievable information rate $I_{\mathsf{HdChaD-SW}} = I(X; \hat{X})$ for symbol-wise
hard-detection channel-aware decoding (HdChaD-SW) under uniform input `PMF.uniformFintype X` over a
discrete memoryless channel `W : InformationTheory.DiscreteChannel X X`. -/
def airHdChaDSW (W : InformationTheory.DiscreteChannel X X) : ℝ :=
  InformationTheory.channelMutualInfo (PMF.uniformFintype X) W

/-- Definitional unfolding of `airHdChaDSW`. -/
theorem airHdChaDSW_def (W : InformationTheory.DiscreteChannel X X) :
    airHdChaDSW W = InformationTheory.channelMutualInfo (PMF.uniformFintype X) W :=
  rfl

/-- Explicit expectation representation of `airHdChaDSW W` under uniform input
$p_X(x) = 1 / M$:
$$I_{\mathsf{HdChaD-SW}} = \frac{1}{M} \sum_{x \in \mathcal{X}} \sum_{\hat{x} \in \mathcal{X}}
  P_{\hat{X}|X}(\hat{x} \mid x) \log_2 \left(\frac{P_{\hat{X}|X}(\hat{x} \mid x)}{\frac{1}{M}
  \sum_{x' \in \mathcal{X}} P_{\hat{X}|X}(\hat{x} \mid x')}\right).$$ -/
theorem airHdChaDSW_eq_expectation (W : InformationTheory.DiscreteChannel X X) :
    airHdChaDSW W =
      (Fintype.card X : ℝ)⁻¹ *
        ∑ x : X, ∑ xHat : X,
          (W x xHat).toReal *
            Real.logb 2 ((W x xHat).toReal /
              ((Fintype.card X : ℝ)⁻¹ * ∑ x' : X, (W x' xHat).toReal)) := by
  have hunif : ∀ x : X, (PMF.uniformFintype X x).toReal = (Fintype.card X : ℝ)⁻¹ := fun x ↦ by
    rw [PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  have hout : ∀ xHat : X,
      (InformationTheory.channelOutputPMF (PMF.uniformFintype X) W xHat).toReal =
        (Fintype.card X : ℝ)⁻¹ * ∑ x' : X, (W x' xHat).toReal := fun xHat ↦ by
    rw [InformationTheory.toReal_channelOutputPMF_apply]
    simp_rw [hunif, ← Finset.mul_sum]
  rw [airHdChaDSW_def, InformationTheory.channelMutualInfo_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun xHat _ ↦ ?_
  rw [hunif x, hout xHat, mul_assoc]

/-- Nonnegativity of `airHdChaDSW W`. -/
theorem airHdChaDSW_nonneg (W : InformationTheory.DiscreteChannel X X) :
    0 ≤ airHdChaDSW W :=
  InformationTheory.channelMutualInfo_nonneg (PMF.uniformFintype X) W

/-- Upper bound `airHdChaDSW W ≤ Real.logb 2 (Fintype.card X)`. -/
theorem airHdChaDSW_le_logb_card (W : InformationTheory.DiscreteChannel X X) :
    airHdChaDSW W ≤ Real.logb 2 (Fintype.card X) :=
  InformationTheory.channelMutualInfo_le_logb_card_left (PMF.uniformFintype X) W

/-- Symbol-wise HdChaD achievable information rate for the complex AWGN channel with constellation
`constellation : X ↪ ℂ` and noise standard deviation `σ > 0`. -/
def awgnAirHdChaDSW (constellation : X ↪ ℂ) (σ : ℝ) (hσ : 0 < σ) : ℝ :=
  airHdChaDSW (hardDecisionDMC constellation σ hσ)

/-- Definitional unfolding of `awgnAirHdChaDSW`. -/
theorem awgnAirHdChaDSW_def (constellation : X ↪ ℂ) (σ : ℝ) (hσ : 0 < σ) :
    awgnAirHdChaDSW constellation σ hσ = airHdChaDSW (hardDecisionDMC constellation σ hσ) :=
  rfl

end HdChaDAIR

/-! ### 4. Mismatched Hamming Metric and Minimum Hamming-Distance Equivalence (Section III-C) -/

section MismatchedHammingMetric

variable {X : Type*} [DecidableEq X]

/-- Symbol-wise mismatched decoding metric
$$\mathrm{q}(\hat{x}, x) = \begin{cases} 1 - \epsilon & \text{if } \hat{x} = x, \\
\epsilon / (M - 1) & \text{otherwise} \end{cases}$$
corresponding to the transition likelihood of an $M$-ary symmetric channel with error probability
$\epsilon$. -/
def hddSWMetric (M : ℕ) (ε : ℝ) (xHat x : X) : ℝ :=
  if xHat = x then 1 - ε else ε / ((M : ℝ) - 1)

/-- Definitional unfolding of `hddSWMetric`. -/
theorem hddSWMetric_def (M : ℕ) (ε : ℝ) (xHat x : X) :
    hddSWMetric M ε xHat x = if xHat = x then 1 - ε else ε / ((M : ℝ) - 1) :=
  rfl

/-- Diagonal evaluation `hddSWMetric M ε x x = 1 - ε`. -/
@[simp, grind =]
theorem hddSWMetric_self (M : ℕ) (ε : ℝ) (x : X) :
    hddSWMetric M ε x x = 1 - ε := by
  simp [hddSWMetric_def]

/-- Off-diagonal evaluation `hddSWMetric M ε xHat x = ε / (M - 1)` when `xHat ≠ x`. -/
@[simp, grind =]
theorem hddSWMetric_ne (M : ℕ) (ε : ℝ) {xHat x : X} (hne : xHat ≠ x) :
    hddSWMetric M ε xHat x = ε / ((M : ℝ) - 1) := by
  simp [hddSWMetric_def, hne]

/-- Symmetry of `hddSWMetric` in `xHat` and `x`. -/
theorem hddSWMetric_comm (M : ℕ) (ε : ℝ) (xHat x : X) :
    hddSWMetric M ε xHat x = hddSWMetric M ε x xHat := by
  simp only [hddSWMetric_def, eq_comm]

/-- Strict positivity of `hddSWMetric M ε xHat x` for `2 ≤ M` and `0 < ε < 1`. -/
theorem hddSWMetric_pos {M : ℕ} (hM : 2 ≤ M) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (xHat x : X) : 0 < hddSWMetric M ε xHat x := by
  rw [hddSWMetric_def]
  have hM1 : (0 : ℝ) < (M : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (M : ℝ) := Nat.ofNat_le_cast.mpr hM; linarith
  split_ifs
  · linarith
  · exact div_pos hε0 hM1

/-- Block mismatched decoding metric
$\mathrm{q}(\hat{\mathbf{x}}, \mathbf{x}) = \prod_{i=1}^N \mathrm{q}(\hat{x}_i, x_i)$ for length-$N$
words `xHat x : Fin N → X`. -/
def blockHDDSWMetric {N : ℕ} (M : ℕ) (ε : ℝ) (xHat x : Fin N → X) : ℝ :=
  ∏ i : Fin N, hddSWMetric M ε (xHat i) (x i)

/-- Definitional unfolding of `blockHDDSWMetric`. -/
theorem blockHDDSWMetric_def {N : ℕ} (M : ℕ) (ε : ℝ) (xHat x : Fin N → X) :
    blockHDDSWMetric M ε xHat x = ∏ i : Fin N, hddSWMetric M ε (xHat i) (x i) :=
  rfl

/-- Exact Hamming-distance factorization of the block mismatched decoding metric:
$$\prod_{i=1}^N \mathrm{q}(\hat{x}_i, x_i) = (1 - \epsilon)^N
  \left[\frac{\epsilon}{(1 - \epsilon)(M - 1)}\right]^{d_{\mathrm{H}}(\hat{\mathbf{x}},
  \mathbf{x})}.$$ -/
theorem blockHDDSWMetric_eq_pow_hammingDist {N : ℕ} (M : ℕ) {ε : ℝ} (hε1 : ε ≠ 1)
    (xHat x : Fin N → X) :
    blockHDDSWMetric M ε xHat x =
      (1 - ε) ^ N * (ε / ((1 - ε) * ((M : ℝ) - 1))) ^ hammingDist xHat x := by
  have h1m : 1 - ε ≠ 0 := sub_ne_zero.mpr hε1.symm
  let r : ℝ := ε / ((1 - ε) * ((M : ℝ) - 1))
  have hfactor : ∀ i : Fin N,
      hddSWMetric M ε (xHat i) (x i) =
        (1 - ε) * r ^ (if xHat i ≠ x i then (1 : ℕ) else 0) := fun i ↦ by
    by_cases hne : xHat i = x i
    · simp [hne]
    · rw [hddSWMetric_ne _ _ hne, ite_eq_left hne, pow_one]
      dsimp [r]
      field_simp [h1m]
  rw [blockHDDSWMetric_def]
  simp_rw [hfactor]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.prod_pow_eq_pow_sum]
  congr 2
  rw [hammingDist, Finset.card_filter]

/-- For `2 ≤ M` and `0 < ε < 1`, the Hamming-distance base ratio
$\frac{\epsilon}{(1 - \epsilon)(M - 1)}$ is strictly less than $1$ if and only if
$\epsilon < (M - 1) / M$. -/
theorem hddSWRatio_lt_one_iff {M : ℕ} (hM : 2 ≤ M) {ε : ℝ} (hε1 : ε < 1) :
    ε / ((1 - ε) * ((M : ℝ) - 1)) < 1 ↔ ε < ((M : ℝ) - 1) / (M : ℝ) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hM1_pos : (0 : ℝ) < (M : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (M : ℝ) := Nat.ofNat_le_cast.mpr hM; linarith
  have h1m_pos : 0 < 1 - ε := sub_pos.mpr hε1
  have hden_pos : 0 < (1 - ε) * ((M : ℝ) - 1) := mul_pos h1m_pos hM1_pos
  rw [div_lt_one hden_pos, lt_div_iff₀ hM_pos]
  constructor <;> intro h <;> nlinarith

/-- For `2 ≤ M` and `0 < ε < (M - 1) / M`, comparing `blockHDDSWMetric M ε xHat` between two
codewords `c₁, c₂` is order-reversing with respect to `hammingDist xHat`. -/
theorem blockHDDSWMetric_le_iff_hammingDist_le {N : ℕ} {M : ℕ} (hM : 2 ≤ M) {ε : ℝ}
    (hε0 : 0 < ε) (hεM : ε < ((M : ℝ) - 1) / (M : ℝ)) (xHat c₁ c₂ : Fin N → X) :
    blockHDDSWMetric M ε xHat c₁ ≤ blockHDDSWMetric M ε xHat c₂ ↔
      hammingDist xHat c₂ ≤ hammingDist xHat c₁ := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hM1_pos : (0 : ℝ) < (M : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (M : ℝ) := Nat.ofNat_le_cast.mpr hM; linarith
  have hε1 : ε < 1 := hεM.trans ((div_lt_one hM_pos).mpr (by linarith))
  have h1m_pos : 0 < 1 - ε := sub_pos.mpr hε1
  have hr_pos : 0 < ε / ((1 - ε) * ((M : ℝ) - 1)) :=
    div_pos hε0 (mul_pos h1m_pos hM1_pos)
  have hr_lt_one : ε / ((1 - ε) * ((M : ℝ) - 1)) < 1 :=
    (hddSWRatio_lt_one_iff hM hε1).mpr hεM
  rw [blockHDDSWMetric_eq_pow_hammingDist M hε1.ne xHat c₁,
    blockHDDSWMetric_eq_pow_hammingDist M hε1.ne xHat c₂,
    mul_le_mul_iff_right₀ (pow_pos h1m_pos N),
    pow_le_pow_iff_right_of_lt_one₀ hr_pos hr_lt_one]

/-- **Equivalence of mismatched ML decoding and minimum Hamming-distance decoding** (Section III-C,
Equation (3) and unnumbered Hamming-equivalence display): for `2 ≤ M` and `0 < ε < (M - 1) / M`, a
decoder `dec` maximizes the block mismatched metric $\prod_{i=1}^N \mathrm{q}(\hat{x}_i, x_i)$ over
`C` if and only if `dec` is a minimum Hamming-distance decoder (`IsMinHammingDecoder C dec`). -/
theorem isMaxBlockHDDSWMetric_iff_isMinHammingDecoder {N : ℕ} {M : ℕ} (hM : 2 ≤ M) {ε : ℝ}
    (hε0 : 0 < ε) (hεM : ε < ((M : ℝ) - 1) / (M : ℝ)) (C : Set (Fin N → X))
    (dec : (Fin N → X) → Fin N → X) :
    (∀ xHat : Fin N → X, dec xHat ∈ C ∧
      ∀ c ∈ C, blockHDDSWMetric M ε xHat c ≤ blockHDDSWMetric M ε xHat (dec xHat)) ↔
      IsMinHammingDecoder C dec := by
  rw [isMinHammingDecoder_def]
  refine forall_congr' fun xHat ↦ and_congr_right fun _ ↦ forall₂_congr fun c _ ↦ ?_
  exact blockHDDSWMetric_le_iff_hammingDist_le hM hε0 hεM xHat c (dec xHat)

/-- Unconditional Hamming-distance factorization of `blockHDDSWMetric` valid for every `ε : ℝ`
(including `ε = 1`):
$$\prod_{i=1}^N \mathrm{q}(\hat{x}_i, x_i) = (1 - \epsilon)^{N - d_{\mathrm{H}}(\hat{\mathbf{x}},
  \mathbf{x})} \left(\frac{\epsilon}{M - 1}\right)^{d_{\mathrm{H}}(\hat{\mathbf{x}},
  \mathbf{x})}.$$ -/
theorem blockHDDSWMetric_eq_pow_mul_pow_hammingDist {N : ℕ} (M : ℕ) (ε : ℝ)
    (xHat x : Fin N → X) :
    blockHDDSWMetric M ε xHat x =
      (1 - ε) ^ (N - hammingDist xHat x) * (ε / ((M : ℝ) - 1)) ^ hammingDist xHat x := by
  let p : Fin N → Prop := fun i ↦ xHat i ≠ x i
  rw [blockHDDSWMetric_def, ← Finset.prod_filter_mul_prod_filter_not Finset.univ p]
  have h1 : (∏ i ∈ Finset.univ.filter p, hddSWMetric M ε (xHat i) (x i)) =
      (ε / ((M : ℝ) - 1)) ^ hammingDist xHat x := by
    have hcongr : (∏ i ∈ Finset.univ.filter p, hddSWMetric M ε (xHat i) (x i)) =
        ∏ _i ∈ Finset.univ.filter p, (ε / ((M : ℝ) - 1)) :=
      Finset.prod_congr rfl fun i hi ↦ hddSWMetric_ne _ _ (Finset.mem_filter.mp hi).2
    rw [hcongr, Finset.prod_const, hammingDist, Finset.card_filter]
  have h2 : (∏ i ∈ Finset.univ.filter (fun i ↦ ¬p i), hddSWMetric M ε (xHat i) (x i)) =
      (1 - ε) ^ (N - hammingDist xHat x) := by
    have hcard : (Finset.univ.filter (fun i ↦ ¬p i)).card = N - hammingDist xHat x := by
      have hadd := Finset.card_filter_add_card_filter_not (s := Finset.univ) p
      rw [Finset.card_univ, Fintype.card_fin, ← hammingDist_eq_card_filter] at hadd
      omega
    have hcongr : (∏ i ∈ Finset.univ.filter (fun i ↦ ¬p i), hddSWMetric M ε (xHat i) (x i)) =
        ∏ _i ∈ Finset.univ.filter (fun i ↦ ¬p i), (1 - ε) :=
      Finset.prod_congr rfl fun i hi ↦ by
        rw [not_not.mp (Finset.mem_filter.mp hi).2, hddSWMetric_self]
    rw [hcongr, Finset.prod_const, hcard]
  rw [h1, h2, mul_comm]

/-- **Full bidirectional equivalence for mismatched ML vs. minimum Hamming-distance decoding**
(Section III-C, unnumbered Hamming-equivalence step `(a)`, lines 270–273): for nontrivial block
length `2 ≤ N`, alphabet `2 ≤ Fintype.card X`, and metric alphabet parameter `2 ≤ M`, maximizing
the block mismatched metric `blockHDDSWMetric M ε` over every code `C` is equivalent to
`IsMinHammingDecoder C` if and only if $0 < \epsilon < (M - 1) / M$. -/
theorem isMaxBlockHDDSWMetric_iff_isMinHammingDecoder_iff [Fintype X] {N M : ℕ} (hN : 2 ≤ N)
    (hM : 2 ≤ M) (hX : 2 ≤ Fintype.card X) (ε : ℝ) :
    (∀ (C : Set (Fin N → X)) (dec : (Fin N → X) → Fin N → X),
      (∀ xHat : Fin N → X, dec xHat ∈ C ∧
        ∀ c ∈ C, blockHDDSWMetric M ε xHat c ≤ blockHDDSWMetric M ε xHat (dec xHat)) ↔
        IsMinHammingDecoder C dec) ↔
      0 < ε ∧ ε < ((M : ℝ) - 1) / (M : ℝ) := by
  constructor
  · intro hforall
    obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card X)
    have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
    have hM1_pos : (0 : ℝ) < (M : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (M : ℝ) := Nat.ofNat_le_cast.mpr hM; linarith
    let y : Fin N → X := fun _ ↦ a
    let i₀ : Fin N := ⟨0, by omega⟩
    let i₁ : Fin N := ⟨1, by omega⟩
    have hi : i₀ ≠ i₁ := fun h ↦ Nat.zero_ne_one (congrArg Fin.val h)
    have hex_counter : ∀ c₁ c₂ : Fin N → X,
        hammingDist y c₁ < hammingDist y c₂ →
        blockHDDSWMetric M ε y c₁ ≤ blockHDDSWMetric M ε y c₂ → False := by
      intro c₁ c₂ hdist hmet
      let C : Set (Fin N → X) := {c₁, c₂}
      let dec : (Fin N → X) → Fin N → X :=
        fun z ↦ if blockHDDSWMetric M ε z c₁ ≤ blockHDDSWMetric M ε z c₂ then c₂ else c₁
      have hmax : ∀ xHat : Fin N → X, dec xHat ∈ C ∧
          ∀ c ∈ C, blockHDDSWMetric M ε xHat c ≤ blockHDDSWMetric M ε xHat (dec xHat) := by
        intro z
        refine ⟨by dsimp [dec, C]; split_ifs <;> simp, fun c hc ↦ ?_⟩
        simp only [C, Set.mem_insert_iff, Set.mem_singleton_iff] at hc
        dsimp [dec]
        split_ifs with hle
        · rcases hc with rfl | rfl <;> [exact hle; exact le_rfl]
        · rcases hc with rfl | rfl <;> [exact le_rfl; exact (not_le.mp hle).le]
      have hmin := (hforall C dec).mp hmax
      have hdec_y : dec y = c₂ := by dsimp [dec]; rw [ite_eq_left hmet]
      have hle_dist := (hmin y).2 c₁ (by simp [C])
      rw [hdec_y] at hle_dist
      exact Nat.not_le_of_lt hdist hle_dist
    have hdist_upd1 : ∀ u v : X, u ≠ v → hammingDist (fun _ : Fin N ↦ u)
        (Function.update (fun _ : Fin N ↦ u) i₀ v) = 1 := fun u v huv ↦ by
      rw [hammingDist_eq_card_filter]
      have hf : (Finset.univ.filter fun i : Fin N ↦ u ≠ Function.update (fun _ ↦ u) i₀ v i) =
          {i₀} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        by_cases h : i = i₀ <;> simp [h, huv]
      rw [hf, Finset.card_singleton]
    by_contra hnot
    rw [not_and_or, not_lt, not_lt] at hnot
    rcases hnot with hε0 | hεM
    · let c₁ : Fin N → X := Function.update y i₀ b
      let c₂ : Fin N → X := Function.update c₁ i₁ b
      have hd₁ : hammingDist y c₁ = 1 := hdist_upd1 a b hab
      have hd₂ : hammingDist y c₂ = 2 := by
        rw [hammingDist_eq_card_filter]
        have hf : (Finset.univ.filter fun i : Fin N ↦ y i ≠ c₂ i) = {i₀, i₁} := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, y, c₂, c₁]
          by_cases h1 : i = i₁
          · simp [h1, hab, hi.symm]
          · by_cases h0 : i = i₀
            · rw [Function.update_of_ne h1, h0, Function.update_self]; simp [hab]
            · simp [h0, h1]
        rw [hf, Finset.card_pair hi]
      have hm₁ : blockHDDSWMetric M ε y c₁ ≤ 0 := by
        rw [blockHDDSWMetric_eq_pow_mul_pow_hammingDist, hd₁, pow_one]
        exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (by linarith) _)
          (div_nonpos_of_nonpos_of_nonneg hε0 hM1_pos.le)
      have hm₂ : 0 ≤ blockHDDSWMetric M ε y c₂ := by
        rw [blockHDDSWMetric_eq_pow_mul_pow_hammingDist, hd₂]
        exact mul_nonneg (pow_nonneg (by linarith) _) (sq_nonneg _)
      exact hex_counter c₁ c₂ (by omega) (hm₁.trans hm₂)
    · by_cases hε1 : ε < 1
      · let c₂ : Fin N → X := Function.update y i₀ b
        have hd₁ : hammingDist y y = 0 := hammingDist_self y
        have hd₂ : hammingDist y c₂ = 1 := hdist_upd1 a b hab
        have hle_coeff : 1 - ε ≤ ε / ((M : ℝ) - 1) := by
          rw [le_div_iff₀ hM1_pos]; nlinarith [(div_le_iff₀ hM_pos).mp hεM]
        have hm_le : blockHDDSWMetric M ε y y ≤ blockHDDSWMetric M ε y c₂ := by
          rw [blockHDDSWMetric_eq_pow_mul_pow_hammingDist, hd₁, Nat.sub_zero, pow_zero, mul_one,
            blockHDDSWMetric_eq_pow_mul_pow_hammingDist, hd₂, pow_one]
          have hpow : (1 - ε) ^ N = (1 - ε) ^ (N - 1) * (1 - ε) := by
            rw [← pow_succ, Nat.sub_add_cancel (by omega)]
          rw [hpow]
          exact mul_le_mul_of_nonneg_left hle_coeff (pow_nonneg (sub_nonneg.mpr hε1.le) _)
        exact hex_counter y c₂ (by omega) hm_le
      · have hε_pos : 0 < ε := by linarith
        let c₁ : Fin N → X := Function.update (fun _ ↦ b) i₀ a
        let c₂ : Fin N → X := fun _ ↦ b
        have hd₁ : hammingDist y c₁ = N - 1 := by
          rw [hammingDist_eq_card_filter]
          have hf : (Finset.univ.filter fun i : Fin N ↦ y i ≠ c₁ i) = Finset.univ.erase i₀ := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, y, c₁]
            by_cases h : i = i₀ <;> simp [h, hab]
          rw [hf, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
        have hd₂ : hammingDist y c₂ = N := by
          rw [hammingDist_eq_card_filter]
          have hf : (Finset.univ.filter fun i : Fin N ↦ y i ≠ c₂ i) = Finset.univ := by
            ext i; simp [y, c₂, hab]
          rw [hf, Finset.card_univ, Fintype.card_fin]
        have hm₁ : blockHDDSWMetric M ε y c₁ ≤ 0 := by
          rw [blockHDDSWMetric_eq_pow_mul_pow_hammingDist, hd₁,
            show N - (N - 1) = 1 by omega, pow_one]
          exact mul_nonpos_of_nonpos_of_nonneg (by linarith)
            (pow_nonneg (div_pos hε_pos hM1_pos).le _)
        have hm₂ : 0 ≤ blockHDDSWMetric M ε y c₂ := by
          rw [blockHDDSWMetric_eq_pow_mul_pow_hammingDist, hd₂, Nat.sub_self, pow_zero, one_mul]
          exact pow_nonneg (div_pos hε_pos hM1_pos).le _
        exact hex_counter c₁ c₂ (by omega) (hm₁.trans hm₂)
  · rintro ⟨hε0, hεM⟩ C dec
    exact isMaxBlockHDDSWMetric_iff_isMinHammingDecoder hM hε0 hεM C dec

end MismatchedHammingMetric

/-! ### 5. Generalized Mutual Information for Symbol-Wise HDD and Proposition 1 (Section III-C) -/

section GMIAndProposition1

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Symbol-wise HDD generalized mutual information (GMI) objective at exponent `s : ℝ` and metric
parameter `ε : ℝ`:
$$I_{\mathsf{HDD-SW}}^{\mathsf{gmi}}(s) = \frac{1}{M} \sum_{\hat{x} \in \mathcal{X}}
  \sum_{x \in \mathcal{X}} P_{\hat{X}|X}(\hat{x} \mid x) \log_2 \left(
  \frac{\mathrm{q}(\hat{x}, x)^s}{\frac{1}{M}\sum_{x' \in \mathcal{X}}
  \mathrm{q}(\hat{x}, x')^s}\right).$$ -/
def gmiHDDSWObjective (W : InformationTheory.DiscreteChannel X X) (ε s : ℝ) : ℝ :=
  (Fintype.card X : ℝ)⁻¹ *
    ∑ xHat : X, ∑ x : X,
      (W x xHat).toReal *
        Real.logb 2 ((hddSWMetric (Fintype.card X) ε xHat x) ^ s /
          ((Fintype.card X : ℝ)⁻¹ *
            ∑ x' : X, (hddSWMetric (Fintype.card X) ε xHat x') ^ s))

/-- Definitional unfolding of `gmiHDDSWObjective`. -/
theorem gmiHDDSWObjective_def (W : InformationTheory.DiscreteChannel X X) (ε s : ℝ) :
    gmiHDDSWObjective W ε s =
      (Fintype.card X : ℝ)⁻¹ *
        ∑ xHat : X, ∑ x : X,
          (W x xHat).toReal *
            Real.logb 2 ((hddSWMetric (Fintype.card X) ε xHat x) ^ s /
              ((Fintype.card X : ℝ)⁻¹ *
                ∑ x' : X, (hddSWMetric (Fintype.card X) ε xHat x') ^ s)) :=
  rfl

/-- Generalized mutual information (GMI) for symbol-wise standard hard decision decoding
(Section III-C, unnumbered GMI supremum display, lines 274–276):
$$I_{\mathsf{HDD-SW}}^{\mathsf{gmi}} = \sup_{s > 0} I_{\mathsf{HDD-SW}}^{\mathsf{gmi}}(s).$$ -/
def gmiHDDSW (W : InformationTheory.DiscreteChannel X X) (ε : ℝ) : ℝ :=
  sSup (gmiHDDSWObjective W ε '' Set.Ioi (0 : ℝ))

/-- Definitional unfolding of `gmiHDDSW`. -/
theorem gmiHDDSW_def (W : InformationTheory.DiscreteChannel X X) (ε : ℝ) :
    gmiHDDSW W ε = sSup (gmiHDDSWObjective W ε '' Set.Ioi (0 : ℝ)) :=
  rfl

/-- Closed-form GMI formula from Proposition 1 (Equation (4)):
$$I_{\mathsf{HDD-SW}}^{\mathsf{gmi}} = \log_2 M - h_{\mathrm{b}}(\delta) -
  \delta \log_2 (M - 1).$$ -/
def gmiHDDSWClosedForm (M : ℕ) (δ : ℝ) : ℝ :=
  Real.logb 2 (M : ℝ) - binaryEntropy2 δ - δ * Real.logb 2 ((M : ℝ) - 1)

/-- Definitional unfolding of `gmiHDDSWClosedForm`. -/
theorem gmiHDDSWClosedForm_def (M : ℕ) (δ : ℝ) :
    gmiHDDSWClosedForm M δ =
      Real.logb 2 (M : ℝ) - binaryEntropy2 δ - δ * Real.logb 2 ((M : ℝ) - 1) :=
  rfl

/-- At `δ = 0` (noiseless hard decisions), `gmiHDDSWClosedForm M 0 = log_2 M`. -/
@[simp, grind =]
theorem gmiHDDSWClosedForm_zero (M : ℕ) :
    gmiHDDSWClosedForm M 0 = Real.logb 2 (M : ℝ) := by
  simp [gmiHDDSWClosedForm_def]

/-- At `δ = (M - 1) / M` (purely random symbol guesses in the absence of channel observation,
Footnote 2), `gmiHDDSWClosedForm M ((M - 1) / M) = 0` for every `2 ≤ M`. -/
theorem gmiHDDSWClosedForm_max_error {M : ℕ} (hM : 2 ≤ M) :
    gmiHDDSWClosedForm M (((M : ℝ) - 1) / (M : ℝ)) = 0 := by
  have hM0 : (0 : ℝ) < (M : ℝ) := by positivity
  have hM1 : (0 : ℝ) < (M : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (M : ℝ) := Nat.ofNat_le_cast.mpr hM; linarith
  have hsub : 1 - ((M : ℝ) - 1) / (M : ℝ) = (M : ℝ)⁻¹ := by
    field_simp [hM0.ne']; ring
  rw [gmiHDDSWClosedForm_def, binaryEntropy2_eq_neg_mul_logb_sub, hsub,
    Real.logb_div hM1.ne' hM0.ne', Real.logb_inv]
  field_simp [hM0.ne']
  ring

/-- Rewriting `gmiHDDSWObjective W ε s` with `M * q(xHat, x)^s / ∑ x', q(xHat, x')^s` inside the
logarithm (Proposition 1 proof, unnumbered display, lines 290–294). -/
theorem gmiHDDSWObjective_eq_mul_card (W : InformationTheory.DiscreteChannel X X)
    (ε s : ℝ) :
    gmiHDDSWObjective W ε s =
      (Fintype.card X : ℝ)⁻¹ *
        ∑ xHat : X, ∑ x : X,
          (W x xHat).toReal *
            Real.logb 2 ((Fintype.card X : ℝ) * (hddSWMetric (Fintype.card X) ε xHat x) ^ s /
              ∑ x' : X, (hddSWMetric (Fintype.card X) ε xHat x') ^ s) := by
  rw [gmiHDDSWObjective_def]
  congr 1
  refine Finset.sum_congr rfl fun xHat _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  rw [div_mul_eq_div_div, div_inv_eq_mul, mul_comm _ (Fintype.card X : ℝ)]

/-- Sum of $s$-th powers of the mismatched decoding metric over all candidate inputs $x' \in X$:
$$\sum_{x' \in \mathcal{X}} \mathrm{q}(\hat{x}, x')^s =
  (1 - \epsilon)^s + (M - 1)\left(\frac{\epsilon}{M - 1}\right)^s.$$ -/
theorem sum_hddSWMetric_rpow [Nonempty X] (ε s : ℝ) (xHat : X) :
    (∑ x' : X, (hddSWMetric (Fintype.card X) ε xHat x') ^ s) =
      (1 - ε) ^ s + ((Fintype.card X : ℝ) - 1) * (ε / ((Fintype.card X : ℝ) - 1)) ^ s := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ xHat), hddSWMetric_self]
  congr 1
  have hcongr :
      (∑ x' ∈ Finset.univ.erase xHat, (hddSWMetric (Fintype.card X) ε xHat x') ^ s) =
        ∑ _x' ∈ Finset.univ.erase xHat, (ε / ((Fintype.card X : ℝ) - 1)) ^ s :=
    Finset.sum_congr rfl fun x' hx' ↦ by
      rw [hddSWMetric_ne _ _ (Finset.ne_of_mem_erase hx').symm]
  rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ xHat),
    Finset.card_univ, nsmul_eq_mul, Nat.cast_sub Fintype.card_pos, Nat.cast_one]

/-- Diagonal normalized metric power ratio (Proposition 1 proof, unnumbered display, lines 298–300):
for $\hat{x} = x$,
$$\frac{\mathrm{q}(\hat{x}, x)^s}{\sum_{x' \in \mathcal{X}} \mathrm{q}(\hat{x}, x')^s} =
  \frac{(1 - \epsilon)^s}{(1 - \epsilon)^s + (M - 1)\left(\frac{\epsilon}{M - 1}\right)^s}.$$ -/
theorem hddSWMetric_rpow_div_sum_self [Nonempty X] (ε s : ℝ) {xHat x : X} (h : xHat = x) :
    (hddSWMetric (Fintype.card X) ε xHat x) ^ s /
        (∑ x' : X, (hddSWMetric (Fintype.card X) ε xHat x') ^ s) =
      (1 - ε) ^ s /
        ((1 - ε) ^ s + ((Fintype.card X : ℝ) - 1) * (ε / ((Fintype.card X : ℝ) - 1)) ^ s) := by
  subst h
  rw [hddSWMetric_self, sum_hddSWMetric_rpow]

/-- Off-diagonal normalized metric power ratio (Proposition 1 proof, unnumbered display,
lines 302–304): for $\hat{x} \neq x$,
$$\frac{\mathrm{q}(\hat{x}, x)^s}{\sum_{x' \in \mathcal{X}} \mathrm{q}(\hat{x}, x')^s} =
  \frac{\left(\frac{\epsilon}{M - 1}\right)^s}{(1 - \epsilon)^s +
  (M - 1)\left(\frac{\epsilon}{M - 1}\right)^s}.$$ -/
theorem hddSWMetric_rpow_div_sum_ne [Nonempty X] (ε s : ℝ) {xHat x : X} (h : xHat ≠ x) :
    (hddSWMetric (Fintype.card X) ε xHat x) ^ s /
        (∑ x' : X, (hddSWMetric (Fintype.card X) ε xHat x') ^ s) =
      (ε / ((Fintype.card X : ℝ) - 1)) ^ s /
        ((1 - ε) ^ s + ((Fintype.card X : ℝ) - 1) * (ε / ((Fintype.card X : ℝ) - 1)) ^ s) := by
  rw [hddSWMetric_ne _ _ h, sum_hddSWMetric_rpow]

omit [DecidableEq X] in
private lemma sum_diag_toReal_eq_card_mul_one_sub_symbolErrorProb
    (W : InformationTheory.DiscreteChannel X X) :
    (∑ x : X, (W x x).toReal) = (Fintype.card X : ℝ) * (1 - symbolErrorProb W) := by
  rcases isEmpty_or_nonempty X with hEmpty | hNe
  · simp [Fintype.card_eq_zero]
  · have hcard : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [symbolErrorProb_def]
    field_simp [hcard]
    ring

private lemma sum_offDiag_toReal_eq_card_mul_symbolErrorProb
    (W : InformationTheory.DiscreteChannel X X) :
    (∑ x : X, ∑ xHat ∈ Finset.univ.erase x, (W x xHat).toReal) =
      (Fintype.card X : ℝ) * symbolErrorProb W := by
  have hrow : ∀ x : X, (∑ xHat ∈ Finset.univ.erase x, (W x xHat).toReal) =
      1 - (W x x).toReal := fun x ↦ by
    have h1 := PMF.sum_toReal_eq_one (W x)
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x)] at h1
    linarith
  simp_rw [hrow, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    sum_diag_toReal_eq_card_mul_one_sub_symbolErrorProb]
  ring

/-- Fundamental reduction of `gmiHDDSWObjective W ε s` in terms of the uncoded symbol error
probability $\delta = \Pr\{\hat{X} \neq X\}$:
$$I_{\mathsf{HDD-SW}}^{\mathsf{gmi}}(s) = (1 - \delta) \log_2 \left(\frac{M (1 - \epsilon)^s}{D(s)}
  \right) + \delta \log_2 \left(\frac{M (\epsilon / (M - 1))^s}{D(s)}\right),$$
where $D(s) = (1 - \epsilon)^s + (M - 1)(\epsilon / (M - 1))^s$. -/
theorem gmiHDDSWObjective_eq_two_term [Nonempty X] (W : InformationTheory.DiscreteChannel X X)
    (ε s : ℝ) :
    let M : ℝ := (Fintype.card X : ℝ)
    let δ : ℝ := symbolErrorProb W
    let D : ℝ := (1 - ε) ^ s + (M - 1) * (ε / (M - 1)) ^ s
    gmiHDDSWObjective W ε s =
      (1 - δ) * Real.logb 2 (M * (1 - ε) ^ s / D) +
        δ * Real.logb 2 (M * (ε / (M - 1)) ^ s / D) := by
  intro M δ D
  have hM_ne : M ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [gmiHDDSWObjective_eq_mul_card, Finset.sum_comm]
  have hinner : ∀ x : X,
      (∑ xHat : X,
        (W x xHat).toReal *
          Real.logb 2 (M * (hddSWMetric (Fintype.card X) ε xHat x) ^ s /
            ∑ x' : X, (hddSWMetric (Fintype.card X) ε xHat x') ^ s)) =
        (W x x).toReal * Real.logb 2 (M * (1 - ε) ^ s / D) +
          (∑ xHat ∈ Finset.univ.erase x, (W x xHat).toReal) *
            Real.logb 2 (M * (ε / (M - 1)) ^ s / D) := fun x ↦ by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x)]
    congr 1
    · rw [hddSWMetric_self, sum_hddSWMetric_rpow]
    · have hcongr :
          (∑ xHat ∈ Finset.univ.erase x,
            (W x xHat).toReal *
              Real.logb 2 (M * (hddSWMetric (Fintype.card X) ε xHat x) ^ s /
                ∑ x' : X, (hddSWMetric (Fintype.card X) ε xHat x') ^ s)) =
            ∑ xHat ∈ Finset.univ.erase x,
              (W x xHat).toReal * Real.logb 2 (M * (ε / (M - 1)) ^ s / D) :=
        Finset.sum_congr rfl fun xHat hxHat ↦ by
          rw [hddSWMetric_ne _ _ (Finset.ne_of_mem_erase hxHat), sum_hddSWMetric_rpow]
      rw [hcongr, ← Finset.sum_mul]
  rw [Finset.sum_congr rfl fun x _ ↦ hinner x, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.sum_mul, sum_diag_toReal_eq_card_mul_one_sub_symbolErrorProb,
    sum_offDiag_toReal_eq_card_mul_symbolErrorProb]
  change M⁻¹ * (M * (1 - δ) * Real.logb 2 (M * (1 - ε) ^ s / D) +
      M * δ * Real.logb 2 (M * (ε / (M - 1)) ^ s / D)) =
    (1 - δ) * Real.logb 2 (M * (1 - ε) ^ s / D) +
      δ * Real.logb 2 (M * (ε / (M - 1)) ^ s / D)
  field_simp [hM_ne]

omit [DecidableEq X] in
private lemma card_pos_and_sub_one_pos (hM : 2 ≤ Fintype.card X) :
    (0 : ℝ) < (Fintype.card X : ℝ) ∧ (0 : ℝ) < (Fintype.card X : ℝ) - 1 := by
  refine ⟨Nat.cast_pos.mpr (by omega), ?_⟩
  have : (2 : ℝ) ≤ (Fintype.card X : ℝ) := Nat.ofNat_le_cast.mpr hM
  linarith

/-- Closed-form expression for `gmiHDDSWObjective W ε s` matching the unnumbered display in the
proof of Proposition 1 (lines 306–310):
$$I_{\mathsf{HDD-SW}}^{\mathsf{gmi}}(s) = \log_2 M -
  (1 - \delta) \log_2 \left(1 + \frac{\epsilon^s (M - 1)^{1 - s}}{(1 - \epsilon)^s}\right) -
  \delta \log_2 \left(M - 1 + \frac{(1 - \epsilon)^s}{\epsilon^s (M - 1)^{-s}}\right).$$ -/
theorem gmiHDDSWObjective_eq_closed (W : InformationTheory.DiscreteChannel X X)
    (hM : 2 ≤ Fintype.card X) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (s : ℝ) :
    let M : ℝ := (Fintype.card X : ℝ)
    let δ : ℝ := symbolErrorProb W
    gmiHDDSWObjective W ε s =
      Real.logb 2 M -
        (1 - δ) * Real.logb 2 (1 + ε ^ s * (M - 1) ^ (1 - s) / (1 - ε) ^ s) -
        δ * Real.logb 2 (M - 1 + (1 - ε) ^ s / (ε ^ s * (M - 1) ^ (-s))) := by
  have _ : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  intro M δ
  obtain ⟨hM_pos, hM1_pos⟩ : 0 < M ∧ 0 < M - 1 := card_pos_and_sub_one_pos hM
  have ha_pos : 0 < (1 - ε) ^ s := Real.rpow_pos_of_pos (sub_pos.mpr hε1) s
  have hb_pos : 0 < (ε / (M - 1)) ^ s := Real.rpow_pos_of_pos (div_pos hε0 hM1_pos) s
  have hD_pos : 0 < (1 - ε) ^ s + (M - 1) * (ε / (M - 1)) ^ s := by positivity
  have hb_eq : (ε / (M - 1)) ^ s = ε ^ s * (M - 1) ^ (-s) := by
    rw [Real.div_rpow hε0.le hM1_pos.le, div_eq_mul_inv, ← Real.rpow_neg hM1_pos.le]
  have hMb_eq : (M - 1) * (ε / (M - 1)) ^ s = ε ^ s * (M - 1) ^ (1 - s) := by
    rw [Real.div_rpow hε0.le hM1_pos.le, Real.rpow_sub hM1_pos, Real.rpow_one]
    field_simp [(Real.rpow_pos_of_pos hM1_pos s).ne']
  have h1 : Real.logb 2 (M * (1 - ε) ^ s / ((1 - ε) ^ s + (M - 1) * (ε / (M - 1)) ^ s)) =
      Real.logb 2 M - Real.logb 2 (1 + ε ^ s * (M - 1) ^ (1 - s) / (1 - ε) ^ s) := by
    have hquot : M * (1 - ε) ^ s / ((1 - ε) ^ s + (M - 1) * (ε / (M - 1)) ^ s) =
        M / (1 + ε ^ s * (M - 1) ^ (1 - s) / (1 - ε) ^ s) := by
      rw [← hMb_eq]
      field_simp [ha_pos.ne', hD_pos.ne']
    have hden1_pos : 0 < 1 + ε ^ s * (M - 1) ^ (1 - s) / (1 - ε) ^ s := by
      rw [← hMb_eq]; positivity
    rw [hquot, Real.logb_div hM_pos.ne' hden1_pos.ne']
  have h2 : Real.logb 2 (M * (ε / (M - 1)) ^ s / ((1 - ε) ^ s + (M - 1) * (ε / (M - 1)) ^ s)) =
      Real.logb 2 M - Real.logb 2 (M - 1 + (1 - ε) ^ s / (ε ^ s * (M - 1) ^ (-s))) := by
    have hquot : M * (ε / (M - 1)) ^ s / ((1 - ε) ^ s + (M - 1) * (ε / (M - 1)) ^ s) =
        M / (M - 1 + (1 - ε) ^ s / (ε ^ s * (M - 1) ^ (-s))) := by
      rw [← hb_eq]
      field_simp [hb_pos.ne', hD_pos.ne']
      ring
    have hden2_pos : 0 < M - 1 + (1 - ε) ^ s / (ε ^ s * (M - 1) ^ (-s)) := by
      rw [← hb_eq]; positivity
    rw [hquot, Real.logb_div hM_pos.ne' hden2_pos.ne']
  rw [gmiHDDSWObjective_eq_two_term W ε s]
  change (1 - δ) * Real.logb 2 (M * (1 - ε) ^ s / ((1 - ε) ^ s + (M - 1) * (ε / (M - 1)) ^ s)) +
      δ * Real.logb 2 (M * (ε / (M - 1)) ^ s / ((1 - ε) ^ s + (M - 1) * (ε / (M - 1)) ^ s)) = _
  rw [h1, h2]
  ring

/-- Likelihood-ratio parameter $\Lambda \triangleq [\delta / (M - 1)] / (1 - \delta)$ in the proof
of Proposition 1 (line 316). -/
def hddSWLambda (M : ℕ) (δ : ℝ) : ℝ :=
  (δ / ((M : ℝ) - 1)) / (1 - δ)

/-- Definitional unfolding of `hddSWLambda`. -/
theorem hddSWLambda_def (M : ℕ) (δ : ℝ) :
    hddSWLambda M δ = (δ / ((M : ℝ) - 1)) / (1 - δ) :=
  rfl

/-- Strict positivity of `hddSWLambda M δ` for `2 ≤ M` and `0 < δ < 1`. -/
theorem hddSWLambda_pos {M : ℕ} (hM : 2 ≤ M) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    0 < hddSWLambda M δ := by
  rw [hddSWLambda_def]
  have hM1 : (0 : ℝ) < (M : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (M : ℝ) := Nat.ofNat_le_cast.mpr hM; linarith
  have h1m : 0 < 1 - δ := sub_pos.mpr hδ1
  exact div_pos (div_pos hδ0 hM1) h1m

/-- Rewriting `gmiHDDSWObjective W δ s` at $\epsilon = \delta$ in terms of
$\Lambda = \mathrm{hddSWLambda}\; M\; \delta$ (Proposition 1 proof, unnumbered display,
lines 312–316):
$$I_{\mathsf{HDD-SW}}^{\mathsf{gmi}}(s) = \log_2 M -
  (1 - \delta) \log_2 \left(1 + (M - 1)\Lambda^s\right) -
  \delta \log_2 \left(1 + (M - 1)^{-1}\Lambda^{-s}\right) - \delta \log_2 (M - 1).$$ -/
theorem gmiHDDSWObjective_self_eq_lambda (W : InformationTheory.DiscreteChannel X X)
    (hM : 2 ≤ Fintype.card X) (hδ0 : 0 < symbolErrorProb W) (hδ1 : symbolErrorProb W < 1)
    (s : ℝ) :
    let M : ℝ := (Fintype.card X : ℝ)
    let δ : ℝ := symbolErrorProb W
    let Λ : ℝ := hddSWLambda (Fintype.card X) δ
    gmiHDDSWObjective W δ s =
      Real.logb 2 M - (1 - δ) * Real.logb 2 (1 + (M - 1) * Λ ^ s) -
        δ * Real.logb 2 (1 + (M - 1)⁻¹ * Λ ^ (-s)) - δ * Real.logb 2 (M - 1) := by
  have _ : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  intro M δ Λ
  have hM_pos : 0 < M := Nat.cast_pos.mpr (by omega)
  have hM1_pos : 0 < M - 1 := by
    have : (2 : ℝ) ≤ M := Nat.ofNat_le_cast.mpr hM; linarith
  have h1m_pos : 0 < 1 - δ := sub_pos.mpr hδ1
  have hΛ_pos : 0 < Λ := hddSWLambda_pos hM hδ0 hδ1
  have ha_pos : 0 < (1 - δ) ^ s := Real.rpow_pos_of_pos h1m_pos s
  have hb_pos : 0 < (δ / (M - 1)) ^ s := Real.rpow_pos_of_pos (div_pos hδ0 hM1_pos) s
  have hD_pos : 0 < (1 - δ) ^ s + (M - 1) * (δ / (M - 1)) ^ s := by positivity
  have hΛs : Λ ^ s = (δ / (M - 1)) ^ s / (1 - δ) ^ s := by
    dsimp only [Λ, hddSWLambda]
    exact Real.div_rpow (div_nonneg hδ0.le hM1_pos.le) h1m_pos.le s
  have hΛns : Λ ^ (-s) = (1 - δ) ^ s / (δ / (M - 1)) ^ s := by
    rw [Real.rpow_neg hΛ_pos.le, hΛs, inv_div]
  have h1 : Real.logb 2 (M * (1 - δ) ^ s / ((1 - δ) ^ s + (M - 1) * (δ / (M - 1)) ^ s)) =
      Real.logb 2 M - Real.logb 2 (1 + (M - 1) * Λ ^ s) := by
    have hquot : M * (1 - δ) ^ s / ((1 - δ) ^ s + (M - 1) * (δ / (M - 1)) ^ s) =
        M / (1 + (M - 1) * Λ ^ s) := by
      rw [hΛs]; field_simp [ha_pos.ne', hD_pos.ne']
    have hden1 : 0 < 1 + (M - 1) * Λ ^ s := by
      have : 0 < Λ ^ s := Real.rpow_pos_of_pos hΛ_pos s; positivity
    rw [hquot, Real.logb_div hM_pos.ne' hden1.ne']
  have h2 : Real.logb 2 (M * (δ / (M - 1)) ^ s / ((1 - δ) ^ s + (M - 1) * (δ / (M - 1)) ^ s)) =
      Real.logb 2 M - Real.logb 2 (1 + (M - 1)⁻¹ * Λ ^ (-s)) - Real.logb 2 (M - 1) := by
    have hquot : M * (δ / (M - 1)) ^ s / ((1 - δ) ^ s + (M - 1) * (δ / (M - 1)) ^ s) =
        M / ((M - 1) * (1 + (M - 1)⁻¹ * Λ ^ (-s))) := by
      rw [hΛns]; field_simp [hb_pos.ne', hD_pos.ne', hM1_pos.ne']; ring
    have hden2 : 0 < 1 + (M - 1)⁻¹ * Λ ^ (-s) := by
      have : 0 < Λ ^ (-s) := Real.rpow_pos_of_pos hΛ_pos (-s); positivity
    rw [hquot, Real.logb_div hM_pos.ne' (mul_pos hM1_pos hden2).ne',
      Real.logb_mul hM1_pos.ne' hden2.ne']
    ring
  rw [gmiHDDSWObjective_eq_two_term W δ s]
  change (1 - δ) * Real.logb 2 (M * (1 - δ) ^ s / ((1 - δ) ^ s + (M - 1) * (δ / (M - 1)) ^ s)) +
      δ * Real.logb 2 (M * (δ / (M - 1)) ^ s / ((1 - δ) ^ s + (M - 1) * (δ / (M - 1)) ^ s)) = _
  rw [h1, h2]
  ring

/-- Evaluating `gmiHDDSWObjective W δ s` at $\epsilon = \delta$ and $s = 1$ yields the closed-form
GMI expression $\log_2 M - h_{\mathrm{b}}(\delta) - \delta \log_2 (M - 1)$ (Proposition 1 proof,
line 317). -/
theorem gmiHDDSWObjective_self_one (W : InformationTheory.DiscreteChannel X X)
    (hM : 2 ≤ Fintype.card X) (hδ0 : 0 < symbolErrorProb W) (hδ1 : symbolErrorProb W < 1) :
    gmiHDDSWObjective W (symbolErrorProb W) 1 =
      gmiHDDSWClosedForm (Fintype.card X) (symbolErrorProb W) := by
  have _ : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  set M : ℝ := (Fintype.card X : ℝ)
  set δ : ℝ := symbolErrorProb W
  obtain ⟨hM_pos, hM1_pos⟩ : 0 < M ∧ 0 < M - 1 := card_pos_and_sub_one_pos hM
  have h1m_pos : 0 < 1 - δ := sub_pos.mpr hδ1
  rw [gmiHDDSWObjective_eq_two_term W δ 1]
  change (1 - δ) * Real.logb 2 (M * (1 - δ) ^ (1 : ℝ) /
      ((1 - δ) ^ (1 : ℝ) + (M - 1) * (δ / (M - 1)) ^ (1 : ℝ))) +
    δ * Real.logb 2 (M * (δ / (M - 1)) ^ (1 : ℝ) /
      ((1 - δ) ^ (1 : ℝ) + (M - 1) * (δ / (M - 1)) ^ (1 : ℝ))) = _
  rw [Real.rpow_one, Real.rpow_one, mul_div_cancel₀ _ hM1_pos.ne', sub_add_cancel, div_one, div_one,
    Real.logb_mul hM_pos.ne' h1m_pos.ne',
    Real.logb_mul hM_pos.ne' (div_pos hδ0 hM1_pos).ne',
    Real.logb_div hδ0.ne' hM1_pos.ne',
    gmiHDDSWClosedForm_def, binaryEntropy2_eq_neg_mul_logb_sub]
  ring

/-- The derivative in $s$ of `gmiHDDSWObjective W (symbolErrorProb W) s` at $s = 1$ equals $0$
(Proposition 1 proof, line 317). -/
theorem hasDerivAt_gmiHDDSWObjective_self_one (W : InformationTheory.DiscreteChannel X X)
    (hM : 2 ≤ Fintype.card X) (hδ0 : 0 < symbolErrorProb W) (hδ1 : symbolErrorProb W < 1) :
    HasDerivAt (gmiHDDSWObjective W (symbolErrorProb W)) 0 1 := by
  have _ : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  set M : ℝ := (Fintype.card X : ℝ)
  set δ : ℝ := symbolErrorProb W
  obtain ⟨hM_pos, hM1_pos⟩ : 0 < M ∧ 0 < M - 1 := card_pos_and_sub_one_pos hM
  have h1m_pos : 0 < 1 - δ := sub_pos.mpr hδ1
  set b : ℝ := δ / (M - 1)
  have hb_pos : 0 < b := div_pos hδ0 hM1_pos
  let D : ℝ → ℝ := fun s ↦ (1 - δ) ^ s + (M - 1) * b ^ s
  have hD1 : D 1 = 1 := by
    dsimp [D, b]; rw [Real.rpow_one, Real.rpow_one, mul_div_cancel₀ _ hM1_pos.ne', sub_add_cancel]
  have hd_a : HasDerivAt (fun s : ℝ ↦ (1 - δ) ^ s) ((1 - δ) * Real.log (1 - δ)) 1 := by
    simpa [Real.rpow_one, mul_comm] using (hasDerivAt_id (1 : ℝ)).const_rpow h1m_pos
  have hd_b : HasDerivAt (fun s : ℝ ↦ b ^ s) (b * Real.log b) 1 := by
    simpa [Real.rpow_one, mul_comm] using (hasDerivAt_id (1 : ℝ)).const_rpow hb_pos
  have hd_D : HasDerivAt D ((1 - δ) * Real.log (1 - δ) + δ * Real.log b) 1 := by
    have h := hd_a.add (hd_b.const_mul (M - 1))
    have hmul : (M - 1) * (b * Real.log b) = δ * Real.log b := by
      dsimp [b]; rw [← mul_assoc, mul_div_cancel₀ _ hM1_pos.ne']
    rwa [hmul] at h
  have hd_logD : HasDerivAt (fun s : ℝ ↦ Real.log (D s))
      ((1 - δ) * Real.log (1 - δ) + δ * Real.log b) 1 := by
    simpa [hD1, div_one] using hd_D.log (by rw [hD1]; exact one_ne_zero)
  have hfn : gmiHDDSWObjective W δ = fun s : ℝ ↦
      Real.logb 2 M +
        (s * ((1 - δ) * Real.log (1 - δ) + δ * Real.log b) - Real.log (D s)) / Real.log 2 := by
    ext s
    have ha_s : 0 < (1 - δ) ^ s := Real.rpow_pos_of_pos h1m_pos s
    have hb_s : 0 < b ^ s := Real.rpow_pos_of_pos hb_pos s
    have hD_s : 0 < D s := by dsimp [D]; positivity
    rw [gmiHDDSWObjective_eq_two_term W δ s]
    dsimp only [Real.logb]
    rw [Real.log_div (mul_pos hM_pos ha_s).ne' hD_s.ne',
      Real.log_div (mul_pos hM_pos hb_s).ne' hD_s.ne',
      Real.log_mul hM_pos.ne' ha_s.ne', Real.log_mul hM_pos.ne' hb_s.ne',
      Real.log_rpow h1m_pos, Real.log_rpow hb_pos]
    dsimp [D, b]
    ring
  rw [hfn]
  have hd_lin : HasDerivAt (fun s : ℝ ↦ s * ((1 - δ) * Real.log (1 - δ) + δ * Real.log b))
      ((1 - δ) * Real.log (1 - δ) + δ * Real.log b) 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).mul_const ((1 - δ) * Real.log (1 - δ) + δ * Real.log b)
  have hd_sub := (hd_lin.sub hd_logD).div_const (Real.log 2)
  rw [sub_self, zero_div] at hd_sub
  exact hd_sub.const_add (Real.logb 2 M)

private lemma mul_log_sub_mul_log_ge_sub {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) :
    p - q ≤ p * Real.log p - p * Real.log q := by
  rcases eq_or_lt_of_le hp with rfl | hp_pos
  · simp [hq.le]
  · have hlog := Real.log_le_sub_one_of_pos (div_pos hq hp_pos)
    have hmul := mul_le_mul_of_nonneg_left hlog hp_pos.le
    rw [Real.log_div hq.ne' hp_pos.ne'] at hmul
    have hrhs : p * (q / p - 1) = q - p := by
      field_simp [hp_pos.ne']
    linarith

/-- For every `s : ℝ` and `0 < ε < 1` (with `2 ≤ Fintype.card X`), `gmiHDDSWObjective W ε s` is
bounded above by `gmiHDDSWClosedForm (Fintype.card X) (symbolErrorProb W)`. -/
theorem gmiHDDSWObjective_le_closedForm (W : InformationTheory.DiscreteChannel X X)
    (hM : 2 ≤ Fintype.card X) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (s : ℝ) :
    gmiHDDSWObjective W ε s ≤
      gmiHDDSWClosedForm (Fintype.card X) (symbolErrorProb W) := by
  have _ : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  set M : ℝ := (Fintype.card X : ℝ)
  set δ : ℝ := symbolErrorProb W
  have hδ0 : 0 ≤ δ := symbolErrorProb_nonneg W
  have hδ1 : 0 ≤ 1 - δ := sub_nonneg.mpr (symbolErrorProb_le_one W)
  obtain ⟨hM_pos, hM1_pos⟩ : 0 < M ∧ 0 < M - 1 := card_pos_and_sub_one_pos hM
  have ha_pos : 0 < (1 - ε) ^ s := Real.rpow_pos_of_pos (sub_pos.mpr hε1) s
  have hb_pos : 0 < (ε / (M - 1)) ^ s := Real.rpow_pos_of_pos (div_pos hε0 hM1_pos) s
  set D : ℝ := (1 - ε) ^ s + (M - 1) * (ε / (M - 1)) ^ s
  have hD_pos : 0 < D := by dsimp [D]; positivity
  set q₀ : ℝ := (1 - ε) ^ s / D
  set q₁ : ℝ := (M - 1) * (ε / (M - 1)) ^ s / D
  have hq₀_pos : 0 < q₀ := div_pos ha_pos hD_pos
  have hq₁_pos : 0 < q₁ := div_pos (mul_pos hM1_pos hb_pos) hD_pos
  have hq_sum : q₀ + q₁ = 1 := by
    dsimp [q₀, q₁, D]; rw [← add_div, div_self hD_pos.ne']
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hkl0 := mul_log_sub_mul_log_ge_sub hδ1 hq₀_pos
  have hkl1 := mul_log_sub_mul_log_ge_sub hδ0 hq₁_pos
  have hkl_sum : 0 ≤ ((1 - δ) * Real.log (1 - δ) - (1 - δ) * Real.log q₀) +
      (δ * Real.log δ - δ * Real.log q₁) := by
    linarith
  have hdiff :
      gmiHDDSWClosedForm (Fintype.card X) δ - gmiHDDSWObjective W ε s =
        (((1 - δ) * Real.log (1 - δ) - (1 - δ) * Real.log q₀) +
          (δ * Real.log δ - δ * Real.log q₁)) / Real.log 2 := by
    rw [gmiHDDSWClosedForm_def, binaryEntropy2_eq_neg_mul_logb_sub,
      gmiHDDSWObjective_eq_two_term W ε s]
    have hlog_q0 : Real.logb 2 (M * (1 - ε) ^ s / D) =
        Real.logb 2 M + Real.log q₀ / Real.log 2 := by
      rw [mul_div_assoc, Real.logb_mul hM_pos.ne' hq₀_pos.ne']
      rfl
    have hlog_q1 : Real.logb 2 (M * (ε / (M - 1)) ^ s / D) =
        Real.logb 2 M + Real.log q₁ / Real.log 2 - Real.logb 2 (M - 1) := by
      have hrew : M * (ε / (M - 1)) ^ s / D = M * (q₁ / (M - 1)) := by
        dsimp [q₁]; field_simp [hM1_pos.ne', hD_pos.ne']
      rw [hrew, Real.logb_mul hM_pos.ne' (div_pos hq₁_pos hM1_pos).ne',
        Real.logb_div hq₁_pos.ne' hM1_pos.ne']
      dsimp [Real.logb]; ring
    change (Real.logb 2 M - (-δ * Real.logb 2 δ - (1 - δ) * Real.logb 2 (1 - δ)) -
        δ * Real.logb 2 (M - 1)) -
      ((1 - δ) * Real.logb 2 (M * (1 - ε) ^ s / D) +
        δ * Real.logb 2 (M * (ε / (M - 1)) ^ s / D)) = _
    rw [hlog_q0, hlog_q1]
    dsimp [Real.logb]
    ring
  linarith [div_nonneg hkl_sum hlog2_pos.le]

/-- At $\epsilon = \delta \in (0, 1)$, `gmiHDDSWClosedForm (Fintype.card X) δ` is the maximum value
of `gmiHDDSWObjective W δ s` over $s \in (0, \infty)$, attained at $s = 1$. -/
theorem isGreatest_gmiHDDSWObjective_self (W : InformationTheory.DiscreteChannel X X)
    (hM : 2 ≤ Fintype.card X) (hδ0 : 0 < symbolErrorProb W) (hδ1 : symbolErrorProb W < 1) :
    IsGreatest (gmiHDDSWObjective W (symbolErrorProb W) '' Set.Ioi (0 : ℝ))
      (gmiHDDSWClosedForm (Fintype.card X) (symbolErrorProb W)) := by
  refine ⟨⟨1, Set.mem_Ioi.mpr zero_lt_one, gmiHDDSWObjective_self_one W hM hδ0 hδ1⟩, ?_⟩
  rintro _ ⟨s, _, rfl⟩
  exact gmiHDDSWObjective_le_closedForm W hM hδ0 hδ1 s

/-- **Proposition 1 at $\epsilon = \delta$**: when the metric parameter is chosen as
$\epsilon = \delta = \Pr\{\hat{X} \neq X\} \in (0, 1)$, the symbol-wise HDD GMI equals
$\log_2 M - h_{\mathrm{b}}(\delta) - \delta \log_2 (M - 1)$. -/
theorem gmiHDDSW_self_eq_closedForm (W : InformationTheory.DiscreteChannel X X)
    (hM : 2 ≤ Fintype.card X) (hδ0 : 0 < symbolErrorProb W) (hδ1 : symbolErrorProb W < 1) :
    gmiHDDSW W (symbolErrorProb W) =
      gmiHDDSWClosedForm (Fintype.card X) (symbolErrorProb W) :=
  (isGreatest_gmiHDDSWObjective_self W hM hδ0 hδ1).csSup_eq

/-- **Proposition 1 for arbitrary $\epsilon \in (0, (M - 1) / M)$** (Section III-C, Proposition 1,
Equation (4)): for any metric parameter $\epsilon \in (0, (M - 1) / M)$ and any
symbol error probability $\delta = \Pr\{\hat{X} \neq X\} \in (0, (M - 1) / M)$, the symbol-wise
hard decision decoding GMI is independent of $\epsilon$ and equals
$$I_{\mathsf{HDD-SW}}^{\mathsf{gmi}} = \log_2 M - h_{\mathrm{b}}(\delta) -
  \delta \log_2 (M - 1).$$ -/
theorem gmiHDDSW_eq_closedForm (W : InformationTheory.DiscreteChannel X X)
    (hM : 2 ≤ Fintype.card X) {ε : ℝ} (hε0 : 0 < ε)
    (hεM : ε < ((Fintype.card X : ℝ) - 1) / (Fintype.card X : ℝ))
    (hδ0 : 0 < symbolErrorProb W)
    (hδM : symbolErrorProb W < ((Fintype.card X : ℝ) - 1) / (Fintype.card X : ℝ)) :
    gmiHDDSW W ε = gmiHDDSWClosedForm (Fintype.card X) (symbolErrorProb W) := by
  have _ : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  set M : ℝ := (Fintype.card X : ℝ)
  set δ : ℝ := symbolErrorProb W
  have hM_pos : 0 < M := Nat.cast_pos.mpr (by omega)
  have hM1_pos : 0 < M - 1 := by
    have : (2 : ℝ) ≤ M := Nat.ofNat_le_cast.mpr hM; linarith
  have hMM_lt : (M - 1) / M < 1 := (div_lt_one hM_pos).mpr (by linarith)
  have hε1 : ε < 1 := hεM.trans hMM_lt
  have hδ1 : δ < 1 := hδM.trans hMM_lt
  have h1mε_pos : 0 < 1 - ε := sub_pos.mpr hε1
  have h1mδ_pos : 0 < 1 - δ := sub_pos.mpr hδ1
  set rε : ℝ := ε / ((1 - ε) * (M - 1))
  set rδ : ℝ := δ / ((1 - δ) * (M - 1))
  have hrε_pos : 0 < rε := div_pos hε0 (mul_pos h1mε_pos hM1_pos)
  have hrδ_pos : 0 < rδ := div_pos hδ0 (mul_pos h1mδ_pos hM1_pos)
  have hrε_lt : rε < 1 := (hddSWRatio_lt_one_iff hM hε1).mpr hεM
  have hrδ_lt : rδ < 1 := (hddSWRatio_lt_one_iff hM hδ1).mpr hδM
  have hlog_rε : Real.log rε < 0 := Real.log_neg hrε_pos hrε_lt
  have hlog_rδ : Real.log rδ < 0 := Real.log_neg hrδ_pos hrδ_lt
  set sStar : ℝ := Real.log rδ / Real.log rε
  have hsStar_pos : 0 < sStar := div_pos_of_neg_of_neg hlog_rδ hlog_rε
  have hrε_sStar : rε ^ sStar = rδ := by
    dsimp [sStar]
    rw [Real.rpow_def_of_pos hrε_pos, mul_div_cancel₀ _ hlog_rε.ne, Real.exp_log hrδ_pos]
  have hatt : gmiHDDSWObjective W ε sStar = gmiHDDSWClosedForm (Fintype.card X) δ := by
    have ha_pos : 0 < (1 - ε) ^ sStar := Real.rpow_pos_of_pos h1mε_pos sStar
    have hb_pos : 0 < (ε / (M - 1)) ^ sStar := Real.rpow_pos_of_pos (div_pos hε0 hM1_pos) sStar
    have hratio : (ε / (M - 1)) ^ sStar / (1 - ε) ^ sStar = rδ := by
      rw [← Real.div_rpow (div_nonneg hε0.le hM1_pos.le) h1mε_pos.le, div_div, mul_comm (M - 1),
        ← hrε_sStar]
    have hba : (ε / (M - 1)) ^ sStar = rδ * (1 - ε) ^ sStar :=
      (div_eq_iff ha_pos.ne').mp hratio
    have hD_eq : (1 - ε) ^ sStar + (M - 1) * (ε / (M - 1)) ^ sStar =
        (1 - ε) ^ sStar / (1 - δ) := by
      rw [hba]; dsimp [rδ]; field_simp [h1mδ_pos.ne', hM1_pos.ne']; ring
    have h1 : M * (1 - ε) ^ sStar / ((1 - ε) ^ sStar + (M - 1) * (ε / (M - 1)) ^ sStar) =
        M * (1 - δ) := by
      rw [hD_eq]; field_simp [ha_pos.ne', h1mδ_pos.ne']
    have h2 : M * (ε / (M - 1)) ^ sStar / ((1 - ε) ^ sStar + (M - 1) * (ε / (M - 1)) ^ sStar) =
        M * (δ / (M - 1)) := by
      rw [hD_eq, hba]; dsimp [rδ]
      field_simp [ha_pos.ne', h1mδ_pos.ne', hM1_pos.ne']
    rw [gmiHDDSWObjective_eq_two_term W ε sStar]
    change (1 - δ) * Real.logb 2
        (M * (1 - ε) ^ sStar / ((1 - ε) ^ sStar + (M - 1) * (ε / (M - 1)) ^ sStar)) +
      δ * Real.logb 2
        (M * (ε / (M - 1)) ^ sStar / ((1 - ε) ^ sStar + (M - 1) * (ε / (M - 1)) ^ sStar)) = _
    rw [h1, h2, Real.logb_mul hM_pos.ne' h1mδ_pos.ne',
      Real.logb_mul hM_pos.ne' (div_pos hδ0 hM1_pos).ne',
      Real.logb_div hδ0.ne' hM1_pos.ne',
      gmiHDDSWClosedForm_def, binaryEntropy2_eq_neg_mul_logb_sub]
    ring
  have hGreat : IsGreatest (gmiHDDSWObjective W ε '' Set.Ioi (0 : ℝ))
      (gmiHDDSWClosedForm (Fintype.card X) δ) :=
    ⟨⟨sStar, Set.mem_Ioi.mpr hsStar_pos, hatt⟩,
      by rintro _ ⟨s, _, rfl⟩; exact gmiHDDSWObjective_le_closedForm W hM hε0 hε1 s⟩
  exact hGreat.csSup_eq

/-- **Fano / mismatched-decoding bound comparing symbol-wise HDD and HdChaD**: for every discrete
channel `W : InformationTheory.DiscreteChannel X X`, `2 ≤ Fintype.card X`, `0 < ε < 1`, and `s : ℝ`,
$$I_{\mathsf{HDD-SW}}^{\mathsf{gmi}}(W, \epsilon, s) \le I_{\mathsf{HdChaD-SW}}(W).$$ -/
theorem gmiHDDSWObjective_le_airHdChaDSW [Nonempty X] (W : InformationTheory.DiscreteChannel X X)
    (hM : 2 ≤ Fintype.card X) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (s : ℝ) :
    gmiHDDSWObjective W ε s ≤ airHdChaDSW W := by
  set M : ℝ := (Fintype.card X : ℝ)
  have hM_pos : 0 < M := Nat.cast_pos.mpr (by omega)
  have hM1_pos : 0 < M - 1 := by
    have : (2 : ℝ) ≤ M := Nat.ofNat_le_cast.mpr hM; linarith
  have h1m_pos : 0 < 1 - ε := sub_pos.mpr hε1
  have ha_pos : 0 < (1 - ε) ^ s := Real.rpow_pos_of_pos h1m_pos s
  have hb_pos : 0 < (ε / (M - 1)) ^ s := Real.rpow_pos_of_pos (div_pos hε0 hM1_pos) s
  set D : ℝ := (1 - ε) ^ s + (M - 1) * (ε / (M - 1)) ^ s
  have hD_pos : 0 < D := by dsimp [D]; positivity
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [← sub_nonneg, airHdChaDSW_eq_expectation, gmiHDDSWObjective_eq_mul_card,
    Finset.sum_comm (f := fun x xHat ↦
      (W x xHat).toReal * Real.logb 2 ((W x xHat).toReal / (M⁻¹ * ∑ x' : X, (W x' xHat).toReal))),
    ← mul_sub, ← Finset.sum_sub_distrib]
  refine mul_nonneg (inv_nonneg.mpr hM_pos.le) (Finset.sum_nonneg fun xHat _ ↦ ?_)
  rw [← Finset.sum_sub_distrib]
  set S : ℝ := ∑ x' : X, (W x' xHat).toReal
  by_cases hS : S = 0
  · have hzero : ∀ x : X, (W x xHat).toReal = 0 := fun x ↦
      le_antisymm
        ((Finset.single_le_sum (f := fun x' : X ↦ (W x' xHat).toReal)
          (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ x)).trans hS.le)
        ENNReal.toReal_nonneg
    simp [hzero]
  · have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
    have hS_pos : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm hS)
    let q : X → ℝ := fun x ↦ S * (hddSWMetric (Fintype.card X) ε xHat x) ^ s / D
    have hq_pos : ∀ x : X, 0 < q x := fun x ↦
      div_pos (mul_pos hS_pos (Real.rpow_pos_of_pos (hddSWMetric_pos hM hε0 hε1 xHat x) s)) hD_pos
    have hq_sum : (∑ x : X, q x) = S := by
      dsimp [q]
      rw [← Finset.sum_div, ← Finset.mul_sum, sum_hddSWMetric_rpow]
      exact mul_div_cancel_right₀ S hD_pos.ne'
    have hterm : ∀ x : X,
        (W x xHat).toReal * Real.logb 2 ((W x xHat).toReal / (M⁻¹ * S)) -
          (W x xHat).toReal *
            Real.logb 2 (M * (hddSWMetric (Fintype.card X) ε xHat x) ^ s /
              ∑ x' : X, (hddSWMetric (Fintype.card X) ε xHat x') ^ s) =
          ((W x xHat).toReal * Real.log (W x xHat).toReal -
            (W x xHat).toReal * Real.log (q x)) / Real.log 2 := fun x ↦ by
      rw [sum_hddSWMetric_rpow]
      change (W x xHat).toReal * Real.logb 2 ((W x xHat).toReal / (M⁻¹ * S)) -
          (W x xHat).toReal * Real.logb 2 (M * (hddSWMetric (Fintype.card X) ε xHat x) ^ s / D) =
        ((W x xHat).toReal * Real.log (W x xHat).toReal -
          (W x xHat).toReal * Real.log (q x)) / Real.log 2
      rcases eq_or_lt_of_le (ENNReal.toReal_nonneg : 0 ≤ (W x xHat).toReal) with hw0 | hw_pos
      · simp [← hw0]
      · have hq_s : 0 < (hddSWMetric (Fintype.card X) ε xHat x) ^ s :=
          Real.rpow_pos_of_pos (hddSWMetric_pos hM hε0 hε1 xHat x) s
        dsimp [Real.logb, q]
        rw [Real.log_div hw_pos.ne' (mul_pos (inv_pos.mpr hM_pos) hS_pos).ne',
          Real.log_mul (inv_pos.mpr hM_pos).ne' hS_pos.ne', Real.log_inv,
          Real.log_div (mul_pos hM_pos hq_s).ne' hD_pos.ne',
          Real.log_mul hM_pos.ne' hq_s.ne',
          Real.log_div (mul_pos hS_pos hq_s).ne' hD_pos.ne',
          Real.log_mul hS_pos.ne' hq_s.ne']
        ring
    rw [Finset.sum_congr rfl fun x _ ↦ hterm x, ← Finset.sum_div]
    refine div_nonneg ?_ hlog2_pos.le
    calc (0 : ℝ) = S - ∑ x : X, q x := by rw [hq_sum, sub_self]
      _ = ∑ x : X, ((W x xHat).toReal - q x) := by rw [Finset.sum_sub_distrib]
      _ ≤ ∑ x : X, ((W x xHat).toReal * Real.log (W x xHat).toReal -
            (W x xHat).toReal * Real.log (q x)) :=
          Finset.sum_le_sum fun x _ ↦
            mul_log_sub_mul_log_ge_sub ENNReal.toReal_nonneg (hq_pos x)

omit [DecidableEq X] in
/-- **Fano lower bound on symbol-wise HdChaD AIR**: for every discrete channel
`W : InformationTheory.DiscreteChannel X X` with `2 ≤ Fintype.card X` satisfying Footnote 2's bound
$\delta \le (M - 1) / M$,
$$I_{\mathsf{HDD-SW}}^{\mathsf{gmi}} = \log_2 M - h_{\mathrm{b}}(\delta) - \delta \log_2 (M - 1)
  \le I_{\mathsf{HdChaD-SW}}(W).$$ -/
theorem gmiHDDSWClosedForm_le_airHdChaDSW [Nonempty X]
    (W : InformationTheory.DiscreteChannel X X) (hM : 2 ≤ Fintype.card X)
    (hδ : symbolErrorProb W ≤ ((Fintype.card X : ℝ) - 1) / (Fintype.card X : ℝ)) :
    gmiHDDSWClosedForm (Fintype.card X) (symbolErrorProb W) ≤ airHdChaDSW W := by
  classical
  have hM_pos : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hδ1 : symbolErrorProb W < 1 :=
    hδ.trans_lt ((div_lt_one hM_pos).mpr (by linarith))
  rcases eq_or_lt_of_le (symbolErrorProb_nonneg W) with hδ0 | hδ0
  · rw [← hδ0, gmiHDDSWClosedForm_zero]
    have hdiag_sum : (∑ x : X, (W x x).toReal) = (Fintype.card X : ℝ) := by
      have h := sum_diag_toReal_eq_card_mul_one_sub_symbolErrorProb W
      rw [← hδ0, sub_zero, mul_one] at h; exact h
    have hdiag_one : ∀ x : X, (W x x).toReal = 1 := by
      intro x
      by_contra hlt
      have hle_all : ∀ x' : X, (W x' x').toReal ≤ 1 := fun x' ↦
        ENNReal.toReal_mono ENNReal.one_ne_top ((W x').coe_le_one x')
      have hlt' : (W x x).toReal < 1 := lt_of_le_of_ne (hle_all x) hlt
      have hsum_lt : (∑ x' : X, (W x' x').toReal) < ∑ _x' : X, (1 : ℝ) :=
        Finset.sum_lt_sum (fun x' _ ↦ hle_all x') ⟨x, Finset.mem_univ x, hlt'⟩
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hsum_lt
      linarith
    have hoff_zero : ∀ (x xHat : X), xHat ≠ x → (W x xHat).toReal = 0 := by
      intro x xHat hne
      have h1 := PMF.sum_toReal_eq_one (W x)
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x), hdiag_one x] at h1
      have hsum0 : (∑ y ∈ Finset.univ.erase x, (W x y).toReal) = 0 := by linarith
      exact le_antisymm
        ((Finset.single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg)
          (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ xHat⟩)).trans hsum0.le)
        ENNReal.toReal_nonneg
    have hout_one : ∀ xHat : X, (∑ x' : X, (W x' xHat).toReal) = 1 := fun xHat ↦ by
      rw [Finset.sum_eq_single xHat]
      · exact hdiag_one xHat
      · intro x' _ hx'; exact hoff_zero x' xHat hx'.symm
      · intro hnot; exact absurd (Finset.mem_univ xHat) hnot
    rw [airHdChaDSW_eq_expectation]
    have hrow : ∀ x : X,
        (∑ xHat : X, (W x xHat).toReal *
          Real.logb 2 ((W x xHat).toReal /
            ((Fintype.card X : ℝ)⁻¹ * ∑ x' : X, (W x' xHat).toReal))) =
          Real.logb 2 (Fintype.card X : ℝ) := fun x ↦ by
      rw [Finset.sum_eq_single x]
      · rw [hdiag_one x, hout_one x, mul_one, one_mul, div_inv_eq_mul, one_mul]
      · intro xHat _ hne; rw [hoff_zero x xHat hne, zero_mul]
      · intro hnot; exact absurd (Finset.mem_univ x) hnot
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      inv_mul_cancel_left₀ hM_pos.ne', le_rfl]
  · rw [← gmiHDDSWObjective_self_one W hM hδ0 hδ1]
    exact gmiHDDSWObjective_le_airHdChaDSW W hM hδ0 hδ1 1

omit [DecidableEq X] in
/-- Unconditional Fano lower bound on the complex AWGN channel with maximum-likelihood hard
detection (`hardDecisionDMC constellation σ hσ`):
$$I_{\mathsf{HDD-SW}}^{\mathsf{gmi}}(\mathrm{hardDecisionDMC}) \le
  I_{\mathsf{HdChaD-SW}}(\mathrm{hardDecisionDMC}).$$ -/
theorem gmiHDDSWClosedForm_hardDecisionDMC_le_awgnAirHdChaDSW [Nonempty X]
    (constellation : X ↪ ℂ) (hM : 2 ≤ Fintype.card X) (σ : ℝ) (hσ : 0 < σ) :
    gmiHDDSWClosedForm (Fintype.card X)
      (symbolErrorProb (hardDecisionDMC constellation σ hσ)) ≤
      awgnAirHdChaDSW constellation σ hσ :=
  gmiHDDSWClosedForm_le_airHdChaDSW (hardDecisionDMC constellation σ hσ) hM
    (symbolErrorProb_hardDecisionDMC_le constellation σ hσ)

/-- On the $q$-ary symmetric channel `qarySymmetricChannel F p hp0 hp1 hq`, the uncoded symbol error
probability equals $p$. -/
@[simp, grind =]
theorem symbolErrorProb_qarySymmetricChannel {F : Type*} [Fintype F] [DecidableEq F]
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq : 2 ≤ Fintype.card F) :
    symbolErrorProb (qarySymmetricChannel F p hp0 hp1 hq) = p := by
  have _ : Nonempty F := Fintype.card_pos_iff.mp (by omega)
  have hcard : (Fintype.card F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [symbolErrorProb_def]
  simp_rw [toReal_qarySymmetricChannel_apply_self]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hcard, sub_sub_cancel]

/-- On the $q$-ary symmetric channel `qarySymmetricChannel F p hp0 hp1 hq`, symbol-wise HdChaD
mutual information coincides with the symbol-wise HDD GMI closed form
$\log_2 q - h_{\mathrm{b}}(p) - p \log_2 (q - 1)$. -/
theorem airHdChaDSW_qarySymmetricChannel {F : Type*} [Fintype F] [DecidableEq F] [Nonempty F]
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq : 2 ≤ Fintype.card F) :
    airHdChaDSW (qarySymmetricChannel F p hp0 hp1 hq) =
      gmiHDDSWClosedForm (Fintype.card F) p := by
  set q : ℝ := (Fintype.card F : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr (by omega)
  have hq1_pos : 0 < q - 1 := by
    have : (2 : ℝ) ≤ q := Nat.ofNat_le_cast.mpr hq; linarith
  have hq1_cast : ((Fintype.card F - 1 : ℕ) : ℝ) = q - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ Fintype.card F), Nat.cast_one]
  have hout : ∀ xHat : F,
      (∑ x' : F, (qarySymmetricChannel F p hp0 hp1 hq x' xHat).toReal) = 1 := fun xHat ↦ by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ xHat),
      toReal_qarySymmetricChannel_apply_self]
    have hcongr :
        (∑ x' ∈ Finset.univ.erase xHat,
          (qarySymmetricChannel F p hp0 hp1 hq x' xHat).toReal) =
          ∑ _x' ∈ Finset.univ.erase xHat, p / (q - 1) :=
      Finset.sum_congr rfl fun x' hx' ↦ by
        rw [toReal_qarySymmetricChannel_apply_ne F p hp0 hp1 hq (Finset.ne_of_mem_erase hx').symm,
          hq1_cast]
    rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ xHat),
      Finset.card_univ, nsmul_eq_mul, hq1_cast, mul_div_cancel₀ _ hq1_pos.ne', sub_add_cancel]
  rw [airHdChaDSW_eq_expectation]
  simp_rw [hout, mul_one, div_inv_eq_mul]
  have hrow : ∀ x : F,
      (∑ xHat : F,
        (qarySymmetricChannel F p hp0 hp1 hq x xHat).toReal *
          Real.logb 2 ((qarySymmetricChannel F p hp0 hp1 hq x xHat).toReal * q)) =
        gmiHDDSWClosedForm (Fintype.card F) p := fun x ↦ by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x),
      toReal_qarySymmetricChannel_apply_self]
    have hcongr :
        (∑ xHat ∈ Finset.univ.erase x,
          (qarySymmetricChannel F p hp0 hp1 hq x xHat).toReal *
            Real.logb 2 ((qarySymmetricChannel F p hp0 hp1 hq x xHat).toReal * q)) =
          ∑ _xHat ∈ Finset.univ.erase x,
            (p / (q - 1)) * Real.logb 2 ((p / (q - 1)) * q) :=
      Finset.sum_congr rfl fun xHat hxHat ↦ by
        rw [toReal_qarySymmetricChannel_apply_ne F p hp0 hp1 hq (Finset.ne_of_mem_erase hxHat),
          hq1_cast]
    rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ x),
      Finset.card_univ, nsmul_eq_mul, hq1_cast, ← mul_assoc,
      mul_div_cancel₀ _ hq1_pos.ne', gmiHDDSWClosedForm_def, binaryEntropy2_eq_neg_mul_logb_sub]
    dsimp only [q]
    rcases eq_or_lt_of_le hp0 with rfl | hp_pos
    · simp
    · rcases eq_or_lt_of_le hp1 with rfl | hp_lt1
      · rw [sub_self, zero_mul, zero_add, one_mul, one_mul, one_div,
          inv_mul_eq_div, Real.logb_div hq_pos.ne' hq1_pos.ne']
        simp
        rfl
      · have h1m_pos : 0 < 1 - p := sub_pos.mpr hp_lt1
        rw [Real.logb_mul h1m_pos.ne' hq_pos.ne',
          Real.logb_mul (div_pos hp_pos hq1_pos).ne' hq_pos.ne',
          Real.logb_div hp_pos.ne' hq1_pos.ne']
        ring
  rw [Finset.sum_congr rfl fun x _ ↦ hrow x, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    inv_mul_cancel_left₀ hq_pos.ne']

section
open PaperLib

/-- At $s = 1$, the symbol-wise HDD GMI objective `gmiHDDSWObjective W ε 1` coincides with
`InformationTheory.mismatchedMutualInfo` under uniform input `PMF.uniformFintype X` when the
auxiliary mismatched channel is the $M$-ary symmetric channel `qarySymmetricChannel X ε`. -/
theorem gmiHDDSWObjective_one_eq_mismatchedMutualInfo [Nonempty X]
    (W : InformationTheory.DiscreteChannel X X) (hM : 2 ≤ Fintype.card X)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    gmiHDDSWObjective W ε 1 =
      InformationTheory.mismatchedMutualInfo (PMF.uniformFintype X) W
        (qarySymmetricChannel X ε hε0.le hε1.le hM) := by
  let W_hat := qarySymmetricChannel X ε hε0.le hε1.le hM
  set M : ℝ := (Fintype.card X : ℝ)
  obtain ⟨hM_pos, hM1_pos⟩ : 0 < M ∧ 0 < M - 1 := card_pos_and_sub_one_pos hM
  have hM1_cast : ((Fintype.card X - 1 : ℕ) : ℝ) = M - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ Fintype.card X), Nat.cast_one]
  have hunif : ∀ x : X, (PMF.uniformFintype X x).toReal = M⁻¹ := fun x ↦ by
    rw [PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  have hmetric_eq : ∀ xHat x : X,
      (W_hat x xHat).toReal = hddSWMetric (Fintype.card X) ε xHat x := fun xHat x ↦ by
    by_cases hx : xHat = x
    · subst hx
      rw [toReal_qarySymmetricChannel_apply_self, hddSWMetric_self]
    · rw [toReal_qarySymmetricChannel_apply_ne X ε hε0.le hε1.le hM hx, hM1_cast,
        hddSWMetric_ne _ _ hx]
  have hsum_metric : ∀ xHat : X,
      (∑ x' : X, (hddSWMetric (Fintype.card X) ε xHat x') ^ (1 : ℝ)) = 1 := fun xHat ↦ by
    rw [sum_hddSWMetric_rpow, Real.rpow_one, Real.rpow_one, mul_div_cancel₀ _ hM1_pos.ne',
      sub_add_cancel]
  have hout : ∀ xHat : X,
      (InformationTheory.channelOutputPMF (PMF.uniformFintype X) W_hat xHat).toReal = M⁻¹ := by
    intro xHat
    rw [InformationTheory.toReal_channelOutputPMF_apply]
    simp_rw [hunif, ← Finset.mul_sum, hmetric_eq]
    have hsum1 := hsum_metric xHat
    simp_rw [Real.rpow_one] at hsum1
    rw [hsum1, mul_one]
  rw [gmiHDDSWObjective_def, InformationTheory.mismatchedMutualInfo_def, Finset.sum_comm,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun xHat _ ↦ ?_
  rw [hunif x, hout xHat, ← hmetric_eq xHat x, hsum_metric xHat, mul_one, Real.rpow_one, mul_assoc]

end

end GMIAndProposition1

end Papers.arxiv_1705_07011
