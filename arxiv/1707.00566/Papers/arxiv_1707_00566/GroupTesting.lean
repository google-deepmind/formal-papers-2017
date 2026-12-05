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

public import Papers.arxiv_1707_00566.SignalModel
public import Papers.arxiv_1707_00566.UtilityFramework
public import Papers.arxiv_1707_00566.SubmodularMatching
public import TauCeti.Probability.Distributions.PoissonBinomial.Cdf
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.Probability.Distributions.Bernoulli
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Group Testing, Conditional Independence, and Pairwise Test Design

This module formalizes the group-testing hypothesis test, conditional error probabilities,
four-cycle-free conditional independence and Poisson-binomial majority-vote error laws,
Poisson-binomial stochastic monotonicity, pairwise (`L = 2`) optimal test weights, SNR
monotonicity, utility nonnegativity, and the connection to submodular matching from Ferrari and
Scaglione (*An Active Sequential Xampling Detector for Spectrum Sensing*, `arXiv:1707.00566v2`,
Section 4.2 and Section 4.2.1).

## Main declarations

* `gtThetaNull`, `gtThetaMin`, `thetaParam_eq_gtThetaNull_of_null`, `gtThetaMin_le_thetaParam`,
  `gtThetaNull_lt_gtThetaMin`, `alphaDI_groupGLRT_eq`, `betaDI_groupGLRT_eq`,
  `probReal_energySample_glrt_null`, `probReal_energySample_glrt_alt`: group-testing null and
  worst-case alternative variance bounds and GLRT probability formulas.
* `piZero`, `piOne`, `piZero_mem_unitInterval`, `piOne_mem_unitInterval`,
  `alphaDI_antitone_gamma`, `betaMaxDI_monotone_gamma`, `piZero_monotone_alpha`,
  `piZero_antitone_beta`, `piOne_antitone_beta`: single-test conditional detection probabilities
  and monotonicity in the test threshold.
* `HasNoFourCycles`, `testsOf`, `pairwiseDisjoint_erase_of_hasNoFourCycles`,
  `iIndepFun_testsOf_cond_of_hasNoFourCycles`, `iIndepFun_testsOf_cond_of_global`,
  `probReal_all_false_erase_cond`, `cond_probReal_indicator_eq_piZero`, `hasLaw_sum_testsOf_cond`:
  conditional independence of tests covering a resource under the 4-cycle-free condition and
  Poisson-binomial law of the positive-test count.
* `alphaGT`, `betaGT`, `probReal_majorityVote_falseAlarm_eq_alphaGT`,
  `probReal_majorityVote_miss_eq_betaGT`, `poissonBinomialMeasure_real_Iic_antitone`,
  `alphaGT_monotone_in_pi`, `betaGT_antitone_in_pi`: majority-vote false-alarm and missed-detection
  probabilities and stochastic monotonicity in trial probabilities.
* `pairThetaRatio_le_equalWeights`, `pairThetaRatio_eq_iff`, `alphaDI_antitone_tau_on_glrt`,
  `alphaDI_pair_equalWeights_le`: optimality of equal mixing weights `b_i = b_j` for pairwise tests
  and monotonicity of the false-alarm probability in the SNR ratio `τ`.
* `thresholdGammaPair`, `unitUtilityGT`, `pairUnitUtility`,
  `thresholdGammaPair_mem_Ioo_of_assumption1`, `thresholdGammaPair_lt_inv_mul_exp`,
  `unitUtilityGT_eq_factored`, `unitUtilityGT_le_pairUnitUtility`, `unitUtilityGT_nonneg`:
  pairwise threshold, factored expected utility, threshold optimality, and nonnegativity under
  the spectrum sensing no-sensing-no-utility condition.
* `testUtilityFromParams`, `pairwiseAndSingletonTests`, `testUtilityFromParams_nonneg`,
  `isSubmodular_penalizedGtUtility_fromParams`, `exists_penalty_equiv_fromParams`,
  `gtGreedy_approximation_factor_fromParams`, `nonvacuity_gt_pairwise_instance`: bridge from the
  constructed pairwise+DI test utilities to `SubmodularMatching` and a joint non-vacuity witness.
* `erratum_eq737_unclamped`: counterexample showing that the unclamped group-testing false-alarm
  expression exceeds `1` on valid parameters.

## Source correspondence

From `Active_Sequential_Sampling_DOUBLE.tex` (`arXiv:1707.00566v2`):

* Section 4.2 (Eqs. (30)–(37)): `gtThetaNull`, `gtThetaMin`,
  `gtThetaMin_le_thetaParam`, `alphaDI_groupGLRT_eq`, `betaDI_groupGLRT_eq`, `piZero`, `piOne`,
  `HasNoFourCycles`, `testsOf`, `pairwiseDisjoint_erase_of_hasNoFourCycles`,
  `iIndepFun_testsOf_cond_of_hasNoFourCycles`, `hasLaw_sum_testsOf_cond`, `alphaGT`, `betaGT`,
  `poissonBinomialMeasure_real_Iic_antitone`, `alphaGT_monotone_in_pi`, `betaGT_antitone_in_pi`.
* Section 4.2.1 (Eqs. (38)–(39)):
  `pairThetaRatio_le_equalWeights`, `pairThetaRatio_eq_iff`, `alphaDI_antitone_tau_on_glrt`,
  `alphaDI_pair_equalWeights_le`, `thresholdGammaPair`, `unitUtilityGT`, `pairUnitUtility`,
  `thresholdGammaPair_mem_Ioo_of_assumption1`, `unitUtilityGT_eq_factored`,
  `unitUtilityGT_le_pairUnitUtility`, `unitUtilityGT_nonneg`, `testUtilityFromParams`,
  `isSubmodular_penalizedGtUtility_fromParams`, `exists_penalty_equiv_fromParams`,
  `gtGreedy_approximation_factor_fromParams`.

## Formalization notes

* Section 4.2 (Eqs. (32)–(33)) writes the group-testing false-alarm formula without `[0, 1]`
  clamping, unlike the direct inspection formula in Section 4.1. Whenever
  `γ_k * (θ_min / θ_0) < 1` (which occurs under the standing assumptions and GLRT regime bound),
  the unclamped expression exceeds `1` and the subsequent miss-probability formula becomes negative
  (`erratum_eq737_unclamped`).
* Equivalence between the composite exponential GLRT and the closed-form energy threshold requires
  `γ ≤ τ⁻¹ * exp (τ - 1)` (automatic in spectrum sensing mode under Assumption 1 via
  `thresholdGammaPair_lt_inv_mul_exp`, and carried explicitly in `alphaDI_groupGLRT_eq`,
  `betaDI_groupGLRT_eq`, `probReal_energySample_glrt_null`, and `probReal_energySample_glrt_alt`).
-/

@[expose] public section

namespace Papers.arxiv_1707_00566

open MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal unitInterval

noncomputable section

/-! ### 1. Group Hypothesis Testing, GLRT Probabilities, and Single-Test Conditional Rates -/

section GroupGLRT

/-- Null-hypothesis variance parameter `θ₀(b) = ∑ i, b i * n i` when no active band in the
group test is occupied. -/
def gtThetaNull {ι : Type*} [Fintype ι] (b n : ι → ℝ) : ℝ := ∑ i, b i * n i

/-- Definitional formula for `gtThetaNull`. -/
theorem gtThetaNull_def {ι : Type*} [Fintype ι] (b n : ι → ℝ) :
    gtThetaNull b n = ∑ i, b i * n i := rfl

/-- Evaluation lemma for `gtThetaNull`. -/
@[simp, grind =] theorem gtThetaNull_apply {ι : Type*} [Fintype ι] (b n : ι → ℝ) :
    gtThetaNull b n = ∑ i, b i * n i := rfl

/-- Strict positivity of `gtThetaNull b n` when weights and noise powers are nonnegative and
strictly positive on a nonempty active set. -/
theorem gtThetaNull_pos {ι : Type*} [Fintype ι] {active : Finset ι} (hact : active.Nonempty)
    {b n : ι → ℝ} (hb_nonneg : ∀ i, 0 ≤ b i) (hn_nonneg : ∀ i, 0 ≤ n i)
    (hb_pos : ∀ i ∈ active, 0 < b i) (hn_pos : ∀ i ∈ active, 0 < n i) :
    0 < gtThetaNull b n := by
  obtain ⟨i₀, hi₀⟩ := hact
  rw [gtThetaNull_apply]
  exact lt_of_lt_of_le (mul_pos (hb_pos i₀ hi₀) (hn_pos i₀ hi₀))
    (Finset.single_le_sum (fun i _ ↦ mul_nonneg (hb_nonneg i) (hn_nonneg i)) (Finset.mem_univ i₀))

/-- Worst-case alternative variance parameter `θmin = (min_{i ∈ active} b i) * φmin +
gtThetaNull b n` for a group test supported on a nonempty active band set `active`. -/
def gtThetaMin {ι : Type*} [Fintype ι] (active : Finset ι) (hact : active.Nonempty)
    (b : ι → ℝ) (φmin : ℝ) (n : ι → ℝ) : ℝ :=
  active.inf' hact b * φmin + gtThetaNull b n

/-- Definitional formula for `gtThetaMin`. -/
theorem gtThetaMin_def {ι : Type*} [Fintype ι] (active : Finset ι) (hact : active.Nonempty)
    (b : ι → ℝ) (φmin : ℝ) (n : ι → ℝ) :
    gtThetaMin active hact b φmin n = active.inf' hact b * φmin + gtThetaNull b n := rfl

/-- Evaluation lemma for `gtThetaMin`. -/
@[simp, grind =] theorem gtThetaMin_apply {ι : Type*} [Fintype ι] (active : Finset ι)
    (hact : active.Nonempty) (b : ι → ℝ) (φmin : ℝ) (n : ι → ℝ) :
    gtThetaMin active hact b φmin n = active.inf' hact b * φmin + gtThetaNull b n := rfl

/-- Under the null hypothesis for `active` (`∀ i ∈ active, s i = false`) and support `∀ i ∉ active,
b i = 0`, `thetaParam b s φ n` reduces to `gtThetaNull b n`. -/
theorem thetaParam_eq_gtThetaNull_of_null {ι : Type*} [Fintype ι] {active : Finset ι}
    {b : ι → ℝ} {s : ι → Bool} {φ n : ι → ℝ}
    (hs0 : ∀ i ∈ active, s i = false) (hb0 : ∀ i ∉ active, b i = 0) :
    thetaParam b s φ n = gtThetaNull b n := by
  rw [thetaParam_apply, gtThetaNull_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ active <;> simp [hs0, hb0, hi]

/-- Worst-case alternative lower bound `gtThetaMin ≤ thetaParam` whenever at least one active band
is occupied, `0 ≤ φmin`, occupied bands have power at least `φmin`, and weights are nonnegative
and supported on `active`. -/
theorem gtThetaMin_le_thetaParam {ι : Type*} [Fintype ι] {active : Finset ι}
    (hact : active.Nonempty) {b : ι → ℝ} {s : ι → Bool} {φ n : ι → ℝ} {φmin : ℝ}
    (hex : ∃ i ∈ active, s i = true) (hφmin : 0 ≤ φmin)
    (hφ : ∀ i, s i = true → φmin ≤ φ i) (hb : ∀ i, 0 ≤ b i)
    (hb0 : ∀ i ∉ active, b i = 0) :
    gtThetaMin active hact b φmin n ≤ thetaParam b s φ n := by
  obtain ⟨i₀, hi₀_act, hi₀_s⟩ := hex
  rw [gtThetaMin_apply, gtThetaNull_apply, thetaParam_apply]
  have hact_sum : ∑ i, b i * (if s i then φ i else 0) =
      ∑ i ∈ active, b i * (if s i then φ i else 0) :=
    (Finset.sum_subset (Finset.subset_univ active) fun i _ hi ↦ by rw [hb0 i hi, zero_mul]).symm
  rw [show ∑ i, b i * ((if s i then φ i else 0) + n i) =
      (∑ i ∈ active, b i * (if s i then φ i else 0)) + ∑ i, b i * n i by
    simp_rw [mul_add, Finset.sum_add_distrib, hact_sum]]
  have hterm_nonneg : ∀ i ∈ active, 0 ≤ b i * (if s i then φ i else 0) := fun i _ ↦
    mul_nonneg (hb i) (by split_ifs with hsi <;> [exact hφmin.trans (hφ i hsi); exact le_rfl])
  have hi₀_le : active.inf' hact b * φmin ≤ b i₀ * (if s i₀ then φ i₀ else 0) := by
    simp only [hi₀_s, ↓reduceIte]
    exact mul_le_mul (Finset.inf'_le b hi₀_act) (hφ i₀ hi₀_s) hφmin (hb i₀)
  linarith [Finset.single_le_sum hterm_nonneg hi₀_act]

/-- Under `0 < φmin` and strictly positive weights on `active`, `gtThetaNull < gtThetaMin`. -/
theorem gtThetaNull_lt_gtThetaMin {ι : Type*} [Fintype ι] {active : Finset ι}
    (hact : active.Nonempty) {b n : ι → ℝ} {φmin : ℝ}
    (hφmin : 0 < φmin) (hb_pos : ∀ i ∈ active, 0 < b i) :
    gtThetaNull b n < gtThetaMin active hact b φmin n := by
  rw [gtThetaMin_apply]
  have hinf_pos : 0 < active.inf' hact b := (Finset.lt_inf'_iff hact).mpr hb_pos
  linarith [mul_pos hinf_pos hφmin]

/-- Exact exponential-law GLRT identification for the group false-alarm probability `alphaDI` at
SNR ratio `τ = gtThetaMin / gtThetaNull`. -/
theorem alphaDI_groupGLRT_eq {ι : Type*} [Fintype ι] {active : Finset ι} (hact : active.Nonempty)
    {b n : ι → ℝ} {φmin γ : ℝ} (hθ₀ : 0 < gtThetaNull b n) (hφmin : 0 < φmin)
    (hb_pos : ∀ i ∈ active, 0 < b i) (hγ0 : 0 < γ)
    (hγ : γ ≤ (gtThetaMin active hact b φmin n / gtThetaNull b n)⁻¹ *
      Real.exp (gtThetaMin active hact b φmin n / gtThetaNull b n - 1)) :
    let θ₀ := gtThetaNull b n
    let θmin := gtThetaMin active hact b φmin n
    alphaDI γ (θmin / θ₀) =
      (expMeasure θ₀⁻¹).real
        {y : ℝ | 0 < y ∧
          exponentialPDFReal (glrtScaleStar y θmin)⁻¹ y / exponentialPDFReal θ₀⁻¹ y ≥ γ} := by
  dsimp only
  have hτ : 1 < gtThetaMin active hact b φmin n / gtThetaNull b n :=
    (one_lt_div hθ₀).mpr (gtThetaNull_lt_gtThetaMin hact hφmin hb_pos)
  have hmul : (gtThetaMin active hact b φmin n / gtThetaNull b n) * gtThetaNull b n =
      gtThetaMin active hact b φmin n := div_mul_cancel₀ _ hθ₀.ne'
  simpa only [hmul] using alphaDI_eq_expMeasure_glrt hθ₀ hτ hγ0 hγ

/-- Exact exponential-law GLRT identification for the group missed-detection probability `betaDI`
under the alternative hypothesis, together with the worst-case bound `betaMaxDI`. -/
theorem betaDI_groupGLRT_eq {ι : Type*} [Fintype ι] {active : Finset ι} (hact : active.Nonempty)
    {b : ι → ℝ} {s : ι → Bool} {φ n : ι → ℝ} {φmin γ : ℝ}
    (hθ₀ : 0 < gtThetaNull b n) (hφmin : 0 < φmin) (hb_pos : ∀ i ∈ active, 0 < b i)
    (hb : ∀ i, 0 ≤ b i) (hb0 : ∀ i ∉ active, b i = 0)
    (hex : ∃ i ∈ active, s i = true) (hφ : ∀ i, s i = true → φmin ≤ φ i)
    (hγ0 : 0 < γ)
    (hγ : γ ≤ (gtThetaMin active hact b φmin n / gtThetaNull b n)⁻¹ *
      Real.exp (gtThetaMin active hact b φmin n / gtThetaNull b n - 1)) :
    let θ₀ := gtThetaNull b n
    let θmin := gtThetaMin active hact b φmin n
    let θ₁ := thetaParam b s φ n
    betaDI γ (θ₁ / θ₀) (θmin / θ₀) =
      1 - (expMeasure θ₁⁻¹).real
        {y : ℝ | 0 < y ∧
          exponentialPDFReal (glrtScaleStar y θmin)⁻¹ y / exponentialPDFReal θ₀⁻¹ y ≥ γ} ∧
      betaDI γ (θ₁ / θ₀) (θmin / θ₀) ≤ betaMaxDI γ (θmin / θ₀) := by
  dsimp only
  have hτ : 1 < gtThetaMin active hact b φmin n / gtThetaNull b n :=
    (one_lt_div hθ₀).mpr (gtThetaNull_lt_gtThetaMin hact hφmin hb_pos)
  have hτ_le : gtThetaMin active hact b φmin n / gtThetaNull b n ≤
      thetaParam b s φ n / gtThetaNull b n :=
    div_le_div_of_nonneg_right (gtThetaMin_le_thetaParam hact hex hφmin.le hφ hb hb0) hθ₀.le
  have hτ₁ : 0 < thetaParam b s φ n / gtThetaNull b n := (zero_lt_one.trans hτ).trans_le hτ_le
  have hmul : (gtThetaMin active hact b φmin n / gtThetaNull b n) * gtThetaNull b n =
      gtThetaMin active hact b φmin n := div_mul_cancel₀ _ hθ₀.ne'
  have hmul₁ : (thetaParam b s φ n / gtThetaNull b n) * gtThetaNull b n = thetaParam b s φ n :=
    div_mul_cancel₀ _ hθ₀.ne'
  refine ⟨?_, betaDI_le_betaMaxDI hτ hτ_le hγ0⟩
  simpa only [hmul, hmul₁] using betaDI_eq_expMeasure_glrt hθ₀ hτ hτ₁ hγ0 hγ

private lemma measurableSet_glrtAccept {θ₀ θmin γ : ℝ} (hθ₀ : 0 < θ₀) (hmin : θ₀ < θmin)
    (hγ0 : 0 < γ) (hγ : γ ≤ (θmin / θ₀)⁻¹ * Real.exp (θmin / θ₀ - 1)) :
    MeasurableSet {y : ℝ | 0 < y ∧
      exponentialPDFReal (glrtScaleStar y θmin)⁻¹ y / exponentialPDFReal θ₀⁻¹ y ≥ γ} := by
  have hτ : 1 < θmin / θ₀ := (one_lt_div hθ₀).mpr hmin
  have hmul : θmin = (θmin / θ₀) * θ₀ := (div_mul_cancel₀ _ hθ₀.ne').symm
  rw [show {y : ℝ | 0 < y ∧
      exponentialPDFReal (glrtScaleStar y θmin)⁻¹ y / exponentialPDFReal θ₀⁻¹ y ≥ γ} =
      Set.Ioi 0 ∩ Set.Ici (Real.log (γ * (θmin / θ₀)) / (θ₀⁻¹ - θmin⁻¹)) by
    ext y; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ici]
    exact and_congr_right fun hy ↦ glrt_accept_iff_ge_threshold hθ₀ hτ hmul hγ0 hγ hy]
  exact measurableSet_Ioi.inter measurableSet_Ici

/-- Null-hypothesis GLRT false-alarm probability on a complex Gaussian sample space equals
`alphaDI γ (gtThetaMin / gtThetaNull)`. -/
theorem probReal_energySample_glrt_null {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → ι → ℂ} {active : Finset ι}
    (hact : active.Nonempty) {b phase : ι → ℝ} {s : ι → Bool} {φ n : ι → ℝ} {φmin γ : ℝ}
    (hb : ∀ i, 0 ≤ b i) (hφ : ∀ i, 0 ≤ φ i) (hn : ∀ i, 0 ≤ n i)
    (hs0 : ∀ i ∈ active, s i = false) (hb0 : ∀ i ∉ active, b i = 0)
    (hθ₀ : 0 < gtThetaNull b n) (hφmin : 0 < φmin) (hb_pos : ∀ i ∈ active, 0 < b i)
    (hγ0 : 0 < γ)
    (hγ : γ ≤ (gtThetaMin active hact b φmin n / gtThetaNull b n)⁻¹ *
      Real.exp (gtThetaMin active hact b φmin n / gtThetaNull b n - 1))
    (hY : HasLaw Y (properComplexGaussianMeasure 0
      (Matrix.diagonal fun i ↦ (((if s i then φ i else 0) + n i : ℝ) : ℂ))) P) :
    let y := fun ω ↦ ‖∑ i, mixingCoeff b phase i * Y ω i‖ ^ 2
    let θ₀ := gtThetaNull b n
    let θmin := gtThetaMin active hact b φmin n
    P.real {ω | 0 < y ω ∧
        exponentialPDFReal (glrtScaleStar (y ω) θmin)⁻¹ (y ω) /
          exponentialPDFReal θ₀⁻¹ (y ω) ≥ γ} =
      alphaDI γ (θmin / θ₀) := by
  dsimp only
  have hθ : thetaParam b s φ n = gtThetaNull b n := thetaParam_eq_gtThetaNull_of_null hs0 hb0
  have hlaw := hasLaw_energySample_expMeasure hb hφ hn (hθ ▸ hθ₀) hY (phase := phase)
  rw [hθ] at hlaw
  rw [hlaw.measureReal_eq
    (measurableSet_glrtAccept hθ₀ (gtThetaNull_lt_gtThetaMin hact hφmin hb_pos) hγ0 hγ)]
  exact (alphaDI_groupGLRT_eq hact hθ₀ hφmin hb_pos hγ0 hγ).symm

/-- Alternative-hypothesis GLRT missed-detection probability on a complex Gaussian sample space
equals `betaDI γ (thetaParam / gtThetaNull) (gtThetaMin / gtThetaNull)` and is bounded above by
`betaMaxDI γ (gtThetaMin / gtThetaNull)`. -/
theorem probReal_energySample_glrt_alt {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → ι → ℂ} {active : Finset ι}
    (hact : active.Nonempty) {b phase : ι → ℝ} {s : ι → Bool} {φ n : ι → ℝ} {φmin γ : ℝ}
    (hb : ∀ i, 0 ≤ b i) (hφ0 : ∀ i, 0 ≤ φ i) (hn : ∀ i, 0 ≤ n i)
    (hb0 : ∀ i ∉ active, b i = 0) (hex : ∃ i ∈ active, s i = true)
    (hφmin_le : ∀ i, s i = true → φmin ≤ φ i)
    (hθ₀ : 0 < gtThetaNull b n) (hφmin : 0 < φmin) (hb_pos : ∀ i ∈ active, 0 < b i)
    (hγ0 : 0 < γ)
    (hγ : γ ≤ (gtThetaMin active hact b φmin n / gtThetaNull b n)⁻¹ *
      Real.exp (gtThetaMin active hact b φmin n / gtThetaNull b n - 1))
    (hY : HasLaw Y (properComplexGaussianMeasure 0
      (Matrix.diagonal fun i ↦ (((if s i then φ i else 0) + n i : ℝ) : ℂ))) P) :
    let y := fun ω ↦ ‖∑ i, mixingCoeff b phase i * Y ω i‖ ^ 2
    let θ₀ := gtThetaNull b n
    let θmin := gtThetaMin active hact b φmin n
    let θ₁ := thetaParam b s φ n
    1 - P.real {ω | 0 < y ω ∧
        exponentialPDFReal (glrtScaleStar (y ω) θmin)⁻¹ (y ω) /
          exponentialPDFReal θ₀⁻¹ (y ω) ≥ γ} =
      betaDI γ (θ₁ / θ₀) (θmin / θ₀) ∧
    betaDI γ (θ₁ / θ₀) (θmin / θ₀) ≤ betaMaxDI γ (θmin / θ₀) := by
  dsimp only
  have hlt := gtThetaNull_lt_gtThetaMin hact (n := n) hφmin hb_pos
  have hθ₁ : 0 < thetaParam b s φ n :=
    lt_of_lt_of_le (hθ₀.trans hlt) (gtThetaMin_le_thetaParam hact hex hφmin.le hφmin_le hb hb0)
  have hlaw := hasLaw_energySample_expMeasure hb hφ0 hn hθ₁ hY (phase := phase)
  rw [hlaw.measureReal_eq (measurableSet_glrtAccept hθ₀ hlt hγ0 hγ)]
  obtain ⟨h1, h2⟩ := betaDI_groupGLRT_eq hact hθ₀ hφmin hb_pos hb hb0 hex hφmin_le hγ0 hγ
  exact ⟨h1.symm, h2⟩

/-- Unclamped group-testing false-alarm formula can exceed `1` on valid spectrum sensing parameters
satisfying both the no-sensing-no-utility bound and the GLRT regime bound `γ ≤ τ⁻¹ * exp (τ - 1)`;
simultaneously, the resulting miss formula turns negative, whereas `alphaDI` and `betaMaxDI` remain
clamped in `[0, 1]`. -/
theorem erratum_eq737_unclamped :
    let b : Fin 2 → ℝ := ![1, 1]
    let n : Fin 2 → ℝ := ![1, 1]
    let φmin : ℝ := 1
    let ω : ℝ := 1 / 4
    let r : ℝ := 1
    let ρ : ℝ := -2
    let hact : (Finset.univ : Finset (Fin 2)).Nonempty := Finset.univ_nonempty
    let θ₀ : ℝ := gtThetaNull b n
    let θmin : ℝ := gtThetaMin Finset.univ hact b φmin n
    let τ : ℝ := θmin / θ₀
    let γ : ℝ := thresholdGamma .spectrumSensing ω r ρ
    (0 < r ∧ ρ < 0 ∧ 0 < ω ∧ ω < (-ρ) / (-ρ + r) ∧ 0 < φmin ∧
      (∀ i, 0 < b i ∧ 0 < n i) ∧ γ ≤ τ⁻¹ * Real.exp (τ - 1)) ∧
    ((γ * τ) ^ (-(τ / (τ - 1))) = 64 ∧ 1 < (γ * τ) ^ (-(τ / (τ - 1)))) ∧
    (1 - ((γ * τ) ^ (-(τ / (τ - 1)))) ^ (θ₀ / θmin) = -15 ∧
      1 - ((γ * τ) ^ (-(τ / (τ - 1)))) ^ (θ₀ / θmin) < 0) ∧
    (alphaDI γ τ = 1 ∧ betaMaxDI γ τ = 0) := by
  dsimp only
  have hθ₀ : gtThetaNull (![(1 : ℝ), 1]) (![(1 : ℝ), 1]) = 2 := by
    rw [gtThetaNull_apply, Fin.sum_univ_two]; norm_num
  have hinf : (Finset.univ : Finset (Fin 2)).inf' Finset.univ_nonempty (![(1 : ℝ), 1]) = 1 :=
    le_antisymm (Finset.inf'_le _ (Finset.mem_univ 0))
      ((Finset.le_inf'_iff _ _).mpr fun i _ ↦ by fin_cases i <;> norm_num)
  have hθmin :
      gtThetaMin Finset.univ Finset.univ_nonempty (![(1 : ℝ), 1]) 1 (![(1 : ℝ), 1]) = 3 := by
    rw [gtThetaMin_apply, hθ₀, hinf]; norm_num
  have hγ_val : thresholdGamma .spectrumSensing (1 / 4) 1 (-2) = 1 / 6 := by
    rw [thresholdGamma_spectrumSensing]; norm_num [abs_of_neg]
  have hτ_val : gtThetaMin Finset.univ Finset.univ_nonempty (![(1 : ℝ), 1]) 1 (![(1 : ℝ), 1]) /
      gtThetaNull (![(1 : ℝ), 1]) (![(1 : ℝ), 1]) = 3 / 2 := by rw [hθ₀, hθmin]
  have hrpow1 : ((1 / 6 : ℝ) * (3 / 2 : ℝ)) ^ (-((3 / 2 : ℝ) / ((3 / 2 : ℝ) - 1))) = 64 := by
    rw [show (1 / 6 : ℝ) * (3 / 2 : ℝ) = (4 : ℝ)⁻¹ by norm_num,
      show -((3 / 2 : ℝ) / ((3 / 2 : ℝ) - 1)) = -(3 : ℝ) by norm_num,
      Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]; norm_num
  have hrpow2 : (64 : ℝ) ^ ((2 : ℝ) / 3) = 16 := by
    rw [show (64 : ℝ) = (4 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]; norm_num
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      fun i ↦ by fin_cases i <;> norm_num, ?_⟩,
    ⟨by rw [hτ_val, hγ_val]; exact hrpow1, by rw [hτ_val, hγ_val, hrpow1]; norm_num⟩,
    ⟨by rw [hτ_val, hγ_val, hrpow1, hθ₀, hθmin, hrpow2]; norm_num,
      by rw [hτ_val, hγ_val, hrpow1, hθ₀, hθmin, hrpow2]; norm_num⟩,
    ⟨by rw [alphaDI_def, hτ_val, hγ_val, hrpow1]; norm_num,
      by rw [betaMaxDI_def, alphaDI_def, hτ_val, hγ_val, hrpow1]; norm_num⟩⟩
  rw [hτ_val, hγ_val]
  exact (by norm_num : (1 / 6 : ℝ) ≤ 1).trans
    (one_lt_inv_mul_exp_sub_one (by norm_num : (1 : ℝ) < 3 / 2)).le

/-- Conditional probability `π₀(i, b, γ)` that a single group test covering band `i` declares
positive (`H₁`) given `s_i = 0`, with false-alarm rate `α` and conditional miss rate `β₀`. -/
def piZero {ι : Type*} [DecidableEq ι] (ω : ι → ℝ) (A : Finset ι) (i : ι) (α β₀ : ℝ) : ℝ :=
  (1 - ∏ j ∈ A.erase i, ω j) * (1 - β₀) + α * ∏ j ∈ A.erase i, ω j

/-- Definitional formula for `piZero`. -/
theorem piZero_def {ι : Type*} [DecidableEq ι] (ω : ι → ℝ) (A : Finset ι) (i : ι) (α β₀ : ℝ) :
    piZero ω A i α β₀ = (1 - ∏ j ∈ A.erase i, ω j) * (1 - β₀) + α * ∏ j ∈ A.erase i, ω j := rfl

/-- Evaluation lemma for `piZero`. -/
@[simp, grind =] theorem piZero_apply {ι : Type*} [DecidableEq ι] (ω : ι → ℝ) (A : Finset ι)
    (i : ι) (α β₀ : ℝ) :
    piZero ω A i α β₀ = (1 - ∏ j ∈ A.erase i, ω j) * (1 - β₀) + α * ∏ j ∈ A.erase i, ω j := rfl

/-- Conditional probability `π₁(i, b, γ) = 1 - β₁` that a single group test covering band `i`
declares positive (`H₁`) given `s_i = 1`. -/
def piOne (β₁ : ℝ) : ℝ := 1 - β₁

/-- Definitional formula for `piOne`. -/
theorem piOne_def (β₁ : ℝ) : piOne β₁ = 1 - β₁ := rfl

/-- Evaluation lemma for `piOne`. -/
@[simp, grind =] theorem piOne_apply (β₁ : ℝ) : piOne β₁ = 1 - β₁ := rfl

/-- When all priors `ω j` for `j ∈ A.erase i` and rates `α, β₀` lie in `[0, 1]`, `piZero` lies
in `[0, 1]`. -/
theorem piZero_mem_unitInterval {ι : Type*} [DecidableEq ι] {ω : ι → ℝ} {A : Finset ι} {i : ι}
    {α β₀ : ℝ} (hω : ∀ j ∈ A.erase i, ω j ∈ Set.Icc 0 1) (hα : α ∈ Set.Icc 0 1)
    (hβ : β₀ ∈ Set.Icc 0 1) : piZero ω A i α β₀ ∈ Set.Icc 0 1 := by
  set p := ∏ j ∈ A.erase i, ω j
  have hp0 : 0 ≤ p := Finset.prod_nonneg fun j hj ↦ (hω j hj).1
  have hp1 : p ≤ 1 := Finset.prod_le_one₀ (fun j hj ↦ (hω j hj).1) (fun j hj ↦ (hω j hj).2)
  rw [piZero_apply]
  exact ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr hp1) (sub_nonneg.mpr hβ.2))
    (mul_nonneg hα.1 hp0), by nlinarith [hα.2, hβ.1]⟩

/-- When `β₁ ∈ [0, 1]`, `piOne β₁ ∈ [0, 1]`. -/
theorem piOne_mem_unitInterval {β₁ : ℝ} (hβ : β₁ ∈ Set.Icc 0 1) : piOne β₁ ∈ Set.Icc 0 1 := by
  rw [piOne_apply]; exact ⟨sub_nonneg.mpr hβ.2, sub_le_self 1 hβ.1⟩

/-- For fixed `τ > 1`, `alphaDI γ τ` is antitone in `γ` on `(0, ∞)`. -/
theorem alphaDI_antitone_gamma {τ γ₁ γ₂ : ℝ} (hτ : 1 < τ) (hγ₁ : 0 < γ₁) (hγ : γ₁ ≤ γ₂) :
    alphaDI γ₂ τ ≤ alphaDI γ₁ τ := by
  have hτ0 : 0 < τ := zero_lt_one.trans hτ
  have hexp : -(τ / (τ - 1)) ≤ 0 := neg_nonpos.mpr (div_nonneg hτ0.le (sub_pos.mpr hτ).le)
  rw [alphaDI_apply, alphaDI_apply]
  exact min_le_min (Real.rpow_le_rpow_of_nonpos (mul_pos hγ₁ hτ0)
    (mul_le_mul_of_nonneg_right hγ hτ0.le) hexp) le_rfl

/-- For fixed `τ > 1`, `betaMaxDI γ τ` is monotone in `γ` on `(0, ∞)`. -/
theorem betaMaxDI_monotone_gamma {τ γ₁ γ₂ : ℝ} (hτ : 1 < τ) (hγ₁ : 0 < γ₁) (hγ : γ₁ ≤ γ₂) :
    betaMaxDI γ₁ τ ≤ betaMaxDI γ₂ τ := by
  have hτ0 : 0 < τ := zero_lt_one.trans hτ
  have hpow : (alphaDI γ₂ τ) ^ (1 / τ) ≤ (alphaDI γ₁ τ) ^ (1 / τ) :=
    Real.rpow_le_rpow (alphaDI_pos (lt_of_lt_of_le hγ₁ hγ) hτ0).le
      (alphaDI_antitone_gamma hτ hγ₁ hγ) (one_div_pos.mpr hτ0).le
  rw [betaMaxDI_apply, betaMaxDI_apply]; linarith

/-- `piZero` is monotone in `α` when all priors on `A.erase i` are nonnegative. -/
theorem piZero_monotone_alpha {ι : Type*} [DecidableEq ι] {ω : ι → ℝ} {A : Finset ι} {i : ι}
    (hω : ∀ j ∈ A.erase i, 0 ≤ ω j) {α₁ α₂ β₀ : ℝ} (hα : α₁ ≤ α₂) :
    piZero ω A i α₁ β₀ ≤ piZero ω A i α₂ β₀ := by
  have hp0 : 0 ≤ ∏ j ∈ A.erase i, ω j := Finset.prod_nonneg hω
  rw [piZero_apply, piZero_apply]; nlinarith

/-- `piZero` is antitone in `β₀` when priors on `A.erase i` lie in `[0, 1]`. -/
theorem piZero_antitone_beta {ι : Type*} [DecidableEq ι] {ω : ι → ℝ} {A : Finset ι} {i : ι}
    (hω : ∀ j ∈ A.erase i, ω j ∈ Set.Icc 0 1) {α β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂) :
    piZero ω A i α β₂ ≤ piZero ω A i α β₁ := by
  have hp1 : ∏ j ∈ A.erase i, ω j ≤ 1 :=
    Finset.prod_le_one₀ (fun j hj ↦ (hω j hj).1) (fun j hj ↦ (hω j hj).2)
  rw [piZero_apply, piZero_apply]; nlinarith

/-- `piOne` is antitone in `β₁`. -/
theorem piOne_antitone_beta {β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂) : piOne β₂ ≤ piOne β₁ := by
  rw [piOne_apply, piOne_apply]; linarith

end GroupGLRT

/-! ### 2. Four-Cycle-Free Conditional Independence and Poisson-Binomial Majority Vote -/

section ConditionalIndependenceAndMajorityVote

/-- A sensing support assignment `A : Fin κ → Finset ι` has no length-4 cycles in the factor
graph if every two distinct tests share at most one resource. -/
def HasNoFourCycles {ι : Type*} [DecidableEq ι] {κ : ℕ} (A : Fin κ → Finset ι) : Prop :=
  ∀ k₁ k₂ : Fin κ, k₁ ≠ k₂ → (A k₁ ∩ A k₂).card ≤ 1

/-- Definitional formula for `HasNoFourCycles`. -/
theorem hasNoFourCycles_def {ι : Type*} [DecidableEq ι] {κ : ℕ} (A : Fin κ → Finset ι) :
    HasNoFourCycles A = ∀ k₁ k₂ : Fin κ, k₁ ≠ k₂ → (A k₁ ∩ A k₂).card ≤ 1 := rfl

/-- Characterization lemma for `HasNoFourCycles`. -/
@[simp, grind =] theorem hasNoFourCycles_iff {ι : Type*} [DecidableEq ι] {κ : ℕ}
    (A : Fin κ → Finset ι) :
    HasNoFourCycles A ↔ ∀ k₁ k₂ : Fin κ, k₁ ≠ k₂ → (A k₁ ∩ A k₂).card ≤ 1 := Iff.rfl

/-- The set `testsOf A i` (`ℬ_i`) of test indices covering resource `i`. -/
def testsOf {ι : Type*} [DecidableEq ι] {κ : ℕ} (A : Fin κ → Finset ι) (i : ι) :
    Finset (Fin κ) := Finset.univ.filter (fun k ↦ i ∈ A k)

/-- Definitional formula for `testsOf`. -/
theorem testsOf_def {ι : Type*} [DecidableEq ι] {κ : ℕ} (A : Fin κ → Finset ι) (i : ι) :
    testsOf A i = Finset.univ.filter (fun k ↦ i ∈ A k) := rfl

/-- Membership characterization for `testsOf`. -/
@[simp, grind =] theorem mem_testsOf {ι : Type*} [DecidableEq ι] {κ : ℕ} {A : Fin κ → Finset ι}
    {i : ι} {k : Fin κ} : k ∈ testsOf A i ↔ i ∈ A k := by
  simp [testsOf_def]

/-- Under `HasNoFourCycles A`, the residual resource sets `(A k).erase i` for tests
`k ∈ testsOf A i` are pairwise disjoint. -/
theorem pairwiseDisjoint_erase_of_hasNoFourCycles {ι : Type*} [DecidableEq ι] {κ : ℕ}
    {A : Fin κ → Finset ι} (hA : HasNoFourCycles A) (i : ι) :
    (testsOf A i : Set (Fin κ)).PairwiseDisjoint (fun k ↦ (A k).erase i) := by
  intro k₁ hk₁ k₂ hk₂ hne
  change Disjoint ((A k₁).erase i) ((A k₂).erase i)
  rw [Finset.disjoint_left]
  intro j hj₁ hj₂
  rw [Finset.mem_erase] at hj₁ hj₂
  have h1 : i ∈ A k₁ := mem_testsOf.mp (Finset.mem_coe.mp hk₁)
  have h2 : i ∈ A k₂ := mem_testsOf.mp (Finset.mem_coe.mp hk₂)
  have hpair : {i, j} ⊆ A k₁ ∩ A k₂ := fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact Finset.mem_inter.mpr ⟨h1, h2⟩
    · rw [Finset.mem_singleton.mp hx']; exact Finset.mem_inter.mpr ⟨hj₁.2, hj₂.2⟩
  have h2le : 2 ≤ (A k₁ ∩ A k₂).card := by
    rw [← Finset.card_pair hj₁.1.symm]; exact Finset.card_le_card hpair
  exact absurd (h2le.trans (hA k₁ k₂ hne)) (by omega)

/-- Disjoint blocks of an independent family generate mutually independent block `σ`-algebras. -/
private lemma iIndep_blockSigma_of_pairwiseDisjoint {Ω ι' K : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {β : ι' → Type*} [∀ x, MeasurableSpace (β x)] {Z : ∀ x, Ω → β x}
    (hZ : iIndepFun Z μ) (hZ_meas : ∀ x, Measurable (Z x)) {U : K → Set ι'}
    (hU : Pairwise (Function.onFun Disjoint U)) :
    iIndep (fun k ↦ blockSigma Z (U k)) μ := by
  classical
  have _ : IsProbabilityMeasure μ := hZ.isProbabilityMeasure
  rw [iIndep_iff]
  intro F
  induction F using Finset.induction with
  | empty => intro _ _; simp [measure_univ]
  | @insert k F hk ih =>
    intro f hf
    have hle_bi : (⨆ j ∈ F, blockSigma Z (U j)) ≤ blockSigma Z (⋃ j ∈ F, U j) :=
      iSup₂_le fun j hj ↦ blockSigma_mono (Set.subset_biUnion_of_mem hj)
    have hmeas_F : MeasurableSet[blockSigma Z (⋃ j ∈ F, U j)] (⋂ j ∈ F, f j) :=
      hle_bi _ (F.measurableSet_biInter fun j hj ↦ le_iSup₂ (f := fun r (_ : r ∈ F) ↦
        blockSigma Z (U r)) j hj _ (hf j (Finset.mem_insert_of_mem hj)))
    have hdisj : Disjoint (U k) (⋃ j ∈ F, U j) :=
      Set.disjoint_iUnion₂_right.mpr fun j hj ↦ hU (fun hkj ↦ hk (hkj ▸ hj))
    rw [Finset.set_biInter_insert, (Indep_iff _ _ _).mp
      (indep_blockSigma_of_disjoint hZ hZ_meas hdisj) _ _ (hf k (Finset.mem_insert_self k F))
        hmeas_F, ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj), Finset.prod_insert hk]

/-- **Conditional independence of tests covering a resource without 4-cycles**: if `(S, W)` is
mutually independent over `ι ⊕ Fin κ` and `A` has no 4-cycles, then conditioned on `{S i = b}`,
any test indicators `T k` (`k ∈ testsOf A i`) measurably determined by `(S|_{(A k).erase i}, W k)`
are mutually independent under `P[|{ω | S i ω = b}]`. -/
theorem iIndepFun_testsOf_cond_of_hasNoFourCycles {ι Ω : Type*} [Finite ι] [DecidableEq ι]
    [MeasurableSpace Ω] {κ : ℕ} {A : Fin κ → Finset ι} (hA : HasNoFourCycles A) (i : ι)
    (b : Bool) {P : Measure Ω} {S : ι → Ω → Bool} (hS : ∀ j, Measurable (S j))
    {W : Fin κ → Ω → ℝ} (hW : ∀ k, Measurable (W k))
    (hSW : iIndepFun (Sum.elim (fun j ω ↦ Sum.inl (S j ω) : ι → Ω → Bool ⊕ ℝ)
      (fun k ω ↦ Sum.inr (W k ω))) P)
    (hb_pos : P {ω | S i ω = b} ≠ 0) {T : Fin κ → Ω → ℕ}
    (hT_det : ∀ k ∈ testsOf A i,
      ∃ g : (((A k).erase i → Bool) × ℝ) → ℕ, Measurable g ∧
        ∀ᵐ ω ∂P[|{ω | S i ω = b}], T k ω = g (fun j ↦ S j.1 ω, W k ω)) :
    iIndepFun (fun (k : testsOf A i) ω ↦ T k.1 ω) P[|{ω | S i ω = b}] := by
  classical
  have _ : IsProbabilityMeasure P := hSW.isProbabilityMeasure
  let Z : ι ⊕ Fin κ → Ω → Bool ⊕ ℝ :=
    Sum.elim (fun j ω ↦ Sum.inl (S j ω)) (fun k ω ↦ Sum.inr (W k ω))
  have hZ_meas : ∀ x, Measurable (Z x) := Sum.rec (fun j ↦ measurable_inl.comp (hS j))
    (fun k ↦ measurable_inr.comp (hW k))
  let Y : ι ⊕ Fin κ → Ω → Bool :=
    Sum.elim (fun j ω ↦ if j = i then S i ω else true) (fun _ _ ↦ true)
  let t : ι ⊕ Fin κ → Set Bool :=
    Sum.elim (fun j ↦ if j = i then {b} else Set.univ) (fun _ ↦ Set.univ)
  have hY_meas : ∀ x, Measurable (Y x) := Sum.rec
    (fun j ↦ by dsimp only [Y, Sum.elim]; split_ifs <;> [exact hS i; exact measurable_const])
    (fun _ ↦ measurable_const)
  have hy_ne : ∀ x, P (Y x ⁻¹' t x) ≠ 0 := Sum.rec
    (fun j ↦ by
      dsimp only [Y, t, Sum.elim]; split_ifs <;> [simpa [Set.preimage] using hb_pos; simp])
    (fun _ ↦ by simp [Y, t])
  let φ : ι ⊕ Fin κ → (Bool ⊕ ℝ) → (Bool ⊕ ℝ) × Bool := Sum.elim
    (fun j z ↦ if j = i then (z, Sum.elim id (fun _ ↦ true) z) else (z, true)) (fun _ z ↦ (z, true))
  have hφ_meas : ∀ x, Measurable (φ x) := Sum.rec (fun j ↦ by
      dsimp only [φ, Sum.elim]; split_ifs
      · exact measurable_id.prodMk (measurable_id.sumElim measurable_const)
      · exact measurable_id.prodMk measurable_const)
    (fun _ ↦ measurable_id.prodMk measurable_const)
  have hpair_eq : (fun x ω ↦ (Z x ω, Y x ω)) = fun x ↦ φ x ∘ Z x := by
    funext x ω; rcases x with j | k
    · dsimp only [Z, Y, φ, Sum.elim, Function.comp_apply]
      split_ifs with hj <;> [subst hj; skip] <;> rfl
    · rfl
  have hZ_cond : iIndepFun Z P[|⋂ x, Y x ⁻¹' t x] :=
    iIndepFun.cond hY_meas (hpair_eq ▸ hSW.comp φ hφ_meas) hy_ne
      (fun _ ↦ MeasurableSet.of_discrete)
  have hInter_eq : (⋂ x, Y x ⁻¹' t x) = {ω | S i ω = b} := by
    ext ω; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq]
    refine ⟨fun h ↦ by simpa [Y, t] using h (.inl i), fun h x ↦ ?_⟩
    rcases x with j | k
    · dsimp only [Y, t, Sum.elim]; split_ifs <;> [simpa using h; exact Set.mem_univ _]
    · exact Set.mem_univ _
  rw [hInter_eq] at hZ_cond
  have hU_disj : Pairwise (Function.onFun Disjoint fun (k : testsOf A i) ↦
      (Sum.inl '' (((A k.1).erase i : Finset ι) : Set ι)) ∪ {Sum.inr k.1}) := by
    intro k₁ k₂ hne; change Disjoint _ _
    have hdisj_erase := pairwiseDisjoint_erase_of_hasNoFourCycles hA i k₁.2 k₂.2
      (fun hval ↦ hne (Subtype.ext hval))
    rw [Set.disjoint_union_left, Set.disjoint_union_right, Set.disjoint_union_right]
    refine ⟨⟨?_, ?_⟩,
      ⟨?_, Set.disjoint_singleton.mpr fun hEq ↦ hne (Subtype.ext (Sum.inr.inj hEq))⟩⟩
    · rw [Set.disjoint_iff]; rintro _ ⟨⟨j, hj₁, rfl⟩, ⟨j', hj₂, hEq⟩⟩; cases Sum.inl.inj hEq
      exact Finset.disjoint_left.mp hdisj_erase (Finset.mem_coe.mp hj₁) (Finset.mem_coe.mp hj₂)
    · rw [Set.disjoint_singleton_right]; rintro ⟨_, _, hEq⟩; cases hEq
    · rw [Set.disjoint_singleton_left]; rintro ⟨_, _, hEq⟩; cases hEq
  have hblocks := iIndep_blockSigma_of_pairwiseDisjoint hZ_cond hZ_meas hU_disj
  let T' : testsOf A i → Ω → ℕ := fun k ω ↦ (hT_det k.1 k.2).choose (fun j ↦ S j.1 ω, W k.1 ω)
  have hT'_le : ∀ k : testsOf A i, MeasurableSpace.comap (T' k) inferInstance ≤
      blockSigma Z ((Sum.inl '' (((A k.1).erase i : Finset ι) : Set ι)) ∪ {Sum.inr k.1}) := by
    intro k
    let Uk : Set (ι ⊕ Fin κ) := (Sum.inl '' (((A k.1).erase i : Finset ι) : Set ι)) ∪ {Sum.inr k.1}
    have hm1 : @Measurable Ω ((A k.1).erase i → Bool) (blockSigma Z Uk) _ (fun ω j ↦ S j.1 ω) := by
      refine @Measurable.of_eval Ω ((A k.1).erase i) (fun _ ↦ Bool)
        (blockSigma Z Uk) (fun _ ↦ inferInstance) (fun ω j ↦ S j.1 ω) fun j ↦ ?_
      have hmZ := measurable_blockSigma_of_mem (Z := Z) (S := Uk)
        (Or.inl ⟨j.1, Finset.mem_coe.mpr j.2, rfl⟩)
      simpa [Z, Function.comp_def] using
        (measurable_id.sumElim (measurable_const (a := false))).comp hmZ
    have hm2 : @Measurable Ω ℝ (blockSigma Z Uk) _ (fun ω ↦ W k.1 ω) := by
      have hmZ := measurable_blockSigma_of_mem (Z := Z) (S := Uk) (Or.inr (Set.mem_singleton _))
      simpa [Z, Function.comp_def] using
        ((measurable_const (a := (0 : ℝ))).sumElim measurable_id).comp hmZ
    exact Measurable.comap_le ((hT_det k.1 k.2).choose_spec.1.comp (hm1.prodMk hm2))
  have hT'_indep : iIndepFun T' P[|{ω | S i ω = b}] := iIndep_of_iIndep_of_le hblocks hT'_le
  exact hT'_indep.congr fun k ↦ by
    filter_upwards [(hT_det k.1 k.2).choose_spec.2] with ω hω; exact hω.symm

/-- Global specialization of `iIndepFun_testsOf_cond_of_hasNoFourCycles`: if each `T k` is a
measurable function of `(S|_{A k}, W k)` on all of `Ω`, then `{T k | k ∈ testsOf A i}` are
mutually independent under `P[|{ω | S i ω = b}]`. -/
theorem iIndepFun_testsOf_cond_of_global {ι Ω : Type*} [Finite ι] [DecidableEq ι]
    [MeasurableSpace Ω] {κ : ℕ} {A : Fin κ → Finset ι} (hA : HasNoFourCycles A) (i : ι)
    (b : Bool) {P : Measure Ω} {S : ι → Ω → Bool} (hS : ∀ j, Measurable (S j))
    {W : Fin κ → Ω → ℝ} (hW : ∀ k, Measurable (W k))
    (hSW : iIndepFun (Sum.elim (fun j ω ↦ Sum.inl (S j ω) : ι → Ω → Bool ⊕ ℝ)
      (fun k ω ↦ Sum.inr (W k ω))) P)
    (hb_pos : P {ω | S i ω = b} ≠ 0) {T : Fin κ → Ω → ℕ}
    (hT_glob : ∀ k ∈ testsOf A i,
      ∃ G : ((A k → Bool) × ℝ) → ℕ, Measurable G ∧
        ∀ ω, T k ω = G (fun j ↦ S j.1 ω, W k ω)) :
    iIndepFun (fun (k : testsOf A i) ω ↦ T k.1 ω) P[|{ω | S i ω = b}] := by
  classical
  refine iIndepFun_testsOf_cond_of_hasNoFourCycles hA i b hS hW hSW hb_pos fun k hk ↦ ?_
  obtain ⟨G, hG_meas, hG_eq⟩ := hT_glob k hk
  let lift : (((A k).erase i → Bool) × ℝ) → ((A k → Bool) × ℝ) := fun p ↦
    (fun j ↦ if hj : j.1 = i then b else p.1 ⟨j.1, Finset.mem_erase.mpr ⟨hj, j.2⟩⟩, p.2)
  have hlift_meas : Measurable lift := by
    refine (measurable_pi_iff.mpr fun j ↦ ?_).prodMk measurable_snd
    by_cases hj : j.1 = i
    · simp only [hj, ↓reduceDIte]; exact measurable_const
    · simp only [hj, ↓reduceDIte]
      exact (measurable_pi_apply (⟨j.1, Finset.mem_erase.mpr ⟨hj, j.2⟩⟩ : (A k).erase i)).comp
        measurable_fst
  refine ⟨G ∘ lift, hG_meas.comp hlift_meas, ?_⟩
  filter_upwards [ae_cond_mem (hS i (MeasurableSet.singleton b))] with ω hω
  rw [hG_eq ω]
  congr 1
  refine Prod.ext (funext fun j ↦ ?_) rfl
  dsimp only [lift]
  split_ifs with hj <;> [exact hj ▸ hω; rfl]

/-- Under `iIndepFun S P` with `P.real {S j = false} = ω j`, the conditional probability given
`S i = false` that all remaining bands in `A.erase i` are empty equals `∏ j ∈ A.erase i, ω j`. -/
theorem probReal_all_false_erase_cond {ι Ω : Type*} [DecidableEq ι] [MeasurableSpace Ω]
    {P : Measure Ω} {S : ι → Ω → Bool} (hS : ∀ j, Measurable (S j))
    (hS_indep : iIndepFun S P) {ω : ι → ℝ} (hω : ∀ j, P.real {v | S j v = false} = ω j)
    (A : Finset ι) (i : ι) (hi_pos : P {v | S i v = false} ≠ 0) :
    (P[|{v | S i v = false}]).real {v | ∀ j ∈ A.erase i, S j v = false} =
      ∏ j ∈ A.erase i, ω j := by
  have _ : IsProbabilityMeasure P := hS_indep.isProbabilityMeasure
  let E₀ : Set Ω := {v | S i v = false}
  let E₁ : Set Ω := {v | ∀ j ∈ A.erase i, S j v = false}
  have hE₀_meas : MeasurableSet E₀ := hS i (MeasurableSet.singleton false)
  have hE₀E₁_eq : E₀ ∩ E₁ = ⋂ j ∈ insert i (A.erase i), S j ⁻¹' {false} := by
    ext v
    simp only [E₀, E₁, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage,
      Set.mem_singleton_iff, Finset.mem_insert]
    exact ⟨fun ⟨h0, h1⟩ j hj ↦ hj.elim (fun h ↦ h ▸ h0) (h1 j),
      fun h ↦ ⟨h i (.inl rfl), fun j hj ↦ h j (.inr hj)⟩⟩
  have hmeas_pre : ∀ j, MeasurableSet[(inferInstance : MeasurableSpace Bool).comap (S j)]
      (S j ⁻¹' {false}) := fun j ↦ ⟨{false}, MeasurableSet.singleton false, rfl⟩
  have hP_E₁ : P E₁ = ∏ j ∈ A.erase i, P (S j ⁻¹' {false}) := by
    rw [show E₁ = ⋂ j ∈ A.erase i, S j ⁻¹' {false} by ext v; simp [E₁],
      hS_indep.meas_biInter fun j _ ↦ hmeas_pre j]
  have hP_inter : P (E₀ ∩ E₁) = P E₀ * P E₁ := by
    rw [hE₀E₁_eq, hS_indep.meas_biInter fun j _ ↦ hmeas_pre j,
      Finset.prod_insert (Finset.notMem_erase i A), hP_E₁]
    rfl
  rw [measureReal_def, cond_apply hE₀_meas, hP_inter, ← mul_assoc,
    ENNReal.inv_mul_cancel hi_pos (measure_ne_top P E₀), one_mul, hP_E₁, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simpa [measureReal_def, Set.preimage] using hω j

private lemma probReal_compl_eq_one_sub {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {s : Set Ω} (hs : MeasurableSet s) :
    μ.real sᶜ = 1 - μ.real s := by
  have h1 : μ.real Set.univ = 1 := by simp [measureReal_def]
  linarith [measureReal_add_measureReal_compl (μ := μ) hs, h1]

/-- Under the hypotheses of `probReal_all_false_erase_cond`, if test `k` has conditional false
alarm `α` when all bands in `A.erase i` are empty and conditional detection `1 - β₀` when at
least one band in `A.erase i` is busy, then its conditional positive-test probability given
`S i = false` equals `piZero ω A i α β₀`. -/
theorem cond_probReal_indicator_eq_piZero {ι Ω : Type*} [DecidableEq ι] [MeasurableSpace Ω]
    {P : Measure Ω} {S : ι → Ω → Bool} (hS : ∀ j, Measurable (S j))
    (hS_indep : iIndepFun S P) {ω : ι → ℝ} (hω : ∀ j, P.real {v | S j v = false} = ω j)
    (A : Finset ι) (i : ι) (hi_pos : P {v | S i v = false} ≠ 0)
    {T : Ω → ℕ} {α β₀ : ℝ}
    (hfa : (P[|{v | S i v = false}]) {v | ∀ j ∈ A.erase i, S j v = false} ≠ 0 →
      ((P[|{v | S i v = false}])[|{v | ∀ j ∈ A.erase i, S j v = false}]).real
        {v | T v = 1} = α)
    (hdet : (P[|{v | S i v = false}]) ({v | ∀ j ∈ A.erase i, S j v = false}ᶜ) ≠ 0 →
      ((P[|{v | S i v = false}])[|{v | ∀ j ∈ A.erase i, S j v = false}ᶜ]).real
        {v | T v = 1} = 1 - β₀) :
    (P[|{v | S i v = false}]).real {v | T v = 1} = piZero ω A i α β₀ := by
  have _ : IsProbabilityMeasure P := hS_indep.isProbabilityMeasure
  let μ₀ := P[|{v | S i v = false}]
  have _ : IsProbabilityMeasure μ₀ := cond_isProbabilityMeasure hi_pos
  let E_all : Set Ω := {v | ∀ j ∈ A.erase i, S j v = false}
  let E_T : Set Ω := {v | T v = 1}
  have hE_all_meas : MeasurableSet E_all := by
    rw [show E_all = ⋂ j ∈ A.erase i, S j ⁻¹' {false} by ext v; simp [E_all]]
    exact Finset.measurableSet_biInter _ fun j _ ↦ hS j (MeasurableSet.singleton false)
  have htot := cond_add_cond_compl_eq (t := E_T) hE_all_meas μ₀
  have htot_real : μ₀.real E_T =
      (μ₀[|E_all]).real E_T * μ₀.real E_all + (μ₀[|E_allᶜ]).real E_T * μ₀.real E_allᶜ := by
    rw [measureReal_def, ← htot, ENNReal.toReal_add (ENNReal.mul_ne_top (measure_ne_top _ _)
      (measure_ne_top _ _)) (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul]; rfl
  have h_all : μ₀.real E_all = ∏ j ∈ A.erase i, ω j :=
    probReal_all_false_erase_cond hS hS_indep hω A i hi_pos
  have ht1 : (μ₀[|E_all]).real E_T * μ₀.real E_all = α * μ₀.real E_all := by
    by_cases h0 : μ₀ E_all = 0 <;> [simp [measureReal_def, h0]; rw [hfa h0]]
  have ht2 : (μ₀[|E_allᶜ]).real E_T * μ₀.real E_allᶜ = (1 - β₀) * μ₀.real E_allᶜ := by
    by_cases h0 : μ₀ E_allᶜ = 0 <;> [simp [measureReal_def, h0]; rw [hdet h0]]
  rw [htot_real, ht1, ht2, probReal_compl_eq_one_sub hE_all_meas, h_all, piZero_apply]; ring

/-- Under `HasNoFourCycles A` and conditional independence on `{S i = b}`, the total positive-test
count `∑ k ∈ testsOf A i, T k` follows `poissonBinomialMeasure p` under `P[|{ω | S i ω = b}]`. -/
theorem hasLaw_sum_testsOf_cond {ι Ω : Type*} [Finite ι] [DecidableEq ι] [MeasurableSpace Ω]
    {κ : ℕ} {A : Fin κ → Finset ι} (hA : HasNoFourCycles A) (i : ι) (b : Bool)
    {P : Measure Ω} {S : ι → Ω → Bool} (hS : ∀ j, Measurable (S j))
    {W : Fin κ → Ω → ℝ} (hW : ∀ k, Measurable (W k))
    (hSW : iIndepFun (Sum.elim (fun j ω ↦ Sum.inl (S j ω) : ι → Ω → Bool ⊕ ℝ)
      (fun k ω ↦ Sum.inr (W k ω))) P)
    (hb_pos : P {ω | S i ω = b} ≠ 0) {T : Fin κ → Ω → ℕ}
    (hT_det : ∀ k ∈ testsOf A i,
      ∃ g : (((A k).erase i → Bool) × ℝ) → ℕ, Measurable g ∧
        ∀ᵐ ω ∂P[|{ω | S i ω = b}], T k ω = g (fun j ↦ S j.1 ω, W k ω))
    (hT_bin : ∀ k ∈ testsOf A i, ∀ ω, T k ω = 0 ∨ T k ω = 1)
    (hT_meas : ∀ k ∈ testsOf A i, Measurable (T k))
    {p : testsOf A i → unitInterval}
    (hp : ∀ k : testsOf A i, (p k : ℝ) = (P[|{ω | S i ω = b}]).real {ω | T k.1 ω = 1}) :
    HasLaw (fun ω ↦ ∑ k ∈ testsOf A i, T k ω) (poissonBinomialMeasure p)
      P[|{ω | S i ω = b}] := by
  have _ : IsProbabilityMeasure P := hSW.isProbabilityMeasure
  let μ := P[|{ω | S i ω = b}]
  have _ : IsProbabilityMeasure μ := cond_isProbabilityMeasure hb_pos
  have hind := iIndepFun_testsOf_cond_of_hasNoFourCycles hA i b hS hW hSW hb_pos hT_det
  have hlaw : ∀ k : testsOf A i, HasLaw (fun ω ↦ T k.1 ω) Ber((1 : ℕ), 0, p k) μ := fun k ↦ by
    have hs : MeasurableSet {ω | T k.1 ω = 1} := hT_meas k.1 k.2 (MeasurableSet.singleton 1)
    have h1 := hasLaw_indicator_one_bernoulliMeasure (M := ℕ) (P := μ) hs.nullMeasurableSet
    have hind_eq : {ω | T k.1 ω = 1}.indicator (1 : Ω → ℕ) = fun ω ↦ T k.1 ω := by
      ext ω; rcases hT_bin k.1 k.2 ω with h0 | h1v <;> simp [Set.indicator, *]
    have hp_eq : (⟨μ.real {ω | T k.1 ω = 1}, by simp⟩ : unitInterval) = p k :=
      Subtype.ext (hp k).symm
    rwa [hind_eq, hp_eq] at h1
  rw [show (fun ω ↦ ∑ k ∈ testsOf A i, T k ω) = fun ω ↦ ∑ k : testsOf A i, T k.1 ω from
    funext fun ω ↦ (Finset.sum_coe_sort (testsOf A i) (fun k ↦ T k ω)).symm]
  exact hind.hasLaw_sum_poissonBinomialMeasure hlaw

/-- Majority-vote false-alarm probability `alphaGT` for band `i` under test family `A` and
conditional test-positive probabilities `p0`. -/
def alphaGT {ι : Type*} [DecidableEq ι] {κ : ℕ} (A : Fin κ → Finset ι) (i : ι)
    (p0 : testsOf A i → unitInterval) : ℝ :=
  1 - (poissonBinomialMeasure p0).real (Set.Iic (Nat.ceil (((testsOf A i).card : ℚ) / 2) - 1))

/-- Definitional formula for `alphaGT`. -/
theorem alphaGT_def {ι : Type*} [DecidableEq ι] {κ : ℕ} (A : Fin κ → Finset ι) (i : ι)
    (p0 : testsOf A i → unitInterval) : alphaGT A i p0 = 1 - (poissonBinomialMeasure p0).real
      (Set.Iic (Nat.ceil (((testsOf A i).card : ℚ) / 2) - 1)) := rfl

/-- Evaluation lemma for `alphaGT`. -/
@[simp, grind =] theorem alphaGT_apply {ι : Type*} [DecidableEq ι] {κ : ℕ} (A : Fin κ → Finset ι)
    (i : ι) (p0 : testsOf A i → unitInterval) : alphaGT A i p0 =
      1 - (poissonBinomialMeasure p0).real
        (Set.Iic (Nat.ceil (((testsOf A i).card : ℚ) / 2) - 1)) := rfl

/-- Majority-vote missed-detection probability `betaGT` for band `i` under test family `A` and
conditional test-positive probabilities `p1`. -/
def betaGT {ι : Type*} [DecidableEq ι] {κ : ℕ} (A : Fin κ → Finset ι) (i : ι)
    (p1 : testsOf A i → unitInterval) : ℝ :=
  (poissonBinomialMeasure p1).real (Set.Iic (Nat.ceil (((testsOf A i).card : ℚ) / 2) - 1))

/-- Definitional formula for `betaGT`. -/
theorem betaGT_def {ι : Type*} [DecidableEq ι] {κ : ℕ} (A : Fin κ → Finset ι) (i : ι)
    (p1 : testsOf A i → unitInterval) :
    betaGT A i p1 = (poissonBinomialMeasure p1).real
      (Set.Iic (Nat.ceil (((testsOf A i).card : ℚ) / 2) - 1)) := rfl

/-- Evaluation lemma for `betaGT`. -/
@[simp, grind =] theorem betaGT_apply {ι : Type*} [DecidableEq ι] {κ : ℕ} (A : Fin κ → Finset ι)
    (i : ι) (p1 : testsOf A i → unitInterval) :
    betaGT A i p1 = (poissonBinomialMeasure p1).real
      (Set.Iic (Nat.ceil (((testsOf A i).card : ℚ) / 2) - 1)) := rfl

private lemma one_le_ceil_half_of_nonempty {α : Type*} {s : Finset α} (hs : s.Nonempty) :
    1 ≤ Nat.ceil ((s.card : ℚ) / 2) :=
  Nat.ceil_pos.mpr (div_pos (by exact_mod_cast Finset.card_pos.mpr hs) zero_lt_two)

/-- Conditional false-alarm probability of majority voting equals `alphaGT A i p0`. -/
theorem probReal_majorityVote_falseAlarm_eq_alphaGT {ι Ω : Type*} [Finite ι] [DecidableEq ι]
    [MeasurableSpace Ω] {κ : ℕ} {A : Fin κ → Finset ι} (hA : HasNoFourCycles A) (i : ι)
    {P : Measure Ω} {S : ι → Ω → Bool} (hS : ∀ j, Measurable (S j))
    {W : Fin κ → Ω → ℝ} (hW : ∀ k, Measurable (W k))
    (hSW : iIndepFun (Sum.elim (fun j ω ↦ Sum.inl (S j ω) : ι → Ω → Bool ⊕ ℝ)
      (fun k ω ↦ Sum.inr (W k ω))) P)
    (hb_pos : P {ω | S i ω = false} ≠ 0) {T : Fin κ → Ω → ℕ}
    (hT_det : ∀ k ∈ testsOf A i,
      ∃ g : (((A k).erase i → Bool) × ℝ) → ℕ, Measurable g ∧
        ∀ᵐ ω ∂P[|{ω | S i ω = false}], T k ω = g (fun j ↦ S j.1 ω, W k ω))
    (hT_bin : ∀ k ∈ testsOf A i, ∀ ω, T k ω = 0 ∨ T k ω = 1)
    (hT_meas : ∀ k ∈ testsOf A i, Measurable (T k))
    {p0 : testsOf A i → unitInterval}
    (hp0 : ∀ k : testsOf A i,
      (p0 k : ℝ) = (P[|{ω | S i ω = false}]).real {ω | T k.1 ω = 1}) :
    let cutoff := Nat.ceil (((testsOf A i).card : ℚ) / 2) - 1
    (P[|{ω | S i ω = false}]).real {ω | cutoff < ∑ k ∈ testsOf A i, T k ω} = alphaGT A i p0 ∧
    ((testsOf A i).Nonempty →
      (P[|{ω | S i ω = false}]).real
        {ω | Nat.ceil (((testsOf A i).card : ℚ) / 2) ≤ ∑ k ∈ testsOf A i, T k ω} =
        alphaGT A i p0) := by
  dsimp only; set cutoff := Nat.ceil (((testsOf A i).card : ℚ) / 2) - 1
  have hsum := hasLaw_sum_testsOf_cond hA i false hS hW hSW hb_pos hT_det hT_bin hT_meas hp0
  have h1 : (P[|{ω | S i ω = false}]).real {ω | cutoff < ∑ k ∈ testsOf A i, T k ω} =
      alphaGT A i p0 := by
    rw [hsum.measureReal_eq (MeasurableSet.of_discrete),
      show {n : ℕ | cutoff < n} = (Set.Iic cutoff)ᶜ by ext n; simp,
      probReal_compl_eq_one_sub (MeasurableSet.of_discrete), alphaGT_apply]
  refine ⟨h1, fun hne ↦ ?_⟩
  have hceil_pos := one_le_ceil_half_of_nonempty hne
  rwa [show {ω | Nat.ceil (((testsOf A i).card : ℚ) / 2) ≤ ∑ k ∈ testsOf A i, T k ω} =
      {ω | cutoff < ∑ k ∈ testsOf A i, T k ω} by
    ext ω; simp only [Set.mem_ofPred_eq, cutoff]; omega]

/-- Conditional missed-detection probability of majority voting equals `betaGT A i p1`. -/
theorem probReal_majorityVote_miss_eq_betaGT {ι Ω : Type*} [Finite ι] [DecidableEq ι]
    [MeasurableSpace Ω] {κ : ℕ} {A : Fin κ → Finset ι} (hA : HasNoFourCycles A) (i : ι)
    {P : Measure Ω} {S : ι → Ω → Bool} (hS : ∀ j, Measurable (S j))
    {W : Fin κ → Ω → ℝ} (hW : ∀ k, Measurable (W k))
    (hSW : iIndepFun (Sum.elim (fun j ω ↦ Sum.inl (S j ω) : ι → Ω → Bool ⊕ ℝ)
      (fun k ω ↦ Sum.inr (W k ω))) P)
    (hb_pos : P {ω | S i ω = true} ≠ 0) {T : Fin κ → Ω → ℕ}
    (hT_det : ∀ k ∈ testsOf A i,
      ∃ g : (((A k).erase i → Bool) × ℝ) → ℕ, Measurable g ∧
        ∀ᵐ ω ∂P[|{ω | S i ω = true}], T k ω = g (fun j ↦ S j.1 ω, W k ω))
    (hT_bin : ∀ k ∈ testsOf A i, ∀ ω, T k ω = 0 ∨ T k ω = 1)
    (hT_meas : ∀ k ∈ testsOf A i, Measurable (T k))
    {p1 : testsOf A i → unitInterval}
    (hp1 : ∀ k : testsOf A i,
      (p1 k : ℝ) = (P[|{ω | S i ω = true}]).real {ω | T k.1 ω = 1}) :
    let cutoff := Nat.ceil (((testsOf A i).card : ℚ) / 2) - 1
    (P[|{ω | S i ω = true}]).real {ω | ∑ k ∈ testsOf A i, T k ω ≤ cutoff} = betaGT A i p1 ∧
    ((testsOf A i).Nonempty →
      (P[|{ω | S i ω = true}]).real
        {ω | ∑ k ∈ testsOf A i, T k ω < Nat.ceil (((testsOf A i).card : ℚ) / 2)} =
        betaGT A i p1) := by
  dsimp only; set cutoff := Nat.ceil (((testsOf A i).card : ℚ) / 2) - 1
  have hsum := hasLaw_sum_testsOf_cond hA i true hS hW hSW hb_pos hT_det hT_bin hT_meas hp1
  have h1 : (P[|{ω | S i ω = true}]).real {ω | ∑ k ∈ testsOf A i, T k ω ≤ cutoff} =
      betaGT A i p1 := by
    rw [betaGT_apply]
    exact hsum.measureReal_eq (MeasurableSet.of_discrete : MeasurableSet (Set.Iic cutoff))
  refine ⟨h1, fun hne ↦ ?_⟩
  have hceil_pos := one_le_ceil_half_of_nonempty hne
  rwa [show {ω | ∑ k ∈ testsOf A i, T k ω < Nat.ceil (((testsOf A i).card : ℚ) / 2)} =
      {ω | ∑ k ∈ testsOf A i, T k ω ≤ cutoff} by
    ext ω; simp only [Set.mem_ofPred_eq, cutoff]; omega]

private lemma measureReal_conv_bernoulli_Iic (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (r : unitInterval) (m : ℕ) :
    (μ ∗ Ber((1 : ℕ), 0, r)).real (Set.Iic m) =
      (r : ℝ) * (if m = 0 then 0 else μ.real (Set.Iic (m - 1))) +
        (1 - (r : ℝ)) * μ.real (Set.Iic m) := by
  have hcomm : μ ∗ Ber((1 : ℕ), 0, r) = Ber((1 : ℕ), 0, r) ∗ μ := Measure.conv_comm μ _
  have hsmul (c : ℝ≥0) (ν : Measure ℕ) : c • ν = (c : ℝ≥0∞) • ν := rfl
  have hdecomp : Ber((1 : ℕ), 0, r) ∗ μ =
      (unitInterval.toNNReal r • μ.map (1 + ·)) + (unitInterval.toNNReal (σ r) • μ) := by
    rw [bernoulliMeasure_def, Measure.add_conv, hsmul, hsmul, hsmul, hsmul,
      Measure.conv_smul_left, Measure.conv_smul_left, Measure.dirac_conv, Measure.dirac_zero_conv]
  rw [hcomm, hdecomp, measureReal_def, add_apply]
  simp only [smul_apply, smul_eq_mul, ENNReal.smul_def]
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _))
    (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal,
    unitInterval.coe_toNNReal, unitInterval.coe_toNNReal, unitInterval.coe_symm_eq,
    Measure.map_apply measurable_from_nat MeasurableSet.of_discrete,
    show (1 + · : ℕ → ℕ) ⁻¹' Set.Iic m = if m = 0 then ∅ else Set.Iic (m - 1) by
      ext y; by_cases hm : m = 0 <;> simp [hm]; omega]
  split_ifs <;> simp [measureReal_def]

private lemma measureReal_conv_bernoulli_Iic_le {μ ν : Measure ℕ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμν : ∀ k : ℕ, ν.real (Set.Iic k) ≤ μ.real (Set.Iic k))
    {p q : unitInterval} (hpq : (p : ℝ) ≤ (q : ℝ)) (m : ℕ) :
    (ν ∗ Ber((1 : ℕ), 0, q)).real (Set.Iic m) ≤ (μ ∗ Ber((1 : ℕ), 0, p)).real (Set.Iic m) := by
  rw [measureReal_conv_bernoulli_Iic ν q m, measureReal_conv_bernoulli_Iic μ p m]
  set a₁ := if m = 0 then 0 else ν.real (Set.Iic (m - 1))
  set b₁ := ν.real (Set.Iic m)
  set a₀ := if m = 0 then 0 else μ.real (Set.Iic (m - 1))
  set b₀ := μ.real (Set.Iic m)
  have ha1_le_b1 : a₁ ≤ b₁ := by
    dsimp [a₁, b₁]; split_ifs
    · exact measureReal_nonneg
    · exact measureReal_mono (Set.Iic_subset_Iic.mpr (Nat.sub_le m 1))
  have ha1_le_a0 : a₁ ≤ a₀ := by dsimp [a₁, a₀]; split_ifs <;> [exact le_rfl; exact hμν (m - 1)]
  have hp0 : 0 ≤ (p : ℝ) := p.2.1
  have hp1 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
  calc (q : ℝ) * a₁ + (1 - (q : ℝ)) * b₁ ≤ (p : ℝ) * a₁ + (1 - (p : ℝ)) * b₁ := by
        nlinarith [hpq, ha1_le_b1]
    _ ≤ (p : ℝ) * a₀ + (1 - (p : ℝ)) * b₀ := by nlinarith [hp0, hp1, ha1_le_a0, hμν m]

private lemma poissonBinomialMeasure_comp_equiv {α ι : Type*} [Fintype α] [Fintype ι]
    (e : α ≃ ι) (p : ι → unitInterval) :
    poissonBinomialMeasure (p ∘ e) = poissonBinomialMeasure p := by
  apply measure_eq_of_pgf_eqOn
  intro z _
  rw [pgf_poissonBinomialMeasure, pgf_poissonBinomialMeasure]
  exact Fintype.prod_equiv e _ _ fun _ ↦ rfl

private lemma poissonBinomialMeasure_real_Iic_antitone_fin :
    ∀ n : ℕ, ∀ (p q : Fin n → unitInterval), (∀ k, (p k : ℝ) ≤ (q k : ℝ)) → ∀ m : ℕ,
      (poissonBinomialMeasure q).real (Set.Iic m) ≤ (poissonBinomialMeasure p).real (Set.Iic m)
  | 0, p, q, _, _ => by
    rw [poissonBinomialMeasure_of_isEmpty p, poissonBinomialMeasure_of_isEmpty q]
  | n + 1, p, q, hpq, m => by
    rw [poissonBinomialMeasure_eq_conv_bernoulliMeasure (0 : Fin (n + 1)) p,
      poissonBinomialMeasure_eq_conv_bernoulliMeasure (0 : Fin (n + 1)) q]
    let e : Fin n ≃ {i : Fin (n + 1) // i ≠ 0} :=
      ⟨fun k ↦ ⟨k.succ, Fin.succ_ne_zero k⟩, fun i ↦ i.1.pred i.2,
        fun k ↦ Fin.pred_succ k, fun i ↦ Subtype.ext (Fin.succ_pred i.1 i.2)⟩
    rw [← poissonBinomialMeasure_comp_equiv e (fun i : {i : Fin (n + 1) // i ≠ 0} ↦ p i),
      ← poissonBinomialMeasure_comp_equiv e (fun i : {i : Fin (n + 1) // i ≠ 0} ↦ q i)]
    exact measureReal_conv_bernoulli_Iic_le
      (poissonBinomialMeasure_real_Iic_antitone_fin n _ _ fun k ↦ hpq (e k).1) (hpq 0) m

/-- **Poisson–Binomial stochastic monotonicity**: if `(p k : ℝ) ≤ (q k : ℝ)` coordinatewise, then
`(poissonBinomialMeasure q).real (Set.Iic m) ≤ (poissonBinomialMeasure p).real (Set.Iic m)` for
every cutoff `m : ℕ`. -/
theorem poissonBinomialMeasure_real_Iic_antitone {ι : Type*} [Fintype ι]
    {p q : ι → unitInterval} (hpq : ∀ k, (p k : ℝ) ≤ (q k : ℝ)) (m : ℕ) :
    (poissonBinomialMeasure q).real (Set.Iic m) ≤ (poissonBinomialMeasure p).real (Set.Iic m) := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  rw [← poissonBinomialMeasure_comp_equiv e p, ← poissonBinomialMeasure_comp_equiv e q]
  exact poissonBinomialMeasure_real_Iic_antitone_fin (Fintype.card ι) (p ∘ e) (q ∘ e)
    (fun k ↦ hpq (e k)) m

/-- Monotonicity of `alphaGT` in the single-test conditional positive probabilities `p`. -/
theorem alphaGT_monotone_in_pi {ι : Type*} [DecidableEq ι] {κ : ℕ} (A : Fin κ → Finset ι)
    (i : ι) {p q : testsOf A i → unitInterval} (hpq : ∀ k, (p k : ℝ) ≤ (q k : ℝ)) :
    alphaGT A i p ≤ alphaGT A i q := by
  rw [alphaGT_apply, alphaGT_apply]
  linarith [poissonBinomialMeasure_real_Iic_antitone hpq
    (Nat.ceil (((testsOf A i).card : ℚ) / 2) - 1)]

/-- Antitonicity of `betaGT` in the single-test conditional positive probabilities `p`. -/
theorem betaGT_antitone_in_pi {ι : Type*} [DecidableEq ι] {κ : ℕ} (A : Fin κ → Finset ι) (i : ι)
    {p q : testsOf A i → unitInterval} (hpq : ∀ k, (p k : ℝ) ≤ (q k : ℝ)) :
    betaGT A i q ≤ betaGT A i p := by
  rw [betaGT_apply, betaGT_apply]
  exact poissonBinomialMeasure_real_Iic_antitone hpq (Nat.ceil (((testsOf A i).card : ℚ) / 2) - 1)

end ConditionalIndependenceAndMajorityVote

/-! ### 3. Pairwise (`L = 2`) Group Testing, Optimal Weights, and Submodular Matching Bridge -/

section PairwiseGroupTesting

/-- For positive weights `b₁, b₂` and positive noise powers `n₁, n₂`, the pairwise worst-case SNR
increment `(min b₁ b₂ * φmin) / (b₁ * n₁ + b₂ * n₂)` is bounded above by `φmin / (n₁ + n₂)`
whenever `0 ≤ φmin`. -/
theorem pairThetaRatio_le_equalWeights {b₁ b₂ n₁ n₂ φmin : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hφ : 0 ≤ φmin) :
    (min b₁ b₂ * φmin) / (b₁ * n₁ + b₂ * n₂) ≤ φmin / (n₁ + n₂) := by
  have hden1 : 0 < b₁ * n₁ + b₂ * n₂ := by positivity
  have hden2 : 0 < n₁ + n₂ := by linarith
  rw [div_le_div_iff₀ hden1 hden2]
  have hmin : min b₁ b₂ * (n₁ + n₂) ≤ b₁ * n₁ + b₂ * n₂ := by
    have h1 : min b₁ b₂ * n₁ ≤ b₁ * n₁ := mul_le_mul_of_nonneg_right (min_le_left _ _) hn₁.le
    have h2 : min b₁ b₂ * n₂ ≤ b₂ * n₂ := mul_le_mul_of_nonneg_right (min_le_right _ _) hn₂.le
    linarith
  nlinarith [mul_le_mul_of_nonneg_right hmin hφ]

/-- Equality in `pairThetaRatio_le_equalWeights` holds if and only if `b₁ = b₂` (`0 < φmin`). -/
theorem pairThetaRatio_eq_iff {b₁ b₂ n₁ n₂ φmin : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hφ : 0 < φmin) :
    (min b₁ b₂ * φmin) / (b₁ * n₁ + b₂ * n₂) = φmin / (n₁ + n₂) ↔ b₁ = b₂ := by
  have hden1 : 0 < b₁ * n₁ + b₂ * n₂ := by positivity
  have hden2 : 0 < n₁ + n₂ := by linarith
  constructor
  · intro heq
    rw [div_eq_div_iff hden1.ne' hden2.ne'] at heq
    have hmul : min b₁ b₂ * (n₁ + n₂) = b₁ * n₁ + b₂ * n₂ := mul_right_cancel₀ hφ.ne' (by linarith)
    have h1 : min b₁ b₂ * n₁ ≤ b₁ * n₁ := mul_le_mul_of_nonneg_right (min_le_left _ _) hn₁.le
    have h2 : min b₁ b₂ * n₂ ≤ b₂ * n₂ := mul_le_mul_of_nonneg_right (min_le_right _ _) hn₂.le
    have hm1 : min b₁ b₂ = b₁ := mul_right_cancel₀ hn₁.ne' (by linarith)
    have hm2 : min b₁ b₂ = b₂ := mul_right_cancel₀ hn₂.ne' (by linarith)
    exact hm1.symm.trans hm2
  · rintro rfl; rw [min_self]; field_simp [hb₁.ne', hden2.ne']

/-- Monotonicity of `alphaDI γ τ` in the SNR ratio `τ`: if `1 < τ₁ ≤ τ₂` and `γ` lies in the
GLRT regime `0 < γ ≤ τ₁⁻¹ * Real.exp (τ₁ - 1)`, then `alphaDI γ τ₂ ≤ alphaDI γ τ₁`. -/
theorem alphaDI_antitone_tau_on_glrt {γ τ₁ τ₂ : ℝ} (hτ₁ : 1 < τ₁) (hτ : τ₁ ≤ τ₂)
    (hγ0 : 0 < γ) (hγ : γ ≤ τ₁⁻¹ * Real.exp (τ₁ - 1)) : alphaDI γ τ₂ ≤ alphaDI γ τ₁ := by
  have hτ₁_pos : 0 < τ₁ := zero_lt_one.trans hτ₁
  have hτ₂ : 1 < τ₂ := lt_of_lt_of_le hτ₁ hτ
  have hτ₂_pos : 0 < τ₂ := zero_lt_one.trans hτ₂
  rcases le_or_gt (γ * τ₁) 1 with hmul | hmul
  · rw [alphaDI_eq_one_of_mul_le_one hγ0 hτ₁ hmul]; exact alphaDI_le_one γ τ₂
  · have hmul₂ : 1 < γ * τ₂ := lt_of_lt_of_le hmul (mul_le_mul_of_nonneg_left hτ hγ0.le)
    rw [alphaDI_eq_rpow_of_one_lt_mul hτ₁ hmul, alphaDI_eq_rpow_of_one_lt_mul hτ₂ hmul₂,
      Real.rpow_def_of_pos (zero_lt_one.trans hmul), Real.rpow_def_of_pos (zero_lt_one.trans hmul₂),
      Real.exp_le_exp]
    have hgt₁ : 0 < γ * τ₁ := zero_lt_one.trans hmul
    have hlog₁ : Real.log (γ * τ₁) ≤ τ₁ - 1 := by
      rw [Real.log_le_iff_le_exp hgt₁]
      calc γ * τ₁ ≤ (τ₁⁻¹ * Real.exp (τ₁ - 1)) * τ₁ := mul_le_mul_of_nonneg_right hγ hτ₁_pos.le
        _ = Real.exp (τ₁ - 1) := by field_simp [hτ₁_pos.ne']
    have hlog_div : Real.log (γ * τ₂) = Real.log (γ * τ₁) - Real.log (τ₁ / τ₂) := by
      rw [← Real.log_div hgt₁.ne' (div_pos hτ₁_pos hτ₂_pos).ne']
      congr 1; field_simp [hτ₁_pos.ne', hτ₂_pos.ne']
    have h1 : 0 < τ₁ - 1 := sub_pos.mpr hτ₁
    have h2 : 0 < τ₂ - 1 := sub_pos.mpr hτ₂
    have hcoef : τ₂ / (τ₂ - 1) - τ₁ / (τ₁ - 1) ≤ 0 := by
      rw [show τ₂ / (τ₂ - 1) - τ₁ / (τ₁ - 1) = -((τ₂ - τ₁) / ((τ₁ - 1) * (τ₂ - 1))) by
        field_simp [h1.ne', h2.ne']; ring, neg_nonpos]
      exact div_nonneg (sub_nonneg.mpr hτ) (mul_pos h1 h2).le
    have hstep1 : -(τ₂ - τ₁) / (τ₂ - 1) ≤ (τ₂ / (τ₂ - 1) - τ₁ / (τ₁ - 1)) * Real.log (γ * τ₁) := by
      calc -(τ₂ - τ₁) / (τ₂ - 1) = (τ₂ / (τ₂ - 1) - τ₁ / (τ₁ - 1)) * (τ₁ - 1) := by
            field_simp [h1.ne', h2.ne']; ring
        _ ≤ _ := mul_le_mul_of_nonpos_left hlog₁ hcoef
    have hstep2 : (τ₂ - τ₁) / (τ₂ - 1) ≤ -(τ₂ / (τ₂ - 1) * Real.log (τ₁ / τ₂)) := by
      rw [show (τ₂ - τ₁) / (τ₂ - 1) = -(τ₂ / (τ₂ - 1) * (τ₁ / τ₂ - 1)) by
        field_simp [h2.ne', hτ₂_pos.ne']; ring, neg_le_neg_iff]
      exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hτ₁_pos hτ₂_pos))
        (div_pos hτ₂_pos h2).le
    have hzero : -(τ₂ - τ₁) / (τ₂ - 1) + (τ₂ - τ₁) / (τ₂ - 1) = 0 := by ring
    rw [hlog_div]; nlinarith [mul_le_mul_of_nonneg_left (le_refl (1 : ℝ)) zero_le_one]

/-- Equal mixing weights minimize the pairwise false-alarm probability `alphaDI` for any threshold
`γ` in the GLRT regime. -/
theorem alphaDI_pair_equalWeights_le {b₁ b₂ n₁ n₂ φmin γ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hφ : 0 < φmin) (hγ0 : 0 < γ)
    (hγ : let τ_b := 1 + (min b₁ b₂ * φmin) / (b₁ * n₁ + b₂ * n₂)
      γ ≤ τ_b⁻¹ * Real.exp (τ_b - 1)) :
    alphaDI γ (1 + φmin / (n₁ + n₂)) ≤
      alphaDI γ (1 + (min b₁ b₂ * φmin) / (b₁ * n₁ + b₂ * n₂)) := by
  have hratio_pos : 0 < (min b₁ b₂ * φmin) / (b₁ * n₁ + b₂ * n₂) :=
    div_pos (mul_pos (lt_min hb₁ hb₂) hφ) (by positivity)
  exact alphaDI_antitone_tau_on_glrt (by linarith)
    (by linarith [pairThetaRatio_le_equalWeights hb₁ hb₂ hn₁ hn₂ hφ.le]) hγ0 hγ

/-- Optimal likelihood-ratio threshold `γ_{ij}` for a pairwise group test `{i, j}`. -/
def thresholdGammaPair {ι : Type*} (ω r ρ : ι → ℝ) (i j : ι) : ℝ :=
  (ω i * ω j * (r i + r j)) /
    ((1 - ω i) * (|ρ i| - ω j * r j) + (1 - ω j) * (|ρ j| - ω i * r i))

/-- Definitional formula for `thresholdGammaPair`. -/
theorem thresholdGammaPair_def {ι : Type*} (ω r ρ : ι → ℝ) (i j : ι) :
    thresholdGammaPair ω r ρ i j = (ω i * ω j * (r i + r j)) /
      ((1 - ω i) * (|ρ i| - ω j * r j) + (1 - ω j) * (|ρ j| - ω i * r i)) := rfl

/-- Evaluation lemma for `thresholdGammaPair`. -/
@[simp, grind =] theorem thresholdGammaPair_apply {ι : Type*} (ω r ρ : ι → ℝ) (i j : ι) :
    thresholdGammaPair ω r ρ i j = (ω i * ω j * (r i + r j)) /
      ((1 - ω i) * (|ρ i| - ω j * r j) + (1 - ω j) * (|ρ j| - ω i * r i)) := rfl

/-- Symmetry of `thresholdGammaPair` in `(i, j)`. -/
theorem thresholdGammaPair_comm {ι : Type*} (ω r ρ : ι → ℝ) (i j : ι) :
    thresholdGammaPair ω r ρ i j = thresholdGammaPair ω r ρ j i := by
  rw [thresholdGammaPair_apply, thresholdGammaPair_apply]; ring

/-- Per-slot expected utility `u_{ij}^{GT}(α, βmax)` of a pairwise group test on `{i, j}`. -/
def unitUtilityGT {ι : Type*} (ω r ρ : ι → ℝ) (α βmax : ℝ) (i j : ι) : ℝ :=
  ω i * ω j * (r i + r j) * (1 - α) + (ω i * (1 - ω j) * (r i + ρ j) +
    ω j * (1 - ω i) * (r j + ρ i) + (1 - ω i) * (1 - ω j) * (ρ i + ρ j)) * βmax

/-- Definitional formula for `unitUtilityGT`. -/
theorem unitUtilityGT_def {ι : Type*} (ω r ρ : ι → ℝ) (α βmax : ℝ) (i j : ι) :
    unitUtilityGT ω r ρ α βmax i j =
      ω i * ω j * (r i + r j) * (1 - α) + (ω i * (1 - ω j) * (r i + ρ j) +
        ω j * (1 - ω i) * (r j + ρ i) + (1 - ω i) * (1 - ω j) * (ρ i + ρ j)) * βmax := rfl

/-- Evaluation lemma for `unitUtilityGT`. -/
@[simp, grind =] theorem unitUtilityGT_apply {ι : Type*} (ω r ρ : ι → ℝ) (α βmax : ℝ) (i j : ι) :
    unitUtilityGT ω r ρ α βmax i j =
      ω i * ω j * (r i + r j) * (1 - α) + (ω i * (1 - ω j) * (r i + ρ j) +
        ω j * (1 - ω i) * (r j + ρ i) + (1 - ω i) * (1 - ω j) * (ρ i + ρ j)) * βmax := rfl

/-- Symmetry of `unitUtilityGT` in `(i, j)`. -/
theorem unitUtilityGT_comm {ι : Type*} (ω r ρ : ι → ℝ) (α βmax : ℝ) (i j : ι) :
    unitUtilityGT ω r ρ α βmax i j = unitUtilityGT ω r ρ α βmax j i := by
  rw [unitUtilityGT_apply, unitUtilityGT_apply]; ring

/-- Worst-case per-slot expected utility of a pairwise group test `{i, j}` at threshold
`thresholdGammaPair ω r ρ i j` and minimum SNR ratio `τ = 1 + φmin / (n_i + n_j)`. -/
def pairUnitUtility {ι : Type*} (ω r ρ : ι → ℝ) (τ : ℝ) (i j : ι) : ℝ :=
  let γ := thresholdGammaPair ω r ρ i j
  unitUtilityGT ω r ρ (alphaDI γ τ) (betaMaxDI γ τ) i j

/-- Definitional formula for `pairUnitUtility`. -/
theorem pairUnitUtility_def {ι : Type*} (ω r ρ : ι → ℝ) (τ : ℝ) (i j : ι) :
    pairUnitUtility ω r ρ τ i j = let γ := thresholdGammaPair ω r ρ i j
      unitUtilityGT ω r ρ (alphaDI γ τ) (betaMaxDI γ τ) i j := rfl

/-- Evaluation lemma for `pairUnitUtility`. -/
@[simp, grind =] theorem pairUnitUtility_apply {ι : Type*} (ω r ρ : ι → ℝ) (τ : ℝ) (i j : ι) :
    pairUnitUtility ω r ρ τ i j = unitUtilityGT ω r ρ (alphaDI (thresholdGammaPair ω r ρ i j) τ)
      (betaMaxDI (thresholdGammaPair ω r ρ i j) τ) i j := rfl

/-- Symmetry of `pairUnitUtility` in `(i, j)`. -/
theorem pairUnitUtility_comm {ι : Type*} (ω r ρ : ι → ℝ) (τ : ℝ) (i j : ι) :
    pairUnitUtility ω r ρ τ i j = pairUnitUtility ω r ρ τ j i := by
  rw [pairUnitUtility_apply, pairUnitUtility_apply, thresholdGammaPair_comm, unitUtilityGT_comm]

private lemma pair_denom_pos_of_assumption1 {ι : Type*} {ω r ρ : ι → ℝ} {i j : ι}
    (hri : 0 < r i) (hrj : 0 < r j) (hρi : ρ i < 0) (hρj : ρ j < 0)
    (hωi0 : 0 < ω i) (hωj0 : 0 < ω j)
    (hωi1 : ω i < (-ρ i) / (-ρ i + r i)) (hωj1 : ω j < (-ρ j) / (-ρ j + r j)) :
    0 < (1 - ω i) * (|ρ i| - ω j * r j) + (1 - ω j) * (|ρ j| - ω i * r i) ∧
      ω i * ω j * (r i + r j) <
        (1 - ω i) * (|ρ i| - ω j * r j) + (1 - ω j) * (|ρ j| - ω i * r i) := by
  have hi : 0 < (1 - ω i) * (-ρ i) - ω i * r i := by
    have hmul := (lt_div_iff₀ (by linarith : 0 < -ρ i + r i)).mp hωi1; linarith
  have hj : 0 < (1 - ω j) * (-ρ j) - ω j * r j := by
    have hmul := (lt_div_iff₀ (by linarith : 0 < -ρ j + r j)).mp hωj1; linarith
  have hnum : 0 < ω i * ω j * (r i + r j) := by positivity
  have hsub : ((1 - ω i) * (|ρ i| - ω j * r j) + (1 - ω j) * (|ρ j| - ω i * r i)) -
      ω i * ω j * (r i + r j) =
      ((1 - ω i) * (-ρ i) - ω i * r i) + ((1 - ω j) * (-ρ j) - ω j * r j) := by
    rw [abs_of_neg hρi, abs_of_neg hρj]; ring
  exact ⟨by linarith, by linarith⟩

/-- Under the spectrum sensing no-sensing-no-utility condition for bands `i` and `j`, the pairwise
optimal threshold `thresholdGammaPair ω r ρ i j` lies strictly inside `(0, 1)`. -/
theorem thresholdGammaPair_mem_Ioo_of_assumption1 {ι : Type*} {ω r ρ : ι → ℝ} {i j : ι}
    (hri : 0 < r i) (hrj : 0 < r j) (hρi : ρ i < 0) (hρj : ρ j < 0)
    (hωi0 : 0 < ω i) (hωj0 : 0 < ω j)
    (hωi1 : ω i < (-ρ i) / (-ρ i + r i)) (hωj1 : ω j < (-ρ j) / (-ρ j + r j)) :
    thresholdGammaPair ω r ρ i j ∈ Set.Ioo 0 1 := by
  obtain ⟨hden_pos, hlt⟩ := pair_denom_pos_of_assumption1 hri hrj hρi hρj hωi0 hωj0 hωi1 hωj1
  have hnum_pos : 0 < ω i * ω j * (r i + r j) := by positivity
  rw [thresholdGammaPair_apply]
  exact ⟨div_pos hnum_pos hden_pos, (div_lt_one hden_pos).mpr hlt⟩

/-- Under the spectrum sensing no-sensing-no-utility condition and `1 < τ`, `thresholdGammaPair`
satisfies the GLRT regime bound `thresholdGammaPair < τ⁻¹ * Real.exp (τ - 1)`. -/
theorem thresholdGammaPair_lt_inv_mul_exp {ι : Type*} {ω r ρ : ι → ℝ} {i j : ι} {τ : ℝ}
    (hri : 0 < r i) (hrj : 0 < r j) (hρi : ρ i < 0) (hρj : ρ j < 0)
    (hωi0 : 0 < ω i) (hωj0 : 0 < ω j)
    (hωi1 : ω i < (-ρ i) / (-ρ i + r i)) (hωj1 : ω j < (-ρ j) / (-ρ j + r j)) (hτ : 1 < τ) :
    thresholdGammaPair ω r ρ i j < τ⁻¹ * Real.exp (τ - 1) :=
  (thresholdGammaPair_mem_Ioo_of_assumption1 hri hrj hρi hρj hωi0 hωj0 hωi1 hωj1).2.trans
    (one_lt_inv_mul_exp_sub_one hτ)

/-- Factoring `unitUtilityGT` around `thresholdGammaPair`: whenever `ρ i ≤ 0`, `ρ j ≤ 0`, and
the threshold denominator `D` is nonzero, `unitUtilityGT = D * (thresholdGammaPair * (1 - α) -
βmax)`. -/
theorem unitUtilityGT_eq_factored {ι : Type*} (ω r ρ : ι → ℝ) (α βmax : ℝ) {i j : ι}
    (hρi : ρ i ≤ 0) (hρj : ρ j ≤ 0)
    (hden : (1 - ω i) * (|ρ i| - ω j * r j) + (1 - ω j) * (|ρ j| - ω i * r i) ≠ 0) :
    unitUtilityGT ω r ρ α βmax i j =
      ((1 - ω i) * (|ρ i| - ω j * r j) + (1 - ω j) * (|ρ j| - ω i * r i)) *
        (thresholdGammaPair ω r ρ i j * (1 - α) - βmax) := by
  set D := (1 - ω i) * (|ρ i| - ω j * r j) + (1 - ω j) * (|ρ j| - ω i * r i)
  have hmul : D * thresholdGammaPair ω r ρ i j = ω i * ω j * (r i + r j) := by
    rw [thresholdGammaPair_apply]; exact mul_div_cancel₀ _ hden
  have hD_neg : -D = ω i * (1 - ω j) * (r i + ρ j) + ω j * (1 - ω i) * (r j + ρ i) +
      (1 - ω i) * (1 - ω j) * (ρ i + ρ j) := by
    dsimp only [D]; rw [abs_of_nonpos hρi, abs_of_nonpos hρj]; ring
  calc unitUtilityGT ω r ρ α βmax i j
      = ω i * ω j * (r i + r j) * (1 - α) + (-D) * βmax := by rw [unitUtilityGT_apply, hD_neg]
    _ = (D * thresholdGammaPair ω r ρ i j) * (1 - α) - D * βmax := by rw [hmul]; ring
    _ = D * (thresholdGammaPair ω r ρ i j * (1 - α) - βmax) := by ring

private lemma glrt_factor_le_threshold {γ₀ τ a : ℝ} (hγ₀ : 0 < γ₀) (hτ : 1 < τ)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    γ₀ * (1 - a) - (1 - a ^ (1 / τ)) ≤ γ₀ * (1 - alphaDI γ₀ τ) - betaMaxDI γ₀ τ := by
  have hτ0 : 0 < τ := zero_lt_one.trans hτ
  have hτ1 : 0 < τ - 1 := sub_pos.mpr hτ
  have hw1 : 0 ≤ 1 / τ := (one_div_pos.mpr hτ0).le
  have hw2 : 0 ≤ (τ - 1) / τ := div_nonneg hτ1.le hτ0.le
  have hws : 1 / τ + (τ - 1) / τ = 1 := by field_simp [hτ0.ne']; ring
  rw [betaMaxDI_def]
  rcases le_or_gt (γ₀ * τ) 1 with hmul | hmul
  · rw [alphaDI_eq_one_of_mul_le_one hγ₀ hτ hmul, Real.one_rpow]
    have hamgm := Real.geom_mean_le_arith_mean2_weighted hw1 hw2 ha0 zero_le_one hws
    rw [Real.one_rpow, mul_one, mul_one] at hamgm
    have hγτ : γ₀ ≤ 1 / τ := (le_div_iff₀ hτ0).mpr (by simpa using hmul)
    have hdiff : γ₀ * (1 - a) ≤ (1 / τ) * (1 - a) :=
      mul_le_mul_of_nonneg_right hγτ (sub_nonneg.mpr ha1)
    have heq : (1 / τ) * a + (τ - 1) / τ = 1 - (1 / τ) * (1 - a) := by
      field_simp [hτ0.ne']; ring
    linarith
  · rw [alphaDI_eq_rpow_of_one_lt_mul hτ hmul]
    set a₀ := (γ₀ * τ) ^ (-(τ / (τ - 1)))
    have hgt0 : 0 < γ₀ * τ := mul_pos hγ₀ hτ0
    have ha₀_pos : 0 < a₀ := Real.rpow_pos_of_pos hgt0 _
    have hamgm := Real.geom_mean_le_arith_mean2_weighted hw1 hw2 (div_nonneg ha0 ha₀_pos.le)
      zero_le_one hws
    rw [Real.one_rpow, mul_one, mul_one, Real.div_rpow ha0 ha₀_pos.le] at hamgm
    have ha₀r_pos : 0 < a₀ ^ (1 / τ) := Real.rpow_pos_of_pos ha₀_pos _
    have hmul_amgm := mul_le_mul_of_nonneg_right hamgm ha₀r_pos.le
    rw [div_mul_cancel₀ _ ha₀r_pos.ne'] at hmul_amgm
    have hratio : a₀ ^ (1 / τ) / a₀ = γ₀ * τ := by
      dsimp [a₀]; rw [← Real.rpow_mul hgt0.le, ← Real.rpow_sub hgt0,
        show -(τ / (τ - 1)) * (1 / τ) - -(τ / (τ - 1)) = 1 by
          field_simp [hτ0.ne', hτ1.ne']; ring, Real.rpow_one]
    have hrhs_eq : ((1 / τ) * (a / a₀) + (τ - 1) / τ) * a₀ ^ (1 / τ) =
        γ₀ * a + (a₀ ^ (1 / τ) - γ₀ * a₀) := by
      have h1 : (1 / τ) * (a / a₀) * a₀ ^ (1 / τ) = (1 / τ) * a * (a₀ ^ (1 / τ) / a₀) := by ring
      have h2 : ((τ - 1) / τ) * a₀ ^ (1 / τ) =
          a₀ ^ (1 / τ) - (1 / τ) * a₀ * (a₀ ^ (1 / τ) / a₀) := by field_simp [hτ0.ne', ha₀_pos.ne']
      rw [add_mul, h1, h2, hratio]; field_simp [hτ0.ne']
    rw [hrhs_eq] at hmul_amgm; linarith

/-- **Optimality of `thresholdGammaPair`**: under the spectrum sensing no-sensing-no-utility
condition for bands `i, j` and `1 < τ`, the threshold `thresholdGammaPair ω r ρ i j` maximizes
`unitUtilityGT ω r ρ (alphaDI γ τ) (betaMaxDI γ τ) i j` over all `γ > 0`. -/
theorem unitUtilityGT_le_pairUnitUtility {ι : Type*} {ω r ρ : ι → ℝ} {i j : ι} {γ τ : ℝ}
    (hri : 0 < r i) (hrj : 0 < r j) (hρi : ρ i < 0) (hρj : ρ j < 0)
    (hωi0 : 0 < ω i) (hωj0 : 0 < ω j)
    (hωi1 : ω i < (-ρ i) / (-ρ i + r i)) (hωj1 : ω j < (-ρ j) / (-ρ j + r j))
    (hγ : 0 < γ) (hτ : 1 < τ) :
    unitUtilityGT ω r ρ (alphaDI γ τ) (betaMaxDI γ τ) i j ≤ pairUnitUtility ω r ρ τ i j := by
  obtain ⟨hden_pos, _⟩ := pair_denom_pos_of_assumption1 hri hrj hρi hρj hωi0 hωj0 hωi1 hωj1
  have hγ₀ := thresholdGammaPair_mem_Ioo_of_assumption1 hri hrj hρi hρj hωi0 hωj0 hωi1 hωj1
  rw [pairUnitUtility_apply, unitUtilityGT_eq_factored ω r ρ _ _ hρi.le hρj.le hden_pos.ne',
    unitUtilityGT_eq_factored ω r ρ _ _ hρi.le hρj.le hden_pos.ne']
  refine mul_le_mul_of_nonneg_left ?_ hden_pos.le
  rw [betaMaxDI_def (γ := γ)]
  exact glrt_factor_le_threshold hγ₀.1 hτ
    (alphaDI_pos hγ (zero_lt_one.trans hτ)).le (alphaDI_le_one γ τ)

/-- **Nonnegativity of pairwise group-testing utility**: under the spectrum sensing
no-sensing-no-utility condition for bands `i, j` and `1 < τ`, `0 ≤ pairUnitUtility ω r ρ τ i j`. -/
theorem unitUtilityGT_nonneg {ι : Type*} {ω r ρ : ι → ℝ} {i j : ι} {τ : ℝ}
    (hri : 0 < r i) (hrj : 0 < r j) (hρi : ρ i < 0) (hρj : ρ j < 0)
    (hωi0 : 0 < ω i) (hωj0 : 0 < ω j)
    (hωi1 : ω i < (-ρ i) / (-ρ i + r i)) (hωj1 : ω j < (-ρ j) / (-ρ j + r j)) (hτ : 1 < τ) :
    0 ≤ pairUnitUtility ω r ρ τ i j := by
  have hτ0 : 0 < τ := zero_lt_one.trans hτ
  have hinv_pos : 0 < τ⁻¹ := inv_pos.mpr hτ0
  have hopt := unitUtilityGT_le_pairUnitUtility hri hrj hρi hρj hωi0 hωj0 hωi1 hωj1 hinv_pos hτ
  have hα : alphaDI τ⁻¹ τ = 1 :=
    alphaDI_eq_one_of_mul_le_one hinv_pos hτ (by rw [inv_mul_cancel₀ hτ0.ne'])
  have hβ : betaMaxDI τ⁻¹ τ = 0 := by rw [betaMaxDI_def, hα, Real.one_rpow, sub_self]
  rw [unitUtilityGT_apply, hα, hβ] at hopt
  simpa using hopt

/-- Per-slot test utility `u_c` constructed from the problem parameters `(ω, r, ρ, n, φmin)` for
direct inspection singletons `{i}` and pairwise group tests `{i, j}` (`0` on other test sizes). -/
def testUtilityFromParams {ι : Type*} [DecidableEq ι] (ω r ρ n : ι → ℝ) (φmin : ℝ)
    (c : Finset ι) : ℝ :=
  if c.card = 1 then
    ∑ i ∈ c, unitUtilityDI .spectrumSensing (ω i) (r i) (ρ i) (1 + φmin / n i)
  else if c.card = 2 then
    (1 / 2 : ℝ) * ∑ i ∈ c, ∑ j ∈ c.erase i, pairUnitUtility ω r ρ (1 + φmin / (n i + n j)) i j
  else 0

/-- Definitional formula for `testUtilityFromParams`. -/
theorem testUtilityFromParams_def {ι : Type*} [DecidableEq ι] (ω r ρ n : ι → ℝ) (φmin : ℝ)
    (c : Finset ι) : testUtilityFromParams ω r ρ n φmin c = if c.card = 1 then
      ∑ i ∈ c, unitUtilityDI .spectrumSensing (ω i) (r i) (ρ i) (1 + φmin / n i)
    else if c.card = 2 then
      (1 / 2 : ℝ) * ∑ i ∈ c, ∑ j ∈ c.erase i, pairUnitUtility ω r ρ (1 + φmin / (n i + n j)) i j
    else 0 := rfl

/-- Evaluation of `testUtilityFromParams` on a singleton `{i}` recovers `unitUtilityDI`. -/
@[simp, grind =] theorem testUtilityFromParams_singleton {ι : Type*} [DecidableEq ι]
    (ω r ρ n : ι → ℝ) (φmin : ℝ) (i : ι) : testUtilityFromParams ω r ρ n φmin {i} =
      unitUtilityDI .spectrumSensing (ω i) (r i) (ρ i) (1 + φmin / n i) := by
  rw [testUtilityFromParams_def]; simp

/-- Evaluation of `testUtilityFromParams` on a pair `{i, j}` (`i ≠ j`) recovers
`pairUnitUtility`. -/
@[simp, grind =] theorem testUtilityFromParams_pair {ι : Type*} [DecidableEq ι]
    (ω r ρ n : ι → ℝ) (φmin : ℝ) {i j : ι} (hij : i ≠ j) :
    testUtilityFromParams ω r ρ n φmin {i, j} =
      pairUnitUtility ω r ρ (1 + φmin / (n i + n j)) i j := by
  rw [testUtilityFromParams_def, ite_eq_right (by rw [Finset.card_pair hij]; omega),
    ite_eq_left (Finset.card_pair hij), Finset.sum_pair hij,
    Finset.erase_insert (Finset.notMem_singleton.mpr hij),
    show ({i, j} : Finset ι).erase j = {i} by
      rw [Finset.pair_comm, Finset.erase_insert (Finset.notMem_singleton.mpr hij.symm)],
    Finset.sum_singleton, Finset.sum_singleton,
    pairUnitUtility_comm ω r ρ (1 + φmin / (n j + n i)) j i, add_comm (n j) (n i)]
  ring

/-- Global nonnegativity of `testUtilityFromParams` under the standing spectrum sensing
assumptions. -/
theorem testUtilityFromParams_nonneg {ι : Type*} [DecidableEq ι] {ω r ρ n : ι → ℝ} {φmin : ℝ}
    (hr : ∀ i, 0 < r i) (hρ : ∀ i, ρ i < 0) (hω0 : ∀ i, 0 < ω i)
    (hω1 : ∀ i, ω i < (-ρ i) / (-ρ i + r i)) (hn : ∀ i, 0 < n i) (hφ : 0 < φmin)
    (c : Finset ι) : 0 ≤ testUtilityFromParams ω r ρ n φmin c := by
  have hω_lt1 : ∀ i, ω i < 1 := fun i ↦
    (hω1 i).trans ((div_lt_one (by linarith [hr i, hρ i])).mpr (by linarith [hr i]))
  rw [testUtilityFromParams_def]
  split_ifs
  · exact Finset.sum_nonneg fun i _ ↦ unitUtilityDI_nonneg .spectrumSensing (hr i) (hρ i)
      (hω0 i) (hω_lt1 i) (by linarith [div_pos hφ (hn i)])
  · exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      unitUtilityGT_nonneg (hr i) (hr j) (hρ i) (hρ j) (hω0 i) (hω0 j) (hω1 i) (hω1 j)
        (by linarith [div_pos hφ (add_pos (hn i) (hn j))]))
  · exact le_rfl

/-- Candidate family of all singleton and pairwise group tests from a finite band set `bands`. -/
def pairwiseAndSingletonTests {ι : Type*} [DecidableEq ι] (bands : Finset ι) :
    Finset (Finset ι) := bands.powersetCard 1 ∪ bands.powersetCard 2

/-- Definitional formula for `pairwiseAndSingletonTests`. -/
theorem pairwiseAndSingletonTests_def {ι : Type*} [DecidableEq ι] (bands : Finset ι) :
    pairwiseAndSingletonTests bands = bands.powersetCard 1 ∪ bands.powersetCard 2 := rfl

/-- Membership characterization for `pairwiseAndSingletonTests`. -/
@[simp, grind =] theorem mem_pairwiseAndSingletonTests_iff {ι : Type*} [DecidableEq ι]
    {bands : Finset ι} {c : Finset ι} :
    c ∈ pairwiseAndSingletonTests bands ↔ c ⊆ bands ∧ (c.card = 1 ∨ c.card = 2) := by
  rw [pairwiseAndSingletonTests_def, Finset.mem_union, Finset.mem_powersetCard,
    Finset.mem_powersetCard]; tauto

/-- Every test in `pairwiseAndSingletonTests bands` is nonempty and has cardinality at most `2`. -/
theorem nonempty_and_card_le_two_of_mem_pairwiseAndSingletonTests {ι : Type*} [DecidableEq ι]
    {bands : Finset ι} {c : Finset ι} (hc : c ∈ pairwiseAndSingletonTests bands) :
    c.Nonempty ∧ c.card ≤ 2 := by
  rw [mem_pairwiseAndSingletonTests_iff] at hc
  rcases hc.2 with h1 | h2 <;> exact ⟨Finset.card_pos.mp (by omega), by omega⟩

/-- Submodularity of the penalized group-testing objective instantiated on
`testUtilityFromParams`. -/
theorem isSubmodular_penalizedGtUtility_fromParams {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : ℝ) {ω r ρ n : ι → ℝ} {φmin M : ℝ}
    (hr : ∀ i, 0 < r i) (hρ : ∀ i, ρ i < 0) (hω0 : ∀ i, 0 < ω i)
    (hω1 : ∀ i, ω i < (-ρ i) / (-ρ i + r i)) (hn : ∀ i, 0 < n i) (hφ : 0 < φmin)
    (hM : 0 ≤ M) :
    TauCeti.IsSubmodular (penalizedGtUtility K (testUtilityFromParams ω r ρ n φmin) M) :=
  isSubmodular_penalizedGtUtility K (testUtilityFromParams_nonneg hr hρ hω0 hω1 hn hφ) hM

/-- Exact penalty equivalence instantiated on `testUtilityFromParams` and `T0`. -/
theorem exists_penalty_equiv_fromParams {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : ℝ) (hK : 0 ≤ K) (ω r ρ n : ι → ℝ) (φmin : ℝ) (T0 : Finset (Finset ι))
    (hr : ∀ i, 0 < r i) (hρ : ∀ i, ρ i < 0) (hω0 : ∀ i, 0 < ω i)
    (hω1 : ∀ i, ω i < (-ρ i) / (-ρ i + r i)) (hn : ∀ i, 0 < n i) (hφ : 0 < φmin) :
    ∃ M_star : ℝ, 0 < M_star ∧ ∀ M : ℝ, M_star < M →
      (∀ C ⊆ T0, ¬ IsTestFeasible C → ∃ C_feas ⊆ C, IsTestFeasible C_feas ∧
        penalizedGtUtility K (testUtilityFromParams ω r ρ n φmin) M C <
          penalizedGtUtility K (testUtilityFromParams ω r ρ n φmin) M C_feas) ∧
      (∀ C : Finset (Finset ι),
        (C ∈ T0.powerset ∧ ∀ C' ∈ T0.powerset,
            penalizedGtUtility K (testUtilityFromParams ω r ρ n φmin) M C' ≤
              penalizedGtUtility K (testUtilityFromParams ω r ρ n φmin) M C) ↔
          (IsTestFeasible C ∧ C ∈ T0.powerset ∧ ∀ C' ∈ T0.powerset, IsTestFeasible C' →
            gtUtility K (testUtilityFromParams ω r ρ n φmin) C' ≤
              gtUtility K (testUtilityFromParams ω r ρ n φmin) C)) :=
  exists_penalty_equiv_constrained K hK (testUtilityFromParams ω r ρ n φmin) T0
    fun c _ ↦ testUtilityFromParams_nonneg hr hρ hω0 hω1 hn hφ c

private lemma half_le_approxAlpha_of_le_two {K L_eff : ℕ} (hK : 2 ≤ K) (hL1 : 1 ≤ L_eff)
    (hL2 : L_eff ≤ 2) : (1 / 2 : ℝ) ≤ approxAlpha K L_eff := by
  rw [approxAlpha_def]; dsimp only
  have hK2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  set m : ℝ := min (L_eff : ℝ) ((K : ℝ) / 2)
  have hm1 : 1 ≤ m := le_min (by exact_mod_cast hL1) (by linarith)
  have hm_pos : 0 < m := zero_lt_one.trans_le hm1
  have hfrac : 1 ≤ ((K : ℝ) - 1) / ((K : ℝ) - m) :=
    (one_le_div (by linarith [min_le_right (L_eff : ℝ) ((K : ℝ) / 2)])).mpr (by linarith)
  have hm_inv : (1 / 2 : ℝ) ≤ m⁻¹ := by
    rw [one_div]
    exact (inv_le_inv₀ (by norm_num) hm_pos).mpr ((min_le_left _ _).trans (by exact_mod_cast hL2))
  calc (1 / 2 : ℝ) = (1 / 2 : ℝ) * 1 := by ring
    _ ≤ m⁻¹ * (((K : ℝ) - 1) / ((K : ℝ) - m)) :=
      mul_le_mul hm_inv hfrac zero_le_one (inv_pos.mpr hm_pos).le

/-- Greedy approximation guarantee (both the exact `approxAlpha` factor and the `1/2` factor for
`L = 2`) applied to `testUtilityFromParams` over any candidate subset of
`pairwiseAndSingletonTests bands`. -/
theorem gtGreedy_approximation_factor_fromParams {ι : Type*} [DecidableEq ι] {K : ℕ}
    (hK : 2 ≤ K) {ω r ρ n : ι → ℝ} {φmin : ℝ} (hr : ∀ i, 0 < r i) (hρ : ∀ i, ρ i < 0)
    (hω0 : ∀ i, 0 < ω i) (hω1 : ∀ i, ω i < (-ρ i) / (-ρ i + r i)) (hn : ∀ i, 0 < n i)
    (hφ : 0 < φmin) {bands : Finset ι} {T0 C_G C_OPT : Finset (Finset ι)}
    (hT0 : T0 ⊆ pairwiseAndSingletonTests bands)
    (hG : IsGtGreedyRun K (testUtilityFromParams ω r ρ n φmin) T0 C_G)
    (hOPT_sub : C_OPT ⊆ T0) (hOPT_feas : IsTestFeasible C_OPT)
    (hOPT_max : ∀ C' ⊆ T0, IsTestFeasible C' →
      gtUtility (K : ℝ) (testUtilityFromParams ω r ρ n φmin) C' ≤
        gtUtility (K : ℝ) (testUtilityFromParams ω r ρ n φmin) C_OPT) :
    let u := testUtilityFromParams ω r ρ n φmin
    approxAlpha K (C_G.sup Finset.card) * gtUtility (K : ℝ) u C_OPT ≤ gtUtility (K : ℝ) u C_G ∧
      (1 / 2 : ℝ) * gtUtility (K : ℝ) u C_OPT ≤ gtUtility (K : ℝ) u C_G := by
  dsimp only; set u := testUtilityFromParams ω r ρ n φmin
  have hT0_ne : ∀ c ∈ T0, c.Nonempty := fun c hc ↦
    (nonempty_and_card_le_two_of_mem_pairwiseAndSingletonTests (hT0 hc)).1
  have hu : ∀ c ∈ T0, 0 ≤ u c := fun c _ ↦ testUtilityFromParams_nonneg hr hρ hω0 hω1 hn hφ c
  have hmain := gtGreedy_approximation_factor hK hT0_ne hu hG hOPT_sub hOPT_feas hOPT_max
  refine ⟨hmain, ?_⟩
  by_cases hOPT_nonpos : gtUtility (K : ℝ) u C_OPT ≤ 0
  · exact (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hOPT_nonpos).trans hG.1.gtUtility_nonneg
  · push Not at hOPT_nonpos
    have hCG_ne : C_G.Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hsum_pos : 0 < ∑ c ∈ C_OPT, u c := by
        by_contra hle; push Not at hle
        rw [gtUtility_def, le_antisymm hle (Finset.sum_nonneg fun c hc ↦ hu c (hOPT_sub hc)),
          mul_zero] at hOPT_nonpos
        exact lt_irrefl 0 hOPT_nonpos
      obtain ⟨c, hcOPT, hcu⟩ := show ∃ c ∈ C_OPT, 0 < u c from by
        by_contra hno; push Not at hno; linarith [Finset.sum_nonpos hno]
      have hK_real : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
      have hmr : 0 < marginalReturn (gtUtility (K : ℝ) u) c C_G := by
        rw [hemp, marginalReturn_gtUtility_of_notMem _ _ (Finset.notMem_empty c)]
        simp only [Finset.card_empty, Nat.cast_zero, sub_zero, Finset.sum_empty]; nlinarith
      have hc_val : c ∈ validGtExtensions K u T0 C_G := mem_validGtExtensions.mpr
        ⟨hOPT_sub hcOPT, by rw [hemp]; exact Finset.notMem_empty c,
          fun g hg ↦ by rw [hemp] at hg; exact absurd hg (Finset.notMem_empty g), hmr⟩
      rw [hG.2] at hc_val; exact absurd hc_val (Finset.notMem_empty c)
    obtain ⟨g₀, hg₀⟩ := hCG_ne
    refine (mul_le_mul_of_nonneg_right (half_le_approxAlpha_of_le_two hK
      ((Nat.succ_le_of_lt (Finset.card_pos.mpr (hT0_ne g₀ (hG.1.subset hg₀)))).trans
        (Finset.le_sup (f := Finset.card) hg₀))
      (Finset.sup_le fun g hg ↦
        (nonempty_and_card_le_two_of_mem_pairwiseAndSingletonTests (hT0 (hG.1.subset hg))).2))
      hOPT_nonpos.le).trans hmain

/-! ### Non-vacuity witness on genuine heterogeneous pairwise group testing parameters -/

/-- Joint satisfiability witness verifying that a heterogeneous 3-band pairwise+DI spectrum sensing
instance simultaneously satisfies the no-sensing-no-utility condition, `HasNoFourCycles`,
`thresholdGammaPair ∈ (0, 1)`, nonnegativity of `testUtilityFromParams`, submodularity of
`penalizedGtUtility`, strictly positive pairwise utility `0 < u {0, 1}`, and existence of a
nonempty terminal `1/2`-approximate greedy run with `0 < gtUtility 4 u C_G`. -/
theorem nonvacuity_gt_pairwise_instance :
    let ω : Fin 3 → ℝ := ![3 / 4, 2 / 3, 1 / 2]
    let r : Fin 3 → ℝ := ![1, 2, 1]
    let ρ : Fin 3 → ℝ := ![-4, -5, -4]
    let n : Fin 3 → ℝ := ![1, 1, 2]
    let φmin : ℝ := 2
    let A : Fin 2 → Finset (Fin 3) := ![({0, 1} : Finset (Fin 3)), ({1, 2} : Finset (Fin 3))]
    let u := testUtilityFromParams ω r ρ n φmin
    let T0 := pairwiseAndSingletonTests Finset.univ
    (∀ i, 0 < r i ∧ ρ i < 0 ∧ 0 < ω i ∧ ω i < (-ρ i) / (-ρ i + r i) ∧ 0 < n i) ∧
    0 < φmin ∧ HasNoFourCycles A ∧ (∀ i j, thresholdGammaPair ω r ρ i j ∈ Set.Ioo 0 1) ∧
    (∀ c, 0 ≤ u c) ∧ TauCeti.IsSubmodular (penalizedGtUtility 4 u 10) ∧ 0 < u {0, 1} ∧
    ∃ C_G : Finset (Finset (Fin 3)), IsGtGreedyRun 4 u T0 C_G ∧ C_G.Nonempty ∧
      0 < gtUtility 4 u C_G ∧ ∀ C_OPT ⊆ T0, IsTestFeasible C_OPT →
        (∀ C' ⊆ T0, IsTestFeasible C' → gtUtility 4 u C' ≤ gtUtility 4 u C_OPT) →
        (1 / 2 : ℝ) * gtUtility 4 u C_OPT ≤ gtUtility 4 u C_G := by
  dsimp only
  let ω : Fin 3 → ℝ := ![3 / 4, 2 / 3, 1 / 2]
  let r : Fin 3 → ℝ := ![1, 2, 1]
  let ρ : Fin 3 → ℝ := ![-4, -5, -4]
  let n : Fin 3 → ℝ := ![1, 1, 2]
  let T0 := pairwiseAndSingletonTests (Finset.univ : Finset (Fin 3))
  have hp : ∀ i : Fin 3, 0 < r i ∧ ρ i < 0 ∧ 0 < ω i ∧ ω i < (-ρ i) / (-ρ i + r i) ∧ 0 < n i :=
    fun i ↦ by fin_cases i <;> norm_num [ω, r, ρ, n]
  have hA : HasNoFourCycles ![({0, 1} : Finset (Fin 3)), ({1, 2} : Finset (Fin 3))] := by
    intro k₁ k₂ hne; fin_cases k₁ <;> fin_cases k₂ <;> first | exact absurd rfl hne | decide
  have hu01 : 0 < testUtilityFromParams ω r ρ n 2 {0, 1} := by
    have hα : alphaDI (18 / 25 : ℝ) 2 = 625 / 1296 := by
      rw [alphaDI_eq_rpow_of_one_lt_mul (by norm_num) (by norm_num),
        show -(2 / (2 - 1) : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]; norm_num
    have hβ : betaMaxDI (18 / 25 : ℝ) 2 = 11 / 36 := by
      rw [betaMaxDI_def, hα, show (625 / 1296 : ℝ) = (25 / 36 : ℝ) ^ (2 : ℕ) by norm_num,
        ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [testUtilityFromParams_pair ω r ρ n 2 (by decide), pairUnitUtility_apply,
      show thresholdGammaPair ω r ρ 0 1 = 18 / 25 by
        rw [thresholdGammaPair_apply]; norm_num [ω, r, ρ, abs_of_neg],
      show (1 : ℝ) + 2 / (n 0 + n 1) = 2 by norm_num [n], hα, hβ]
    norm_num [unitUtilityGT_apply, ω, r, ρ]
  have hr := fun i ↦ (hp i).1; have hρ := fun i ↦ (hp i).2.1
  have hω0 := fun i ↦ (hp i).2.2.1; have hω1 := fun i ↦ (hp i).2.2.2.1
  have hn := fun i ↦ (hp i).2.2.2.2
  obtain ⟨C_G, hCG⟩ := exists_isGtGreedyRun 4 (testUtilityFromParams ω r ρ n 2) T0
  have happrox := fun (C_OPT : Finset (Finset (Fin 3))) hsub hfeas hmax ↦
    (gtGreedy_approximation_factor_fromParams (C_OPT := C_OPT) (by norm_num) hr hρ hω0 hω1 hn
      (by norm_num) Finset.Subset.rfl hCG hsub hfeas hmax).2
  obtain ⟨C_OPT, hOPT_sub, hOPT_feas, hOPT_max, _⟩ := exists_gtOptimal_card_le_half
    (testUtilityFromParams ω r ρ n 2) T0 fun c _ ↦
      testUtilityFromParams_nonneg hr hρ hω0 hω1 hn (by norm_num) c
  have hCG_pos : 0 < gtUtility 4 (testUtilityFromParams ω r ρ n 2) C_G := by
    have h2 : 0 < gtUtility (4 : ℕ) (testUtilityFromParams ω r ρ n 2) {{0, 1}} := by
      rw [gtUtility_def]; simp only [Finset.card_singleton, Nat.cast_one, Nat.cast_ofNat,
        Finset.sum_singleton]; linarith
    have h3 := hOPT_max {{0, 1}} (by decide) (by rw [isTestFeasible_iff_pairwiseDisjoint]; simp)
    simpa only [Nat.cast_ofNat] using lt_of_lt_of_le (mul_pos (by norm_num) (h2.trans_le h3))
      (happrox C_OPT hOPT_sub hOPT_feas hOPT_max)
  exact ⟨hp, by norm_num, hA, fun i j ↦ thresholdGammaPair_mem_Ioo_of_assumption1 (hr i) (hr j)
      (hρ i) (hρ j) (hω0 i) (hω0 j) (hω1 i) (hω1 j),
    testUtilityFromParams_nonneg hr hρ hω0 hω1 hn (by norm_num),
    isSubmodular_penalizedGtUtility_fromParams 4 hr hρ hω0 hω1 hn (by norm_num) (by norm_num),
    hu01, C_G, hCG, Finset.nonempty_iff_ne_empty.mpr fun h ↦ by simp [h] at hCG_pos,
    hCG_pos, happrox⟩

end PairwiseGroupTesting

end

end Papers.arxiv_1707_00566
