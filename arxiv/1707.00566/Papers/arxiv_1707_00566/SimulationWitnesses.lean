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

public import Papers.arxiv_1707_00566.AlternativeEstimators
public import Papers.arxiv_1707_00566.GroupTesting

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Simulation Regimes, Scale Invariance, Figure Witnesses, and Formalization Notes

This module completes the formalization of Ferrari and Scaglione (*An Active Sequential Xampling
Detector for Spectrum Sensing*, `arXiv:1707.00566v2`) across the direct-inspection scale
invariance remark, structural trends of Section 6, concrete spectrum-sensing and radar parameter
regimes, diagram checks from Fig. 3 and Fig. 8, and formalization note witnesses:

1. **Direct-inspection scale invariance (Remark 3, Section 4.1)**:
   Scaling the mixing weights `b ↦ c • b` (`c > 0`) leaves `gtThetaMin / gtThetaNull`,
   `thetaParam / gtThetaNull`, `alphaDI`, `betaDI`, `betaMaxDI`, and the GLRT probabilities
   invariant; on a single sensed band `{i}`, the GLRT rates reduce to `τ = 1 + φmin / n_i`
   independently of `b_i > 0`.
2. **Test-size monotonicity vs. greedy factor decay (Section 6, lines 967–968)**:
   Enlarging the maximum test cardinality `L₁ ≤ L₂` monotonically enlarges the optimal feasible
   `gtUtility` (`gtOptimal_mono_in_testSize`), whereas `approxAlpha K L` is antitone in `L` for
   `1 ≤ L` (`approxAlpha_antitone_right`, e.g., `approxAlpha 30 3 < approxAlpha 30 2`).
3. **Section 6 spectrum-sensing (`GT > DI`) and radar parameter regimes**:
   On the Section 6 regime `K = 30`, `N = 60`, `r = 1`, `ρ = -10`, `φmin / n = 10` (`10 dB`) with
   prior `ω = 9 / 10` strictly satisfying Assumption 1, pairwise group testing satisfies
   `u^{DI} < 7 / 10 < u^{GT}_{01}` (`section6_ss_gt_strictly_beats_di`) and exhibits a concrete
   terminal greedy run `C_pairs` (`IsGtGreedyRun`) of 15 disjoint pairs strictly outperforming
   every direct-inspection subset `A : Finset (Fin 60)`. We also record a concrete `K = 30` radar
   regime witness (`section6_radar_regime_witness`).
4. **Figure verification and formalization note witnesses**:
   * `fig_cyclesCondition_feasible_and_infeasible`: verifies the left-hand disjoint configuration
     (sizes `1, 2, 3, 4`) and right-hand intersecting configuration of Fig. 3 (`cycles_condition`).
   * `fig_approxFactor_diagram_counterexample`: verifies that on the graph in Fig. 8
     (`factor_approximation_proof_general_new`, `|C_G| = 2, d_{C_1} = 3, d_{C_2} = 1`,
     `|C_{OPT}| = 4`), the additive lower bound `|C_hat| + d - 1 ≤ |C_{OPT}|` holds while the
     printed multiplicative formula `|C_G| * d - 1 = 5 ≤ 4` fails.
   * `erratum_eq658_di_penalty_sign`, `erratum_eq457_theta_def_missing_state`, and
     `erratum_eq439_expanded_sign`: compiling counterexamples to the sign of `- (1 - ω_i) ρ_i β` in
     Eq. (26), the omitted state indicator `s_i` in Eq. (14), and the conjugate-sign mismatch in
     Eq. (9).

## Main declarations

* `totalUtility_pair_eq_gtUtility`: exact reduction of `totalUtility .spectrumSensing` to
  `gtUtility` via `piZero`, `piOne`, `thresholdGammaPair`, and `testUtilityFromParams`.
* `gtThetaMin_div_gtThetaNull_smul`, `thetaParam_div_gtThetaNull_smul`,
  `singleton_gtThetaMin_div_gtThetaNull`, `di_glrt_scale_invariant`: Remark 3 scale invariance.
* `maxCardTests`, `gtOptimal_mono_in_testSize`, `approxAlpha_antitone_right`,
  `approxAlpha_thirty_three_lt_two`: optimal-value monotonicity vs. greedy factor decay in `L`.
* `section6_ss_gt_strictly_beats_di`, `section6_radar_regime_witness`: concrete Section 6
  spectrum-sensing separation (`GT` strictly beats `DI`) and radar witness.
* `fig_cyclesCondition_feasible_and_infeasible`, `fig_approxFactor_diagram_counterexample`,
  `erratum_eq658_di_penalty_sign`, `erratum_eq457_theta_def_missing_state`,
  `erratum_eq439_expanded_sign`: figure checks and formalization note witnesses.

## Source correspondence

Formalizes `Active_Sequential_Sampling_DOUBLE.tex` (`arXiv:1707.00566v2`) under standard
Lean axioms:

* Section 2 (Eqs. (9) and (14)): `erratum_eq439_expanded_sign`,
  `erratum_eq457_theta_def_missing_state`.
* Section 4.1 (Remark 3, Eq. (26)): `singleton_gtThetaMin_div_gtThetaNull`,
  `di_glrt_scale_invariant`, `erratum_eq658_di_penalty_sign`.
* Section 4.2.1 (Eqs. (38) and (41)): `totalUtility_pair_eq_gtUtility`.
* Section 4.2.2 (Fig. 3) and Appendix C (Fig. 8):
  `fig_cyclesCondition_feasible_and_infeasible`, `fig_approxFactor_diagram_counterexample`.
* Section 6: `gtOptimal_mono_in_testSize`, `approxAlpha_antitone_right`,
  `approxAlpha_thirty_three_lt_two`, `section6_ss_gt_strictly_beats_di`,
  `section6_radar_regime_witness`.

## Formalization notes

* Section 2 (Eq. (9), line 439) writes `+j` rather than `-j` in `x(t)`
  (`erratum_eq439_expanded_sign`), and Eq. (14) (line 457) omits `s_i`
  (`erratum_eq457_theta_def_missing_state`).
* Section 4.1 (Eq. (26), line 657) writes `- (1 - ω_i) ρ_i β_{i,max}^{DI}` under `ρ_i < 0`
  (`erratum_eq658_di_penalty_sign`).
* Section 4.2.2 (Fig. 3, lines 849–855) reverses left/right labels relative to the
  figure markings (`fig_cyclesCondition_feasible_and_infeasible`), and Appendix C Fig. 8
  (line 1072) prints `|C^G| max{d_{C_1}, d_{C_2}} - 1` instead of
  `|C^G| + max{d_{C_1}, d_{C_2}} - 1` (`fig_approxFactor_diagram_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_1707_00566

open MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal

noncomputable section

/-! ### 1. Direct Inspection Scale Invariance (Remark 3, Section 4.1) -/

section ScaleInvariance

private lemma gtThetaNull_smul {ι : Type*} [Fintype ι] (c : ℝ) (b n : ι → ℝ) :
    gtThetaNull (fun j ↦ c * b j) n = c * gtThetaNull b n := by
  rw [gtThetaNull_apply, gtThetaNull_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

private lemma thetaParam_smul {ι : Type*} [Fintype ι] (c : ℝ) (b : ι → ℝ) (s : ι → Bool)
    (φ n : ι → ℝ) :
    thetaParam (fun j ↦ c * b j) s φ n = c * thetaParam b s φ n := by
  rw [thetaParam_apply, thetaParam_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

private lemma gtThetaMin_smul {ι : Type*} [Fintype ι] (active : Finset ι) (hact : active.Nonempty)
    {c : ℝ} (hc : 0 ≤ c) (b : ι → ℝ) (φmin : ℝ) (n : ι → ℝ) :
    gtThetaMin active hact (fun j ↦ c * b j) φmin n = c * gtThetaMin active hact b φmin n := by
  rw [gtThetaMin_apply, gtThetaMin_apply, gtThetaNull_smul]
  have hinf : active.inf' hact (fun j ↦ c * b j) = c * active.inf' hact b := by
    apply le_antisymm
    · obtain ⟨i₀, hi₀, heq⟩ := Finset.exists_mem_eq_inf' hact b
      calc active.inf' hact (fun j ↦ c * b j)
          ≤ c * b i₀ := Finset.inf'_le _ hi₀
        _ = c * active.inf' hact b := by rw [heq]
    · refine Finset.le_inf' hact _ fun j hj ↦ ?_
      exact mul_le_mul_of_nonneg_left (Finset.inf'_le b hj) hc
  rw [hinf]
  ring

/-- Positive scaling `b ↦ fun j ↦ c * b j` (`c > 0`) leaves `gtThetaMin / gtThetaNull` invariant. -/
theorem gtThetaMin_div_gtThetaNull_smul {ι : Type*} [Fintype ι] (active : Finset ι)
    (hact : active.Nonempty) {c : ℝ} (hc : 0 < c) (b : ι → ℝ) (φmin : ℝ) (n : ι → ℝ) :
    gtThetaMin active hact (fun j ↦ c * b j) φmin n / gtThetaNull (fun j ↦ c * b j) n =
      gtThetaMin active hact b φmin n / gtThetaNull b n := by
  rw [gtThetaMin_smul active hact hc.le, gtThetaNull_smul, mul_div_mul_left _ _ hc.ne']

/-- Positive scaling `b ↦ fun j ↦ c * b j` (`c > 0`) leaves `thetaParam / gtThetaNull` invariant. -/
theorem thetaParam_div_gtThetaNull_smul {ι : Type*} [Fintype ι] {c : ℝ} (hc : 0 < c)
    (b : ι → ℝ) (s : ι → Bool) (φ n : ι → ℝ) :
    thetaParam (fun j ↦ c * b j) s φ n / gtThetaNull (fun j ↦ c * b j) n =
      thetaParam b s φ n / gtThetaNull b n := by
  rw [thetaParam_smul, gtThetaNull_smul, mul_div_mul_left _ _ hc.ne']

/-- For a direct-inspection singleton test on band `i` (`b j = 0` for `j ≠ i`, `b i > 0`),
`gtThetaMin {i} / gtThetaNull = 1 + φmin / n i` independently of `b i`. -/
theorem singleton_gtThetaMin_div_gtThetaNull {ι : Type*} [Fintype ι] (i : ι)
    {b n : ι → ℝ} (hbi : 0 < b i) (hb0 : ∀ j ≠ i, b j = 0) (hni : n i ≠ 0) (φmin : ℝ) :
    gtThetaMin {i} (Finset.singleton_nonempty i) b φmin n / gtThetaNull b n =
      1 + φmin / n i := by
  classical
  have hθ₀ : gtThetaNull b n = b i * n i := by
    rw [gtThetaNull_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    have hrest : ∑ j ∈ Finset.univ.erase i, b j * n j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by rw [hb0 j (Finset.mem_erase.mp hj).1, zero_mul]
    rw [hrest, add_zero]
  have hinf : ({i} : Finset ι).inf' (Finset.singleton_nonempty i) b = b i := by simp
  rw [gtThetaMin_apply, hinf, hθ₀]
  field_simp [hbi.ne', hni]
  ring

/-- **Remark 3 (Direct Inspection Scale Invariance)**: for a single-band test supported on `{i}`
with `b i > 0`, `n i > 0`, and `φmin > 0`, the GLRT null false-alarm probability and alternative
missed-detection probability depend only on `1 + φmin / n i` and `1 + φ i / n i`, completely
independently of the sensing weight `b i > 0`. -/
theorem di_glrt_scale_invariant {ι : Type*} [Fintype ι] (i : ι)
    {b n φ : ι → ℝ} {s : ι → Bool} {φmin γ : ℝ}
    (hbi : 0 < b i) (hb0 : ∀ j ≠ i, b j = 0) (hni : 0 < n i) (hφmin : 0 < φmin)
    (hsi : s i = true) (hφi : φmin ≤ φ i) (hγ0 : 0 < γ)
    (hγ : γ ≤ (1 + φmin / n i)⁻¹ * Real.exp ((1 + φmin / n i) - 1)) :
    let θ₀ := gtThetaNull b n
    let θmin := gtThetaMin {i} (Finset.singleton_nonempty i) b φmin n
    let θ₁ := thetaParam b s φ n
    (expMeasure θ₀⁻¹).real {y : ℝ | 0 < y ∧
        exponentialPDFReal (glrtScaleStar y θmin)⁻¹ y / exponentialPDFReal θ₀⁻¹ y ≥ γ} =
      alphaDI γ (1 + φmin / n i) ∧
    1 - (expMeasure θ₁⁻¹).real {y : ℝ | 0 < y ∧
        exponentialPDFReal (glrtScaleStar y θmin)⁻¹ y / exponentialPDFReal θ₀⁻¹ y ≥ γ} =
      betaDI γ (1 + φ i / n i) (1 + φmin / n i) := by
  classical
  dsimp only
  have hθ₀_eq : gtThetaNull b n = b i * n i := by
    rw [gtThetaNull_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    have hrest : ∑ j ∈ Finset.univ.erase i, b j * n j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by rw [hb0 j (Finset.mem_erase.mp hj).1, zero_mul]
    rw [hrest, add_zero]
  have hθ₀_pos : 0 < gtThetaNull b n := by rw [hθ₀_eq]; exact mul_pos hbi hni
  have hτ_eq := singleton_gtThetaMin_div_gtThetaNull i hbi hb0 hni.ne' φmin
  have hθ₁_eq : thetaParam b s φ n = b i * (φ i + n i) := by
    rw [thetaParam_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    have hrest : ∑ j ∈ Finset.univ.erase i, b j * ((if s j then φ j else 0) + n j) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by rw [hb0 j (Finset.mem_erase.mp hj).1, zero_mul]
    rw [hrest, add_zero, hsi]
    simp only [ite_true]
  have hτ₁_eq : thetaParam b s φ n / gtThetaNull b n = 1 + φ i / n i := by
    rw [hθ₁_eq, hθ₀_eq]
    field_simp [hbi.ne', hni.ne']
    ring
  have hτ : 1 < 1 + φmin / n i := by linarith [div_pos hφmin hni]
  have hτ₁ : 0 < 1 + φ i / n i := by linarith [div_pos (hφmin.trans_le hφi) hni]
  have hmul_min : gtThetaMin {i} (Finset.singleton_nonempty i) b φmin n =
      (1 + φmin / n i) * gtThetaNull b n := by
    rw [← hτ_eq, div_mul_cancel₀ _ hθ₀_pos.ne']
  have hmul_1 : thetaParam b s φ n = (1 + φ i / n i) * gtThetaNull b n := by
    rw [← hτ₁_eq, div_mul_cancel₀ _ hθ₀_pos.ne']
  have ha_eq := alphaDI_eq_expMeasure_glrt hθ₀_pos hτ hγ0 hγ
  have hb_eq := betaDI_eq_expMeasure_glrt hθ₀_pos hτ hτ₁ hγ0 hγ
  rw [← hmul_min] at ha_eq hb_eq
  rw [← hmul_1] at hb_eq
  exact ⟨ha_eq.symm, hb_eq.symm⟩

end ScaleInvariance

/-! ### 2. Monotonicity in `L` vs. Greedy Factor Antitonicity (Section 6) -/

section TestSizeAndGreedyDecay

/-- All nonempty candidate tests over `bands` of cardinality at most `L`. -/
def maxCardTests {ι : Type*} (bands : Finset ι) (L : ℕ) :
    Finset (Finset ι) :=
  bands.powerset.filter (fun c ↦ c.Nonempty ∧ c.card ≤ L)

/-- Definitional formula for `maxCardTests`. -/
theorem maxCardTests_def {ι : Type*} (bands : Finset ι) (L : ℕ) :
    maxCardTests bands L = bands.powerset.filter (fun c ↦ c.Nonempty ∧ c.card ≤ L) := rfl

/-- Membership characterization for `maxCardTests`. -/
@[simp, grind =] theorem mem_maxCardTests_iff {ι : Type*} {bands : Finset ι}
    {L : ℕ} {c : Finset ι} :
    c ∈ maxCardTests bands L ↔ c ⊆ bands ∧ c.Nonempty ∧ c.card ≤ L := by
  rw [maxCardTests_def, Finset.mem_filter, Finset.mem_powerset]

/-- Enlarging `L₁ ≤ L₂` enlarges `maxCardTests bands L₁ ⊆ maxCardTests bands L₂`. -/
theorem maxCardTests_mono {ι : Type*} (bands : Finset ι) {L₁ L₂ : ℕ}
    (hL : L₁ ≤ L₂) : maxCardTests bands L₁ ⊆ maxCardTests bands L₂ := fun _ hc ↦ by
  rw [mem_maxCardTests_iff] at hc ⊢
  exact ⟨hc.1, hc.2.1, hc.2.2.trans hL⟩

/-- **Monotonicity of optimal `gtUtility` in maximum test size `L` (Section 6)**: if `L₁ ≤ L₂`,
the maximum feasible `gtUtility` over `maxCardTests bands L₂` is at least the maximum over
`maxCardTests bands L₁`. -/
theorem gtOptimal_mono_in_testSize {ι : Type*} [DecidableEq ι] (K : ℝ) (u : Finset ι → ℝ)
    (bands : Finset ι) {L₁ L₂ : ℕ} (hL : L₁ ≤ L₂)
    {C₁_OPT C₂_OPT : Finset (Finset ι)}
    (h1_sub : C₁_OPT ⊆ maxCardTests bands L₁) (h1_feas : IsTestFeasible C₁_OPT)
    (h2_max : ∀ C' ⊆ maxCardTests bands L₂, IsTestFeasible C' →
      gtUtility K u C' ≤ gtUtility K u C₂_OPT) :
    gtUtility K u C₁_OPT ≤ gtUtility K u C₂_OPT :=
  h2_max C₁_OPT (h1_sub.trans (maxCardTests_mono bands hL)) h1_feas

/-- **Antitonicity of `approxAlpha K L` in `L` (Section 6)**: for `K ≥ 2` and `1 ≤ L₁ ≤ L₂`,
`approxAlpha K L₂ ≤ approxAlpha K L₁`. -/
theorem approxAlpha_antitone_right {K L₁ L₂ : ℕ} (hK : 2 ≤ K) (hL1 : 1 ≤ L₁) (hL : L₁ ≤ L₂) :
    approxAlpha K L₂ ≤ approxAlpha K L₁ := by
  rw [approxAlpha_def, approxAlpha_def]; dsimp only
  set m₁ : ℝ := min (L₁ : ℝ) ((K : ℝ) / 2)
  set m₂ : ℝ := min (L₂ : ℝ) ((K : ℝ) / 2)
  have hK2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hL1_R : (1 : ℝ) ≤ (L₁ : ℝ) := by exact_mod_cast hL1
  have hm1_pos : 0 < m₁ := by linarith [le_min hL1_R (by linarith : (1 : ℝ) ≤ (K : ℝ) / 2)]
  have hm1_le_m2 : m₁ ≤ m₂ := min_le_min (by exact_mod_cast hL) le_rfl
  have hm2_le_half : m₂ ≤ (K : ℝ) / 2 := min_le_right _ _
  have hm1_Km_pos : 0 < (K : ℝ) - m₁ := by linarith [min_le_right (L₁ : ℝ) ((K : ℝ) / 2)]
  have hm2_Km_pos : 0 < (K : ℝ) - m₂ := by linarith
  have hprod_pos1 : 0 < m₁ * ((K : ℝ) - m₁) := mul_pos hm1_pos hm1_Km_pos
  have hprod_pos2 : 0 < m₂ * ((K : ℝ) - m₂) := mul_pos (lt_of_lt_of_le hm1_pos hm1_le_m2) hm2_Km_pos
  have hrew1 : m₁⁻¹ * (((K : ℝ) - 1) / ((K : ℝ) - m₁)) = ((K : ℝ) - 1) / (m₁ * ((K : ℝ) - m₁)) := by
    rw [inv_mul_eq_div, div_div, mul_comm ((K : ℝ) - m₁) m₁]
  have hrew2 : m₂⁻¹ * (((K : ℝ) - 1) / ((K : ℝ) - m₂)) = ((K : ℝ) - 1) / (m₂ * ((K : ℝ) - m₂)) := by
    rw [inv_mul_eq_div, div_div, mul_comm ((K : ℝ) - m₂) m₂]
  rw [hrew1, hrew2]
  have hprod_le : m₁ * ((K : ℝ) - m₁) ≤ m₂ * ((K : ℝ) - m₂) := by
    linarith [mul_nonneg (sub_nonneg.mpr hm1_le_m2) (by linarith : 0 ≤ (K : ℝ) - m₁ - m₂)]
  exact div_le_div_of_nonneg_left (by linarith) hprod_pos1 hprod_le

/-- Concrete Section 6 (`K = 30`) greedy factor comparison:
`approxAlpha 30 3 < approxAlpha 30 2`. -/
theorem approxAlpha_thirty_three_lt_two : approxAlpha 30 3 < approxAlpha 30 2 := by
  rw [approxAlpha_apply, approxAlpha_apply]
  norm_num

end TestSizeAndGreedyDecay

/-! ### 3. Section 6 Spectrum-Sensing (`GT > DI`) and Radar Witnesses -/

section SectionSixWitnesses

/-- Helper upper bound on `unitUtilityDI` in the concrete Section 6 regime `(ω, r, ρ, τ) =
(9/10, 1, -10, 11)`. -/
private lemma section6_unitUtilityDI_lt :
    unitUtilityDI .spectrumSensing (9 / 10) 1 (-10) 11 < 7 / 10 := by
  rw [unitUtilityDI_spectrumSensing]
  set γ : ℝ := thresholdGamma .spectrumSensing (9 / 10) 1 (-10)
  have hγ_eq : γ = 9 / 10 := by
    dsimp [γ]; norm_num [abs_of_neg]
  have hγ_pos : 0 < γ := by rw [hγ_eq]; norm_num
  have htau : (0 : ℝ) < 11 := by norm_num
  have hα_nonneg : 0 ≤ alphaDI γ 11 := (alphaDI_pos hγ_pos htau).le
  have hpow_lt : (5 / 4 : ℝ) ^ (10 : ℝ) < (99 / 10 : ℝ) := by
    have hnat : ((5 / 4 : ℝ) ^ (10 : ℕ)) < 99 / 10 := by norm_num
    rwa [← Real.rpow_natCast] at hnat
  have hroot_lt : (5 / 4 : ℝ) < (99 / 10 : ℝ) ^ (1 / 10 : ℝ) := by
    calc (5 / 4 : ℝ) = ((5 / 4 : ℝ) ^ (10 : ℝ)) ^ (1 / 10 : ℝ) := by
          rw [← Real.rpow_mul (by norm_num)]; norm_num
      _ < (99 / 10 : ℝ) ^ (1 / 10 : ℝ) :=
          Real.rpow_lt_rpow (Real.rpow_nonneg (by norm_num) _) hpow_lt (by norm_num)
  have hα_gt1 : 1 < γ * 11 := by rw [hγ_eq]; norm_num
  have hα_rpow : (alphaDI γ 11) ^ (1 / 11 : ℝ) = (99 / 10 : ℝ) ^ (-(1 / 10 : ℝ)) := by
    rw [alphaDI_eq_rpow_of_one_lt_mul (by norm_num) hα_gt1, hγ_eq]
    rw [show (9 / 10 : ℝ) * 11 = 99 / 10 by norm_num,
      show -(11 / (11 - 1) : ℝ) = -(11 / 10 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num)]
    congr 1; norm_num
  have hinv_lt : (99 / 10 : ℝ) ^ (-(1 / 10 : ℝ)) < 4 / 5 := by
    rw [Real.rpow_neg (by norm_num)]
    have := (inv_lt_inv₀ (Real.rpow_pos_of_pos (by norm_num) _) (by norm_num : (0 : ℝ) < 5 / 4)).mpr
      hroot_lt
    rwa [show ((5 / 4 : ℝ)⁻¹) = 4 / 5 by norm_num] at this
  have hβ_gt : 1 / 5 < betaMaxDI γ 11 := by
    rw [betaMaxDI_apply, hα_rpow]; linarith
  nlinarith

/-- Helper lower bound on `pairUnitUtility` in the concrete Section 6 regime `(ω, r, ρ, τ) =
(9/10, 1, -10, 6)`. -/
private lemma section6_pairUnitUtility_gt :
    (7 / 10 : ℝ) < pairUnitUtility (fun _ : Fin 60 ↦ 9 / 10) (fun _ ↦ 1) (fun _ ↦ -10) 6 0 1 := by
  rw [pairUnitUtility_apply, unitUtilityGT_apply]
  set γ : ℝ := thresholdGammaPair (fun _ : Fin 60 ↦ 9 / 10) (fun _ ↦ 1) (fun _ ↦ -10) 0 1
  have hγ_eq : γ = 81 / 91 := by
    dsimp [γ]; norm_num [abs_of_neg]
  have hgt1 : 1 < γ * 6 := by rw [hγ_eq]; norm_num
  have hα_lt : alphaDI γ 6 < 1 / 5 := by
    rw [alphaDI_eq_rpow_of_one_lt_mul (by norm_num) hgt1, hγ_eq]
    have hexp : -(6 / (6 - 1) : ℝ) ≤ -1 := by norm_num
    have hstep1 : ((81 / 91 : ℝ) * 6) ^ (-(6 / (6 - 1) : ℝ)) ≤ ((81 / 91 : ℝ) * 6) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    have hstep2 : ((81 / 91 : ℝ) * 6) ^ (-1 : ℝ) < 1 / 5 := by
      rw [Real.rpow_neg_one]; norm_num
    exact hstep1.trans_lt hstep2
  have hpow_gt : (486 / 91 : ℝ) < (7 / 5 : ℝ) ^ (5 : ℝ) := by
    have hnat : (486 / 91 : ℝ) < (7 / 5 : ℝ) ^ (5 : ℕ) := by norm_num
    rwa [← Real.rpow_natCast] at hnat
  have hroot_lt : (486 / 91 : ℝ) ^ (1 / 5 : ℝ) < 7 / 5 := by
    calc (486 / 91 : ℝ) ^ (1 / 5 : ℝ)
        < ((7 / 5 : ℝ) ^ (5 : ℝ)) ^ (1 / 5 : ℝ) :=
          Real.rpow_lt_rpow (by norm_num) hpow_gt (by norm_num)
      _ = 7 / 5 := by rw [← Real.rpow_mul (by norm_num)]; norm_num
  have hinv_gt : (5 / 7 : ℝ) < (486 / 91 : ℝ) ^ (-(1 / 5 : ℝ)) := by
    rw [Real.rpow_neg (by norm_num)]
    have := (inv_lt_inv₀ (by norm_num : (0 : ℝ) < 7 / 5)
      (Real.rpow_pos_of_pos (by norm_num) _)).mpr hroot_lt
    rwa [show ((7 / 5 : ℝ)⁻¹) = 5 / 7 by norm_num] at this
  have hβ_lt : betaMaxDI γ 6 < 2 / 7 := by
    rw [betaMaxDI_apply, alphaDI_eq_rpow_of_one_lt_mul (by norm_num) hgt1, hγ_eq]
    rw [show (81 / 91 : ℝ) * 6 = 486 / 91 by norm_num,
      show -(6 / (6 - 1) : ℝ) = -(6 / 5 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num), show -(6 / 5 : ℝ) * (1 / 6) = -(1 / 5) by norm_num]
    linarith
  nlinarith

/-- **Section 6 Spectrum-Sensing Regime Separation (`GT` strictly beats `DI`)**: on the Section 6
regime `K = 30`, `N = 60`, `r = 1`, `ρ = -10`, `n = 1`, `φmin = 10` (`10 dB`) with prior
`ω = 9 / 10` strictly satisfying Assumption 1, there exists a 15-pair feasible terminal greedy run
`C_pairs` in `pairwiseAndSingletonTests Finset.univ` whose `gtUtility 30 u_test C_pairs` strictly
exceeds `diUtility 30 u_DI A` for *every* subset `A : Finset (Fin 60)`. -/
theorem section6_ss_gt_strictly_beats_di :
    let ω : Fin 60 → ℝ := fun _ ↦ 9 / 10
    let r : Fin 60 → ℝ := fun _ ↦ 1
    let ρ : Fin 60 → ℝ := fun _ ↦ -10
    let n : Fin 60 → ℝ := fun _ ↦ 1
    let φmin : ℝ := 10
    let u_DI : Fin 60 → ℝ :=
      fun i ↦ unitUtilityDI .spectrumSensing (ω i) (r i) (ρ i) (1 + φmin / n i)
    let u_test := testUtilityFromParams ω r ρ n φmin
    let T0 := pairwiseAndSingletonTests (Finset.univ : Finset (Fin 60))
    (∀ i, 0 < r i ∧ ρ i < 0 ∧ 0 < ω i ∧ ω i < (-ρ i) / (-ρ i + r i) ∧ 0 < n i) ∧
    (∃ C_G : Finset (Finset (Fin 60)),
      IsGtGreedyRun 30 u_test T0 C_G ∧ C_G.card = 15 ∧
      ∀ A : Finset (Fin 60), diUtility 30 u_DI A < gtUtility 30 u_test C_G) := by
  dsimp only
  have hp : ∀ i : Fin 60, 0 < (1 : ℝ) ∧ (-10 : ℝ) < 0 ∧ (0 : ℝ) < 9 / 10 ∧
      (9 / 10 : ℝ) < -(-10 : ℝ) / (-(-10 : ℝ) + 1) ∧ (0 : ℝ) < 1 := fun _ ↦ by norm_num
  refine ⟨hp, ?_⟩
  let ω : Fin 60 → ℝ := fun _ ↦ 9 / 10
  let r : Fin 60 → ℝ := fun _ ↦ 1
  let ρ : Fin 60 → ℝ := fun _ ↦ -10
  let n : Fin 60 → ℝ := fun _ ↦ 1
  let φmin : ℝ := 10
  let u_DI : Fin 60 → ℝ :=
    fun i ↦ unitUtilityDI .spectrumSensing (ω i) (r i) (ρ i) (1 + φmin / n i)
  let u_test := testUtilityFromParams ω r ρ n φmin
  let T0 := pairwiseAndSingletonTests (Finset.univ : Finset (Fin 60))
  let pairFn : ℕ → Finset (Fin 60) := fun m ↦
    if hm : 2 * m + 1 < 60 then {⟨2 * m, by omega⟩, ⟨2 * m + 1, hm⟩} else ∅
  have hpairFn_ne : ∀ (m : ℕ) (hm : m < 15),
      (⟨2 * m, by omega⟩ : Fin 60) ≠ ⟨2 * m + 1, by omega⟩ := fun m hm h ↦ by
    simp only [Fin.mk.injEq] at h; omega
  have hpairFn_eq : ∀ (m : ℕ) (hm : m < 15),
      pairFn m = {⟨2 * m, by omega⟩, ⟨2 * m + 1, by omega⟩} := fun m hm ↦ by
    simp only [pairFn, show 2 * m + 1 < 60 by omega, ↓reduceDIte]
  have hpairFn_inj : ∀ a < 15, ∀ b < 15, pairFn a = pairFn b → a = b := fun a ha b hb hab ↦ by
    rw [hpairFn_eq a ha, hpairFn_eq b hb] at hab
    have hmem : (⟨2 * a, by omega⟩ : Fin 60) ∈
        ({⟨2 * b, by omega⟩, ⟨2 * b + 1, by omega⟩} : Finset (Fin 60)) :=
      hab ▸ Finset.mem_insert_self _ _
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hmem
    omega
  have hpairFn_disj : ∀ a < 15, ∀ b < 15, a ≠ b → Disjoint (pairFn a) (pairFn b) :=
    fun a ha b hb hne ↦ by
      rw [hpairFn_eq a ha, hpairFn_eq b hb, Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
      rcases hx1 with rfl | rfl <;> rcases hx2 with h | h <;>
        exact hne (by simp only [Fin.mk.injEq] at h; omega)
  have hu_di_val : ∀ i, u_DI i = unitUtilityDI .spectrumSensing (9 / 10) 1 (-10) 11 := fun i ↦ by
    dsimp only [u_DI, ω, r, ρ, n, φmin]; norm_num
  have hu_pair_val : ∀ {a b : Fin 60}, a ≠ b →
      u_test {a, b} = pairUnitUtility ω r ρ 6 0 1 := fun {a b} hab ↦ by
    dsimp only [u_test]
    rw [testUtilityFromParams_pair ω r ρ n φmin hab, pairUnitUtility_apply, pairUnitUtility_apply]
    simp only [ω, r, ρ, n, φmin, thresholdGammaPair_apply, unitUtilityGT_apply,
      show (1 : ℝ) + 10 / (1 + 1) = 6 by norm_num]
  have hu_sing_val : ∀ a : Fin 60,
      u_test {a} = unitUtilityDI .spectrumSensing (9 / 10) 1 (-10) 11 := fun a ↦ by
    dsimp only [u_test]
    rw [testUtilityFromParams_singleton]
    simp only [ω, r, ρ, n, φmin]
    norm_num
  have hu_pair_gt : (7 / 10 : ℝ) < pairUnitUtility ω r ρ 6 0 1 := section6_pairUnitUtility_gt
  have hu_di_lt : unitUtilityDI .spectrumSensing (9 / 10) 1 (-10) 11 < 7 / 10 :=
    section6_unitUtilityDI_lt
  have hu_c_le_pair : ∀ c ∈ T0, u_test c ≤ pairUnitUtility ω r ρ 6 0 1 := fun c hc ↦ by
    rw [mem_pairwiseAndSingletonTests_iff] at hc
    rcases hc.2 with h1 | h2
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
      rw [hu_sing_val a]
      exact (hu_di_lt.trans hu_pair_gt).le
    · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h2
      rw [hu_pair_val hab]
  let pref : ℕ → Finset (Finset (Fin 60)) := fun k ↦ (Finset.range k).image pairFn
  have hpref_card : ∀ k ≤ 15, (pref k).card = k := fun k hk ↦ by
    rw [Finset.card_image_of_injOn (fun a ha b hb ↦
      hpairFn_inj a ((Finset.mem_range.mp ha).trans_le hk)
        b ((Finset.mem_range.mp hb).trans_le hk)), Finset.card_range]
  have hpref_sum : ∀ k ≤ 15, ∑ g ∈ pref k, u_test g = (k : ℝ) * pairUnitUtility ω r ρ 6 0 1 :=
    fun k hk ↦ by
      rw [Finset.sum_image (fun a ha b hb ↦
        hpairFn_inj a ((Finset.mem_range.mp ha).trans_le hk)
          b ((Finset.mem_range.mp hb).trans_le hk))]
      have hterm : ∀ m ∈ Finset.range k, u_test (pairFn m) = pairUnitUtility ω r ρ 6 0 1 :=
        fun m hm ↦ by
          have hm15 : m < 15 := (Finset.mem_range.mp hm).trans_le hk
          rw [hpairFn_eq m hm15, hu_pair_val (hpairFn_ne m hm15)]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hpref_pre : ∀ k ≤ 15, IsGtGreedyPrefix 30 u_test T0 (pref k) := fun k hk ↦ by
    induction k with
    | zero => simpa [pref] using IsGtGreedyPrefix.empty
    | succ m ih =>
      have hm15 : m < 15 := hk
      have hnot : pairFn m ∉ pref m := by
        intro hmem
        obtain ⟨a, ha, heq⟩ := Finset.mem_image.mp hmem
        have := hpairFn_inj a ((Finset.mem_range.mp ha).trans hm15) m hm15 heq
        have := Finset.mem_range.mp ha
        omega
      have hmemT0 : pairFn m ∈ T0 := by
        rw [mem_pairwiseAndSingletonTests_iff, hpairFn_eq m hm15]
        exact ⟨Finset.subset_univ _, Or.inr (Finset.card_pair (hpairFn_ne m hm15))⟩
      have hdisj : ∀ g ∈ pref m, Disjoint (pairFn m) g := fun g hg ↦ by
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hg
        exact hpairFn_disj m hm15 a ((Finset.mem_range.mp ha).trans hm15)
          (by have := Finset.mem_range.mp ha; omega)
      have hmr_pos : 0 < marginalReturn (gtUtility (30 : ℝ) u_test) (pairFn m) (pref m) := by
        rw [marginalReturn_gtUtility_of_notMem _ _ hnot, hpref_card m hm15.le,
          hpref_sum m hm15.le, hpairFn_eq m hm15, hu_pair_val (hpairFn_ne m hm15)]
        have hm_R : (m : ℝ) ≤ 14 := by exact_mod_cast (by omega : m ≤ 14)
        nlinarith [hu_pair_gt]
      have hmax : ∀ c' ∈ validGtExtensions 30 u_test T0 (pref m),
          marginalReturn (gtUtility (30 : ℝ) u_test) c' (pref m) ≤
            marginalReturn (gtUtility (30 : ℝ) u_test) (pairFn m) (pref m) := fun c' hc' ↦ by
        have hc'm := mem_validGtExtensions.mp hc'
        rw [marginalReturn_gtUtility_of_notMem _ _ hc'm.2.1,
          marginalReturn_gtUtility_of_notMem _ _ hnot, hpref_card m hm15.le,
          hpairFn_eq m hm15, hu_pair_val (hpairFn_ne m hm15)]
        have hpos_coef : 0 ≤ (30 : ℝ) - (m : ℝ) - 1 := by
          have : (m : ℝ) ≤ 14 := by exact_mod_cast (by omega : m ≤ 14)
          linarith
        linarith [mul_le_mul_of_nonneg_left (hu_c_le_pair c' hc'm.1) hpos_coef]
      have hstep : IsGtGreedyStep 30 u_test T0 (pref m) (pref (m + 1)) := by
        refine ⟨pairFn m, mem_validGtExtensions.mpr ⟨hmemT0, hnot, hdisj, hmr_pos⟩, hmax, ?_⟩
        simp [pref, Finset.range_add_one]
      exact (ih hm15.le).step hstep
  have hdone : validGtExtensions 30 u_test T0 (pref 15) = ∅ := by
    ext c
    simp only [Finset.notMem_empty, iff_false, mem_validGtExtensions]
    rintro ⟨hcT, hc_not, _, hmr⟩
    rw [marginalReturn_gtUtility_of_notMem _ _ hc_not, hpref_card 15 le_rfl,
      hpref_sum 15 le_rfl] at hmr
    push_cast at hmr
    have hle : u_test c ≤ pairUnitUtility ω r ρ 6 0 1 := hu_c_le_pair c hcT
    linarith [hu_pair_gt]
  refine ⟨pref 15, ⟨hpref_pre 15 le_rfl, hdone⟩, hpref_card 15 le_rfl, fun A ↦ ?_⟩
  have hdi_ub : diUtility 30 u_DI A ≤ (30 : ℝ) ^ 2 * (7 / 10) / 4 := by
    refine diUtility_le_sq_div_four 30 (7 / 10) (by norm_num) ?_ ?_
    · intro i _
      rw [hu_di_val i]
      exact unitUtilityDI_nonneg .spectrumSensing (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · intro i _
      rw [hu_di_val i]
      exact hu_di_lt.le
  have hgt_eq : gtUtility 30 u_test (pref 15) =
      (30 - 15) * (15 * pairUnitUtility ω r ρ 6 0 1) := by
    rw [gtUtility_def, hpref_card 15 le_rfl, hpref_sum 15 le_rfl]
    norm_num
  dsimp only [u_test, u_DI] at hgt_eq hdi_ub ⊢
  nlinarith [hdi_ub, hu_pair_gt]

/-- **Section 6 RADAR Regime Witness (`R` mode)**: on `K = 30`, `r = 10`, `ρ = -1`, `ω = 11 / 12`
(`|ρ| / r = 1 / 10`, `r / (|ρ| + r) = 10 / 11 < ω < 1`), the radar no-sensing-no-utility bound
holds, `thresholdGamma .radar > 1`, `unitUtilityDI .radar` is nonnegative, and `diUtility` is
submodular. -/
theorem section6_radar_regime_witness :
    let ω : ℝ := 11 / 12
    let r : ℝ := 10
    let ρ : ℝ := -1
    let τ : ℝ := 11
    let u : Fin 60 → ℝ := fun _ ↦ unitUtilityDI .radar ω r ρ τ
    (0 < r ∧ ρ < 0 ∧ 0 < ω ∧ ω < 1 ∧ r / (-ρ + r) < ω ∧ 1 < τ) ∧
    (1 < thresholdGamma .radar ω r ρ ∧ 0 ≤ unitUtilityDI .radar ω r ρ τ ∧
      TauCeti.IsSubmodular (diUtility 30 u)) := by
  dsimp only
  refine ⟨by norm_num, one_lt_thresholdGamma_radar_of_assumption1 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num),
    unitUtilityDI_nonneg .radar (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num),
    isSubmodular_diUtility 30 fun _ ↦
      unitUtilityDI_nonneg .radar (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)⟩

end SectionSixWitnesses

/-! ### 4. Figure Checks and Formalization Note Counterexamples -/

section FigureAndErrataWitnesses

/-- **Fig. 3 (`cycles_condition.pdf`) verification (Section 4.2.2, lines 849–855)**:
the left-hand configuration of 4 disjoint cycles of sizes `1, 2, 3, 4` on `Fin 12` satisfies both
`IsTestFeasible` and `HasNoFourCycles`, whereas the right-hand configuration where a singleton
`{0}` and a 4-cycle `{0, 1, 2, 3}` intersect at `0` violates `IsTestFeasible`. Note that the
compiled text/caption swaps "left" and "right" relative to the figure's `✓` and `✗` markings. -/
theorem fig_cyclesCondition_feasible_and_infeasible :
    let c1 : Finset (Fin 12) := {0}
    let c2Left : Finset (Fin 12) := {1, 2}
    let c3 : Finset (Fin 12) := {3, 4, 5}
    let c4 : Finset (Fin 12) := {6, 7, 8, 9}
    let c2Right : Finset (Fin 12) := {0, 1, 2, 3}
    let ALeft : Fin 4 → Finset (Fin 12) := ![c1, c2Left, c3, c4]
    (IsTestFeasible ({c1, c2Left, c3, c4} : Finset (Finset (Fin 12))) ∧ HasNoFourCycles ALeft) ∧
      ¬ IsTestFeasible ({c1, c2Right, c3, c4} : Finset (Finset (Fin 12))) := by
  dsimp only
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [isTestFeasible_iff_pairwiseDisjoint]
    intro x hx y hy hne
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hne | decide
  · intro k₁ k₂ hne
    fin_cases k₁ <;> fin_cases k₂ <;> first | exact absurd rfl hne | decide
  · rw [isTestFeasible_iff_pairwiseDisjoint]
    intro hpair
    have h1 : ({0} : Finset (Fin 12)) ∈
        ({({0} : Finset (Fin 12)), {0, 1, 2, 3}, {3, 4, 5}, {6, 7, 8, 9}} :
          Finset (Finset (Fin 12))) := by simp
    have h2 : ({0, 1, 2, 3} : Finset (Fin 12)) ∈
        ({({0} : Finset (Fin 12)), {0, 1, 2, 3}, {3, 4, 5}, {6, 7, 8, 9}} :
          Finset (Finset (Fin 12))) := by simp
    have hne : ({0} : Finset (Fin 12)) ≠ {0, 1, 2, 3} := by decide
    have hdisj : Disjoint ({0} : Finset (Fin 12)) {0, 1, 2, 3} := hpair h1 h2 hne
    exact absurd hdisj (by decide)

/-- **Figure `factor_approximation_proof_general_new.pdf` check (Appendix, line 1072)**:
for `|C_G| = 2`, `d_{C_1} = 3`, `d_{C_2} = 1`, `d = max 3 1 = 3`, and `|C_OPT| = 4`, the additive
bound `|C_G| + d - 1 ≤ |C_OPT|` (`4 ≤ 4`) holds, whereas the printed multiplicative expression
`|C_G| * d - 1 = 5 ≤ |C_OPT|` fails (`4 < 5`). -/
theorem fig_approxFactor_diagram_counterexample :
    let cG : ℕ := 2
    let d1 : ℕ := 3
    let d2 : ℕ := 1
    let cOPT : ℕ := cG + (d1 - 1) + (d2 - 1)
    let d : ℕ := max d1 d2
    cOPT = 4 ∧ cG + d - 1 ≤ cOPT ∧ cOPT < cG * d - 1 := by
  decide

/-- **Counterexample to the literal sign in Eq. (26) (line 657)**: under `ρ < 0`,
`ω * r * (1 - α) - (1 - ω) * ρ * β_max` adds `|ρ| * (1 - ω) * β_max ≥ 0` instead of subtracting
the missed-detection penalty, strictly exceeding `ω * r * (1 - α)` and `unitUtilityDI` on valid
spectrum sensing parameters `(ω, r, ρ, τ) = (2/5, 1, -1, 4)`. -/
theorem erratum_eq658_di_penalty_sign :
    let ω : ℝ := 2 / 5
    let r : ℝ := 1
    let ρ : ℝ := -1
    let τ : ℝ := 4
    let γ : ℝ := thresholdGamma .spectrumSensing ω r ρ
    let α : ℝ := alphaDI γ τ
    let βmax : ℝ := betaMaxDI γ τ
    (0 < r ∧ ρ < 0 ∧ 0 < ω ∧ ω < (-ρ) / (-ρ + r) ∧ 1 < τ ∧ γ ≤ τ⁻¹ * Real.exp (τ - 1)) ∧
    0 < βmax ∧
    unitUtilityDI .spectrumSensing ω r ρ τ < ω * r * (1 - α) - (1 - ω) * ρ * βmax := by
  dsimp only
  have hγ_eq : thresholdGamma .spectrumSensing (2 / 5) 1 (-1) = 2 / 3 := by
    rw [thresholdGamma_spectrumSensing]; norm_num [abs_of_neg]
  have hγ_exp : thresholdGamma .spectrumSensing (2 / 5) 1 (-1) ≤
      (4 : ℝ)⁻¹ * Real.exp ((4 : ℝ) - 1) :=
    (thresholdGamma_ss_lt_inv_mul_exp (by norm_num) (by norm_num) (by norm_num)
      (by norm_num : (1 : ℝ) < 4)).le
  have hgt1 : 1 < thresholdGamma .spectrumSensing (2 / 5) 1 (-1) * 4 := by
    rw [hγ_eq]; norm_num
  have hα_lt1 : alphaDI (thresholdGamma .spectrumSensing (2 / 5) 1 (-1)) 4 < 1 := by
    rw [alphaDI_eq_rpow_of_one_lt_mul (by norm_num) hgt1]
    exact Real.rpow_lt_one_of_one_lt_of_neg hgt1 (by norm_num)
  have hα_pos : 0 < alphaDI (thresholdGamma .spectrumSensing (2 / 5) 1 (-1)) 4 :=
    alphaDI_pos (by rw [hγ_eq]; norm_num) (by norm_num)
  have hβ_pos : 0 < betaMaxDI (thresholdGamma .spectrumSensing (2 / 5) 1 (-1)) 4 := by
    rw [betaMaxDI_apply]
    have : (alphaDI (thresholdGamma .spectrumSensing (2 / 5) 1 (-1)) 4) ^ (1 / 4 : ℝ) < 1 :=
      Real.rpow_lt_one hα_pos.le hα_lt1 (by norm_num)
    linarith
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, hγ_exp⟩, hβ_pos, ?_⟩
  rw [unitUtilityDI_spectrumSensing]
  nlinarith

/-- **Counterexample to Eq. (14) (line 457)**: the literal formula `b_k^T (φ + n)` omits
the occupancy state `s_i`, strictly overestimating `thetaParam b s φ n` whenever any empty band
(`s i = false`) carries positive weight `b i > 0` and signal power `φ i > 0`. -/
theorem erratum_eq457_theta_def_missing_state :
    let b : Fin 2 → ℝ := ![1, 0]
    let s : Fin 2 → Bool := ![false, true]
    let φ : Fin 2 → ℝ := ![2, 2]
    let n : Fin 2 → ℝ := ![1, 1]
    thetaParam b s φ n = 1 ∧ ∑ i : Fin 2, b i * (φ i + n i) = 3 ∧
      thetaParam b s φ n ≠ ∑ i : Fin 2, b i * (φ i + n i) := by
  dsimp only
  rw [thetaParam_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  norm_num

/-- **Counterexample to the `+j` sign in Eq. (9) (line 439)**: if the RF multiband
expansion uses `+2π I R_s (i - 1) t` instead of `-2π I R_s (i - 1) t`, then for 1-based band
`i = 2` (`0`-based shift index `1`) and sample `k = 1` (`0`-based shift index `0`), mixing with
`mixingSignal` (`+2π I R_s 1 t`) and filtering through the baseband LPF `sinc (π R_s t)` yields `0`
instead of `x_2[1] = 1` (`xCoeff 1 0 = 1`). -/
theorem erratum_eq439_expanded_sign :
    ∫ t : ℝ, sincAtom 1 1 0 t * mixingSignal 1 {1} (fun _ ↦ 1) t *
        ((1 * Real.sinc (Real.pi * (1 * t - 0)) : ℝ) : ℂ) = 0 ∧ (0 : ℂ) ≠ 1 := by
  have heq : (fun t : ℝ ↦ sincAtom 1 1 0 t * mixingSignal 1 {1} (fun _ ↦ 1) t *
      ((1 * Real.sinc (Real.pi * (1 * t - 0)) : ℝ) : ℂ)) =
      fun t : ℝ ↦ star (sincAtom 1 (-2) 0 t) * sincAtom 1 0 0 t := by
    ext t
    rw [sincAtom_apply, mixingSignal_apply, Finset.sum_singleton, one_mul,
      sincAtom_apply, sincAtom_apply]
    simp only [Int.cast_one, mul_one, one_mul, sub_zero, Complex.ofReal_one, Int.cast_zero,
      mul_zero, zero_mul, Complex.exp_zero, Int.cast_neg, Int.cast_ofNat, star_mul',
      Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, map_ofNat, map_neg,
      Complex.conj_I]
    have hexp : Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)) =
        Complex.exp (2 * Real.pi * -Complex.I * (-2 : ℂ) * (t : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    calc
      Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)) * ↑(Real.sinc (Real.pi * t)) *
          Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)) * ↑(Real.sinc (Real.pi * t))
          = ↑(Real.sinc (Real.pi * t)) ^ 2 *
              (Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)) *
                Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))) := by ring
      _ = ↑(Real.sinc (Real.pi * t)) ^ 2 *
            Complex.exp (2 * Real.pi * -Complex.I * (-2 : ℂ) * (t : ℂ)) := by rw [hexp]
      _ = Complex.exp (2 * Real.pi * -Complex.I * (-2 : ℂ) * (t : ℂ)) *
            ↑(Real.sinc (Real.pi * t)) * ↑(Real.sinc (Real.pi * t)) := by ring
  rw [heq, integral_star_sincAtom_mul_sincAtom one_pos (-2) 0 0 0]
  simp

end FigureAndErrataWitnesses

/-! ### 5. Bridge from `totalUtility` to `gtUtility` via `piZero` and `piOne` -/

section TotalUtilityPairBridge

/-- Exact reduction of `totalUtility .spectrumSensing` to `gtUtility` for any feasible collection
`C ⊆ pairwiseAndSingletonTests Finset.univ`: resources `i ∈ c` (`c ∈ C`) use the single-test
group-testing rates `piZero ω c i α_c β_c` and `1 - piOne β_c`, and unsensed resources use the
null-action decision `(α_i, β_i) = (1, 0)`. -/
theorem totalUtility_pair_eq_gtUtility {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : ℝ) (ω r ρ n : ι → ℝ) (φmin : ℝ) {C : Finset (Finset ι)}
    (hC_sub : C ⊆ pairwiseAndSingletonTests Finset.univ) (hC_feas : IsTestFeasible C) :
    let γTest : Finset ι → ℝ := fun c ↦
      if c.card = 1 then ∑ j ∈ c, thresholdGamma .spectrumSensing (ω j) (r j) (ρ j)
      else (1 / 2 : ℝ) * ∑ j ∈ c, ∑ k ∈ c.erase j, thresholdGammaPair ω r ρ j k
    let τTest : Finset ι → ℝ := fun c ↦ 1 + φmin / ∑ j ∈ c, n j
    let αTest : Finset ι → ℝ := fun c ↦ alphaDI (γTest c) (τTest c)
    let βTest : Finset ι → ℝ := fun c ↦ betaMaxDI (γTest c) (τTest c)
    let α : ι → ℝ := fun i ↦
      if h : ∃ c ∈ C, i ∈ c then piZero ω h.choose i (αTest h.choose) (βTest h.choose) else 1
    let β : ι → ℝ := fun i ↦
      if h : ∃ c ∈ C, i ∈ c then 1 - piOne (βTest h.choose) else 0
    totalUtility .spectrumSensing K (C.card : ℝ) ω r ρ α β =
      gtUtility K (testUtilityFromParams ω r ρ n φmin) C := by
  dsimp only
  rw [totalUtility_spectrumSensing, gtUtility_def]
  congr 1
  have hdisj := isTestFeasible_iff_pairwiseDisjoint.mp hC_feas
  have hchoose_eq : ∀ {c : Finset ι} (hc : c ∈ C) {i : ι} (hi : i ∈ c)
      (h : ∃ c' ∈ C, i ∈ c'), h.choose = c := fun {c} hc {i} hi h ↦ by
    obtain ⟨hc', hi'⟩ := h.choose_spec
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj hc' hc hne) hi' hi
  have houtside : ∀ i ∉ C.biUnion id,
      ω i * r i * (1 - if h : ∃ c ∈ C, i ∈ c then
        piZero ω h.choose i (alphaDI (if h.choose.card = 1 then
          ∑ j ∈ h.choose, thresholdGamma .spectrumSensing (ω j) (r j) (ρ j)
          else (1 / 2 : ℝ) * ∑ j ∈ h.choose, ∑ k ∈ h.choose.erase j, thresholdGammaPair ω r ρ j k)
          (1 + φmin / ∑ j ∈ h.choose, n j))
          (betaMaxDI (if h.choose.card = 1 then
            ∑ j ∈ h.choose, thresholdGamma .spectrumSensing (ω j) (r j) (ρ j)
            else (1 / 2 : ℝ) * ∑ j ∈ h.choose, ∑ k ∈ h.choose.erase j,
              thresholdGammaPair ω r ρ j k) (1 + φmin / ∑ j ∈ h.choose, n j)) else 1) +
      (1 - ω i) * ρ i * (if h : ∃ c ∈ C, i ∈ c then
        1 - piOne (betaMaxDI (if h.choose.card = 1 then
          ∑ j ∈ h.choose, thresholdGamma .spectrumSensing (ω j) (r j) (ρ j)
          else (1 / 2 : ℝ) * ∑ j ∈ h.choose, ∑ k ∈ h.choose.erase j, thresholdGammaPair ω r ρ j k)
          (1 + φmin / ∑ j ∈ h.choose, n j)) else 0) = 0 := fun i hi ↦ by
    have hnot : ¬ ∃ c ∈ C, i ∈ c := fun ⟨c, hc, hic⟩ ↦
      hi (Finset.mem_biUnion.mpr ⟨c, hc, hic⟩)
    simp [hnot]
  rw [← Finset.sum_subset (Finset.subset_univ (C.biUnion id)) (fun i _ hi ↦ houtside i hi),
    Finset.sum_biUnion fun c₁ hc₁ c₂ hc₂ hne ↦ hdisj hc₁ hc₂ hne]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  have hmem_pair := mem_pairwiseAndSingletonTests_iff.mp (hC_sub hc)
  have hterm : ∀ i ∈ c,
      (ω i * r i * (1 - if h : ∃ c ∈ C, i ∈ c then
        piZero ω h.choose i (alphaDI (if h.choose.card = 1 then
          ∑ j ∈ h.choose, thresholdGamma .spectrumSensing (ω j) (r j) (ρ j)
          else (1 / 2 : ℝ) * ∑ j ∈ h.choose, ∑ k ∈ h.choose.erase j, thresholdGammaPair ω r ρ j k)
          (1 + φmin / ∑ j ∈ h.choose, n j))
          (betaMaxDI (if h.choose.card = 1 then
            ∑ j ∈ h.choose, thresholdGamma .spectrumSensing (ω j) (r j) (ρ j)
            else (1 / 2 : ℝ) * ∑ j ∈ h.choose, ∑ k ∈ h.choose.erase j,
              thresholdGammaPair ω r ρ j k) (1 + φmin / ∑ j ∈ h.choose, n j)) else 1) +
      (1 - ω i) * ρ i * (if h : ∃ c ∈ C, i ∈ c then
        1 - piOne (betaMaxDI (if h.choose.card = 1 then
          ∑ j ∈ h.choose, thresholdGamma .spectrumSensing (ω j) (r j) (ρ j)
          else (1 / 2 : ℝ) * ∑ j ∈ h.choose, ∑ k ∈ h.choose.erase j, thresholdGammaPair ω r ρ j k)
          (1 + φmin / ∑ j ∈ h.choose, n j)) else 0)) =
      ω i * r i * (1 - piZero ω c i
        (alphaDI (if c.card = 1 then
          ∑ j ∈ c, thresholdGamma .spectrumSensing (ω j) (r j) (ρ j)
          else (1 / 2 : ℝ) * ∑ j ∈ c, ∑ k ∈ c.erase j, thresholdGammaPair ω r ρ j k)
          (1 + φmin / ∑ j ∈ c, n j))
        (betaMaxDI (if c.card = 1 then
          ∑ j ∈ c, thresholdGamma .spectrumSensing (ω j) (r j) (ρ j)
          else (1 / 2 : ℝ) * ∑ j ∈ c, ∑ k ∈ c.erase j, thresholdGammaPair ω r ρ j k)
          (1 + φmin / ∑ j ∈ c, n j))) +
      (1 - ω i) * ρ i * (1 - piOne (betaMaxDI (if c.card = 1 then
          ∑ j ∈ c, thresholdGamma .spectrumSensing (ω j) (r j) (ρ j)
          else (1 / 2 : ℝ) * ∑ j ∈ c, ∑ k ∈ c.erase j, thresholdGammaPair ω r ρ j k)
          (1 + φmin / ∑ j ∈ c, n j))) := fun i hi ↦ by
    have hex : ∃ c' ∈ C, i ∈ c' := ⟨c, hc, hi⟩
    simp only [hex, ↓reduceDIte, hchoose_eq hc hi hex]
  dsimp only [id_eq]
  rw [Finset.sum_congr rfl hterm]
  rcases hmem_pair.2 with h1 | h2
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
    rw [Finset.sum_singleton, testUtilityFromParams_singleton, unitUtilityDI_spectrumSensing]
    simp [piZero_apply, piOne_apply]
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h2
    have hcard_ne : ({a, b} : Finset ι).card ≠ 1 := by rw [Finset.card_pair hab]; omega
    have hγ_pair : (if ({a, b} : Finset ι).card = 1 then
          ∑ j ∈ ({a, b} : Finset ι), thresholdGamma .spectrumSensing (ω j) (r j) (ρ j)
        else (1 / 2 : ℝ) * ∑ j ∈ ({a, b} : Finset ι),
          ∑ k ∈ ({a, b} : Finset ι).erase j, thresholdGammaPair ω r ρ j k) =
        thresholdGammaPair ω r ρ a b := by
      rw [ite_eq_right hcard_ne, Finset.sum_pair hab,
        Finset.erase_insert (Finset.notMem_singleton.mpr hab),
        show ({a, b} : Finset ι).erase b = {a} by
          rw [Finset.pair_comm, Finset.erase_insert (Finset.notMem_singleton.mpr hab.symm)],
        Finset.sum_singleton, Finset.sum_singleton, thresholdGammaPair_comm ω r ρ b a]
      ring
    have hτ_pair : (1 : ℝ) + φmin / ∑ j ∈ ({a, b} : Finset ι), n j = 1 + φmin / (n a + n b) := by
      rw [Finset.sum_pair hab]
    rw [hγ_pair, hτ_pair, Finset.sum_pair hab, testUtilityFromParams_pair ω r ρ n φmin hab,
      pairUnitUtility_apply, unitUtilityGT_apply]
    simp only [piZero_apply, Finset.erase_insert (Finset.notMem_singleton.mpr hab),
      show ({a, b} : Finset ι).erase b = {a} by
        rw [Finset.pair_comm, Finset.erase_insert (Finset.notMem_singleton.mpr hab.symm)],
      Finset.prod_singleton, piOne_apply, sub_sub_cancel]
    ring

end TotalUtilityPairBridge

end

end Papers.arxiv_1707_00566

end
