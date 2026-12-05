module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meysam Masoudi, Amin Azari, Emre Altug
   Yavuz, Cicek Cavdar, "Grant-free Radio Access IoT Networks: Scalability Analysis in
   Coexistence Scenarios", arXiv:1711.00581 (v1), https://arxiv.org/abs/1711.00581. Original
   paper copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1711_00581.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Analytical Delay, Battery Lifetime, LoRa, and Multi-AP Joint Reception Theorems

This module proves the closed-form performance evaluation theorems from Sections III-B, III-C,
and III-D of Masoudi, Azari, Yavuz, and Cavdar, *Grant-free Radio Access IoT Networks: Scalability
Analysis in Coexistence Scenarios* (`arXiv:1711.00581v1`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Experienced delay and battery lifetime KPIs (Section III-B, Eqs. (14)--(16))**:
   closed-form evaluation and unbounded-retransmission limits for average experienced delay
   `experiencedDelay` and average transmission count `avgTransmissions`, monotonicity of per-period
   energy consumption `energyPerPeriod`, anti-monotonicity of battery lifetime `batteryLifetime`,
   and the coexistence degradation theorems `coexistence_degrades_batteryLifetime` and
   `coexistence_degrades_asymptotic_batteryLifetime`.
2. **LoRa specialization (Section III-C, Eqs. (17)--(18))**:
   specialization of `CoexistenceNetwork.timeActivity` to `loraTimeActivity` and set-theoretic
   probability verification for `loraAckSuccessProb`.
3. **Multi-AP MRC joint reception (Section III-D, Eq. (19))**:
   single-AP lower bound on `mrcCombinedSinr`, scaling-law CDF identity `scaledSinrCdf`,
   Rayleigh-fading half-line derivative and Lebesgue density recovery `scaledSinrPdf`, iterated
   convolution CDF identity `jointReceptionCdf`, and integral bounds for
   `CoexistenceNetwork.jointReceptionSuccessProb`.

## Main declarations

- `Papers.arxiv_1711_00581.experiencedDelay_closed_form`,
  `Papers.arxiv_1711_00581.tendsto_experiencedDelay_atTop`: closed-form sum and large-`N_{tx}`
  asymptotic limit for average experienced packet delay.
- `Papers.arxiv_1711_00581.avgTransmissions_closed_form`,
  `Papers.arxiv_1711_00581.tendsto_avgTransmissions_atTop`,
  `Papers.arxiv_1711_00581.avgTransmissions_pos`,
  `Papers.arxiv_1711_00581.avgTransmissions_strict_anti_succProb`: closed-form sum, asymptotic
  limit, positivity, and strict monotonicity properties of average transmission count.
- `Papers.arxiv_1711_00581.energyPerPeriod_pos`,
  `Papers.arxiv_1711_00581.energyPerPeriod_strict_mono_n_bar`,
  `Papers.arxiv_1711_00581.batteryLifetime_strict_anti_energy`,
  `Papers.arxiv_1711_00581.coexistence_degrades_batteryLifetime`,
  `Papers.arxiv_1711_00581.coexistence_degrades_asymptotic_batteryLifetime`: energy and battery
  lifetime degradation under coexisting interference.
- `Papers.arxiv_1711_00581.CoexistenceNetwork.timeActivity_eq_loraTimeActivity`,
  `Papers.arxiv_1711_00581.loraAckSuccessProb_eq_one_sub_mul`,
  `Papers.arxiv_1711_00581.loraAckSuccessProb_mem_Icc`,
  `Papers.arxiv_1711_00581.probReal_union_eq_loraAckSuccessProb`: LoRa activity factor and
  two-window acknowledgment success probability identities.
- `Papers.arxiv_1711_00581.mrcCombinedSinr_ge_first_ap`,
  `Papers.arxiv_1711_00581.scaledSinrCdf_eq_cdf_const_mul`,
  `Papers.arxiv_1711_00581.scaledSinrCdf_rayleigh_hasDerivWithinAt_Ioi`,
  `Papers.arxiv_1711_00581.scaledSinrPdf_withDensity_eq`,
  `Papers.arxiv_1711_00581.jointReceptionCdf_eq_cdf_mrcCombinedSinr`,
  `Papers.arxiv_1711_00581.CoexistenceNetwork.jointReceptionSuccessProb_eq_avgSuccessProb`,
  `Papers.arxiv_1711_00581.CoexistenceNetwork.jointReceptionSuccessProb_eq_integral`,
  `Papers.arxiv_1711_00581.CoexistenceNetwork.jointReceptionSuccessProb_mem_Icc`: multi-AP MRC
  SINR lower bound, scaled Rayleigh SINR density recovery, convolution CDF identity, and
  carrier-averaged joint reception probability theorems.

## Source correspondence

- `LoWPowerWA.tex`, Section III-B (`\label{dr}`), Eqs. (14)--(16) (`\label{dn}`, `\label{bn}`):
  `Papers.arxiv_1711_00581.experiencedDelay_closed_form`,
  `Papers.arxiv_1711_00581.tendsto_experiencedDelay_atTop`,
  `Papers.arxiv_1711_00581.avgTransmissions_closed_form`,
  `Papers.arxiv_1711_00581.tendsto_avgTransmissions_atTop`,
  `Papers.arxiv_1711_00581.avgTransmissions_pos`,
  `Papers.arxiv_1711_00581.avgTransmissions_strict_anti_succProb`,
  `Papers.arxiv_1711_00581.energyPerPeriod_pos`,
  `Papers.arxiv_1711_00581.energyPerPeriod_strict_mono_n_bar`,
  `Papers.arxiv_1711_00581.batteryLifetime_strict_anti_energy`,
  `Papers.arxiv_1711_00581.coexistence_degrades_batteryLifetime`,
  `Papers.arxiv_1711_00581.coexistence_degrades_asymptotic_batteryLifetime`.
- `LoWPowerWA.tex`, Section III-C, Eqs. (17)--(18) (`\label{prob}`):
  `Papers.arxiv_1711_00581.CoexistenceNetwork.timeActivity_eq_loraTimeActivity`,
  `Papers.arxiv_1711_00581.loraAckSuccessProb_eq_one_sub_mul`,
  `Papers.arxiv_1711_00581.loraAckSuccessProb_mem_Icc`,
  `Papers.arxiv_1711_00581.probReal_union_eq_loraAckSuccessProb`.
- `LoWPowerWA.tex`, Section III-D (`\label{mul}`), Eq. (19) (`\label{eqo}`):
  `Papers.arxiv_1711_00581.mrcCombinedSinr_ge_first_ap`,
  `Papers.arxiv_1711_00581.scaledSinrCdf_eq_cdf_const_mul`,
  `Papers.arxiv_1711_00581.scaledSinrCdf_rayleigh_hasDerivWithinAt_Ioi`,
  `Papers.arxiv_1711_00581.scaledSinrPdf_withDensity_eq`,
  `Papers.arxiv_1711_00581.jointReceptionCdf_eq_cdf_mrcCombinedSinr`,
  `Papers.arxiv_1711_00581.CoexistenceNetwork.jointReceptionSuccessProb_eq_avgSuccessProb`,
  `Papers.arxiv_1711_00581.CoexistenceNetwork.jointReceptionSuccessProb_eq_integral`,
  `Papers.arxiv_1711_00581.CoexistenceNetwork.jointReceptionSuccessProb_mem_Icc`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_1711_00581

/-! ### Delay and battery lifetime KPIs -/

private lemma sum_Icc_geom (N : ℕ) (p : ℝ) :
    ∑ n ∈ Finset.Icc 1 N, p * (1 - p) ^ (n - 1) = 1 - (1 - p) ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hnot : N + 1 ∉ Finset.Icc 1 N := by simp
    have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.sum_insert hnot, ih, Nat.add_sub_cancel]
    ring

private lemma mul_sum_Icc_arith_geom (N : ℕ) (p : ℝ) :
    p * ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * p * (1 - p) ^ (n - 1) =
      1 - ((N : ℝ) + 1) * (1 - p) ^ N + (N : ℝ) * (1 - p) ^ (N + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hnot : N + 1 ∉ Finset.Icc 1 N := by simp
    have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.sum_insert hnot, mul_add, ih, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    ring

private lemma sum_Icc_arith_geom (N : ℕ) {p : ℝ} (hp : p ≠ 0) :
    ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * p * (1 - p) ^ (n - 1) =
      (1 - ((N : ℝ) + 1) * (1 - p) ^ N + (N : ℝ) * (1 - p) ^ (N + 1)) / p := by
  rw [eq_div_iff hp, mul_comm, mul_sum_Icc_arith_geom]

private lemma tendsto_arith_geom_num_atTop {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    Filter.Tendsto
      (fun N : ℕ ↦ 1 - ((N : ℝ) + 1) * (1 - p) ^ N + (N : ℝ) * (1 - p) ^ (N + 1))
      Filter.atTop (nhds 1) := by
  set q : ℝ := 1 - p
  have hq0 : 0 ≤ q := sub_nonneg.mpr hp1
  have hq1 : q < 1 := sub_lt_self 1 hp0
  have hpow : Filter.Tendsto (fun N : ℕ ↦ q ^ N) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1
  have hnpow : Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) * q ^ N) Filter.atTop (nhds 0) :=
    tendsto_self_mul_const_pow_of_lt_one hq0 hq1
  have h1 : Filter.Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1) * q ^ N) Filter.atTop (nhds 0) := by
    have heq : (fun N : ℕ ↦ ((N : ℝ) + 1) * q ^ N) =
        fun N : ℕ ↦ (N : ℝ) * q ^ N + q ^ N := by
      ext N
      ring
    rw [heq]
    simpa using hnpow.add hpow
  have h2 : Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) * q ^ (N + 1)) Filter.atTop (nhds 0) := by
    have heq : (fun N : ℕ ↦ (N : ℝ) * q ^ (N + 1)) =
        fun N : ℕ ↦ ((N : ℝ) * q ^ N) * q := by
      ext N
      ring
    rw [heq]
    simpa using hnpow.mul_const q
  simpa using (tendsto_const_nhds.sub h1).add h2

/-- Closed-form geometric series evaluation of the average experienced packet delay
`experiencedDelay N_tx T_j T_wj p_sc` for positive per-attempt success probability `p_sc`. -/
theorem experiencedDelay_closed_form (N_tx : ℕ) (T_j T_wj : ℝ) {p_sc : ℝ} (hp : 0 < p_sc) :
    experiencedDelay N_tx T_j T_wj p_sc =
      (T_j + T_wj) *
          (1 - ((N_tx : ℝ) + 1) * (1 - p_sc) ^ N_tx + (N_tx : ℝ) * (1 - p_sc) ^ (N_tx + 1)) /
        p_sc -
        T_wj * (1 - (1 - p_sc) ^ N_tx) := by
  rw [experiencedDelay_def]
  have hterm :
      (∑ n ∈ Finset.Icc 1 N_tx,
        ((n : ℝ) * T_j + ((n : ℝ) - 1) * T_wj) * p_sc * (1 - p_sc) ^ (n - 1)) =
      ∑ n ∈ Finset.Icc 1 N_tx,
        ((T_j + T_wj) * ((n : ℝ) * p_sc * (1 - p_sc) ^ (n - 1)) -
          T_wj * (p_sc * (1 - p_sc) ^ (n - 1))) := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    ring
  rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_Icc_arith_geom N_tx hp.ne', sum_Icc_geom N_tx p_sc, mul_div_assoc]

/-- Asymptotic limit of the average experienced delay as the maximum retransmission bound
`N_tx → ∞` when `0 < p_sc ≤ 1`. -/
theorem tendsto_experiencedDelay_atTop (T_j T_wj : ℝ) {p_sc : ℝ} (hp0 : 0 < p_sc) (hp1 : p_sc ≤ 1) :
    Filter.Tendsto (fun N_tx ↦ experiencedDelay N_tx T_j T_wj p_sc)
      Filter.atTop (nhds ((T_j + T_wj) / p_sc - T_wj)) := by
  simp_rw [experiencedDelay_closed_form _ T_j T_wj hp0]
  have hnum := tendsto_arith_geom_num_atTop hp0 hp1
  have hpow : Filter.Tendsto (fun N : ℕ ↦ (1 - p_sc) ^ N) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hp1) (sub_lt_self 1 hp0)
  have hfirst :
      Filter.Tendsto
        (fun N : ℕ ↦
          (T_j + T_wj) *
              (1 - ((N : ℝ) + 1) * (1 - p_sc) ^ N + (N : ℝ) * (1 - p_sc) ^ (N + 1)) /
            p_sc)
        Filter.atTop (nhds ((T_j + T_wj) / p_sc)) := by
    simpa using (hnum.const_mul (T_j + T_wj)).div_const p_sc
  have hsecond :
      Filter.Tendsto (fun N : ℕ ↦ T_wj * (1 - (1 - p_sc) ^ N)) Filter.atTop (nhds T_wj) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hpow).const_mul T_wj
  exact hfirst.sub hsecond

/-- Closed-form arithmetico-geometric sum for the average number of transmissions
`avgTransmissions N_tx p_sc p_ack` when `0 < p_sc * p_ack`. -/
theorem avgTransmissions_closed_form (N_tx : ℕ) {p_sc p_ack : ℝ} (hp : 0 < p_sc * p_ack) :
    avgTransmissions N_tx p_sc p_ack =
      (1 - ((N_tx : ℝ) + 1) * (1 - p_sc * p_ack) ^ N_tx +
          (N_tx : ℝ) * (1 - p_sc * p_ack) ^ (N_tx + 1)) /
        (p_sc * p_ack) := by
  rw [avgTransmissions_def, sum_Icc_arith_geom N_tx hp.ne']

/-- Asymptotic limit `1 / (p_sc * p_ack)` of the average number of transmissions as
`N_tx → ∞` when `0 < p_sc * p_ack ≤ 1`. -/
theorem tendsto_avgTransmissions_atTop {p_sc p_ack : ℝ}
    (hp0 : 0 < p_sc * p_ack) (hp1 : p_sc * p_ack ≤ 1) :
    Filter.Tendsto (fun N_tx ↦ avgTransmissions N_tx p_sc p_ack)
      Filter.atTop (nhds (1 / (p_sc * p_ack))) := by
  simp_rw [avgTransmissions_closed_form _ hp0]
  exact (tendsto_arith_geom_num_atTop hp0 hp1).div_const (p_sc * p_ack)

/-- For at least one allowed transmission `1 ≤ N_tx` and `0 < p_sc * p_ack ≤ 1`, the average
number of transmissions `avgTransmissions N_tx p_sc p_ack` is strictly positive. -/
theorem avgTransmissions_pos {N_tx : ℕ} (hN : 1 ≤ N_tx) {p_sc p_ack : ℝ}
    (hp0 : 0 < p_sc * p_ack) (hp1 : p_sc * p_ack ≤ 1) :
    0 < avgTransmissions N_tx p_sc p_ack := by
  rw [avgTransmissions_def]
  refine Finset.sum_pos' (fun n _ ↦ ?_) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN⟩, ?_⟩
  · have hq : 0 ≤ 1 - p_sc * p_ack := sub_nonneg.mpr hp1
    positivity
  · simp [hp0]

private def truncGeomTailPoly (N : ℕ) (q : ℝ) : ℝ :=
  (∑ k ∈ Finset.range N, q ^ k) - (N : ℝ) * q ^ N

private lemma geom_sum_one_sub (N : ℕ) (q : ℝ) :
    (1 - q) * ∑ k ∈ Finset.range N, q ^ k = 1 - q ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

private lemma avgTransmissions_one_eq_truncGeomTailPoly (N : ℕ) {p : ℝ} (hp : p ≠ 0) :
    avgTransmissions N p 1 = truncGeomTailPoly N (1 - p) := by
  rw [avgTransmissions_def, mul_one, sum_Icc_arith_geom N hp, div_eq_iff hp]
  dsimp [truncGeomTailPoly]
  have hgeom : (1 - (1 - p)) * ∑ k ∈ Finset.range N, (1 - p) ^ k = 1 - (1 - p) ^ N :=
    geom_sum_one_sub N (1 - p)
  have hp_eq : p = 1 - (1 - p) := by ring
  symm
  calc
    ((∑ k ∈ Finset.range N, (1 - p) ^ k) - (N : ℝ) * (1 - p) ^ N) * p
      = (1 - (1 - p)) * ∑ k ∈ Finset.range N, (1 - p) ^ k -
          (N : ℝ) * (1 - p) ^ N * p := by rw [← hp_eq]; ring
    _ = (1 - (1 - p) ^ N) - (N : ℝ) * (1 - p) ^ N * p := by rw [hgeom]
    _ = 1 - ((N : ℝ) + 1) * (1 - p) ^ N + (N : ℝ) * (1 - p) ^ (N + 1) := by ring

private lemma truncGeomTailPoly_hasDerivAt (N : ℕ) (q : ℝ) :
    HasDerivAt (truncGeomTailPoly N)
      ((∑ k ∈ Finset.range N, (k : ℝ) * q ^ (k - 1)) - (N : ℝ) ^ 2 * q ^ (N - 1)) q := by
  have hsum : HasDerivAt (fun x : ℝ ↦ ∑ k ∈ Finset.range N, x ^ k)
      (∑ k ∈ Finset.range N, (k : ℝ) * q ^ (k - 1)) q := by
    simpa using HasDerivAt.fun_sum fun k _ ↦ hasDerivAt_pow k q
  have htail : HasDerivAt (fun x : ℝ ↦ (N : ℝ) * x ^ N) ((N : ℝ) ^ 2 * q ^ (N - 1)) q := by
    convert (hasDerivAt_pow N q).const_mul (N : ℝ) using 1
    ring
  exact hsum.sub htail

private lemma truncGeomTailPoly_strictMonoOn {N : ℕ} (hN : 2 ≤ N) :
    StrictMonoOn (truncGeomTailPoly N) (Set.Icc (0 : ℝ) (((N : ℝ) - 1) / (N : ℝ) ^ 2)) := by
  have hNpos : (0 : ℝ) < N := by positivity
  intro q₂ hq₂ q₁ hq₁ hlt
  have hcont : ContinuousOn (truncGeomTailPoly N) (Set.Icc q₂ q₁) :=
    fun x _ ↦ (truncGeomTailPoly_hasDerivAt N x).continuousAt.continuousWithinAt
  have hderiv : ∀ x ∈ Set.Ioo q₂ q₁,
      HasDerivAt (truncGeomTailPoly N)
        ((∑ k ∈ Finset.range N, (k : ℝ) * x ^ (k - 1)) - (N : ℝ) ^ 2 * x ^ (N - 1)) x :=
    fun x _ ↦ truncGeomTailPoly_hasDerivAt N x
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (truncGeomTailPoly N) _ hlt hcont hderiv
  have hc0 : 0 < c := lt_of_le_of_lt hq₂.1 hc.1
  have hc1 : c < ((N : ℝ) - 1) / (N : ℝ) ^ 2 := lt_of_lt_of_le hc.2 hq₁.2
  have hmem : N - 1 ∈ Finset.range N := Finset.mem_range.mpr (by omega)
  have hterm_le : ((N - 1 : ℕ) : ℝ) * c ^ (N - 1 - 1) ≤
      ∑ k ∈ Finset.range N, (k : ℝ) * c ^ (k - 1) :=
    Finset.single_le_sum (f := fun k : ℕ ↦ (k : ℝ) * c ^ (k - 1))
      (fun k _ ↦ mul_nonneg (Nat.cast_nonneg k) (pow_nonneg hc0.le _)) hmem
  have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  have hpow : c ^ (N - 1) = c ^ (N - 1 - 1) * c := by
    have hidx : N - 1 = (N - 1 - 1) + 1 := by omega
    conv_lhs => rw [hidx, pow_succ]
  have hN2c : (N : ℝ) ^ 2 * c < (N : ℝ) - 1 := by
    rwa [← lt_div_iff₀' (sq_pos_of_pos hNpos)]
  have hpos_deriv :
      0 < (∑ k ∈ Finset.range N, (k : ℝ) * c ^ (k - 1)) - (N : ℝ) ^ 2 * c ^ (N - 1) := by
    have hdiff :
        0 < c ^ (N - 1 - 1) * (((N : ℝ) - 1) - (N : ℝ) ^ 2 * c) :=
      mul_pos (pow_pos hc0 _) (sub_pos.mpr hN2c)
    rw [hcast] at hterm_le
    rw [hpow]
    linarith
  rw [eq_div_iff (sub_pos.mpr hlt).ne'] at hslope
  linarith [mul_pos hpos_deriv (sub_pos.mpr hlt)]

private lemma avgTransmissions_strict_anti_succProb_unit {N_tx : ℕ} (hN : 2 ≤ N_tx) {p₁ p₂ : ℝ}
    (hp₁ : 1 - ((N_tx : ℝ) - 1) / (N_tx : ℝ) ^ 2 ≤ p₁) (hlt : p₁ < p₂) (hp₂ : p₂ ≤ 1) :
    avgTransmissions N_tx p₂ 1 < avgTransmissions N_tx p₁ 1 := by
  have hNpos : (0 : ℝ) < N_tx := by positivity
  have hN1 : (0 : ℝ) < (N_tx : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N_tx : ℝ) := by exact_mod_cast hN
    linarith
  have hthresh_lt : ((N_tx : ℝ) - 1) / (N_tx : ℝ) ^ 2 < 1 := by
    rw [div_lt_one (sq_pos_of_pos hNpos)]
    have : (2 : ℝ) ≤ (N_tx : ℝ) := by exact_mod_cast hN
    nlinarith
  have hp₁_pos : 0 < p₁ := by linarith
  have hp₂_pos : 0 < p₂ := lt_trans hp₁_pos hlt
  rw [avgTransmissions_one_eq_truncGeomTailPoly N_tx hp₂_pos.ne',
    avgTransmissions_one_eq_truncGeomTailPoly N_tx hp₁_pos.ne']
  exact truncGeomTailPoly_strictMonoOn hN
    ⟨sub_nonneg.mpr hp₂, by linarith⟩
    ⟨sub_nonneg.mpr (hlt.le.trans hp₂), by linarith⟩
    (sub_lt_sub_left hlt 1)

private lemma one_le_avgTransmissions_unit {N_tx : ℕ} (hN : 2 ≤ N_tx) {p : ℝ}
    (hp0 : 1 - ((N_tx : ℝ) - 1) / (N_tx : ℝ) ^ 2 ≤ p) (hp1 : p ≤ 1) :
    1 ≤ avgTransmissions N_tx p 1 := by
  have h1 : 1 ≤ avgTransmissions N_tx 1 1 := by
    rw [avgTransmissions_one_eq_truncGeomTailPoly N_tx one_ne_zero]
    dsimp [truncGeomTailPoly]
    have hpow : (0 : ℝ) ^ N_tx = 0 := zero_pow (by omega)
    simp only [sub_self, hpow, mul_zero, sub_zero]
    have hmem : 0 ∈ Finset.range N_tx := Finset.mem_range.mpr (by omega)
    calc
      (1 : ℝ) = (0 : ℝ) ^ 0 := by simp
      _ ≤ ∑ k ∈ Finset.range N_tx, (0 : ℝ) ^ k :=
        Finset.single_le_sum (f := fun k ↦ (0 : ℝ) ^ k) (fun k _ ↦ pow_nonneg le_rfl k) hmem
  rcases eq_or_lt_of_le hp1 with rfl | hlt
  · exact h1
  · exact h1.trans (avgTransmissions_strict_anti_succProb_unit hN hp0 hlt le_rfl).le

/-- Strict anti-monotonicity of the truncated average transmission count
`avgTransmissions N_tx p 1` in the per-attempt success probability `p` on the high-reliability
regime `1 - (N_tx - 1) / N_tx^2 ≤ p₁ < p₂ ≤ 1` when `2 ≤ N_tx`. -/
theorem avgTransmissions_strict_anti_succProb {N_tx : ℕ} (hN : 2 ≤ N_tx) {p₁ p₂ : ℝ}
    (hp₁ : 1 - ((N_tx : ℝ) - 1) / (N_tx : ℝ) ^ 2 ≤ p₁) (hlt : p₁ < p₂) (hp₂ : p₂ ≤ 1) :
    avgTransmissions N_tx p₂ 1 < avgTransmissions N_tx p₁ 1 :=
  avgTransmissions_strict_anti_succProb_unit hN hp₁ hlt hp₂

/-- Strict positivity of the average per-period device energy consumption `energyPerPeriod`
under positive circuit power `P_c`, positive transmission duration `T_j`, nonnegative auxiliary
parameters, and `1 ≤ n_bar`. -/
theorem energyPerPeriod_pos {P_c η P_j T_aj T_j T_w P_r T_ack n_bar : ℝ}
    (hPc : 0 < P_c) (hη : 0 ≤ η) (hPj : 0 ≤ P_j) (hTaj : 0 ≤ T_aj)
    (hTj : 0 < T_j) (hTw : 0 ≤ T_w) (hPr : 0 ≤ P_r) (hTack : 0 ≤ T_ack) (hn : 1 ≤ n_bar) :
    0 < energyPerPeriod P_c η P_j T_aj T_j T_w P_r T_ack n_bar := by
  rw [energyPerPeriod_def]
  have hrew :
      P_c * T_aj + (P_c + η * P_j) * T_j * n_bar +
        (n_bar - 1) * (P_c * T_w + P_r * T_ack) + P_r * T_ack =
      P_c * T_aj + (P_c + η * P_j) * T_j * n_bar +
        (n_bar - 1) * P_c * T_w + n_bar * (P_r * T_ack) := by
    ring
  rw [hrew]
  have h1 : 0 ≤ P_c * T_aj := mul_nonneg hPc.le hTaj
  have h2 : 0 < (P_c + η * P_j) * T_j * n_bar := by
    have : 0 < P_c + η * P_j := by positivity
    positivity
  have h3 : 0 ≤ (n_bar - 1) * P_c * T_w := by
    have : 0 ≤ n_bar - 1 := sub_nonneg.mpr hn
    positivity
  have h4 : 0 ≤ n_bar * (P_r * T_ack) := by positivity
  linarith

/-- Strict monotonicity of per-period device energy consumption `energyPerPeriod` with respect to
the average number of transmissions `n_bar`. -/
theorem energyPerPeriod_strict_mono_n_bar
    {P_c η P_j T_aj T_j T_w P_r T_ack n_bar₁ n_bar₂ : ℝ}
    (hPc : 0 < P_c) (hη : 0 ≤ η) (hPj : 0 ≤ P_j) (hTj : 0 < T_j)
    (hTw : 0 ≤ T_w) (hPr : 0 ≤ P_r) (hTack : 0 ≤ T_ack) (hn : n_bar₁ < n_bar₂) :
    energyPerPeriod P_c η P_j T_aj T_j T_w P_r T_ack n_bar₁ <
      energyPerPeriod P_c η P_j T_aj T_j T_w P_r T_ack n_bar₂ := by
  rw [energyPerPeriod_def, energyPerPeriod_def]
  have hdiff :
      (P_c * T_aj + (P_c + η * P_j) * T_j * n_bar₂ +
          (n_bar₂ - 1) * (P_c * T_w + P_r * T_ack) + P_r * T_ack) -
        (P_c * T_aj + (P_c + η * P_j) * T_j * n_bar₁ +
          (n_bar₁ - 1) * (P_c * T_w + P_r * T_ack) + P_r * T_ack) =
      ((P_c + η * P_j) * T_j + P_c * T_w + P_r * T_ack) * (n_bar₂ - n_bar₁) := by
    ring
  have hcoef : 0 < (P_c + η * P_j) * T_j + P_c * T_w + P_r * T_ack := by
    have : 0 < P_c + η * P_j := by positivity
    positivity
  linarith [mul_pos hcoef (sub_pos.mpr hn)]

/-- Strict anti-monotonicity of expected battery lifetime `batteryLifetime` in the per-period
energy consumption `E_jb`. -/
theorem batteryLifetime_strict_anti_energy {E_j T_period E_jb₁ E_jb₂ : ℝ}
    (hEj : 0 < E_j) (hT : 0 < T_period) (hEjb₁ : 0 < E_jb₁) (hEjb : E_jb₁ < E_jb₂) :
    batteryLifetime E_j T_period E_jb₂ < batteryLifetime E_j T_period E_jb₁ := by
  rw [batteryLifetime_def, batteryLifetime_def]
  exact div_lt_div_of_pos_left (mul_pos hEj hT) hEjb₁ hEjb

/-- Coexistence degradation theorem (Section III-B, Eq. (16)): in the high-reliability regime
`2 ≤ N_tx` and `1 - (N_tx - 1) / N_tx ^ 2 ≤ p_sc_coex * p_ack`, when coexisting interference
strictly reduces single-attempt transmission success probability from `p_sc_single` to `p_sc_coex`,
the average number of transmissions strictly increases, per-period energy consumption strictly
increases, and expected battery lifetime strictly decreases. -/
theorem coexistence_degrades_batteryLifetime {N_tx : ℕ} (hN : 2 ≤ N_tx)
    {p_sc_coex p_sc_single p_ack E_j T_period P_c η P_j T_aj T_j T_w P_r T_ack : ℝ}
    (hpack0 : 0 < p_ack) (hpack1 : p_ack ≤ 1)
    (hcoex_thresh : 1 - ((N_tx : ℝ) - 1) / (N_tx : ℝ) ^ 2 ≤ p_sc_coex * p_ack)
    (hlt : p_sc_coex < p_sc_single) (hsingle1 : p_sc_single ≤ 1)
    (hEj : 0 < E_j) (hT : 0 < T_period) (hPc : 0 < P_c) (hη : 0 ≤ η) (hPj : 0 ≤ P_j)
    (hTaj : 0 ≤ T_aj) (hTj : 0 < T_j) (hTw : 0 ≤ T_w) (hPr : 0 ≤ P_r) (hTack : 0 ≤ T_ack) :
    avgTransmissions N_tx p_sc_single p_ack < avgTransmissions N_tx p_sc_coex p_ack ∧
      energyPerPeriod P_c η P_j T_aj T_j T_w P_r T_ack
          (avgTransmissions N_tx p_sc_single p_ack) <
        energyPerPeriod P_c η P_j T_aj T_j T_w P_r T_ack
          (avgTransmissions N_tx p_sc_coex p_ack) ∧
      batteryLifetime E_j T_period
          (energyPerPeriod P_c η P_j T_aj T_j T_w P_r T_ack
            (avgTransmissions N_tx p_sc_coex p_ack)) <
        batteryLifetime E_j T_period
          (energyPerPeriod P_c η P_j T_aj T_j T_w P_r T_ack
            (avgTransmissions N_tx p_sc_single p_ack)) := by
  have hprod_lt : p_sc_coex * p_ack < p_sc_single * p_ack :=
    mul_lt_mul_of_pos_right hlt hpack0
  have hprod_le : p_sc_single * p_ack ≤ 1 := by nlinarith
  have havg_eq (p : ℝ) : avgTransmissions N_tx p p_ack = avgTransmissions N_tx (p * p_ack) 1 := by
    rw [avgTransmissions_def, avgTransmissions_def, mul_one]
  have hn_lt : avgTransmissions N_tx p_sc_single p_ack < avgTransmissions N_tx p_sc_coex p_ack := by
    rw [havg_eq p_sc_single, havg_eq p_sc_coex]
    exact avgTransmissions_strict_anti_succProb hN hcoex_thresh hprod_lt hprod_le
  have hn_ge_one : 1 ≤ avgTransmissions N_tx p_sc_single p_ack := by
    rw [havg_eq p_sc_single]
    exact one_le_avgTransmissions_unit hN (hcoex_thresh.trans hprod_lt.le) hprod_le
  have hE_pos :
      0 < energyPerPeriod P_c η P_j T_aj T_j T_w P_r T_ack
        (avgTransmissions N_tx p_sc_single p_ack) :=
    energyPerPeriod_pos hPc hη hPj hTaj hTj hTw hPr hTack hn_ge_one
  have hE_lt :
      energyPerPeriod P_c η P_j T_aj T_j T_w P_r T_ack
          (avgTransmissions N_tx p_sc_single p_ack) <
        energyPerPeriod P_c η P_j T_aj T_j T_w P_r T_ack
          (avgTransmissions N_tx p_sc_coex p_ack) :=
    energyPerPeriod_strict_mono_n_bar hPc hη hPj hTj hTw hPr hTack hn_lt
  exact ⟨hn_lt, hE_lt, batteryLifetime_strict_anti_energy hEj hT hE_pos hE_lt⟩

/-- Asymptotic coexistence battery lifetime degradation in the unbounded-retransmission limit
`n_bar = 1 / (p_sc * p_ack)` for all `0 < p_sc_coex < p_sc_single ≤ 1` and `0 < p_ack ≤ 1`. -/
theorem coexistence_degrades_asymptotic_batteryLifetime
    {p_sc_coex p_sc_single p_ack E_j T_period P_c η P_j T_aj T_j T_w P_r T_ack : ℝ}
    (hcoex0 : 0 < p_sc_coex) (hlt : p_sc_coex < p_sc_single) (hsingle1 : p_sc_single ≤ 1)
    (hpack0 : 0 < p_ack) (hpack1 : p_ack ≤ 1)
    (hEj : 0 < E_j) (hT : 0 < T_period) (hPc : 0 < P_c) (hη : 0 ≤ η) (hPj : 0 ≤ P_j)
    (hTaj : 0 ≤ T_aj) (hTj : 0 < T_j) (hTw : 0 ≤ T_w) (hPr : 0 ≤ P_r) (hTack : 0 ≤ T_ack) :
    let n_single := 1 / (p_sc_single * p_ack)
    let n_coex := 1 / (p_sc_coex * p_ack)
    n_single < n_coex ∧
      energyPerPeriod P_c η P_j T_aj T_j T_w P_r T_ack n_single <
        energyPerPeriod P_c η P_j T_aj T_j T_w P_r T_ack n_coex ∧
      batteryLifetime E_j T_period
          (energyPerPeriod P_c η P_j T_aj T_j T_w P_r T_ack n_coex) <
        batteryLifetime E_j T_period
          (energyPerPeriod P_c η P_j T_aj T_j T_w P_r T_ack n_single) := by
  intro n_single n_coex
  have hn_lt : n_single < n_coex :=
    one_div_lt_one_div_of_lt (mul_pos hcoex0 hpack0) (mul_lt_mul_of_pos_right hlt hpack0)
  have hprod_le : p_sc_single * p_ack ≤ 1 := by nlinarith
  have hn_ge_one : 1 ≤ n_single :=
    one_le_one_div (mul_pos (lt_trans hcoex0 hlt) hpack0) hprod_le
  have hE_pos : 0 < energyPerPeriod P_c η P_j T_aj T_j T_w P_r T_ack n_single :=
    energyPerPeriod_pos hPc hη hPj hTaj hTj hTw hPr hTack hn_ge_one
  have hE_lt :
      energyPerPeriod P_c η P_j T_aj T_j T_w P_r T_ack n_single <
        energyPerPeriod P_c η P_j T_aj T_j T_w P_r T_ack n_coex :=
    energyPerPeriod_strict_mono_n_bar hPc hη hPj hTj hTw hPr hTack hn_lt
  exact ⟨hn_lt, hE_lt, batteryLifetime_strict_anti_energy hEj hT hE_pos hE_lt⟩

/-! ### LoRa specialization -/

/-- Specialization of `CoexistenceNetwork.timeActivity` to LoRa intra-technology orthogonality
`loraOrthFactor numChannels numSF = (1 / numChannels) * (1 / numSF)`. -/
theorem CoexistenceNetwork.timeActivity_eq_loraTimeActivity {K : ℕ} (net : CoexistenceNetwork K)
    (i j : Fin K) (numChannels numSF : ℕ)
    (horth : net.orthFactor i j = loraOrthFactor numChannels numSF) :
    net.timeActivity i j =
      loraTimeActivity numChannels numSF (net.classes i).txTime (net.classes i).genPeriod := by
  rw [CoexistenceNetwork.timeActivity_def, horth, loraOrthFactor_def, loraTimeActivity_def]
  ring

/-- Complement product factorization `1 - (1 - p_ack₁) * (1 - p_ack₂)` of the two-window LoRa
acknowledgment success probability `loraAckSuccessProb`. -/
theorem loraAckSuccessProb_eq_one_sub_mul (p_ack₁ p_ack₂ : ℝ) :
    loraAckSuccessProb p_ack₁ p_ack₂ = 1 - (1 - p_ack₁) * (1 - p_ack₂) := by
  rw [loraAckSuccessProb_def]
  ring

/-- Whenever `p_ack₁` and `p_ack₂` lie in `[0, 1]`, the combined two-window ACK probability
`loraAckSuccessProb p_ack₁ p_ack₂` also lies in `[0, 1]`. -/
theorem loraAckSuccessProb_mem_Icc {p_ack₁ p_ack₂ : ℝ}
    (h₁ : p_ack₁ ∈ Set.Icc (0 : ℝ) 1) (h₂ : p_ack₂ ∈ Set.Icc (0 : ℝ) 1) :
    loraAckSuccessProb p_ack₁ p_ack₂ ∈ Set.Icc (0 : ℝ) 1 := by
  rw [loraAckSuccessProb_eq_one_sub_mul]
  have h1' : 0 ≤ 1 - p_ack₁ ∧ 1 - p_ack₁ ≤ 1 := ⟨sub_nonneg.mpr h₁.2, sub_le_self 1 h₁.1⟩
  have h2' : 0 ≤ 1 - p_ack₂ ∧ 1 - p_ack₂ ≤ 1 := ⟨sub_nonneg.mpr h₂.2, sub_le_self 1 h₂.1⟩
  refine ⟨sub_nonneg.mpr (by nlinarith), ?_⟩
  linarith [mul_nonneg h1'.1 h2'.1]

/-- For two independent ACK-reception events `A₁` and `A₂` in a probability space `(Ω, P)`,
the probability of receiving an ACK in at least one window equals
`loraAckSuccessProb (P.real A₁) (P.real A₂)`. -/
theorem probReal_union_eq_loraAckSuccessProb {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A₁ A₂ : Set Ω} (hA₂ : MeasurableSet A₂)
    (hInd : IndepSet A₁ A₂ P) :
    P.real (A₁ ∪ A₂) = loraAckSuccessProb (P.real A₁) (P.real A₂) := by
  have hunion := measureReal_union_add_inter (μ := P) (s := A₁) hA₂
  have hinter : P.real (A₁ ∩ A₂) = P.real A₁ * P.real A₂ := by
    rw [measureReal_def, hInd.measure_inter_eq_mul, ENNReal.toReal_mul, ← measureReal_def,
      ← measureReal_def]
  rw [loraAckSuccessProb_def]
  linarith

/-! ### Multi-AP MRC joint reception -/

/-- With at least one cooperating access point `0 < M` and nonnegative availabilities and SINRs,
the MRC combined SINR `mrcCombinedSinr avail sinrVec` is bounded below by the first AP's
weighted SINR `avail ⟨0, hM⟩ * sinrVec ⟨0, hM⟩`. -/
theorem mrcCombinedSinr_ge_first_ap {M : ℕ} (hM : 0 < M) {avail sinrVec : Fin M → ℝ}
    (havail : ∀ m, 0 ≤ avail m) (hsinr : ∀ m, 0 ≤ sinrVec m) :
    avail ⟨0, hM⟩ * sinrVec ⟨0, hM⟩ ≤ mrcCombinedSinr avail sinrVec := by
  rw [mrcCombinedSinr_def]
  exact Finset.single_le_sum (fun m _ ↦ mul_nonneg (havail m) (hsinr m)) (Finset.mem_univ _)

/-- Distribution function identity for an availability-weighted nonnegative random SINR
`p_av * γ` with continuous survival profile `S` on `[0, ∞)` and `0 < p_av`. -/
theorem scaledSinrCdf_eq_cdf_const_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {γ : Ω → ℝ} (hγ : AEMeasurable γ P) (hγ_nn : 0 ≤ᵐ[P] γ)
    {S : ℝ → ℝ} (hS_cont : ContinuousOn S (Set.Ici 0))
    (hS_eq : ∀ t ≥ 0, P.real {ω | t ≤ γ ω} = S t) {p_av : ℝ} (hp : 0 < p_av) (x : ℝ) :
    cdf (P.map (fun ω ↦ p_av * γ ω)) x = scaledSinrCdf p_av S x := by
  rw [hasLaw_const_mul_of_survival hγ hγ_nn hS_cont hS_eq hp x, scaledSinrCdf_def]

private def rayleighNoiseCoeff {K : ℕ} (net : CoexistenceNetwork K) (j : Fin K) (d : ℝ) : ℝ :=
  d ^ net.pathlossExp * net.noisePower / (net.classes j).txPower

private def rayleighInterfCoeff {K : ℕ} (net : CoexistenceNetwork K)
    (j : Fin K) (d : ℝ) (upsilon : Fin K → ℝ) (i : Fin K) : ℝ :=
  net.timeActivity i j * (net.classes i).deviceDensity * Real.pi *
    (upsilon i * (net.classes i).txPower / (net.classes j).txPower) ^ net.sigma *
    d ^ 2 / normalizedSinc net.sigma

private lemma rayleighNoiseCoeff_nonneg {K : ℕ} {net : CoexistenceNetwork K}
    (hnet : net.IsValid) (j : Fin K) {d : ℝ} (hd : 0 < d) :
    0 ≤ rayleighNoiseCoeff net j d := by
  simp only [CoexistenceNetwork.isValid_def, DeviceClass.isValid_def] at hnet
  rcases hnet with ⟨hcls, _, hN, _, _⟩
  have hPj : 0 < (net.classes j).txPower := (hcls j).1
  dsimp [rayleighNoiseCoeff]
  positivity

private lemma rayleighInterfCoeff_nonneg {K : ℕ} {net : CoexistenceNetwork K}
    (hnet : net.IsValid) (j : Fin K) {d : ℝ} (hd : 0 < d)
    {upsilon : Fin K → ℝ} (hups : ∀ i, 0 ≤ upsilon i) (i : Fin K) :
    0 ≤ rayleighInterfCoeff net j d upsilon i := by
  simp only [CoexistenceNetwork.isValid_def, DeviceClass.isValid_def] at hnet
  rcases hnet with ⟨hcls, hα, _, _, horth⟩
  have hPi : 0 < (net.classes i).txPower := (hcls i).1
  have hPj : 0 < (net.classes j).txPower := (hcls j).1
  have hTi : 0 < (net.classes i).txTime := (hcls i).2.2.2.1
  have hPeri : 0 < (net.classes i).genPeriod := (hcls i).2.2.2.2.1
  have hlami : 0 ≤ (net.classes i).deviceDensity := (hcls i).2.2.2.2.2.1
  have hxi : 0 ≤ net.timeActivity i j := by
    rw [CoexistenceNetwork.timeActivity_def]
    have := horth i j
    positivity
  have hσ0 : 0 < net.sigma := by
    rw [CoexistenceNetwork.sigma_def]
    positivity
  have hσ1 : net.sigma < 1 := by
    rw [CoexistenceNetwork.sigma_def, div_lt_one (by linarith)]
    exact hα
  have hsinc : 0 < normalizedSinc net.sigma := normalizedSinc_pos_of_mem_Ioo hσ0 hσ1
  have hupsi := hups i
  dsimp [rayleighInterfCoeff]
  positivity

private lemma successProbRayleigh_eq_exp_neg_sum {K : ℕ} {net : CoexistenceNetwork K}
    (hnet : net.IsValid) (j : Fin K) (d : ℝ)
    {upsilon : Fin K → ℝ} (hups : ∀ i, 0 ≤ upsilon i) {θ : ℝ} (hθ : 0 ≤ θ) :
    {net with sinrThreshold := θ}.successProbRayleigh j d upsilon =
      Real.exp (-(rayleighNoiseCoeff net j d * θ +
        ∑ i : Fin K, rayleighInterfCoeff net j d upsilon i * θ ^ net.sigma)) := by
  simp only [CoexistenceNetwork.isValid_def, DeviceClass.isValid_def] at hnet
  rcases hnet with ⟨hcls, _, _, _, _⟩
  have hPj : 0 < (net.classes j).txPower := (hcls j).1
  rw [CoexistenceNetwork.successProbRayleigh_def, ← Real.exp_sum, ← Real.exp_add]
  congr 1
  have hnoise :
      -θ * d ^ net.pathlossExp * net.noisePower / (net.classes j).txPower =
        -(rayleighNoiseCoeff net j d * θ) := by
    dsimp [rayleighNoiseCoeff]
    ring
  have hinterf :
      (∑ i : Fin K,
        -{net with sinrThreshold := θ}.timeActivity i j *
          ({net with sinrThreshold := θ}.classes i).deviceDensity * Real.pi *
          ({net with sinrThreshold := θ}.sinrThreshold * upsilon i *
            ({net with sinrThreshold := θ}.classes i).txPower /
            ({net with sinrThreshold := θ}.classes j).txPower) ^
            {net with sinrThreshold := θ}.sigma *
          d ^ 2 / normalizedSinc {net with sinrThreshold := θ}.sigma) =
      -(∑ i : Fin K, rayleighInterfCoeff net j d upsilon i * θ ^ net.sigma) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have htime : {net with sinrThreshold := θ}.timeActivity i j = net.timeActivity i j := by
      rw [CoexistenceNetwork.timeActivity_def, CoexistenceNetwork.timeActivity_def]
    have hsig : {net with sinrThreshold := θ}.sigma = net.sigma := by
      rw [CoexistenceNetwork.sigma_def, CoexistenceNetwork.sigma_def]
    rw [htime, hsig]
    dsimp only
    have hPi : 0 < (net.classes i).txPower := (hcls i).1
    have hupsi := hups i
    have hbase : 0 ≤ upsilon i * (net.classes i).txPower / (net.classes j).txPower := by
      positivity
    have hmul_eq :
        θ * upsilon i * (net.classes i).txPower / (net.classes j).txPower =
          θ * (upsilon i * (net.classes i).txPower / (net.classes j).txPower) := by
      ring
    rw [hmul_eq, Real.mul_rpow hθ hbase]
    dsimp [rayleighInterfCoeff]
    ring
  rw [hnoise, hinterf]
  ring

private def scaledSinrRayleighDensity {K : ℕ} (net : CoexistenceNetwork K)
    (j : Fin K) (d : ℝ) (upsilon : Fin K → ℝ) (p_av x : ℝ) : ℝ :=
  {net with sinrThreshold := x / p_av}.successProbRayleigh j d upsilon *
    (rayleighNoiseCoeff net j d +
      ∑ i : Fin K,
        rayleighInterfCoeff net j d upsilon i * net.sigma * (x / p_av) ^ (net.sigma - 1)) /
    p_av

private lemma scaledSinrRayleighDensity_nonneg {K : ℕ} {net : CoexistenceNetwork K}
    (hnet : net.IsValid) (j : Fin K) {d : ℝ} (hd : 0 < d)
    {upsilon : Fin K → ℝ} (hups : ∀ i, 0 ≤ upsilon i) {p_av x : ℝ} (hp : 0 < p_av) (hx : 0 < x) :
    0 ≤ scaledSinrRayleighDensity net j d upsilon p_av x := by
  have hθ : 0 < x / p_av := div_pos hx hp
  have hσ : 0 < net.sigma := by
    have hnet' := hnet
    rw [CoexistenceNetwork.isValid_def] at hnet'
    rcases hnet' with ⟨_, hα, _, _, _⟩
    rw [CoexistenceNetwork.sigma_def]
    positivity
  have hS_pos : 0 < {net with sinrThreshold := x / p_av}.successProbRayleigh j d upsilon := by
    rw [successProbRayleigh_eq_exp_neg_sum hnet j d hups hθ.le]
    exact Real.exp_pos _
  have hA : 0 ≤ rayleighNoiseCoeff net j d := rayleighNoiseCoeff_nonneg hnet j hd
  have hsum : 0 ≤ ∑ i : Fin K,
      rayleighInterfCoeff net j d upsilon i * net.sigma * (x / p_av) ^ (net.sigma - 1) := by
    refine Finset.sum_nonneg fun i _ ↦ ?_
    have hBi := rayleighInterfCoeff_nonneg hnet j hd hups i
    have hrpow := Real.rpow_nonneg hθ.le (net.sigma - 1)
    positivity
  dsimp [scaledSinrRayleighDensity]
  positivity

/-- Half-line derivative of the availability-weighted Rayleigh-fading SINR distribution
function
`scaledSinrCdf p_av (fun θ ↦ {net with sinrThreshold := θ}.successProbRayleigh j d upsilon)`
on `(0, ∞)`, yielding a nonnegative explicit density. -/
theorem scaledSinrCdf_rayleigh_hasDerivWithinAt_Ioi {K : ℕ} {net : CoexistenceNetwork K}
    (hnet : net.IsValid) (j : Fin K) {d : ℝ} (hd : 0 < d)
    {upsilon : Fin K → ℝ} (hups : ∀ i, 0 ≤ upsilon i) {p_av : ℝ} (hp : 0 < p_av)
    {x : ℝ} (hx : x ∈ Set.Ioi (0 : ℝ)) :
    let F : ℝ → ℝ :=
      scaledSinrCdf p_av
        (fun θ ↦ {net with sinrThreshold := θ}.successProbRayleigh j d upsilon)
    let g : ℝ → ℝ :=
      fun y ↦
        {net with sinrThreshold := y / p_av}.successProbRayleigh j d upsilon *
          (d ^ net.pathlossExp * net.noisePower / (net.classes j).txPower +
            ∑ i : Fin K,
              net.timeActivity i j * (net.classes i).deviceDensity * Real.pi *
                (upsilon i * (net.classes i).txPower / (net.classes j).txPower) ^ net.sigma *
                d ^ 2 / normalizedSinc net.sigma * net.sigma *
                (y / p_av) ^ (net.sigma - 1)) / p_av
    HasDerivWithinAt F (g x) (Set.Ioi 0) x ∧ 0 ≤ g x := by
  intro F g
  have hx_pos : 0 < x := hx
  have hθ_pos : 0 < x / p_av := div_pos hx_pos hp
  have hA_deriv : HasDerivAt (fun y : ℝ ↦ rayleighNoiseCoeff net j d * (y / p_av))
      (rayleighNoiseCoeff net j d * p_av⁻¹) x := by
    simpa using ((hasDerivAt_id x).div_const p_av).const_mul (rayleighNoiseCoeff net j d)
  have hB_deriv :
      HasDerivAt
        (fun y : ℝ ↦ ∑ i : Fin K, rayleighInterfCoeff net j d upsilon i * (y / p_av) ^ net.sigma)
        (∑ i : Fin K,
          rayleighInterfCoeff net j d upsilon i *
            (p_av⁻¹ * net.sigma * (x / p_av) ^ (net.sigma - 1)))
        x := by
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    have hθ_deriv : HasDerivAt (fun y : ℝ ↦ y / p_av) p_av⁻¹ x := by
      simpa using (hasDerivAt_id x).div_const p_av
    exact (hθ_deriv.rpow_const (Or.inl hθ_pos.ne')).const_mul
      (rayleighInterfCoeff net j d upsilon i)
  let Φ : ℝ → ℝ := fun y ↦
    1 - Real.exp (-(rayleighNoiseCoeff net j d * (y / p_av) +
      ∑ i : Fin K, rayleighInterfCoeff net j d upsilon i * (y / p_av) ^ net.sigma))
  have hΦ_deriv : HasDerivAt Φ (scaledSinrRayleighDensity net j d upsilon p_av x) x := by
    have h1 := (hA_deriv.add hB_deriv).neg.exp.const_sub (1 : ℝ)
    convert h1 using 1
    dsimp [scaledSinrRayleighDensity]
    rw [successProbRayleigh_eq_exp_neg_sum hnet j d hups hθ_pos.le, div_eq_mul_inv]
    have hsum_fac :
        (∑ i : Fin K,
          rayleighInterfCoeff net j d upsilon i *
            (p_av⁻¹ * net.sigma * (x / p_av) ^ (net.sigma - 1))) =
        (∑ i : Fin K,
          rayleighInterfCoeff net j d upsilon i *
            net.sigma * (x / p_av) ^ (net.sigma - 1)) * p_av⁻¹ := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hsum_fac]
    ring
  have hev : F =ᶠ[𝓝[Set.Ioi 0] x] Φ := by
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hx_pos)] with y (hy : 0 < y)
    dsimp only [F, Φ]
    rw [scaledSinrCdf_def, ite_eq_right (not_lt.mpr hy.le),
      successProbRayleigh_eq_exp_neg_sum hnet j d hups (div_pos hy hp).le]
  have hF0 : F x = Φ x := by
    dsimp only [F, Φ]
    rw [scaledSinrCdf_def, ite_eq_right (not_lt.mpr hx_pos.le),
      successProbRayleigh_eq_exp_neg_sum hnet j d hups hθ_pos.le]
  have hg_eq : g = scaledSinrRayleighDensity net j d upsilon p_av := by
    ext y
    dsimp [g, scaledSinrRayleighDensity, rayleighNoiseCoeff, rayleighInterfCoeff]
  rw [hg_eq]
  exact ⟨(hΦ_deriv.hasDerivWithinAt).congr_of_eventuallyEq hev hF0,
    scaledSinrRayleighDensity_nonneg hnet j hd hups hp hx_pos⟩

/-- Under standing network validity and at least one active noise or interference source, the
availability-weighted Rayleigh-fading SINR function `scaledSinrCdf` satisfies
`ProbabilityTheory.IsCdf`, and `scaledSinrPdf` induces a Lebesgue probability measure whose
cumulative distribution function coincides with `scaledSinrCdf`. -/
theorem scaledSinrPdf_withDensity_eq {K : ℕ} {net : CoexistenceNetwork K}
    (hnet : net.IsValid) (j : Fin K) {d : ℝ} (hd : 0 < d)
    {upsilon : Fin K → ℝ} (hups : ∀ i, 0 ≤ upsilon i) {p_av : ℝ} (hp : 0 < p_av)
    (hactive : 0 < net.noisePower ∨
      ∃ i : Fin K, 0 < net.orthFactor i j ∧ 0 < (net.classes i).deviceDensity ∧ 0 < upsilon i) :
    let S : ℝ → ℝ := fun θ ↦ {net with sinrThreshold := θ}.successProbRayleigh j d upsilon
    IsCdf (scaledSinrCdf p_av S) ∧
      IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (scaledSinrPdf p_av S x)) ∧
      ∀ x : ℝ,
        cdf (volume.withDensity fun y ↦ ENNReal.ofReal (scaledSinrPdf p_av S y)) x =
          scaledSinrCdf p_av S x := by
  intro S
  let F : ℝ → ℝ := scaledSinrCdf p_av S
  let g : ℝ → ℝ := scaledSinrRayleighDensity net j d upsilon p_av
  have hnet' := hnet
  simp only [CoexistenceNetwork.isValid_def, DeviceClass.isValid_def] at hnet'
  have hσ0 : 0 < net.sigma := by
    rcases hnet' with ⟨_, hα, _, _, _⟩
    rw [CoexistenceNetwork.sigma_def]
    positivity
  have hS0 : S 0 = 1 := by
    dsimp [S]
    rw [successProbRayleigh_eq_exp_neg_sum hnet j d hups le_rfl]
    simp [Real.zero_rpow hσ0.ne']
  have hF_nonpos : ∀ x ≤ 0, F x = 0 := by
    intro x hx
    rcases lt_or_eq_of_le hx with hlt | rfl
    · dsimp [F]
      rw [scaledSinrCdf_def, ite_eq_left hlt]
    · dsimp [F]
      rw [scaledSinrCdf_def, ite_eq_right (lt_irrefl 0), zero_div, hS0, sub_self]
  let Φ : ℝ → ℝ := fun x ↦
    1 - Real.exp (-(rayleighNoiseCoeff net j d * (x / p_av) +
      ∑ i : Fin K, rayleighInterfCoeff net j d upsilon i * (x / p_av) ^ net.sigma))
  have hΦ_cont : Continuous Φ := by
    dsimp [Φ]
    fun_prop
  have hΦ0 : Φ 0 = 0 := by
    dsimp [Φ]
    simp [Real.zero_rpow hσ0.ne']
  have hF_cont : Continuous F := by
    refine continuous_iff_continuousAt.mpr fun x ↦ ?_
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · exact continuousAt_const.congr
        (Filter.Eventually.mono (Iio_mem_nhds hx) fun y hy ↦ (hF_nonpos y hy.le).symm)
    · rw [ContinuousAt, hF_nonpos 0 le_rfl]
      have hlim : Filter.Tendsto Φ (𝓝 0) (𝓝 0) := by
        simpa [hΦ0] using hΦ_cont.tendsto 0
      refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
      filter_upwards [Metric.tendsto_nhds.mp hlim ε hε] with y hy
      by_cases hy0 : y ≤ 0
      · simpa [hF_nonpos y hy0] using hε
      · have hy_pos : 0 < y := lt_of_not_ge hy0
        have hFy : F y = Φ y := by
          dsimp [F, S, Φ]
          rw [scaledSinrCdf_def, ite_eq_right (not_lt.mpr hy_pos.le),
            successProbRayleigh_eq_exp_neg_sum hnet j d hups (div_pos hy_pos hp).le]
        simpa [hFy] using hy
    · refine hΦ_cont.continuousAt.congr ?_
      filter_upwards [Ioi_mem_nhds hx] with y (hy : 0 < y)
      dsimp [F, S, Φ]
      rw [scaledSinrCdf_def, ite_eq_right (not_lt.mpr hy.le),
        successProbRayleigh_eq_exp_neg_sum hnet j d hups (div_pos hy hp).le]
  have hF_top : Filter.Tendsto F Filter.atTop (nhds 1) := by
    have hθ_top : Filter.Tendsto (fun x : ℝ ↦ x / p_av) Filter.atTop Filter.atTop :=
      Filter.tendsto_id.atTop_div_const hp
    have hexp_arg :
        Filter.Tendsto
          (fun x : ℝ ↦ rayleighNoiseCoeff net j d * (x / p_av) +
            ∑ i : Fin K, rayleighInterfCoeff net j d upsilon i * (x / p_av) ^ net.sigma)
          Filter.atTop Filter.atTop := by
      rcases hactive with hN | ⟨i₀, horth₀, hlam₀, hups₀⟩
      · have hA_pos : 0 < rayleighNoiseCoeff net j d := by
          rcases hnet' with ⟨hcls, _, _, _, _⟩
          have hPj : 0 < (net.classes j).txPower := (hcls j).1
          dsimp [rayleighNoiseCoeff]
          positivity
        have h1 : Filter.Tendsto (fun x : ℝ ↦ rayleighNoiseCoeff net j d * (x / p_av))
            Filter.atTop Filter.atTop :=
          hθ_top.const_mul_atTop hA_pos
        refine Filter.tendsto_atTop_mono' Filter.atTop ?_ h1
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
        have hsum_nn : 0 ≤ ∑ i : Fin K,
            rayleighInterfCoeff net j d upsilon i * (x / p_av) ^ net.sigma :=
          Finset.sum_nonneg fun i _ ↦
            mul_nonneg (rayleighInterfCoeff_nonneg hnet j hd hups i)
              (Real.rpow_nonneg (div_nonneg hx hp.le) net.sigma)
        linarith
      · have hB_pos : 0 < rayleighInterfCoeff net j d upsilon i₀ := by
          rcases hnet' with ⟨hcls, hα, _, _, _⟩
          have hPi : 0 < (net.classes i₀).txPower := (hcls i₀).1
          have hPj : 0 < (net.classes j).txPower := (hcls j).1
          have hTi : 0 < (net.classes i₀).txTime := (hcls i₀).2.2.2.1
          have hPeri : 0 < (net.classes i₀).genPeriod := (hcls i₀).2.2.2.2.1
          have hxi : 0 < net.timeActivity i₀ j := by
            rw [CoexistenceNetwork.timeActivity_def]
            positivity
          have hσ1 : net.sigma < 1 := by
            rw [CoexistenceNetwork.sigma_def, div_lt_one (by linarith)]
            exact hα
          have hsinc : 0 < normalizedSinc net.sigma := normalizedSinc_pos_of_mem_Ioo hσ0 hσ1
          dsimp [rayleighInterfCoeff]
          positivity
        have hterm_top :
            Filter.Tendsto
              (fun x : ℝ ↦ rayleighInterfCoeff net j d upsilon i₀ * (x / p_av) ^ net.sigma)
              Filter.atTop Filter.atTop :=
          ((tendsto_rpow_atTop hσ0).comp hθ_top).const_mul_atTop hB_pos
        refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hterm_top
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
        have hterm_le :
            rayleighInterfCoeff net j d upsilon i₀ * (x / p_av) ^ net.sigma ≤
              ∑ i : Fin K, rayleighInterfCoeff net j d upsilon i * (x / p_av) ^ net.sigma :=
          Finset.single_le_sum
            (f := fun i ↦ rayleighInterfCoeff net j d upsilon i * (x / p_av) ^ net.sigma)
            (fun i _ ↦ mul_nonneg (rayleighInterfCoeff_nonneg hnet j hd hups i)
              (Real.rpow_nonneg (div_nonneg hx hp.le) net.sigma))
            (Finset.mem_univ i₀)
        have hA_nn : 0 ≤ rayleighNoiseCoeff net j d * (x / p_av) :=
          mul_nonneg (rayleighNoiseCoeff_nonneg hnet j hd) (div_nonneg hx hp.le)
        linarith
    have hΦ_top : Filter.Tendsto Φ Filter.atTop (nhds 1) := by
      dsimp [Φ]
      simpa using tendsto_const_nhds.sub
        (Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp hexp_arg))
    refine hΦ_top.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x (hx : 0 < x)
    dsimp [F, S, Φ]
    rw [scaledSinrCdf_def, ite_eq_right (not_lt.mpr hx.le),
      successProbRayleigh_eq_exp_neg_sum hnet j d hups (div_pos hx hp).le]
  have hF_mono : Monotone F := by
    intro x y hxy
    rcases le_or_gt y 0 with hy | hy
    · rw [hF_nonpos x (hxy.trans hy), hF_nonpos y hy]
    · have hFy : F y = Φ y := by
        dsimp [F, S, Φ]
        rw [scaledSinrCdf_def, ite_eq_right (not_lt.mpr hy.le),
          successProbRayleigh_eq_exp_neg_sum hnet j d hups (div_pos hy hp).le]
      rcases le_or_gt x 0 with hx | hx
      · rw [hF_nonpos x hx, hFy]
        dsimp [Φ]
        have harg : 0 ≤ rayleighNoiseCoeff net j d * (y / p_av) +
            ∑ i : Fin K, rayleighInterfCoeff net j d upsilon i * (y / p_av) ^ net.sigma := by
          have hA := mul_nonneg (rayleighNoiseCoeff_nonneg hnet j hd) (div_nonneg hy.le hp.le)
          have hB : 0 ≤ ∑ i : Fin K,
              rayleighInterfCoeff net j d upsilon i * (y / p_av) ^ net.sigma :=
            Finset.sum_nonneg fun i _ ↦
              mul_nonneg (rayleighInterfCoeff_nonneg hnet j hd hups i)
                (Real.rpow_nonneg (div_nonneg hy.le hp.le) net.sigma)
          linarith
        linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr harg)]
      · have hFx : F x = Φ x := by
          dsimp [F, S, Φ]
          rw [scaledSinrCdf_def, ite_eq_right (not_lt.mpr hx.le),
            successProbRayleigh_eq_exp_neg_sum hnet j d hups (div_pos hx hp).le]
        rw [hFx, hFy]
        dsimp [Φ]
        have hdiv : x / p_av ≤ y / p_av := div_le_div_of_nonneg_right hxy hp.le
        have hA : rayleighNoiseCoeff net j d * (x / p_av) ≤
            rayleighNoiseCoeff net j d * (y / p_av) :=
          mul_le_mul_of_nonneg_left hdiv (rayleighNoiseCoeff_nonneg hnet j hd)
        have hB :
            (∑ i : Fin K, rayleighInterfCoeff net j d upsilon i * (x / p_av) ^ net.sigma) ≤
              ∑ i : Fin K, rayleighInterfCoeff net j d upsilon i * (y / p_av) ^ net.sigma := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (div_nonneg hx.le hp.le) hdiv hσ0.le)
            (rayleighInterfCoeff_nonneg hnet j hd hups i)
        linarith [Real.exp_le_exp.mpr (neg_le_neg (add_le_add hA hB))]
  have hderiv_all : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt F (g x) (Set.Ioi 0) x := fun x hx ↦
    (scaledSinrCdf_rayleigh_hasDerivWithinAt_Ioi hnet j hd hups hp hx).1
  have hg_nn_all : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ g x := fun x hx ↦
    (scaledSinrCdf_rayleigh_hasDerivWithinAt_Ioi hnet j hd hups hp hx).2
  have hpdf_eq : scaledSinrPdf p_av S = fun x ↦ if 0 < x then g x else 0 := by
    ext x
    rw [scaledSinrPdf_def]
    by_cases hx : 0 < x
    · have hder : HasDerivAt F (g x) x := (hderiv_all x hx).hasDerivAt (Ioi_mem_nhds hx)
      simp only [hx, ↓reduceIte, F, hder.deriv]
    · simp only [hx, ↓reduceIte]
  have hrec := withDensity_eq_measure_of_hasDerivWithinAt_Ioi
    hF_cont hF_nonpos hF_top hF_mono hderiv_all hg_nn_all
  dsimp only at hrec
  simp_rw [hpdf_eq]
  exact hrec

/-- Iterated convolution formula `jointReceptionCdf avail p_sc_thresh x` for the cumulative
distribution function of the MRC combined SINR `mrcCombinedSinr avail (fun m ↦ γ m ω)` across
`M + 1` independent cooperating access points. -/
theorem jointReceptionCdf_eq_cdf_mrcCombinedSinr {M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {γ : Fin (M + 1) → Ω → ℝ}
    (hInd : iIndepFun γ P) (hγ_meas : ∀ m, AEMeasurable (γ m) P)
    (hγ_nn : ∀ m, 0 ≤ᵐ[P] γ m) {avail : Fin (M + 1) → ℝ} (havail : ∀ m, 0 < avail m)
    {p_sc_thresh : Fin (M + 1) → ℝ → ℝ}
    (hS_cont : ∀ m, ContinuousOn (p_sc_thresh m) (Set.Ici 0))
    (hS_eq : ∀ m, ∀ t ≥ 0, P.real {ω | t ≤ γ m ω} = p_sc_thresh m t)
    (hg_meas : ∀ k : Fin M,
      AEMeasurable (scaledSinrPdf (avail k.succ) (p_sc_thresh k.succ)) volume)
    (hg_nn : ∀ k : Fin M, 0 ≤ᵐ[volume] scaledSinrPdf (avail k.succ) (p_sc_thresh k.succ))
    (hg_prob : ∀ k : Fin M,
      IsProbabilityMeasure
        (volume.withDensity fun y ↦
          ENNReal.ofReal (scaledSinrPdf (avail k.succ) (p_sc_thresh k.succ) y)))
    (hXk : ∀ k : Fin M,
      HasLaw (fun ω ↦ avail k.succ * γ k.succ ω)
        (volume.withDensity fun y ↦
          ENNReal.ofReal (scaledSinrPdf (avail k.succ) (p_sc_thresh k.succ) y)) P)
    (x : ℝ) :
    cdf (P.map (fun ω ↦ mrcCombinedSinr avail (fun m ↦ γ m ω))) x =
      jointReceptionCdf avail p_sc_thresh x := by
  let X : Fin (M + 1) → Ω → ℝ := fun m ω ↦ avail m * γ m ω
  have hIndX : iIndepFun X P :=
    hInd.comp (fun m z ↦ avail m * z) (fun m ↦ measurable_const.mul measurable_id)
  let μ₀ : Measure ℝ := P.map (X 0)
  have hX₀ : HasLaw (X 0) μ₀ P := hasLaw_map ((hγ_meas 0).const_mul (avail 0))
  have hmrc : (fun ω ↦ mrcCombinedSinr avail (fun m ↦ γ m ω)) =
      fun ω ↦ ∑ m : Fin (M + 1), X m ω := by
    ext ω
    rw [mrcCombinedSinr_def]
  rw [hmrc, hIndX.cdf_sum_fin_eq_cdfPdfConvList hX₀ hg_meas hg_nn hg_prob hXk x,
    jointReceptionCdf_def]
  have hcdf₀ : cdf μ₀ = scaledSinrCdf (avail 0) (p_sc_thresh 0) :=
    funext fun z ↦
      scaledSinrCdf_eq_cdf_const_mul (hγ_meas 0) (hγ_nn 0) (hS_cont 0) (hS_eq 0) (havail 0) z
  rw [hcdf₀]

/-- Equivalence between `CoexistenceNetwork.jointReceptionSuccessProb` and the carrier-averaged
success probability `CoexistenceNetwork.avgSuccessProb` with per-frequency survival profile
`1 - joint_cdf_freq f net.sinrThreshold`. -/
theorem CoexistenceNetwork.jointReceptionSuccessProb_eq_avgSuccessProb {K : ℕ}
    (net : CoexistenceNetwork K) (j : Fin K) (pdf_f : ℝ → ℝ) (joint_cdf_freq : ℝ → ℝ → ℝ) :
    net.jointReceptionSuccessProb j pdf_f joint_cdf_freq =
      net.avgSuccessProb j pdf_f (fun f ↦ 1 - joint_cdf_freq f net.sinrThreshold) := by
  rw [CoexistenceNetwork.jointReceptionSuccessProb_def, CoexistenceNetwork.avgSuccessProb_def]

/-- Integral representation of `CoexistenceNetwork.jointReceptionSuccessProb` when for every
carrier frequency `f` in `[freqMin, freqMax]`, `joint_cdf_freq f net.sinrThreshold` equals the
cumulative distribution function at `net.sinrThreshold` of the combined SINR law `P_f f`. -/
theorem CoexistenceNetwork.jointReceptionSuccessProb_eq_integral {K : ℕ}
    (net : CoexistenceNetwork K) (j : Fin K) (pdf_f : ℝ → ℝ)
    (joint_cdf_freq : ℝ → ℝ → ℝ) (P_f : ℝ → Measure ℝ)
    (hfreq : (net.classes j).freqMin ≤ (net.classes j).freqMax)
    (hcdf : ∀ f ∈ Set.Icc (net.classes j).freqMin (net.classes j).freqMax,
      joint_cdf_freq f net.sinrThreshold = cdf (P_f f) net.sinrThreshold) :
    net.jointReceptionSuccessProb j pdf_f joint_cdf_freq =
      ∫ x in (net.classes j).freqMin..(net.classes j).freqMax,
        pdf_f x * (1 - cdf (P_f x) net.sinrThreshold) := by
  rw [CoexistenceNetwork.jointReceptionSuccessProb_def]
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [Set.uIcc_of_le hfreq] at hx
  rw [hcdf x hx]

/-- Probability bounds `net.jointReceptionSuccessProb j pdf_f joint_cdf_freq ∈ [0, 1]` when
`pdf_f` is a nonnegative unit-integral density on `[freqMin, freqMax]` and
`joint_cdf_freq f net.sinrThreshold ∈ [0, 1]` across the carrier band. -/
theorem CoexistenceNetwork.jointReceptionSuccessProb_mem_Icc {K : ℕ}
    (net : CoexistenceNetwork K) (j : Fin K) (pdf_f : ℝ → ℝ)
    (joint_cdf_freq : ℝ → ℝ → ℝ)
    (hfreq : (net.classes j).freqMin ≤ (net.classes j).freqMax)
    (hpdf_nn : ∀ x ∈ Set.Icc (net.classes j).freqMin (net.classes j).freqMax, 0 ≤ pdf_f x)
    (hpdf_int :
      IntervalIntegrable pdf_f volume (net.classes j).freqMin (net.classes j).freqMax)
    (hpdf_one :
      ∫ x in (net.classes j).freqMin..(net.classes j).freqMax, pdf_f x = 1)
    (hcdf_mem : ∀ x ∈ Set.Icc (net.classes j).freqMin (net.classes j).freqMax,
      joint_cdf_freq x net.sinrThreshold ∈ Set.Icc (0 : ℝ) 1)
    (hint :
      IntervalIntegrable
        (fun x ↦ pdf_f x * (1 - joint_cdf_freq x net.sinrThreshold))
        volume (net.classes j).freqMin (net.classes j).freqMax) :
    net.jointReceptionSuccessProb j pdf_f joint_cdf_freq ∈ Set.Icc (0 : ℝ) 1 := by
  rw [CoexistenceNetwork.jointReceptionSuccessProb_def]
  refine ⟨?_, ?_⟩
  · refine intervalIntegral.integral_nonneg hfreq fun x hx ↦ ?_
    have h1 : 0 ≤ pdf_f x := hpdf_nn x hx
    have h2 : 0 ≤ 1 - joint_cdf_freq x net.sinrThreshold := sub_nonneg.mpr (hcdf_mem x hx).2
    exact mul_nonneg h1 h2
  · have hle : ∀ x ∈ Set.Icc (net.classes j).freqMin (net.classes j).freqMax,
        pdf_f x * (1 - joint_cdf_freq x net.sinrThreshold) ≤ pdf_f x := by
      intro x hx
      exact mul_le_of_le_one_right (hpdf_nn x hx) (sub_le_self 1 (hcdf_mem x hx).1)
    calc
      ∫ x in (net.classes j).freqMin..(net.classes j).freqMax,
          pdf_f x * (1 - joint_cdf_freq x net.sinrThreshold)
        ≤ ∫ x in (net.classes j).freqMin..(net.classes j).freqMax, pdf_f x :=
          intervalIntegral.integral_mono_on hfreq hint hpdf_int hle
      _ = 1 := hpdf_one

end Papers.arxiv_1711_00581
