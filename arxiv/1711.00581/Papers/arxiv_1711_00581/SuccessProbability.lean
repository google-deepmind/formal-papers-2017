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

/-!
# Analytical Transmission Success Probability and Frequency-Band Overlap

This module formalizes Section III-A of Masoudi, Azari, Yavuz, and Cavdar,
*Grant-free Radio Access IoT Networks: Scalability Analysis in Coexistence Scenarios*
(`arXiv:1711.00581v1`), deriving closed-form expressions for the Laplace functional of aggregated
multi-class Poisson shot-noise interference, single-AP transmission success probability under
general and Rayleigh fading, expected frequency-band overlap ratios, and coexistence degradation
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1711_00581.CoexistenceNetwork.sigma_pos`,
  `Papers.arxiv_1711_00581.CoexistenceNetwork.sigma_lt_one`,
  `Papers.arxiv_1711_00581.CoexistenceNetwork.sigma_mem_Ioo`,
  `Papers.arxiv_1711_00581.CoexistenceNetwork.timeActivity_nonneg`: basic parameter positivity and
  range bounds.
- `Papers.arxiv_1711_00581.CoexistenceNetwork.successProbGeneral_pos`,
  `Papers.arxiv_1711_00581.CoexistenceNetwork.successProbGeneral_le_one`,
  `Papers.arxiv_1711_00581.CoexistenceNetwork.successProbRayleigh_pos`,
  `Papers.arxiv_1711_00581.CoexistenceNetwork.successProbRayleigh_le_one`: probability range
  bounds `[0, 1]` for closed-form success probabilities.
- `Papers.arxiv_1711_00581.CoexistenceNetwork.laplace_totalInterference_eq`: closed-form Laplace
  functional of total aggregated interference across `K` independent Poisson classes (Eq. (8)).
- `Papers.arxiv_1711_00581.CoexistenceNetwork.successProb_eq_exp_mul_laplace`,
  `Papers.arxiv_1711_00581.CoexistenceNetwork.proposition_1_success_prob`: Proposition III.1,
  expressing transmission success probability under general fading mark distributions via the
  Laplace transform of total interference (Eqs. (2) and (4)).
- `Papers.arxiv_1711_00581.CoexistenceNetwork.successProbGeneral_rayleigh_eq`,
  `Papers.arxiv_1711_00581.CoexistenceNetwork.success_prob_rayleigh_eq`: Rayleigh fading
  specialization with unit-mean exponential channel gain (Eq. (9)).
- `Papers.arxiv_1711_00581.CoexistenceNetwork.proposition_2_freq_overlap_ratio`,
  `Papers.arxiv_1711_00581.CoexistenceNetwork.freqOverlapRatio_nonneg`,
  `Papers.arxiv_1711_00581.CoexistenceNetwork.freqOverlapRatio_le_one`,
  `Papers.arxiv_1711_00581.CoexistenceNetwork.freq_overlap_ratio_uniform`: Proposition III.2 on
  expected frequency-band overlap ratio for arbitrary carrier CDFs and uniform carriers
  (Eqs. (10) and (12)).
- `Papers.arxiv_1711_00581.CoexistenceNetwork.avgSuccessProb_nonneg`,
  `Papers.arxiv_1711_00581.CoexistenceNetwork.avgSuccessProb_le_one`,
  `Papers.arxiv_1711_00581.CoexistenceNetwork.successProbRayleigh_strict_anti_interferer`,
  `Papers.arxiv_1711_00581.exists_coexistence_network_witness`: frequency-averaged success
  probability bounds (Eq. (13)), strict monotonicity under interfering classes, and a
  non-degenerate two-class parameter witness from Table II.

## Source correspondence

- `LoWPowerWA.tex`, Section III-A Eq. (8) (`\label{Laplace_final}`):
  `Papers.arxiv_1711_00581.CoexistenceNetwork.laplace_totalInterference_eq`.
- `LoWPowerWA.tex`, Section III-A Proposition III.1, Eqs. (2) and (4)
  (`\label{PsuccessCalc0}`, `\label{PsuccessCalc}`):
  `Papers.arxiv_1711_00581.CoexistenceNetwork.successProb_eq_exp_mul_laplace`,
  `Papers.arxiv_1711_00581.CoexistenceNetwork.proposition_1_success_prob`.
- `LoWPowerWA.tex`, Section III-A Eq. (9) (`\label{PsuccessCalc0_R}`):
  `Papers.arxiv_1711_00581.CoexistenceNetwork.successProbGeneral_rayleigh_eq`,
  `Papers.arxiv_1711_00581.CoexistenceNetwork.success_prob_rayleigh_eq`.
- `LoWPowerWA.tex`, Section III-A Proposition III.2, Eqs. (10) and (12)
  (`\label{pr2}`, `\label{p1}`, `\label{e1}`):
  `Papers.arxiv_1711_00581.CoexistenceNetwork.proposition_2_freq_overlap_ratio`,
  `Papers.arxiv_1711_00581.CoexistenceNetwork.freq_overlap_ratio_uniform`.
- `LoWPowerWA.tex`, Section III-A Eq. (13) (`\label{hazf}`) and Section IV Table II
  (`\label{simR}`):
  `Papers.arxiv_1711_00581.CoexistenceNetwork.avgSuccessProb_nonneg`,
  `Papers.arxiv_1711_00581.CoexistenceNetwork.avgSuccessProb_le_one`,
  `Papers.arxiv_1711_00581.CoexistenceNetwork.successProbRayleigh_strict_anti_interferer`,
  `Papers.arxiv_1711_00581.exists_coexistence_network_witness`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal

namespace Papers.arxiv_1711_00581

/-! ### Basic parameter and success-probability range bounds -/

/-- For a valid network (`α > 2`), the spatial path-loss ratio `σ = 2 / α` is strictly positive. -/
theorem CoexistenceNetwork.sigma_pos {K : ℕ} {net : CoexistenceNetwork K}
    (hnet : net.IsValid) : 0 < net.sigma := by
  obtain ⟨_, hα_gt, _, _, _⟩ := (CoexistenceNetwork.isValid_def net).mp hnet
  rw [CoexistenceNetwork.sigma_def]
  have hα : 0 < net.pathlossExp := by linarith
  exact div_pos two_pos hα

/-- For a valid network (`α > 2`), the spatial path-loss ratio `σ = 2 / α` is strictly less than
`1`. -/
theorem CoexistenceNetwork.sigma_lt_one {K : ℕ} {net : CoexistenceNetwork K}
    (hnet : net.IsValid) : net.sigma < 1 := by
  obtain ⟨_, hα_gt, _, _, _⟩ := (CoexistenceNetwork.isValid_def net).mp hnet
  rw [CoexistenceNetwork.sigma_def]
  have hα : 0 < net.pathlossExp := by linarith
  exact (div_lt_one hα).mpr hα_gt

/-- For a valid network (`α > 2`), `σ = 2 / α` lies in the open unit interval `(0, 1)`. -/
theorem CoexistenceNetwork.sigma_mem_Ioo {K : ℕ} {net : CoexistenceNetwork K}
    (hnet : net.IsValid) : net.sigma ∈ Set.Ioo 0 1 :=
  ⟨net.sigma_pos hnet, net.sigma_lt_one hnet⟩

/-- For a valid network, every time activity factor `ξ_{i,j}` is nonnegative. -/
theorem CoexistenceNetwork.timeActivity_nonneg {K : ℕ} {net : CoexistenceNetwork K}
    (hnet : net.IsValid) (i j : Fin K) : 0 ≤ net.timeActivity i j := by
  obtain ⟨hcls, _, _, _, horth⟩ := (CoexistenceNetwork.isValid_def net).mp hnet
  obtain ⟨_, _, _, hT, hper, _, _⟩ := (DeviceClass.isValid_def (net.classes i)).mp (hcls i)
  rw [CoexistenceNetwork.timeActivity_def]
  exact div_nonneg (mul_nonneg (horth i j) hT.le) hper.le

/-- The general-fading closed-form success probability is strictly positive. -/
theorem CoexistenceNetwork.successProbGeneral_pos {K : ℕ} (net : CoexistenceNetwork K)
    (j : Fin K) (d : ℝ) (upsilon fadingMoment : Fin K → ℝ) :
    0 < net.successProbGeneral j d upsilon fadingMoment := by
  rw [CoexistenceNetwork.successProbGeneral_def]
  exact mul_pos (Real.exp_pos _) (Finset.prod_pos fun _ _ ↦ Real.exp_pos _)

/-- Under standing network validity, nonnegative distance, nonnegative frequency overlap factors,
and nonnegative fractional fading moments, `successProbGeneral` is at most `1`. -/
theorem CoexistenceNetwork.successProbGeneral_le_one {K : ℕ} {net : CoexistenceNetwork K}
    (hnet : net.IsValid) (j : Fin K) {d : ℝ} (hd : 0 ≤ d)
    {upsilon fadingMoment : Fin K → ℝ}
    (hup : ∀ i, 0 ≤ upsilon i) (hmom : ∀ i, 0 ≤ fadingMoment i) :
    net.successProbGeneral j d upsilon fadingMoment ≤ 1 := by
  obtain ⟨hcls, _, hN_nn, hth_pos, _⟩ := (CoexistenceNetwork.isValid_def net).mp hnet
  obtain ⟨hj_pow, _, _, _, _, _, _⟩ := (DeviceClass.isValid_def (net.classes j)).mp (hcls j)
  rw [CoexistenceNetwork.successProbGeneral_def]
  have hσ1 : net.sigma < 1 := net.sigma_lt_one hnet
  have hγ_nn : 0 ≤ Real.Gamma (1 - net.sigma) :=
    (Real.Gamma_pos_of_pos (sub_pos.mpr hσ1)).le
  have hnoise_exp :
      Real.exp (-net.sinrThreshold * d ^ net.pathlossExp * net.noisePower /
        (net.classes j).txPower) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have hnum : 0 ≤ net.sinrThreshold * d ^ net.pathlossExp * net.noisePower :=
      mul_nonneg (mul_nonneg hth_pos.le (Real.rpow_nonneg hd _)) hN_nn
    have hdiv : 0 ≤ net.sinrThreshold * d ^ net.pathlossExp * net.noisePower /
        (net.classes j).txPower := div_nonneg hnum hj_pow.le
    calc
      -net.sinrThreshold * d ^ net.pathlossExp * net.noisePower / (net.classes j).txPower
        = -(net.sinrThreshold * d ^ net.pathlossExp * net.noisePower /
            (net.classes j).txPower) := by ring
      _ ≤ 0 := neg_nonpos.mpr hdiv
  have hprod_le :
      (∏ i : Fin K, Real.exp (-net.timeActivity i j * (net.classes i).deviceDensity * Real.pi *
        (net.sinrThreshold * upsilon i * (net.classes i).txPower /
          (net.classes j).txPower) ^ net.sigma *
        fadingMoment i * Real.Gamma (1 - net.sigma) * d ^ 2)) ≤ 1 := by
    rw [← Real.exp_sum, Real.exp_le_one_iff]
    refine Finset.sum_nonpos fun i _ ↦ ?_
    obtain ⟨hi_pow, _, _, _, _, hden, _⟩ := (DeviceClass.isValid_def (net.classes i)).mp (hcls i)
    have hact : 0 ≤ net.timeActivity i j := net.timeActivity_nonneg hnet i j
    have hbase : 0 ≤ net.sinrThreshold * upsilon i * (net.classes i).txPower /
        (net.classes j).txPower :=
      div_nonneg (mul_nonneg (mul_nonneg hth_pos.le (hup i)) hi_pow.le) hj_pow.le
    have hrpow : 0 ≤ (net.sinrThreshold * upsilon i * (net.classes i).txPower /
        (net.classes j).txPower) ^ net.sigma := Real.rpow_nonneg hbase _
    have hterm : 0 ≤ net.timeActivity i j * (net.classes i).deviceDensity * Real.pi *
        (net.sinrThreshold * upsilon i * (net.classes i).txPower /
          (net.classes j).txPower) ^ net.sigma *
        fadingMoment i * Real.Gamma (1 - net.sigma) * d ^ 2 := by
      have h1 : 0 ≤ net.timeActivity i j * (net.classes i).deviceDensity * Real.pi :=
        mul_nonneg (mul_nonneg hact hden) Real.pi_pos.le
      have h2 : 0 ≤ fadingMoment i * Real.Gamma (1 - net.sigma) * d ^ 2 :=
        mul_nonneg (mul_nonneg (hmom i) hγ_nn) (sq_nonneg d)
      calc
        0 ≤ (net.timeActivity i j * (net.classes i).deviceDensity * Real.pi) *
              (net.sinrThreshold * upsilon i * (net.classes i).txPower /
                (net.classes j).txPower) ^ net.sigma *
              (fadingMoment i * Real.Gamma (1 - net.sigma) * d ^ 2) :=
          mul_nonneg (mul_nonneg h1 hrpow) h2
        _ = _ := by ring
    linarith
  have hprod_nn :
      0 ≤ ∏ i : Fin K, Real.exp (-net.timeActivity i j * (net.classes i).deviceDensity * Real.pi *
        (net.sinrThreshold * upsilon i * (net.classes i).txPower /
          (net.classes j).txPower) ^ net.sigma *
        fadingMoment i * Real.Gamma (1 - net.sigma) * d ^ 2) :=
    Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le
  calc
    Real.exp (-net.sinrThreshold * d ^ net.pathlossExp * net.noisePower /
          (net.classes j).txPower) *
        ∏ i : Fin K, Real.exp (-net.timeActivity i j * (net.classes i).deviceDensity * Real.pi *
          (net.sinrThreshold * upsilon i * (net.classes i).txPower /
            (net.classes j).txPower) ^ net.sigma *
          fadingMoment i * Real.Gamma (1 - net.sigma) * d ^ 2)
      ≤ 1 *
        ∏ i : Fin K, Real.exp (-net.timeActivity i j * (net.classes i).deviceDensity * Real.pi *
          (net.sinrThreshold * upsilon i * (net.classes i).txPower /
            (net.classes j).txPower) ^ net.sigma *
          fadingMoment i * Real.Gamma (1 - net.sigma) * d ^ 2) :=
        mul_le_mul_of_nonneg_right hnoise_exp hprod_nn
    _ ≤ 1 * 1 := mul_le_mul_of_nonneg_left hprod_le zero_le_one
    _ = 1 := mul_one 1

/-- The Rayleigh-fading closed-form success probability is strictly positive. -/
theorem CoexistenceNetwork.successProbRayleigh_pos {K : ℕ} (net : CoexistenceNetwork K)
    (j : Fin K) (d : ℝ) (upsilon : Fin K → ℝ) :
    0 < net.successProbRayleigh j d upsilon := by
  rw [CoexistenceNetwork.successProbRayleigh_def]
  exact mul_pos (Real.exp_pos _) (Finset.prod_pos fun _ _ ↦ Real.exp_pos _)

/-- Under standing network validity, nonnegative distance, and nonnegative frequency overlap
factors, `successProbRayleigh` is at most `1`. -/
theorem CoexistenceNetwork.successProbRayleigh_le_one {K : ℕ} {net : CoexistenceNetwork K}
    (hnet : net.IsValid) (j : Fin K) {d : ℝ} (hd : 0 ≤ d)
    {upsilon : Fin K → ℝ} (hup : ∀ i, 0 ≤ upsilon i) :
    net.successProbRayleigh j d upsilon ≤ 1 := by
  obtain ⟨hcls, _, hN_nn, hth_pos, _⟩ := (CoexistenceNetwork.isValid_def net).mp hnet
  obtain ⟨hj_pow, _, _, _, _, _, _⟩ := (DeviceClass.isValid_def (net.classes j)).mp (hcls j)
  rw [CoexistenceNetwork.successProbRayleigh_def]
  have hsinc_pos : 0 < normalizedSinc net.sigma :=
    normalizedSinc_pos_of_mem_Ioo (net.sigma_pos hnet) (net.sigma_lt_one hnet)
  have hnoise_exp :
      Real.exp (-net.sinrThreshold * d ^ net.pathlossExp * net.noisePower /
        (net.classes j).txPower) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have hnum : 0 ≤ net.sinrThreshold * d ^ net.pathlossExp * net.noisePower :=
      mul_nonneg (mul_nonneg hth_pos.le (Real.rpow_nonneg hd _)) hN_nn
    have hdiv : 0 ≤ net.sinrThreshold * d ^ net.pathlossExp * net.noisePower /
        (net.classes j).txPower := div_nonneg hnum hj_pow.le
    calc
      -net.sinrThreshold * d ^ net.pathlossExp * net.noisePower / (net.classes j).txPower
        = -(net.sinrThreshold * d ^ net.pathlossExp * net.noisePower /
            (net.classes j).txPower) := by ring
      _ ≤ 0 := neg_nonpos.mpr hdiv
  have hprod_le :
      (∏ i : Fin K, Real.exp (-net.timeActivity i j * (net.classes i).deviceDensity * Real.pi *
        (net.sinrThreshold * upsilon i * (net.classes i).txPower /
          (net.classes j).txPower) ^ net.sigma *
        d ^ 2 / normalizedSinc net.sigma)) ≤ 1 := by
    rw [← Real.exp_sum, Real.exp_le_one_iff]
    refine Finset.sum_nonpos fun i _ ↦ ?_
    obtain ⟨hi_pow, _, _, _, _, hden, _⟩ := (DeviceClass.isValid_def (net.classes i)).mp (hcls i)
    have hact : 0 ≤ net.timeActivity i j := net.timeActivity_nonneg hnet i j
    have hbase : 0 ≤ net.sinrThreshold * upsilon i * (net.classes i).txPower /
        (net.classes j).txPower :=
      div_nonneg (mul_nonneg (mul_nonneg hth_pos.le (hup i)) hi_pow.le) hj_pow.le
    have hrpow : 0 ≤ (net.sinrThreshold * upsilon i * (net.classes i).txPower /
        (net.classes j).txPower) ^ net.sigma := Real.rpow_nonneg hbase _
    have hnum : 0 ≤ net.timeActivity i j * (net.classes i).deviceDensity * Real.pi *
        (net.sinrThreshold * upsilon i * (net.classes i).txPower /
          (net.classes j).txPower) ^ net.sigma * d ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hact hden) Real.pi_pos.le) hrpow) (sq_nonneg d)
    have hdiv : 0 ≤ net.timeActivity i j * (net.classes i).deviceDensity * Real.pi *
        (net.sinrThreshold * upsilon i * (net.classes i).txPower /
          (net.classes j).txPower) ^ net.sigma * d ^ 2 / normalizedSinc net.sigma :=
      div_nonneg hnum hsinc_pos.le
    calc
      -net.timeActivity i j * (net.classes i).deviceDensity * Real.pi *
          (net.sinrThreshold * upsilon i * (net.classes i).txPower /
            (net.classes j).txPower) ^ net.sigma * d ^ 2 / normalizedSinc net.sigma
        = -(net.timeActivity i j * (net.classes i).deviceDensity * Real.pi *
            (net.sinrThreshold * upsilon i * (net.classes i).txPower /
              (net.classes j).txPower) ^ net.sigma * d ^ 2 / normalizedSinc net.sigma) := by ring
      _ ≤ 0 := neg_nonpos.mpr hdiv
  have hprod_nn :
      0 ≤ ∏ i : Fin K, Real.exp (-net.timeActivity i j * (net.classes i).deviceDensity * Real.pi *
        (net.sinrThreshold * upsilon i * (net.classes i).txPower /
          (net.classes j).txPower) ^ net.sigma *
        d ^ 2 / normalizedSinc net.sigma) :=
    Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le
  calc
    Real.exp (-net.sinrThreshold * d ^ net.pathlossExp * net.noisePower /
          (net.classes j).txPower) *
        ∏ i : Fin K, Real.exp (-net.timeActivity i j * (net.classes i).deviceDensity * Real.pi *
          (net.sinrThreshold * upsilon i * (net.classes i).txPower /
            (net.classes j).txPower) ^ net.sigma *
          d ^ 2 / normalizedSinc net.sigma)
      ≤ 1 *
        ∏ i : Fin K, Real.exp (-net.timeActivity i j * (net.classes i).deviceDensity * Real.pi *
          (net.sinrThreshold * upsilon i * (net.classes i).txPower /
            (net.classes j).txPower) ^ net.sigma *
          d ^ 2 / normalizedSinc net.sigma) :=
        mul_le_mul_of_nonneg_right hnoise_exp hprod_nn
    _ ≤ 1 * 1 := mul_le_mul_of_nonneg_left hprod_le zero_le_one
    _ = 1 := mul_one 1

/-! ### Laplace functional and Proposition III.1 (Section III-A, Eqs. (2)--(9)) -/

private lemma classInterference_aemeasurable {K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (net : CoexistenceNetwork K) (i : Fin K) (upsilon : ℝ)
    {M : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ)} (hM : Measurable M) :
    AEMeasurable (fun ω ↦ net.classInterference i upsilon M ω) P := by
  have hfun : (fun ω ↦ net.classInterference i upsilon M ω) =
      fun ω ↦ upsilon * (net.classes i).txPower *
        (planarPowerLawShotNoise M net.pathlossExp ω).toReal := by
    ext ω
    exact net.classInterference_def i upsilon M ω
  rw [hfun]
  exact ((measurable_planarPowerLawShotNoise hM net.pathlossExp).ennreal_toReal.const_mul
    (upsilon * (net.classes i).txPower)).aemeasurable

private lemma classInterference_nonneg {K : ℕ} {Ω : Type*}
    (net : CoexistenceNetwork K) (hnet : net.IsValid) (i : Fin K)
    {upsilon : ℝ} (hup : 0 ≤ upsilon)
    (M : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ)) (ω : Ω) :
    0 ≤ net.classInterference i upsilon M ω := by
  obtain ⟨hcls, _, _, _, _⟩ := (CoexistenceNetwork.isValid_def net).mp hnet
  obtain ⟨hi_pow, _, _, _, _, _, _⟩ := (DeviceClass.isValid_def (net.classes i)).mp (hcls i)
  rw [net.classInterference_def]
  exact mul_nonneg (mul_nonneg hup hi_pow.le) ENNReal.toReal_nonneg

/-- **Laplace functional of total aggregated interference (Eq. (8), `\label{Laplace_final}`).**
For `K` independent marked planar Poisson point processes with time-thinned spatial densities
`ξ_{i,j} λ_{i,b}` and fading mark laws `μ_h i`, the Laplace transform of total aggregated
interference `ℐ_j = ∑_{i=1}^K ℐ_{i,j}` at `s ≥ 0` factors into the product of class Laplace
transforms. -/
theorem CoexistenceNetwork.laplace_totalInterference_eq
    {K : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (net : CoexistenceNetwork K) (j : Fin K)
    (upsilon : Fin K → ℝ)
    (M : Fin K → Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ))
    (μ_h : Fin K → Measure ℝ) [∀ i, IsProbabilityMeasure (μ_h i)]
    (hnet : net.IsValid)
    (hup : ∀ i, 0 ≤ upsilon i)
    (hM : ∀ i, IsPoissonRandomMeasure P (M i)
      ((ENNReal.ofReal (net.timeActivity i j * (net.classes i).deviceDensity) • volume).prod
        (μ_h i)))
    (hind : iIndepFun (fun i ω ↦ net.classInterference i (upsilon i) (M i) ω) P)
    (hint : ∀ i, Integrable (fun h : ℝ ↦ max h 0 ^ net.sigma) (μ_h i))
    {s : ℝ} (hs : 0 ≤ s) :
    ∫ ω, Real.exp (-(s * net.totalInterference upsilon M ω)) ∂P =
      ∏ i : Fin K, Real.exp (-net.timeActivity i j * (net.classes i).deviceDensity * Real.pi *
        (s * upsilon i * (net.classes i).txPower) ^ net.sigma *
        (∫ h : ℝ, max h 0 ^ net.sigma ∂μ_h i) * Real.Gamma (1 - net.sigma)) := by
  obtain ⟨hcls, hα_gt, _, _, _⟩ := (CoexistenceNetwork.isValid_def net).mp hnet
  have htot : (fun ω ↦ Real.exp (-(s * net.totalInterference upsilon M ω))) =
      fun ω ↦ Real.exp (-(s * ∑ i : Fin K, net.classInterference i (upsilon i) (M i) ω)) := by
    ext ω
    rw [net.totalInterference_def]
  rw [htot, ProbabilityTheory.iIndepFun.integral_exp_neg_sum hind
    (fun i ↦ classInterference_aemeasurable net i (upsilon i) (hM i).measurable)
    (fun i ↦ ae_of_all P fun ω ↦ classInterference_nonneg net hnet i (hup i) (M i) ω) hs]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  obtain ⟨hi_pow, _, _, _, _, hden, _⟩ := (DeviceClass.isValid_def (net.classes i)).mp (hcls i)
  have hlam : 0 ≤ net.timeActivity i j * (net.classes i).deviceDensity :=
    mul_nonneg (net.timeActivity_nonneg hnet i j) hden
  have hsi : 0 ≤ s * upsilon i * (net.classes i).txPower :=
    mul_nonneg (mul_nonneg hs (hup i)) hi_pow.le
  have hint_i : Integrable (fun h : ℝ ↦ max h 0 ^ (2 / net.pathlossExp)) (μ_h i) := by
    rw [← net.sigma_def]
    exact hint i
  have hrew : (fun ω ↦ Real.exp (-(s * net.classInterference i (upsilon i) (M i) ω))) =
      fun ω ↦ Real.exp (-((s * upsilon i * (net.classes i).txPower) *
        (planarPowerLawShotNoise (M i) net.pathlossExp ω).toReal)) := by
    ext ω
    rw [net.classInterference_def]
    ring_nf
  rw [hrew, (hM i).integral_exp_neg_planarPowerLawShotNoise hlam hα_gt hsi hint_i,
    ← net.sigma_def]
  congr 1
  ring

/-- **Success probability via the Laplace transform of total interference (Eq. (4),
`\label{PsuccessCalc}`).**
When the desired link has unit-mean exponential power fading `h₀ ~ Exp(1)` independent of total
interference `ℐ_j`, the SINR survival probability equals
`exp(-γ_{th} d^α 𝒩 / P_j) · ℒ_{ℐ_j}(γ_{th} d^α / P_j)`. -/
theorem CoexistenceNetwork.successProb_eq_exp_mul_laplace
    {K : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (net : CoexistenceNetwork K) (j : Fin K) {d : ℝ}
    (upsilon : Fin K → ℝ)
    (M : Fin K → Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ))
    {h₀ : Ω → ℝ}
    (hnet : net.IsValid) (hN : 0 < net.noisePower) (hd : 0 < d)
    (hup : ∀ i, 0 ≤ upsilon i)
    (hM : ∀ i, Measurable (M i))
    (hh₀ : HasLaw h₀ (expMeasure 1) P)
    (hind_h₀ : IndepFun h₀ (fun ω ↦ net.totalInterference upsilon M ω) P) :
    P.real {ω | net.sinrThreshold ≤
      net.sinr (net.signalPower j d (h₀ ω)) (net.totalInterference upsilon M ω)} =
      Real.exp (-net.sinrThreshold * d ^ net.pathlossExp * net.noisePower /
        (net.classes j).txPower) *
      ∫ ω, Real.exp (-((net.sinrThreshold * d ^ net.pathlossExp / (net.classes j).txPower) *
        net.totalInterference upsilon M ω)) ∂P := by
  obtain ⟨hcls, _, hN_nn, hth_pos, _⟩ := (CoexistenceNetwork.isValid_def net).mp hnet
  obtain ⟨hj_pow, _, _, _, _, _, _⟩ := (DeviceClass.isValid_def (net.classes j)).mp (hcls j)
  let I : Ω → ℝ := fun ω ↦ net.totalInterference upsilon M ω
  have hI_meas : AEMeasurable I P := by
    have hsum : I = fun ω ↦ ∑ i : Fin K, net.classInterference i (upsilon i) (M i) ω := by
      ext ω
      exact net.totalInterference_def upsilon M ω
    rw [hsum]
    exact Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
      classInterference_aemeasurable net i (upsilon i) (hM i)
  have hI_nn : 0 ≤ᵐ[P] I := by
    refine ae_of_all P fun ω ↦ ?_
    change 0 ≤ net.totalInterference upsilon M ω
    rw [net.totalInterference_def]
    exact Finset.sum_nonneg fun i _ ↦ classInterference_nonneg net hnet i (hup i) (M i) ω
  let s : ℝ := net.sinrThreshold * d ^ net.pathlossExp / (net.classes j).txPower
  have hd_pow_pos : 0 < d ^ net.pathlossExp := Real.rpow_pos_of_pos hd _
  have hs_nn : 0 ≤ s := div_nonneg (mul_nonneg hth_pos.le hd_pow_pos.le) hj_pow.le
  have hset :
      {ω | net.sinrThreshold ≤
        net.sinr (net.signalPower j d (h₀ ω)) (net.totalInterference upsilon M ω)} =
      {ω | s * (I ω + net.noisePower) ≤ h₀ ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, I]
    rw [net.sinr_def, net.signalPower_def]
    have hden_pos : 0 < net.totalInterference upsilon M ω + net.noisePower := by
      have h0 : 0 ≤ net.totalInterference upsilon M ω := by
        rw [net.totalInterference_def]
        exact Finset.sum_nonneg fun i _ ↦ classInterference_nonneg net hnet i (hup i) (M i) ω
      linarith
    rw [le_div_iff₀ hden_pos]
    have hfac_pos : 0 < d ^ (-net.pathlossExp) * (net.classes j).txPower :=
      mul_pos (Real.rpow_pos_of_pos hd _) hj_pow
    have hcancel :
        s * (net.totalInterference upsilon M ω + net.noisePower) *
          (d ^ (-net.pathlossExp) * (net.classes j).txPower) =
        net.sinrThreshold * (net.totalInterference upsilon M ω + net.noisePower) := by
      dsimp only [s]
      have hrpow_id : d ^ net.pathlossExp * d ^ (-net.pathlossExp) = 1 := by
        rw [← Real.rpow_add hd, add_neg_cancel, Real.rpow_zero]
      calc
        net.sinrThreshold * d ^ net.pathlossExp / (net.classes j).txPower *
            (net.totalInterference upsilon M ω + net.noisePower) *
            (d ^ (-net.pathlossExp) * (net.classes j).txPower)
          = net.sinrThreshold * (net.totalInterference upsilon M ω + net.noisePower) *
              (d ^ net.pathlossExp * d ^ (-net.pathlossExp)) *
              ((net.classes j).txPower / (net.classes j).txPower) := by ring
        _ = net.sinrThreshold * (net.totalInterference upsilon M ω + net.noisePower) := by
            rw [hrpow_id, div_self hj_pow.ne', mul_one, mul_one]
    constructor
    · intro h
      refine le_of_mul_le_mul_right ?_ hfac_pos
      calc
        s * (net.totalInterference upsilon M ω + net.noisePower) *
            (d ^ (-net.pathlossExp) * (net.classes j).txPower)
          = net.sinrThreshold * (net.totalInterference upsilon M ω + net.noisePower) := hcancel
        _ ≤ h₀ ω * d ^ (-net.pathlossExp) * (net.classes j).txPower := h
        _ = h₀ ω * (d ^ (-net.pathlossExp) * (net.classes j).txPower) := by ring
    · intro h
      have hmul := mul_le_mul_of_nonneg_right h hfac_pos.le
      rw [hcancel] at hmul
      linarith [show h₀ ω * (d ^ (-net.pathlossExp) * (net.classes j).txPower) =
        h₀ ω * d ^ (-net.pathlossExp) * (net.classes j).txPower by ring]
  rw [hset, measureReal_exp_ge_mul_add_of_indepFun hh₀ hI_meas hI_nn hind_h₀ hs_nn hN_nn]
  congr 2
  dsimp only [s]
  ring

/-- **Proposition III.1 (Eq. (2), `\label{PsuccessCalc0}`).**
For a tagged class `j` device at distance `d > 0` with unit-mean exponential desired-link fading
`h₀ ~ Exp(1)` independent of `K` independent Poisson interferer classes with fading mark laws
`μ_h i`, the transmission success probability `P(γ ≥ γ_{th})` equals
`successProbGeneral j d upsilon (fun i ↦ ∫ h, max h 0 ^ σ ∂μ_h i)`. -/
theorem CoexistenceNetwork.proposition_1_success_prob
    {K : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (net : CoexistenceNetwork K) (j : Fin K) {d : ℝ}
    (upsilon : Fin K → ℝ)
    (M : Fin K → Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ))
    (μ_h : Fin K → Measure ℝ) [∀ i, IsProbabilityMeasure (μ_h i)]
    {h₀ : Ω → ℝ}
    (hnet : net.IsValid) (hN : 0 < net.noisePower) (hd : 0 < d)
    (hup : ∀ i, 0 ≤ upsilon i)
    (hM : ∀ i, IsPoissonRandomMeasure P (M i)
      ((ENNReal.ofReal (net.timeActivity i j * (net.classes i).deviceDensity) • volume).prod
        (μ_h i)))
    (hind_I : iIndepFun (fun i ω ↦ net.classInterference i (upsilon i) (M i) ω) P)
    (hint : ∀ i, Integrable (fun h : ℝ ↦ max h 0 ^ net.sigma) (μ_h i))
    (hh₀ : HasLaw h₀ (expMeasure 1) P)
    (hind_h₀ : IndepFun h₀ (fun ω ↦ net.totalInterference upsilon M ω) P) :
    P.real {ω | net.sinrThreshold ≤
      net.sinr (net.signalPower j d (h₀ ω)) (net.totalInterference upsilon M ω)} =
      net.successProbGeneral j d upsilon (fun i ↦ ∫ h : ℝ, max h 0 ^ net.sigma ∂μ_h i) := by
  obtain ⟨hcls, hα_gt, _, hth_pos, _⟩ := (CoexistenceNetwork.isValid_def net).mp hnet
  obtain ⟨hj_pow, _, _, _, _, _, _⟩ := (DeviceClass.isValid_def (net.classes j)).mp (hcls j)
  let s : ℝ := net.sinrThreshold * d ^ net.pathlossExp / (net.classes j).txPower
  have hd_pow_pos : 0 < d ^ net.pathlossExp := Real.rpow_pos_of_pos hd _
  have hs_nn : 0 ≤ s := div_nonneg (mul_nonneg hth_pos.le hd_pow_pos.le) hj_pow.le
  rw [net.successProb_eq_exp_mul_laplace j upsilon M hnet hN hd hup (fun i ↦ (hM i).measurable)
    hh₀ hind_h₀,
    net.laplace_totalInterference_eq j upsilon M μ_h hnet hup hM hind_I hint hs_nn,
    net.successProbGeneral_def]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  congr 1
  obtain ⟨hi_pow, _, _, _, _, _, _⟩ := (DeviceClass.isValid_def (net.classes i)).mp (hcls i)
  have hbase_nn : 0 ≤ net.sinrThreshold * upsilon i * (net.classes i).txPower /
      (net.classes j).txPower :=
    div_nonneg (mul_nonneg (mul_nonneg hth_pos.le (hup i)) hi_pow.le) hj_pow.le
  have hs_split : s * upsilon i * (net.classes i).txPower =
      (net.sinrThreshold * upsilon i * (net.classes i).txPower / (net.classes j).txPower) *
        d ^ net.pathlossExp := by
    dsimp only [s]
    ring
  have hα_ne : net.pathlossExp ≠ 0 := by linarith
  have hd_rpow : (d ^ net.pathlossExp) ^ net.sigma = d ^ 2 := by
    rw [← Real.rpow_mul hd.le, net.sigma_def, mul_div_cancel₀ _ hα_ne, Real.rpow_two]
  rw [hs_split, Real.mul_rpow hbase_nn hd_pow_pos.le, hd_rpow]
  ring

/-- Algebraic specialization of `successProbGeneral` when every class has fractional fading moment
`Γ(1 + σ)` (unit-mean exponential Rayleigh fading): `Γ(1 + σ) Γ(1 - σ) = 1 / sinc(σ)`. -/
theorem CoexistenceNetwork.successProbGeneral_rayleigh_eq {K : ℕ}
    {net : CoexistenceNetwork K} (hnet : net.IsValid)
    (j : Fin K) (d : ℝ) (upsilon : Fin K → ℝ) :
    net.successProbGeneral j d upsilon (fun _ ↦ Real.Gamma (1 + net.sigma)) =
      net.successProbRayleigh j d upsilon := by
  rw [net.successProbGeneral_def, net.successProbRayleigh_def]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  congr 1
  have hγ : Real.Gamma (1 + net.sigma) * Real.Gamma (1 - net.sigma) =
      (normalizedSinc net.sigma)⁻¹ :=
    Gamma_one_add_mul_Gamma_one_sub_eq_inv_normalizedSinc
      (net.sigma_pos hnet) (net.sigma_lt_one hnet)
  calc
    -net.timeActivity i j * (net.classes i).deviceDensity * Real.pi *
        (net.sinrThreshold * upsilon i * (net.classes i).txPower /
          (net.classes j).txPower) ^ net.sigma *
        Real.Gamma (1 + net.sigma) * Real.Gamma (1 - net.sigma) * d ^ 2
      = (-net.timeActivity i j * (net.classes i).deviceDensity * Real.pi *
          (net.sinrThreshold * upsilon i * (net.classes i).txPower /
            (net.classes j).txPower) ^ net.sigma * d ^ 2) *
          (Real.Gamma (1 + net.sigma) * Real.Gamma (1 - net.sigma)) := by ring
    _ = (-net.timeActivity i j * (net.classes i).deviceDensity * Real.pi *
          (net.sinrThreshold * upsilon i * (net.classes i).txPower /
            (net.classes j).txPower) ^ net.sigma * d ^ 2) *
          (normalizedSinc net.sigma)⁻¹ := by rw [hγ]
    _ = -net.timeActivity i j * (net.classes i).deviceDensity * Real.pi *
          (net.sinrThreshold * upsilon i * (net.classes i).txPower /
            (net.classes j).txPower) ^ net.sigma * d ^ 2 / normalizedSinc net.sigma := by
        rw [← div_eq_mul_inv]

/-- **Rayleigh fading closed-form success probability (Eq. (9), `\label{PsuccessCalc0_R}`).**
When all interferer fading marks follow the unit-mean exponential distribution `expMeasure 1`,
Proposition III.1 specializes to `successProbRayleigh`. -/
theorem CoexistenceNetwork.success_prob_rayleigh_eq
    {K : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (net : CoexistenceNetwork K) (j : Fin K) {d : ℝ}
    (upsilon : Fin K → ℝ)
    (M : Fin K → Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ))
    {h₀ : Ω → ℝ}
    (hnet : net.IsValid) (hN : 0 < net.noisePower) (hd : 0 < d)
    (hup : ∀ i, 0 ≤ upsilon i)
    (hM : ∀ i, IsPoissonRandomMeasure P (M i)
      ((ENNReal.ofReal (net.timeActivity i j * (net.classes i).deviceDensity) • volume).prod
        (expMeasure 1)))
    (hind_I : iIndepFun (fun i ω ↦ net.classInterference i (upsilon i) (M i) ω) P)
    (hh₀ : HasLaw h₀ (expMeasure 1) P)
    (hind_h₀ : IndepFun h₀ (fun ω ↦ net.totalInterference upsilon M ω) P) :
    P.real {ω | net.sinrThreshold ≤
      net.sinr (net.signalPower j d (h₀ ω)) (net.totalInterference upsilon M ω)} =
      net.successProbRayleigh j d upsilon := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hσ_pos : 0 < net.sigma := net.sigma_pos hnet
  have hgt : (-1 : ℝ) < net.sigma := by linarith
  have hint_pow : Integrable (fun h : ℝ ↦ h ^ net.sigma) (expMeasure 1) :=
    (integrable_rpow_expMeasure_iff one_pos net.sigma).mpr hgt
  have hae_eq :
      (fun h : ℝ ↦ max h 0 ^ net.sigma) =ᵐ[expMeasure 1] fun h : ℝ ↦ h ^ net.sigma := by
    filter_upwards [ae_pos_expMeasure 1] with h (hh : 0 < h)
    rw [max_eq_left hh.le]
  have hint_max : Integrable (fun h : ℝ ↦ max h 0 ^ net.sigma) (expMeasure 1) :=
    hint_pow.congr hae_eq.symm
  have hint_val : ∫ h : ℝ, max h 0 ^ net.sigma ∂expMeasure 1 = Real.Gamma (1 + net.sigma) := by
    rw [integral_congr_ae hae_eq, integral_rpow_expMeasure one_pos hgt, Real.one_rpow, div_one]
  rw [net.proposition_1_success_prob j upsilon M (fun _ ↦ expMeasure 1)
    hnet hN hd hup hM hind_I (fun _ ↦ hint_max) hh₀ hind_h₀]
  have hmom : (fun _ : Fin K ↦ ∫ h : ℝ, max h 0 ^ net.sigma ∂expMeasure 1) =
      fun _ : Fin K ↦ Real.Gamma (1 + net.sigma) := by
    ext _
    exact hint_val
  rw [hmom, net.successProbGeneral_rayleigh_eq hnet]

/-! ### Proposition III.2: Expected frequency-band overlap ratio (Section III-A, Eqs. (10), (12)) -/

/-- **Proposition III.2 (Eq. (10), `\label{pr2}`, `\label{p1}`).**
For a tagged packet at carrier frequency `f₁` of bandwidth `ω₁ > 0` and an interfering packet of
bandwidth `ω₂ > 0` whose carrier `f₂` has probability law `μ` and cumulative distribution function
`cdf μ`, `ω₁ * freqOverlapRatio (cdf μ) ω₂ ω₁ f₁` equals the expected frequency-band overlap length
`∫ f₂, intervalOverlapLen f₁ ω₁ f₂ ω₂ ∂μ`. -/
theorem CoexistenceNetwork.proposition_2_freq_overlap_ratio
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {ω₁ ω₂ : ℝ} (hω₁ : 0 < ω₁) (hω₂ : 0 < ω₂) (f₁ : ℝ) :
    ω₁ * CoexistenceNetwork.freqOverlapRatio (cdf μ) ω₂ ω₁ f₁ =
      ∫ f₂ : ℝ, intervalOverlapLen f₁ ω₁ f₂ ω₂ ∂μ := by
  rw [CoexistenceNetwork.freqOverlapRatio_def, mul_div_cancel₀ _ hω₁.ne',
    integral_intervalOverlapLen_eq_integral_cdf μ f₁ hω₁ hω₂]

/-- The expected frequency-band overlap ratio for any probability distribution `μ` is
nonnegative. -/
theorem CoexistenceNetwork.freqOverlapRatio_nonneg
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {ω₁ ω₂ : ℝ} (hω₁ : 0 < ω₁) (hω₂ : 0 < ω₂) (f₁ : ℝ) :
    0 ≤ CoexistenceNetwork.freqOverlapRatio (cdf μ) ω₂ ω₁ f₁ := by
  rw [← mul_le_mul_iff_of_pos_left hω₁, mul_zero,
    CoexistenceNetwork.proposition_2_freq_overlap_ratio μ hω₁ hω₂ f₁]
  exact integral_nonneg fun f₂ ↦ intervalOverlapLen_nonneg f₁ ω₁ f₂ ω₂

/-- The expected frequency-band overlap ratio for any probability distribution `μ` is at most
`1`. -/
theorem CoexistenceNetwork.freqOverlapRatio_le_one
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {ω₁ ω₂ : ℝ} (hω₁ : 0 < ω₁) (hω₂ : 0 < ω₂) (f₁ : ℝ) :
    CoexistenceNetwork.freqOverlapRatio (cdf μ) ω₂ ω₁ f₁ ≤ 1 := by
  rw [← mul_le_mul_iff_of_pos_left hω₁, mul_one,
    CoexistenceNetwork.proposition_2_freq_overlap_ratio μ hω₁ hω₂ f₁]
  have hint_lhs : Integrable (fun f₂ : ℝ ↦ intervalOverlapLen f₁ ω₁ f₂ ω₂) μ := by
    refine Integrable.of_bound
      (measurable_intervalOverlapLen f₁ ω₁ ω₂).aestronglyMeasurable ω₁
      (ae_of_all μ fun f₂ ↦ ?_)
    rw [Real.norm_of_nonneg (intervalOverlapLen_nonneg f₁ ω₁ f₂ ω₂)]
    exact intervalOverlapLen_le_left f₁ f₂ ω₂ hω₁.le
  calc
    ∫ f₂ : ℝ, intervalOverlapLen f₁ ω₁ f₂ ω₂ ∂μ
      ≤ ∫ _ : ℝ, ω₁ ∂μ :=
        integral_mono hint_lhs (integrable_const ω₁) fun f₂ ↦
          intervalOverlapLen_le_left f₁ f₂ ω₂ hω₁.le
    _ = ω₁ := by simp

/-- **Uniform carrier frequency specialization (Eq. (12), `\label{e1}`).**
When the interfering carrier `f₂` is uniformly distributed on `[f₂_mn, f₂_mx]` with interior
margin `f₂_mn < f₁ - (ω₁ + ω₂) / 2` and `f₁ + (ω₁ + ω₂) / 2 < f₂_mx`, the expected frequency
overlap ratio equals `ω₂ / (f₂_mx - f₂_mn)`. -/
theorem CoexistenceNetwork.freq_overlap_ratio_uniform
    {f₂_mn f₂_mx ω₁ ω₂ f₁ : ℝ}
    (hω₁ : 0 < ω₁) (hω₂ : 0 < ω₂)
    (hmin : f₂_mn < f₁ - (ω₁ + ω₂) / 2)
    (hmax : f₁ + (ω₁ + ω₂) / 2 < f₂_mx) :
    CoexistenceNetwork.freqOverlapRatio (cdf (uniformMeasure f₂_mn f₂_mx)) ω₂ ω₁ f₁ =
      ω₂ / (f₂_mx - f₂_mn) := by
  have hab : f₂_mn < f₂_mx := by linarith
  let _ : IsProbabilityMeasure (uniformMeasure f₂_mn f₂_mx) :=
    isProbabilityMeasure_uniformMeasure hab
  have h1 := CoexistenceNetwork.proposition_2_freq_overlap_ratio
    (uniformMeasure f₂_mn f₂_mx) hω₁ hω₂ f₁
  rw [integral_intervalOverlapLen_uniformMeasure hω₁ hω₂ hmin hmax] at h1
  have h2 : ω₁ * CoexistenceNetwork.freqOverlapRatio (cdf (uniformMeasure f₂_mn f₂_mx)) ω₂ ω₁ f₁ =
      ω₁ * (ω₂ / (f₂_mx - f₂_mn)) := by
    rw [h1]
    ring
  exact mul_left_cancel₀ hω₁.ne' h2

/-! ### Frequency-averaged success probability, coexistence degradation, and Table II witness -/

/-- The carrier-frequency averaged success probability (Eq. (13)) is nonnegative whenever the
carrier PDF and frequency-dependent success probability are nonnegative on `[f_{j,mn}, f_{j,mx}]`.
-/
theorem CoexistenceNetwork.avgSuccessProb_nonneg {K : ℕ} {net : CoexistenceNetwork K}
    (hnet : net.IsValid) (j : Fin K) {pdf_f p_sc_freq : ℝ → ℝ}
    (hpdf : ∀ x ∈ Set.Icc (net.classes j).freqMin (net.classes j).freqMax, 0 ≤ pdf_f x)
    (hpsc : ∀ x ∈ Set.Icc (net.classes j).freqMin (net.classes j).freqMax, 0 ≤ p_sc_freq x) :
    0 ≤ net.avgSuccessProb j pdf_f p_sc_freq := by
  obtain ⟨hcls, _, _, _, _⟩ := (CoexistenceNetwork.isValid_def net).mp hnet
  obtain ⟨_, _, hf_le, _, _, _, _⟩ := (DeviceClass.isValid_def (net.classes j)).mp (hcls j)
  rw [CoexistenceNetwork.avgSuccessProb_def]
  exact intervalIntegral.integral_nonneg hf_le
    fun x hx ↦ mul_nonneg (hpdf x hx) (hpsc x hx)

/-- The carrier-frequency averaged success probability (Eq. (13)) is at most `1` whenever `pdf_f`
is a normalized nonnegative density on `[f_{j,mn}, f_{j,mx}]` and `p_sc_freq x ≤ 1`. -/
theorem CoexistenceNetwork.avgSuccessProb_le_one {K : ℕ} {net : CoexistenceNetwork K}
    (hnet : net.IsValid) (j : Fin K) {pdf_f p_sc_freq : ℝ → ℝ}
    (hint_pdf : IntervalIntegrable pdf_f volume
      (net.classes j).freqMin (net.classes j).freqMax)
    (hint_prod : IntervalIntegrable (fun x ↦ pdf_f x * p_sc_freq x) volume
      (net.classes j).freqMin (net.classes j).freqMax)
    (hpdf_nn : ∀ x ∈ Set.Icc (net.classes j).freqMin (net.classes j).freqMax, 0 ≤ pdf_f x)
    (hpdf_one : ∫ x in (net.classes j).freqMin..(net.classes j).freqMax, pdf_f x = 1)
    (hpsc_le : ∀ x ∈ Set.Icc (net.classes j).freqMin (net.classes j).freqMax, p_sc_freq x ≤ 1) :
    net.avgSuccessProb j pdf_f p_sc_freq ≤ 1 := by
  obtain ⟨hcls, _, _, _, _⟩ := (CoexistenceNetwork.isValid_def net).mp hnet
  obtain ⟨_, _, hf_le, _, _, _, _⟩ := (DeviceClass.isValid_def (net.classes j)).mp (hcls j)
  rw [CoexistenceNetwork.avgSuccessProb_def, ← hpdf_one]
  refine intervalIntegral.integral_mono_on hf_le hint_prod hint_pdf fun x hx ↦ ?_
  calc
    pdf_f x * p_sc_freq x ≤ pdf_f x * 1 := mul_le_mul_of_nonneg_left (hpsc_le x hx) (hpdf_nn x hx)
    _ = pdf_f x := mul_one _

/-- **Strict performance degradation under coexisting interferers.**
Activating any interferer class `i` with positive spatial density, positive resource-sharing factor
`\mathcal{Z}(i, j) > 0`, and positive frequency overlap `υ_{i,j} > 0` strictly decreases the
Rayleigh transmission success probability at any positive link distance `d > 0` compared to the
configuration with class `i` silenced (`Function.update upsilon i 0`). -/
theorem CoexistenceNetwork.successProbRayleigh_strict_anti_interferer
    {K : ℕ} {net : CoexistenceNetwork K}
    (hnet : net.IsValid) (j i : Fin K) {d : ℝ} (hd : 0 < d)
    {upsilon : Fin K → ℝ}
    (hup : ∀ k, 0 ≤ upsilon k) (hup_i : 0 < upsilon i)
    (hlam_i : 0 < (net.classes i).deviceDensity)
    (horth_i : 0 < net.orthFactor i j) :
    net.successProbRayleigh j d upsilon <
      net.successProbRayleigh j d (Function.update upsilon i 0) := by
  obtain ⟨hcls, _, _, hth_pos, _⟩ := (CoexistenceNetwork.isValid_def net).mp hnet
  obtain ⟨hj_pow, _, _, _, _, _, _⟩ := (DeviceClass.isValid_def (net.classes j)).mp (hcls j)
  rw [CoexistenceNetwork.successProbRayleigh_def, CoexistenceNetwork.successProbRayleigh_def]
  have hσ_pos : 0 < net.sigma := net.sigma_pos hnet
  have hsinc_pos : 0 < normalizedSinc net.sigma :=
    normalizedSinc_pos_of_mem_Ioo hσ_pos (net.sigma_lt_one hnet)
  let g : (Fin K → ℝ) → Fin K → ℝ := fun u k ↦
    -net.timeActivity k j * (net.classes k).deviceDensity * Real.pi *
      (net.sinrThreshold * u k * (net.classes k).txPower /
        (net.classes j).txPower) ^ net.sigma *
      d ^ 2 / normalizedSinc net.sigma
  have hle : ∀ k ∈ (Finset.univ : Finset (Fin K)),
      g upsilon k ≤ g (Function.update upsilon i 0) k := by
    intro k _
    by_cases hki : k = i
    · subst hki
      dsimp only [g]
      rw [Function.update_self, mul_zero, zero_mul, zero_div, Real.zero_rpow hσ_pos.ne']
      simp only [mul_zero, zero_mul, zero_div]
      obtain ⟨hk_pow, _, _, _, _, hk_den, _⟩ :=
        (DeviceClass.isValid_def (net.classes k)).mp (hcls k)
      have hact : 0 ≤ net.timeActivity k j := net.timeActivity_nonneg hnet k j
      have hbase : 0 ≤ net.sinrThreshold * upsilon k * (net.classes k).txPower /
          (net.classes j).txPower :=
        div_nonneg (mul_nonneg (mul_nonneg hth_pos.le (hup k)) hk_pow.le) hj_pow.le
      have hnum : 0 ≤ net.timeActivity k j * (net.classes k).deviceDensity * Real.pi *
          (net.sinrThreshold * upsilon k * (net.classes k).txPower /
            (net.classes j).txPower) ^ net.sigma * d ^ 2 :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hact hk_den) Real.pi_pos.le)
          (Real.rpow_nonneg hbase _)) (sq_nonneg d)
      have hdiv : 0 ≤ net.timeActivity k j * (net.classes k).deviceDensity * Real.pi *
          (net.sinrThreshold * upsilon k * (net.classes k).txPower /
            (net.classes j).txPower) ^ net.sigma * d ^ 2 / normalizedSinc net.sigma :=
        div_nonneg hnum hsinc_pos.le
      calc
        -net.timeActivity k j * (net.classes k).deviceDensity * Real.pi *
            (net.sinrThreshold * upsilon k * (net.classes k).txPower /
              (net.classes j).txPower) ^ net.sigma * d ^ 2 / normalizedSinc net.sigma
          = -(net.timeActivity k j * (net.classes k).deviceDensity * Real.pi *
              (net.sinrThreshold * upsilon k * (net.classes k).txPower /
                (net.classes j).txPower) ^ net.sigma * d ^ 2 / normalizedSinc net.sigma) := by
            ring
        _ ≤ 0 := neg_nonpos.mpr hdiv
    · dsimp only [g]
      rw [Function.update_of_ne hki]
  have hlt_i : g upsilon i < g (Function.update upsilon i 0) i := by
    dsimp only [g]
    rw [Function.update_self, mul_zero, zero_mul, zero_div, Real.zero_rpow hσ_pos.ne']
    simp only [mul_zero, zero_mul, zero_div]
    obtain ⟨hi_pow, _, _, hi_T, hi_per, _, _⟩ :=
      (DeviceClass.isValid_def (net.classes i)).mp (hcls i)
    have hact_pos : 0 < net.timeActivity i j := by
      rw [CoexistenceNetwork.timeActivity_def]
      exact div_pos (mul_pos horth_i hi_T) hi_per
    have hbase_pos : 0 < net.sinrThreshold * upsilon i * (net.classes i).txPower /
        (net.classes j).txPower :=
      div_pos (mul_pos (mul_pos hth_pos hup_i) hi_pow) hj_pow
    have hnum_pos : 0 < net.timeActivity i j * (net.classes i).deviceDensity * Real.pi *
        (net.sinrThreshold * upsilon i * (net.classes i).txPower /
          (net.classes j).txPower) ^ net.sigma * d ^ 2 :=
      mul_pos (mul_pos (mul_pos (mul_pos hact_pos hlam_i) Real.pi_pos)
        (Real.rpow_pos_of_pos hbase_pos _)) (sq_pos_of_pos hd)
    have hdiv_pos : 0 < net.timeActivity i j * (net.classes i).deviceDensity * Real.pi *
        (net.sinrThreshold * upsilon i * (net.classes i).txPower /
          (net.classes j).txPower) ^ net.sigma * d ^ 2 / normalizedSinc net.sigma :=
      div_pos hnum_pos hsinc_pos
    calc
      -net.timeActivity i j * (net.classes i).deviceDensity * Real.pi *
          (net.sinrThreshold * upsilon i * (net.classes i).txPower /
            (net.classes j).txPower) ^ net.sigma * d ^ 2 / normalizedSinc net.sigma
        = -(net.timeActivity i j * (net.classes i).deviceDensity * Real.pi *
            (net.sinrThreshold * upsilon i * (net.classes i).txPower /
              (net.classes j).txPower) ^ net.sigma * d ^ 2 / normalizedSinc net.sigma) := by ring
      _ < 0 := neg_lt_zero.mpr hdiv_pos
  have hprod_lt :
      (∏ k : Fin K, Real.exp (g upsilon k)) <
        ∏ k : Fin K, Real.exp (g (Function.update upsilon i 0) k) := by
    rw [← Real.exp_sum, ← Real.exp_sum, Real.exp_lt_exp]
    exact Finset.sum_lt_sum hle ⟨i, Finset.mem_univ i, hlt_i⟩
  exact mul_lt_mul_of_pos_left hprod_lt (Real.exp_pos _)

/-- **Non-degenerate two-class Table II network witness.**
Instantiates `CoexistenceNetwork 2` with the Section IV / Table II parameters (`α = 4`,
`P_0 = 0.1` W [20 dBm], `P_1 = 1/40` W [14 dBm], `ω = 125000` Hz, `γ_{th} = 2` [3 dB],
`𝒩 = 10^{-12}` W, `λ_{i,b} = 10^{-2}` m⁻², `ξ_{i,j} = 0.01`, `υ_{i,j} = 0.1`) and certifies
`net.IsValid`, positive background noise, and strict success-probability degradation at `d = 100` m
when the interfering technology is active. -/
theorem exists_coexistence_network_witness :
    ∃ (net : CoexistenceNetwork 2) (upsilon : Fin 2 → ℝ),
      net.IsValid ∧
      0 < net.noisePower ∧
      (∀ i, 0 < upsilon i) ∧
      net.successProbRayleigh 0 100 upsilon <
        net.successProbRayleigh 0 100 (Function.update upsilon 1 0) := by
  let rtClass : DeviceClass :=
    { txPower := 1 / 10
      bandwidth := 125000
      freqMin := 868000000
      freqMax := 869000000
      txTime := 3 / 100
      genPeriod := 1
      deviceDensity := 1 / 100
      apDensity := 1 / 10000 }
  let itClass : DeviceClass :=
    { txPower := 1 / 40
      bandwidth := 125000
      freqMin := 868000000
      freqMax := 869000000
      txTime := 1 / 100
      genPeriod := 1
      deviceDensity := 1 / 100
      apDensity := 1 / 10000 }
  let net : CoexistenceNetwork 2 :=
    { classes := fun i ↦ if i = 0 then rtClass else itClass
      pathlossExp := 4
      noisePower := 1 / 10 ^ 12
      sinrThreshold := 2
      orthFactor := fun i j ↦ if i = j then 1 / 3 else 1 }
  let upsilon : Fin 2 → ℝ := fun _ ↦ 1 / 10
  have hnet : net.IsValid := by
    rw [CoexistenceNetwork.isValid_def]
    refine ⟨?_, by norm_num, by norm_num, by norm_num, ?_⟩
    · rw [Fin.forall_fin_two]
      exact ⟨by simp [net, rtClass, DeviceClass.isValid_def]; norm_num,
        by simp [net, itClass, DeviceClass.isValid_def]; norm_num⟩
    · rw [Fin.forall_fin_two]
      refine ⟨?_, ?_⟩
      · rw [Fin.forall_fin_two]
        exact ⟨by simp [net], by simp [net]⟩
      · rw [Fin.forall_fin_two]
        exact ⟨by simp [net], by simp [net]⟩
  have hup_pos : ∀ i : Fin 2, 0 < upsilon i := by
    rw [Fin.forall_fin_two]
    exact ⟨by norm_num [upsilon], by norm_num [upsilon]⟩
  refine ⟨net, upsilon, hnet, by norm_num [net], hup_pos, ?_⟩
  exact net.successProbRayleigh_strict_anti_interferer hnet 0 1 (by norm_num)
    (fun i ↦ (hup_pos i).le) (by norm_num [upsilon])
    (by simp [net, itClass]) (by simp [net])

end Papers.arxiv_1711_00581
