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

public import PaperLib.Probability.Cdf.Convolution
public import PaperLib.Probability.StochasticGeometry.PlanarShotNoise
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# System Model and Analytical Definitions for Coexisting Grant-Free IoT Networks

This module defines the wireless coexistence system model, cross-layer physical/MAC parameters,
and closed-form analytical expressions for transmission success probability, expected
frequency-band overlap ratio, experienced delay, battery lifetime, LoRa activity factors, and
multi-AP maximum-ratio combining (MRC) joint reception from Masoudi, Azari, Yavuz, and Cavdar,
*Grant-free Radio Access IoT Networks: Scalability Analysis in Coexistence Scenarios*
(`arXiv:1711.00581v1`).

## Main declarations

- `Papers.arxiv_1711_00581.DeviceClass`, `Papers.arxiv_1711_00581.DeviceClass.IsValid`:
  device-class radio and traffic parameters (`P_i`, `ω_i`, `f_{i,mn}`, `f_{i,mx}`, `T_i`,
  `\mathcal{T}_i`, `λ_{i,b}`, `λ_{i,a}`).
- `Papers.arxiv_1711_00581.CoexistenceNetwork`,
  `Papers.arxiv_1711_00581.CoexistenceNetwork.IsValid`: multi-class coexistence network with
  path-loss exponent `α`, noise power `\mathcal{N}`, SINR threshold `γ_{th}`, and orthogonality
  factors `\mathcal{Z}(i, j)`.
- `Papers.arxiv_1711_00581.CoexistenceNetwork.sigma`,
  `Papers.arxiv_1711_00581.CoexistenceNetwork.timeActivity`,
  `Papers.arxiv_1711_00581.CoexistenceNetwork.sinr`,
  `Papers.arxiv_1711_00581.CoexistenceNetwork.signalPower`,
  `Papers.arxiv_1711_00581.CoexistenceNetwork.classInterference`,
  `Papers.arxiv_1711_00581.CoexistenceNetwork.totalInterference`: SINR and planar shot-noise
  interference model.
- `Papers.arxiv_1711_00581.CoexistenceNetwork.successProbGeneral`,
  `Papers.arxiv_1711_00581.CoexistenceNetwork.successProbRayleigh`,
  `Papers.arxiv_1711_00581.CoexistenceNetwork.freqOverlapRatio`,
  `Papers.arxiv_1711_00581.CoexistenceNetwork.avgSuccessProb`: closed-form success probability
  and frequency-overlap formulas.
- `Papers.arxiv_1711_00581.experiencedDelay`, `Papers.arxiv_1711_00581.avgTransmissions`,
  `Papers.arxiv_1711_00581.energyPerPeriod`, `Papers.arxiv_1711_00581.batteryLifetime`:
  retransmission delay and battery lifetime KPIs.
- `Papers.arxiv_1711_00581.loraOrthFactor`, `Papers.arxiv_1711_00581.loraTimeActivity`,
  `Papers.arxiv_1711_00581.loraAckSuccessProb`: LoRa specialization and two-window ACK
  probability.
- `Papers.arxiv_1711_00581.mrcCombinedSinr`, `Papers.arxiv_1711_00581.scaledSinrCdf`,
  `Papers.arxiv_1711_00581.scaledSinrPdf`, `Papers.arxiv_1711_00581.jointReceptionCdf`,
  `Papers.arxiv_1711_00581.CoexistenceNetwork.jointReceptionSuccessProb`: multi-AP MRC joint
  reception definitions.

## Source correspondence

- `LoWPowerWA.tex`, Section II (`\label{sectionII}`) and Table I (`\label{AnaR}`):
  `Papers.arxiv_1711_00581.DeviceClass`, `Papers.arxiv_1711_00581.CoexistenceNetwork`,
  `Papers.arxiv_1711_00581.CoexistenceNetwork.sigma`,
  `Papers.arxiv_1711_00581.CoexistenceNetwork.timeActivity`.
- `LoWPowerWA.tex`, Section III-A (`\label{sectionIII}`), Eqs. (1), (2), (5), (9), (10), and (13)
  (`\label{PSuccess}`, `\label{PsuccessCalc0}`, `\label{eq2t}`, `\label{PsuccessCalc0_R}`,
  `\label{p1}`, `\label{hazf}`):
  `Papers.arxiv_1711_00581.CoexistenceNetwork.sinr`,
  `Papers.arxiv_1711_00581.CoexistenceNetwork.signalPower`,
  `Papers.arxiv_1711_00581.CoexistenceNetwork.classInterference`,
  `Papers.arxiv_1711_00581.CoexistenceNetwork.totalInterference`,
  `Papers.arxiv_1711_00581.CoexistenceNetwork.successProbGeneral`,
  `Papers.arxiv_1711_00581.CoexistenceNetwork.successProbRayleigh`,
  `Papers.arxiv_1711_00581.CoexistenceNetwork.freqOverlapRatio`,
  `Papers.arxiv_1711_00581.CoexistenceNetwork.avgSuccessProb`.
- `LoWPowerWA.tex`, Section III-B (`\label{dr}`), Eqs. (14)--(16) (`\label{dn}`, `\label{bn}`):
  `Papers.arxiv_1711_00581.experiencedDelay`, `Papers.arxiv_1711_00581.avgTransmissions`,
  `Papers.arxiv_1711_00581.energyPerPeriod`, `Papers.arxiv_1711_00581.batteryLifetime`.
- `LoWPowerWA.tex`, Section III-C, Eqs. (17)--(18) (`\label{prob}`):
  `Papers.arxiv_1711_00581.loraOrthFactor`, `Papers.arxiv_1711_00581.loraTimeActivity`,
  `Papers.arxiv_1711_00581.loraAckSuccessProb`.
- `LoWPowerWA.tex`, Section III-D (`\label{mul}`), Eq. (19) (`\label{eqo}`):
  `Papers.arxiv_1711_00581.mrcCombinedSinr`, `Papers.arxiv_1711_00581.scaledSinrCdf`,
  `Papers.arxiv_1711_00581.scaledSinrPdf`, `Papers.arxiv_1711_00581.jointReceptionCdf`,
  `Papers.arxiv_1711_00581.CoexistenceNetwork.jointReceptionSuccessProb`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace Papers.arxiv_1711_00581

/-! ### System model parameters (Section II, Table I) -/

/-- Radio, spectral, timing, and spatial-density parameters of a device class `i` in a grant-free
coexistence network (`P_i`, `ω_i`, `f_{i,mn}`, `f_{i,mx}`, `T_i`, `\mathcal{T}_i`, `λ_{i,b}`,
`λ_{i,a}`). -/
structure DeviceClass where
  /-- Transmit power `P_i` (in Watts) of each class `i` device. -/
  txPower : ℝ
  /-- Signal bandwidth `ω_i` (in Hz) of a packet from class `i`. -/
  bandwidth : ℝ
  /-- Lower carrier frequency bound `f_{i,mn}` (in Hz). -/
  freqMin : ℝ
  /-- Upper carrier frequency bound `f_{i,mx}` (in Hz). -/
  freqMax : ℝ
  /-- Packet transmission duration `T_i` (in seconds). -/
  txTime : ℝ
  /-- Average inter-packet generation period `\mathcal{T}_i` (in seconds). -/
  genPeriod : ℝ
  /-- Spatial Poisson point process density `λ_{i,b}` of class `i` devices. -/
  deviceDensity : ℝ
  /-- Spatial Poisson point process density `λ_{i,a}` of class `i` access points. -/
  apDensity : ℝ

/-- Physical positivity and ordering conditions for a valid device class `c`. -/
def DeviceClass.IsValid (c : DeviceClass) : Prop :=
  0 < c.txPower ∧ 0 < c.bandwidth ∧ c.freqMin ≤ c.freqMax ∧
  0 < c.txTime ∧ 0 < c.genPeriod ∧ 0 ≤ c.deviceDensity ∧ 0 ≤ c.apDensity

@[simp]
theorem DeviceClass.isValid_def (c : DeviceClass) :
    c.IsValid ↔
      0 < c.txPower ∧ 0 < c.bandwidth ∧ c.freqMin ≤ c.freqMax ∧
      0 < c.txTime ∧ 0 < c.genPeriod ∧ 0 ≤ c.deviceDensity ∧ 0 ≤ c.apDensity :=
  Iff.rfl

/-- Multi-class grant-free IoT coexistence network with `K` device classes sharing spectrum over
`ℝ²` under power-law path loss with exponent `α`, background noise `\mathcal{N}`, SINR decoding
threshold `γ_{th}`, and intra- and inter-technology orthogonality factors `\mathcal{Z}(i, j)`. -/
structure CoexistenceNetwork (K : ℕ) where
  /-- Per-class device and access-point parameters for classes `0, ..., K - 1`. -/
  classes : Fin K → DeviceClass
  /-- Path-loss exponent `α > 2`. -/
  pathlossExp : ℝ
  /-- Thermal background noise power `\mathcal{N}` at the receiver. -/
  noisePower : ℝ
  /-- Minimum required SINR threshold `γ_{th}` for successful packet decoding. -/
  sinrThreshold : ℝ
  /-- Resource-sharing factor `\mathcal{Z}(i, j)` (`1` across distinct technologies, inverse of
  orthogonal channel/code count within the same technology). -/
  orthFactor : Fin K → Fin K → ℝ

/-- Standing physical well-formedness conditions on a `K`-class coexistence network. -/
def CoexistenceNetwork.IsValid {K : ℕ} (net : CoexistenceNetwork K) : Prop :=
  (∀ i, (net.classes i).IsValid) ∧
  2 < net.pathlossExp ∧
  0 ≤ net.noisePower ∧
  0 < net.sinrThreshold ∧
  (∀ i j, 0 ≤ net.orthFactor i j)

@[simp]
theorem CoexistenceNetwork.isValid_def {K : ℕ} (net : CoexistenceNetwork K) :
    net.IsValid ↔
      (∀ i, (net.classes i).IsValid) ∧
      2 < net.pathlossExp ∧
      0 ≤ net.noisePower ∧
      0 < net.sinrThreshold ∧
      (∀ i j, 0 ≤ net.orthFactor i j) :=
  Iff.rfl

/-- Spatial-path-loss ratio `σ = 2 / α` (Table I). -/
def CoexistenceNetwork.sigma {K : ℕ} (net : CoexistenceNetwork K) : ℝ :=
  2 / net.pathlossExp

theorem CoexistenceNetwork.sigma_def {K : ℕ} (net : CoexistenceNetwork K) :
    net.sigma = 2 / net.pathlossExp :=
  (rfl)

/-- Time activity factor `ξ_{i,j} = \mathcal{Z}(i, j) * T_i / \mathcal{T}_i` of class `i` devices
relative to class `j` devices. -/
def CoexistenceNetwork.timeActivity {K : ℕ} (net : CoexistenceNetwork K) (i j : Fin K) : ℝ :=
  net.orthFactor i j * (net.classes i).txTime / (net.classes i).genPeriod

theorem CoexistenceNetwork.timeActivity_def {K : ℕ} (net : CoexistenceNetwork K) (i j : Fin K) :
    net.timeActivity i j =
      net.orthFactor i j * (net.classes i).txTime / (net.classes i).genPeriod :=
  (rfl)

/-! ### SINR, shot-noise interference, and success probabilities (Section III-A) -/

/-- Signal-to-interference-plus-noise ratio `γ = \mathcal{S} / (\mathcal{I} + \mathcal{N})`. -/
def CoexistenceNetwork.sinr {K : ℕ} (net : CoexistenceNetwork K) (sig interf : ℝ) : ℝ :=
  sig / (interf + net.noisePower)

theorem CoexistenceNetwork.sinr_def {K : ℕ} (net : CoexistenceNetwork K) (sig interf : ℝ) :
    net.sinr sig interf = sig / (interf + net.noisePower) :=
  (rfl)

/-- Received desired signal power `\mathcal{S} = h_0 * d^{-α} * P_j` from a class `j` device at
distance `d` with fading power gain `h_0`. -/
def CoexistenceNetwork.signalPower {K : ℕ} (net : CoexistenceNetwork K)
    (j : Fin K) (d h₀ : ℝ) : ℝ :=
  h₀ * d ^ (-net.pathlossExp) * (net.classes j).txPower

theorem CoexistenceNetwork.signalPower_def {K : ℕ} (net : CoexistenceNetwork K)
    (j : Fin K) (d h₀ : ℝ) :
    net.signalPower j d h₀ = h₀ * d ^ (-net.pathlossExp) * (net.classes j).txPower :=
  (rfl)

/-- Aggregated interference `\mathcal{I}_{i,j} = υ_{i,j} P_i I_α(M_i)` from class `i` interferers
with frequency overlap factor `υ_{i,j}` on a tagged class `j` packet. -/
def CoexistenceNetwork.classInterference {K : ℕ} {Ω : Type*} (net : CoexistenceNetwork K)
    (i : Fin K) (upsilon : ℝ) (M : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ)) (ω : Ω) : ℝ :=
  upsilon * (net.classes i).txPower * (planarPowerLawShotNoise M net.pathlossExp ω).toReal

theorem CoexistenceNetwork.classInterference_def {K : ℕ} {Ω : Type*} (net : CoexistenceNetwork K)
    (i : Fin K) (upsilon : ℝ) (M : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ)) (ω : Ω) :
    net.classInterference i upsilon M ω =
      upsilon * (net.classes i).txPower * (planarPowerLawShotNoise M net.pathlossExp ω).toReal :=
  (rfl)

/-- Total aggregated interference `\mathcal{I}_j = ∑_{i=1}^K \mathcal{I}_{i,j}` across all `K`
classes on a tagged class `j` packet (Eq. (5)). -/
def CoexistenceNetwork.totalInterference {K : ℕ} {Ω : Type*} (net : CoexistenceNetwork K)
    (upsilon : Fin K → ℝ) (M : Fin K → Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ)) (ω : Ω) : ℝ :=
  ∑ i : Fin K, net.classInterference i (upsilon i) (M i) ω

theorem CoexistenceNetwork.totalInterference_def {K : ℕ} {Ω : Type*} (net : CoexistenceNetwork K)
    (upsilon : Fin K → ℝ) (M : Fin K → Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ)) (ω : Ω) :
    net.totalInterference upsilon M ω =
      ∑ i : Fin K, net.classInterference i (upsilon i) (M i) ω :=
  (rfl)

/-- Closed-form transmission success probability `\mathcal{P}_{sc}(j, d, γ_{th}, f_j)` under
general fading mark laws `μ_h` with fractional moments `m_h i = \mathbb{E}[h_i^σ]`
(Proposition III.1, Eq. (2)). -/
def CoexistenceNetwork.successProbGeneral {K : ℕ} (net : CoexistenceNetwork K)
    (j : Fin K) (d : ℝ) (upsilon : Fin K → ℝ) (fadingMoment : Fin K → ℝ) : ℝ :=
  Real.exp (-net.sinrThreshold * d ^ net.pathlossExp * net.noisePower /
    (net.classes j).txPower) *
  ∏ i : Fin K, Real.exp (-net.timeActivity i j * (net.classes i).deviceDensity * Real.pi *
    (net.sinrThreshold * upsilon i * (net.classes i).txPower /
      (net.classes j).txPower) ^ net.sigma *
    fadingMoment i * Real.Gamma (1 - net.sigma) * d ^ 2)

theorem CoexistenceNetwork.successProbGeneral_def {K : ℕ} (net : CoexistenceNetwork K)
    (j : Fin K) (d : ℝ) (upsilon : Fin K → ℝ) (fadingMoment : Fin K → ℝ) :
    net.successProbGeneral j d upsilon fadingMoment =
      Real.exp (-net.sinrThreshold * d ^ net.pathlossExp * net.noisePower /
        (net.classes j).txPower) *
      ∏ i : Fin K, Real.exp (-net.timeActivity i j * (net.classes i).deviceDensity * Real.pi *
        (net.sinrThreshold * upsilon i * (net.classes i).txPower /
          (net.classes j).txPower) ^ net.sigma *
        fadingMoment i * Real.Gamma (1 - net.sigma) * d ^ 2) :=
  (rfl)

/-- Closed-form transmission success probability `\mathcal{P}_{sc}(j, d, γ_{th}, f_j)` under
unit-mean exponential (Rayleigh power) fading (Eq. (9)). -/
def CoexistenceNetwork.successProbRayleigh {K : ℕ} (net : CoexistenceNetwork K)
    (j : Fin K) (d : ℝ) (upsilon : Fin K → ℝ) : ℝ :=
  Real.exp (-net.sinrThreshold * d ^ net.pathlossExp * net.noisePower /
    (net.classes j).txPower) *
  ∏ i : Fin K, Real.exp (-net.timeActivity i j * (net.classes i).deviceDensity * Real.pi *
    (net.sinrThreshold * upsilon i * (net.classes i).txPower /
      (net.classes j).txPower) ^ net.sigma *
    d ^ 2 / normalizedSinc net.sigma)

theorem CoexistenceNetwork.successProbRayleigh_def {K : ℕ} (net : CoexistenceNetwork K)
    (j : Fin K) (d : ℝ) (upsilon : Fin K → ℝ) :
    net.successProbRayleigh j d upsilon =
      Real.exp (-net.sinrThreshold * d ^ net.pathlossExp * net.noisePower /
        (net.classes j).txPower) *
      ∏ i : Fin K, Real.exp (-net.timeActivity i j * (net.classes i).deviceDensity * Real.pi *
        (net.sinrThreshold * upsilon i * (net.classes i).txPower /
          (net.classes j).txPower) ^ net.sigma *
        d ^ 2 / normalizedSinc net.sigma) :=
  (rfl)

/-- Expected frequency-band overlap ratio `\mathcal{F}(G_{f_2}, ω_2, ω_1, f_1)` between a tagged
packet at carrier `f_1` of bandwidth `ω_1` and an interfering packet of bandwidth `ω_2` whose
carrier `f_2` has CDF `G_{f_2}` (Proposition III.2, Eq. (10)). -/
def CoexistenceNetwork.freqOverlapRatio (G_f₂ : ℝ → ℝ) (ω₂ ω₁ f₁ : ℝ) : ℝ :=
  (∫ x in (0 : ℝ)..min ω₁ ω₂,
    (G_f₂ (f₁ + (ω₁ + ω₂) / 2 - x) - G_f₂ (f₁ - (ω₁ + ω₂) / 2 + x))) / ω₁

theorem CoexistenceNetwork.freqOverlapRatio_def (G_f₂ : ℝ → ℝ) (ω₂ ω₁ f₁ : ℝ) :
    CoexistenceNetwork.freqOverlapRatio G_f₂ ω₂ ω₁ f₁ =
      (∫ x in (0 : ℝ)..min ω₁ ω₂,
        (G_f₂ (f₁ + (ω₁ + ω₂) / 2 - x) - G_f₂ (f₁ - (ω₁ + ω₂) / 2 + x))) / ω₁ :=
  (rfl)

/-- Carrier-frequency averaged transmission success probability `\mathcal{P}_{sc}(j, d, γ_{th})`
integrated over `[f_{j,mn}, f_{j,mx}]` against carrier PDF `\mathcal{G}_{f_j}` (Eq. (13)). -/
def CoexistenceNetwork.avgSuccessProb {K : ℕ} (net : CoexistenceNetwork K)
    (j : Fin K) (pdf_f : ℝ → ℝ) (p_sc_freq : ℝ → ℝ) : ℝ :=
  ∫ x in (net.classes j).freqMin..(net.classes j).freqMax, pdf_f x * p_sc_freq x

theorem CoexistenceNetwork.avgSuccessProb_def {K : ℕ} (net : CoexistenceNetwork K)
    (j : Fin K) (pdf_f : ℝ → ℝ) (p_sc_freq : ℝ → ℝ) :
    net.avgSuccessProb j pdf_f p_sc_freq =
      ∫ x in (net.classes j).freqMin..(net.classes j).freqMax, pdf_f x * p_sc_freq x :=
  (rfl)

/-! ### Delay and battery lifetime KPIs (Section III-B, Eqs. (14)--(16)) -/

/-- Average experienced packet delay `D_j` over up to `N_{tx}` transmission attempts with packet
duration `T_j`, inter-retransmission wait `T_{w_j}`, and per-attempt success probability `p_{sc}`
(Eq. (14)). -/
def experiencedDelay (N_tx : ℕ) (T_j T_wj p_sc : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N_tx, ((n : ℝ) * T_j + ((n : ℝ) - 1) * T_wj) * p_sc * (1 - p_sc) ^ (n - 1)

theorem experiencedDelay_def (N_tx : ℕ) (T_j T_wj p_sc : ℝ) :
    experiencedDelay N_tx T_j T_wj p_sc =
      ∑ n ∈ Finset.Icc 1 N_tx,
        ((n : ℝ) * T_j + ((n : ℝ) - 1) * T_wj) * p_sc * (1 - p_sc) ^ (n - 1) :=
  (rfl)

/-- Average number of transmissions `\bar{n}_j` over up to `N_{tx}` attempts when each round
succeeds with probability `p_{sc} * p_{ack}` (Eq. (16)). -/
def avgTransmissions (N_tx : ℕ) (p_sc p_ack : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N_tx, (n : ℝ) * (p_sc * p_ack) * (1 - p_sc * p_ack) ^ (n - 1)

theorem avgTransmissions_def (N_tx : ℕ) (p_sc p_ack : ℝ) :
    avgTransmissions N_tx p_sc p_ack =
      ∑ n ∈ Finset.Icc 1 N_tx, (n : ℝ) * (p_sc * p_ack) * (1 - p_sc * p_ack) ^ (n - 1) :=
  (rfl)

/-- Average device energy consumption `\mathcal{E}_{j,b}` per reporting period (Section III-B). -/
def energyPerPeriod (P_c η P_j T_aj T_j T_w P_r T_ack n_bar : ℝ) : ℝ :=
  P_c * T_aj + (P_c + η * P_j) * T_j * n_bar +
  (n_bar - 1) * (P_c * T_w + P_r * T_ack) + P_r * T_ack

theorem energyPerPeriod_def (P_c η P_j T_aj T_j T_w P_r T_ack n_bar : ℝ) :
    energyPerPeriod P_c η P_j T_aj T_j T_w P_r T_ack n_bar =
      P_c * T_aj + (P_c + η * P_j) * T_j * n_bar +
      (n_bar - 1) * (P_c * T_w + P_r * T_ack) + P_r * T_ack :=
  (rfl)

/-- Expected battery lifetime `L_j = E_j * \mathcal{T}_j / \mathcal{E}_{j,b}` for battery capacity
`E_j` and reporting period `\mathcal{T}_j` (Section III-B, Eq. (15)). -/
def batteryLifetime (E_j T_period E_jb : ℝ) : ℝ :=
  E_j * T_period / E_jb

theorem batteryLifetime_def (E_j T_period E_jb : ℝ) :
    batteryLifetime E_j T_period E_jb = E_j * T_period / E_jb :=
  (rfl)

/-! ### LoRa specialization (Section III-C, Eqs. (17)--(18)) -/

/-- Intra-technology orthogonality factor `(\mathcal{C} * |SF|)^{-1}` for LoRa with `\mathcal{C}`
frequency channels and `|SF|` spreading factors. -/
def loraOrthFactor (numChannels numSF : ℕ) : ℝ :=
  (1 / (numChannels : ℝ)) * (1 / (numSF : ℝ))

theorem loraOrthFactor_def (numChannels numSF : ℕ) :
    loraOrthFactor numChannels numSF = (1 / (numChannels : ℝ)) * (1 / (numSF : ℝ)) :=
  (rfl)

/-- LoRa time activity factor `ξ_{i,j} = (1 / \mathcal{C}) * (1 / |SF|) * (T_i / \mathcal{T}_i)`
(Eq. (17)). -/
def loraTimeActivity (numChannels numSF : ℕ) (T_i T_period : ℝ) : ℝ :=
  (1 / (numChannels : ℝ)) * (1 / (numSF : ℝ)) * (T_i / T_period)

theorem loraTimeActivity_def (numChannels numSF : ℕ) (T_i T_period : ℝ) :
    loraTimeActivity numChannels numSF T_i T_period =
      (1 / (numChannels : ℝ)) * (1 / (numSF : ℝ)) * (T_i / T_period) :=
  (rfl)

/-- Two-window LoRa ACK reception probability
`\mathcal{P}_{ack} = \mathcal{P}_{ack,1} + \mathcal{P}_{ack,2}`
`- \mathcal{P}_{ack,1} \mathcal{P}_{ack,2}` (Section III-C, Eq. (18)). -/
def loraAckSuccessProb (p_ack₁ p_ack₂ : ℝ) : ℝ :=
  p_ack₁ + p_ack₂ - p_ack₁ * p_ack₂

theorem loraAckSuccessProb_def (p_ack₁ p_ack₂ : ℝ) :
    loraAckSuccessProb p_ack₁ p_ack₂ = p_ack₁ + p_ack₂ - p_ack₁ * p_ack₂ :=
  (rfl)

/-! ### Multi-AP MRC joint reception (Section III-D, Eq. (19)) -/

/-- Maximum-ratio combining (MRC) effective SINR
`H(Γ, Π) = ∑_{m=1}^{\mathcal{M}} p^{av}_{m,j} γ_{m,j}` across `\mathcal{M}` cooperating access
points with listening availabilities `p^{av}_{m,j}` and received SINRs `γ_{m,j}`
(Section III-D). -/
def mrcCombinedSinr {M : ℕ} (avail sinrVec : Fin M → ℝ) : ℝ :=
  ∑ m : Fin M, avail m * sinrVec m

theorem mrcCombinedSinr_def {M : ℕ} (avail sinrVec : Fin M → ℝ) :
    mrcCombinedSinr avail sinrVec = ∑ m : Fin M, avail m * sinrVec m :=
  (rfl)

/-- Cumulative distribution function `G_{p^{av}_{m,j} γ_{m,j}}(x)` of the availability-weighted
SINR at AP `m` on `[0, ∞)` (zero on `(-∞, 0)`), given single-AP survival probability
`p_sc_thresh θ` at SINR threshold `θ` (Section III-D). -/
def scaledSinrCdf (p_av : ℝ) (p_sc_thresh : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x < 0 then 0 else 1 - p_sc_thresh (x / p_av)

theorem scaledSinrCdf_def (p_av : ℝ) (p_sc_thresh : ℝ → ℝ) (x : ℝ) :
    scaledSinrCdf p_av p_sc_thresh x = if x < 0 then 0 else 1 - p_sc_thresh (x / p_av) :=
  (rfl)

/-- Probability density function `\mathcal{G}_{p^{av}_{m,j} γ_{m,j}}(x)` on `(0, ∞)` (zero on
`(-∞, 0]`) obtained by differentiating `scaledSinrCdf` with respect to `x` (Section III-D). -/
def scaledSinrPdf (p_av : ℝ) (p_sc_thresh : ℝ → ℝ) (x : ℝ) : ℝ :=
  if 0 < x then deriv (scaledSinrCdf p_av p_sc_thresh) x else 0

theorem scaledSinrPdf_def (p_av : ℝ) (p_sc_thresh : ℝ → ℝ) (x : ℝ) :
    scaledSinrPdf p_av p_sc_thresh x =
      if 0 < x then deriv (scaledSinrCdf p_av p_sc_thresh) x else 0 :=
  (rfl)

/-- Joint reception combined-SINR CDF `G_{H(Γ,Π)}(x)` for `M + 1` cooperating APs via iterated
convolution of the first AP's CDF with the remaining APs' densities (Section III-D). -/
def jointReceptionCdf {M : ℕ} (avail : Fin (M + 1) → ℝ)
    (p_sc_thresh : Fin (M + 1) → ℝ → ℝ) (x : ℝ) : ℝ :=
  cdfPdfConvList
    (scaledSinrCdf (avail 0) (p_sc_thresh 0))
    (List.ofFn fun k : Fin M ↦ scaledSinrPdf (avail k.succ) (p_sc_thresh k.succ)) x

theorem jointReceptionCdf_def {M : ℕ} (avail : Fin (M + 1) → ℝ)
    (p_sc_thresh : Fin (M + 1) → ℝ → ℝ) (x : ℝ) :
    jointReceptionCdf avail p_sc_thresh x =
      cdfPdfConvList
        (scaledSinrCdf (avail 0) (p_sc_thresh 0))
        (List.ofFn fun k : Fin M ↦ scaledSinrPdf (avail k.succ) (p_sc_thresh k.succ)) x :=
  (rfl)

/-- Carrier-frequency averaged joint reception success probability `\mathcal{P}_{sc}(j, d, γ_{th})`
across `[f_{j,mn}, f_{j,mx}]` (Eq. (19)). -/
def CoexistenceNetwork.jointReceptionSuccessProb {K : ℕ} (net : CoexistenceNetwork K)
    (j : Fin K) (pdf_f : ℝ → ℝ) (joint_cdf_freq : ℝ → ℝ → ℝ) : ℝ :=
  ∫ x in (net.classes j).freqMin..(net.classes j).freqMax,
    pdf_f x * (1 - joint_cdf_freq x net.sinrThreshold)

theorem CoexistenceNetwork.jointReceptionSuccessProb_def {K : ℕ} (net : CoexistenceNetwork K)
    (j : Fin K) (pdf_f : ℝ → ℝ) (joint_cdf_freq : ℝ → ℝ → ℝ) :
    net.jointReceptionSuccessProb j pdf_f joint_cdf_freq =
      ∫ x in (net.classes j).freqMin..(net.classes j).freqMax,
        pdf_f x * (1 - joint_cdf_freq x net.sinrThreshold) :=
  (rfl)

end Papers.arxiv_1711_00581
