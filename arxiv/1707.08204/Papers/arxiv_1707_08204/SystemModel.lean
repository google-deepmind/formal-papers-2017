module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaohui Yang, Cunhua Pan, Wei Xu, Yijin
   Pan, Ming Chen, Maged Elkashlan, "Power Control for Multi-Cell Networks with Non-Orthogonal
   Multiple Access", arXiv:1707.08204 (v2), https://arxiv.org/abs/1707.08204. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.Monotone.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Cell NOMA and MIMO-NOMA System Models and Problem Formulation

Formalization of the downlink multi-cell non-orthogonal multiple access (NOMA) system models,
successive interference cancellation (SIC) achievable rates, effective interference kernels, and
joint power-control feasibility problem from Zhaohui Yang, Cunhua Pan, Wei Xu, Yijin Pan,
Ming Chen, and Maged Elkashlan, "Power Control for Multi-Cell Networks with Non-Orthogonal
Multiple Access" (`arXiv:1707.08204v2`).

## Main declarations

- `MultiCellNOMA`: SISO multi-cell NOMA network parameters with sorted direct channel gains,
  cross-cell channel gains, per-user rate demands, and per-BS power budgets, together with
  `MultiCellNOMA.directGain`, `MultiCellNOMA.totalBandwidth`, `MultiCellNOMA.UserPower`,
  `MultiCellNOMA.SubchannelPower`, and `MultiCellNOMA.subchannelTotalPower`.
- `MIMOMultiCellNOMA`: MIMO-NOMA multi-cell network parameters with cluster-level zero-forcing
  detection vectors `detectVec` (`zeroForcing`) and sorted effective direct channel gains,
  together with `MIMOMultiCellNOMA.effectiveDirectGain`, `MIMOMultiCellNOMA.UserPower`,
  `MIMOMultiCellNOMA.ClusterPower`, and `MIMOMultiCellNOMA.clusterTotalPower`.
- `IsNOMAInterferenceKernel`, `isNOMAInterferenceKernel_iff`: abstract specification of a
  NOMA effective interference kernel (strict positivity, monotonicity, strict scalability for
  `1 < c`, and antitonicity in the sorted user index `j`).
- `MultiCellNOMA.interferenceTerm`, `MultiCellNOMA.isNOMAInterferenceKernel`,
  `MIMOMultiCellNOMA.interferenceTerm`, `MIMOMultiCellNOMA.isNOMAInterferenceKernel`: worst-case
  SIC-normalized interference terms `H_{ijm}` and proof that both satisfy
  `IsNOMAInterferenceKernel`.
- `MultiCellNOMA.detectRate`, `MultiCellNOMA.achievableRate`,
  `MultiCellNOMA.achievableRate_eq_inf_detectRate`, `logb_rate_ge_iff`,
  `MultiCellNOMA.achievableRate_ge_iff`, `MIMOMultiCellNOMA.detectRate`,
  `MIMOMultiCellNOMA.achievableRate`, `MIMOMultiCellNOMA.achievableRate_eq_inf_detectRate`,
  `MIMOMultiCellNOMA.achievableRate_ge_iff`: SIC detection and achievable user rates together
  with the linear rate-demand reformulation.
- `IsMasterFeasible`, `MultiCellNOMA.IsMasterFeasible`, `MultiCellNOMA.isMasterFeasible_iff_rate`,
  `MIMOMultiCellNOMA.IsMasterFeasible`: feasible region of the multi-cell NOMA power-control
  master problem.
- `sampleTwoCellNetwork`, `sampleTwoCellNetwork_isMasterFeasible`,
  `exists_feasible_multiCellNOMA`, `sampleTwoCellMIMONetwork`,
  `sampleTwoCellMIMONetwork_isMasterFeasible`: non-degenerate two-cell, two-subchannel/cluster,
  two-user-per-group witnesses with positive cross-cell interference.

## Source correspondence

- Section II (System Model and Problem Formulation, eqs. (1)–(8)):
  - Bandwidth partitioning $B = B_{\mathrm{total}} / M$ and user sorting: `MultiCellNOMA`.
  - SIC detection rate $r_{ijlm}$ and achievable rate $r_{ijm} = \min_{l \ge j} r_{iljm}$
    with effective interference $H_{ijm}$: `MultiCellNOMA.detectRate`,
    `MultiCellNOMA.achievableRate`, `MultiCellNOMA.achievableRate_eq_inf_detectRate`,
    `MultiCellNOMA.interferenceTerm`.
  - Linearization of $r_{ijm} \ge R_{ijm}$: `logb_rate_ge_iff`,
    `MultiCellNOMA.achievableRate_ge_iff`.
  - Master power-control problem constraints: `IsMasterFeasible`,
    `MultiCellNOMA.IsMasterFeasible`, `MultiCellNOMA.isMasterFeasible_iff_rate`.
- Section III-C (eq. (12)):
  - Antitonicity $H_{i(j-1)m} \ge H_{ijm}$ and standard interference properties:
    `IsNOMAInterferenceKernel`, `MultiCellNOMA.isNOMAInterferenceKernel`.
- Section V (Extension to MIMO-NOMA Systems, eqs. (26)–(32)):
  - MIMO-NOMA system model, zero-forcing detection vectors, effective interference
    $H^{\mathrm{MIMO}}_{ijm}$, and SIC rates: `MIMOMultiCellNOMA`,
    `MIMOMultiCellNOMA.interferenceTerm`, `MIMOMultiCellNOMA.isNOMAInterferenceKernel`,
    `MIMOMultiCellNOMA.detectRate`, `MIMOMultiCellNOMA.achievableRate`,
    `MIMOMultiCellNOMA.achievableRate_eq_inf_detectRate`, `MIMOMultiCellNOMA.IsMasterFeasible`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace Papers.arxiv_1707_08204

/-! ### Auxiliary Index Sets and Scalar Rate-Linearization Lemma -/

/-- The nonempty finite set `{l : Fin n | j ≤ l}` of users on the same subchannel or cluster
whose channel gain is at least that of user `j` (and who therefore decode user `j`'s message
during successive interference cancellation). -/
def strongerUsers (n : ℕ) (j : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun l ↦ j ≤ l)

/-- Definitional unfolding of `strongerUsers`. -/
theorem strongerUsers_def (n : ℕ) (j : Fin n) :
    strongerUsers n j = Finset.univ.filter (fun l ↦ j ≤ l) :=
  rfl

/-- Membership characterization for `strongerUsers`. -/
@[simp, grind =]
theorem mem_strongerUsers_iff {n : ℕ} {j l : Fin n} :
    l ∈ strongerUsers n j ↔ j ≤ l := by
  simp [strongerUsers]

/-- `strongerUsers n j` is nonempty because `j` belongs to it. -/
theorem strongerUsers_nonempty {n : ℕ} (j : Fin n) :
    (strongerUsers n j).Nonempty :=
  ⟨j, mem_strongerUsers_iff.mpr le_rfl⟩

/-- `strongerUsers` is antitone in the threshold user index `j`: if `j₁ ≤ j₂`, then every user
stronger than `j₂` is also stronger than `j₁`. -/
theorem strongerUsers_subset_of_le {n : ℕ} {j₁ j₂ : Fin n} (hle : j₁ ≤ j₂) :
    strongerUsers n j₂ ⊆ strongerUsers n j₁ := by
  intro l hl
  rw [mem_strongerUsers_iff] at hl ⊢
  exact le_trans hle hl

/-- Equivalence between the Shannon base-2 rate requirement
`B * Real.logb 2 (1 + P / (S + H)) ≥ R` and the linear power inequality
`P ≥ (2 ^ (R / B) - 1) * (S + H)` for `B > 0`, `H > 0`, `P ≥ 0`, and `S ≥ 0`. -/
theorem logb_rate_ge_iff {B H P S R : ℝ}
    (hB : 0 < B) (hH : 0 < H) (hP : 0 ≤ P) (hS : 0 ≤ S) :
    B * Real.logb 2 (1 + P / (S + H)) ≥ R ↔ P ≥ (2 ^ (R / B) - 1) * (S + H) := by
  have hSH : 0 < S + H := add_pos_of_nonneg_of_pos hS hH
  have harg : 0 < 1 + P / (S + H) := add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg hP hSH.le)
  have htwo : (1 : ℝ) < 2 := by norm_num
  have h1 : R / B ≤ Real.logb 2 (1 + P / (S + H)) ↔ (2 : ℝ) ^ (R / B) ≤ 1 + P / (S + H) :=
    Real.le_logb_iff_rpow_le htwo harg
  have h2 : (2 : ℝ) ^ (R / B) ≤ 1 + P / (S + H) ↔ (2 : ℝ) ^ (R / B) - 1 ≤ P / (S + H) :=
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  change R ≤ B * Real.logb 2 (1 + P / (S + H)) ↔ (2 ^ (R / B) - 1) * (S + H) ≤ P
  rw [← div_le_iff₀' hB, h1, h2, le_div_iff₀ hSH]

/-! ### SISO Multi-Cell NOMA System Model -/

/-- Downlink multi-cell SISO-NOMA network model with `numBS` base stations, `numSubchannels`
orthogonal subchannels of equal bandwidth `subchannelBandwidth`, `usersPerSubchannel i m ≥ 2`
users served by BS `i` on subchannel `m` ordered by nondecreasing direct channel norm
`‖crossGain i i m j‖`, additive Gaussian noise variance `noiseVar`, minimum rate demands
`rateDemand`, and per-BS transmit power budgets `maxPower`. -/
@[ext]
structure MultiCellNOMA where
  /-- Number of base stations `I`. -/
  numBS : ℕ
  /-- Positivity of the number of base stations. -/
  numBS_pos : 0 < numBS
  /-- Number of orthogonal subchannels `M`. -/
  numSubchannels : ℕ
  /-- Positivity of the number of subchannels. -/
  numSubchannels_pos : 0 < numSubchannels
  /-- Number of NOMA users served by BS `i` on subchannel `m`. -/
  usersPerSubchannel : Fin numBS → Fin numSubchannels → ℕ
  /-- At least two users are multiplexed per cell and subchannel. -/
  two_le_users : ∀ i m, 2 ≤ usersPerSubchannel i m
  /-- Bandwidth `B` of each subchannel. -/
  subchannelBandwidth : ℝ
  /-- Positivity of the subchannel bandwidth. -/
  subchannelBandwidth_pos : 0 < subchannelBandwidth
  /-- Additive white Gaussian noise variance `σ²`. -/
  noiseVar : ℝ
  /-- Positivity of the noise variance. -/
  noiseVar_pos : 0 < noiseVar
  /-- Complex channel gain `h_{kjm}` from BS `k` to user `j` of BS `i` on subchannel `m`. -/
  crossGain : (k i : Fin numBS) → (m : Fin numSubchannels) → Fin (usersPerSubchannel i m) → ℂ
  /-- Direct channel gains `h_{ijm}` are nonzero. -/
  directGain_ne_zero : ∀ i m j, crossGain i i m j ≠ 0
  /-- Users in each cell and subchannel are ordered by nondecreasing direct channel magnitude. -/
  directGain_mono : ∀ i m, Monotone (fun j ↦ ‖crossGain i i m j‖)
  /-- Minimum rate demand `R_{ijm}` of user `j` served by BS `i` on subchannel `m`. -/
  rateDemand : (i : Fin numBS) → (m : Fin numSubchannels) → Fin (usersPerSubchannel i m) → ℝ
  /-- Positivity of individual rate demands. -/
  rateDemand_pos : ∀ i m j, 0 < rateDemand i m j
  /-- Maximum total transmit power budget `Q_i` of BS `i`. -/
  maxPower : Fin numBS → ℝ
  /-- Positivity of per-BS power budgets. -/
  maxPower_pos : ∀ i, 0 < maxPower i

namespace MultiCellNOMA

/-- Type of per-user power allocations `p_{ijm}` for a SISO multi-cell NOMA network. -/
abbrev UserPower (net : MultiCellNOMA) : Type :=
  (i : Fin net.numBS) → (m : Fin net.numSubchannels) → Fin (net.usersPerSubchannel i m) → ℝ

/-- Type of per-BS, per-subchannel total transmit powers `q_{im}` for a SISO multi-cell NOMA
network. -/
abbrev SubchannelPower (net : MultiCellNOMA) : Type :=
  Fin net.numBS → Fin net.numSubchannels → ℝ

/-- Direct complex channel gain `h_{ijm} = crossGain i i m j` between BS `i` and its served
user `j` on subchannel `m`. -/
def directGain (net : MultiCellNOMA) (i : Fin net.numBS) (m : Fin net.numSubchannels)
    (j : Fin (net.usersPerSubchannel i m)) : ℂ :=
  net.crossGain i i m j

/-- Definitional unfolding of `MultiCellNOMA.directGain`. -/
theorem directGain_def (net : MultiCellNOMA) :
    net.directGain = fun i m j ↦ net.crossGain i i m j :=
  rfl

/-- Componentwise evaluation of `MultiCellNOMA.directGain`. -/
@[simp, grind =]
theorem directGain_apply (net : MultiCellNOMA) (i : Fin net.numBS) (m : Fin net.numSubchannels)
    (j : Fin (net.usersPerSubchannel i m)) :
    net.directGain i m j = net.crossGain i i m j :=
  rfl

/-- Strict positivity of the squared direct channel gain `‖directGain i m j‖ ^ 2`. -/
theorem directGain_norm_sq_pos (net : MultiCellNOMA) (i : Fin net.numBS)
    (m : Fin net.numSubchannels) (j : Fin (net.usersPerSubchannel i m)) :
    0 < ‖net.directGain i m j‖ ^ 2 :=
  sq_pos_of_pos (norm_pos_iff.mpr (net.directGain_ne_zero i m j))

/-- Total system bandwidth `B_total = M * B` across all `M = numSubchannels` subchannels. -/
def totalBandwidth (net : MultiCellNOMA) : ℝ :=
  net.numSubchannels * net.subchannelBandwidth

/-- Definitional unfolding of `MultiCellNOMA.totalBandwidth`. -/
theorem totalBandwidth_def (net : MultiCellNOMA) :
    net.totalBandwidth = net.numSubchannels * net.subchannelBandwidth :=
  rfl

/-- Positivity of the total system bandwidth. -/
theorem totalBandwidth_pos (net : MultiCellNOMA) : 0 < net.totalBandwidth := by
  have hM : (0 : ℝ) < net.numSubchannels := Nat.cast_pos.mpr net.numSubchannels_pos
  exact mul_pos hM net.subchannelBandwidth_pos

/-- Each subchannel receives an equal share `B = B_total / M` of the total bandwidth. -/
theorem totalBandwidth_div_numSubchannels (net : MultiCellNOMA) :
    net.totalBandwidth / net.numSubchannels = net.subchannelBandwidth := by
  have hM : (net.numSubchannels : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr net.numSubchannels_pos.ne'
  simp [totalBandwidth, mul_div_cancel_left₀ _ hM]

/-- Total transmit power `q_{im} = ∑ j, p_{ijm}` allocated by BS `i` on subchannel `m`. -/
def subchannelTotalPower (net : MultiCellNOMA) (p : net.UserPower)
    (i : Fin net.numBS) (m : Fin net.numSubchannels) : ℝ :=
  ∑ j, p i m j

/-- Definitional unfolding of `MultiCellNOMA.subchannelTotalPower`. -/
theorem subchannelTotalPower_def (net : MultiCellNOMA) (p : net.UserPower) :
    net.subchannelTotalPower p = fun i m ↦ ∑ j, p i m j :=
  rfl

/-- Componentwise evaluation of `MultiCellNOMA.subchannelTotalPower`. -/
@[simp, grind =]
theorem subchannelTotalPower_apply (net : MultiCellNOMA) (p : net.UserPower)
    (i : Fin net.numBS) (m : Fin net.numSubchannels) :
    net.subchannelTotalPower p i m = ∑ j, p i m j :=
  rfl

end MultiCellNOMA

/-! ### MIMO-NOMA Multi-Cell System Model -/

/-- Downlink multi-cell MIMO-NOMA network model with `numBS` base stations, `numClusters` spatial
clusters (matching the number of BS antennas `M`), `numUserAntennas ≥ numClusters` antennas per
user, zero-forcing detection vectors `detectVec` suppressing intra-cell inter-cluster
interference, and sorted effective direct channel gains
`‖⟪detectVec i m j, mimoChannel i i m m j⟫‖`. -/
@[ext]
structure MIMOMultiCellNOMA where
  /-- Number of base stations `I`. -/
  numBS : ℕ
  /-- Positivity of the number of base stations. -/
  numBS_pos : 0 < numBS
  /-- Number of clusters `M` (also the number of antennas per base station). -/
  numClusters : ℕ
  /-- Positivity of the number of clusters. -/
  numClusters_pos : 0 < numClusters
  /-- Number of receive antennas `N` at each user terminal. -/
  numUserAntennas : ℕ
  /-- Each user has at least as many antennas as the BS (`N ≥ M`) for zero-forcing. -/
  numClusters_le_userAntennas : numClusters ≤ numUserAntennas
  /-- Number of NOMA users served by BS `i` in cluster `m`. -/
  usersPerCluster : Fin numBS → Fin numClusters → ℕ
  /-- At least two users are multiplexed per cell and cluster. -/
  two_le_users : ∀ i m, 2 ≤ usersPerCluster i m
  /-- Bandwidth `B` shared across clusters. -/
  subchannelBandwidth : ℝ
  /-- Positivity of the bandwidth. -/
  subchannelBandwidth_pos : 0 < subchannelBandwidth
  /-- Additive white Gaussian noise variance `σ²`. -/
  noiseVar : ℝ
  /-- Positivity of the noise variance. -/
  noiseVar_pos : 0 < noiseVar
  /-- Vector channel `h_{kjt}` from BS `k` to user `j` of BS `i` in cluster `m`, carrying cluster
  `t`'s beamformed stream. -/
  mimoChannel :
    (k i : Fin numBS) → (t m : Fin numClusters) → Fin (usersPerCluster i m) →
      EuclideanSpace ℂ (Fin numUserAntennas)
  /-- Receive detection vector `v_{ijm}` used by user `j` of BS `i` in cluster `m`. -/
  detectVec :
    (i : Fin numBS) → (m : Fin numClusters) → Fin (usersPerCluster i m) →
      EuclideanSpace ℂ (Fin numUserAntennas)
  /-- Detection vectors are nonzero. -/
  detectVec_ne_zero : ∀ i m j, detectVec i m j ≠ 0
  /-- Zero-forcing condition `v_{ijm}^H h_{ijt} = 0` for `t ≠ m` eliminating intra-cell
  inter-cluster interference. -/
  zeroForcing : ∀ i m j t, t ≠ m → inner ℂ (detectVec i m j) (mimoChannel i i t m j) = 0
  /-- Effective direct channel gains `v_{ijm}^H h_{ijm}` are nonzero. -/
  effectiveDirectGain_ne_zero : ∀ i m j, inner ℂ (detectVec i m j) (mimoChannel i i m m j) ≠ 0
  /-- Users in each cell and cluster are ordered by nondecreasing effective channel gain. -/
  effectiveDirectGain_mono :
    ∀ i m, Monotone (fun j ↦ ‖inner ℂ (detectVec i m j) (mimoChannel i i m m j)‖)
  /-- Minimum rate demand `R_{ijm}` of user `j` served by BS `i` in cluster `m`. -/
  rateDemand : (i : Fin numBS) → (m : Fin numClusters) → Fin (usersPerCluster i m) → ℝ
  /-- Positivity of individual rate demands. -/
  rateDemand_pos : ∀ i m j, 0 < rateDemand i m j
  /-- Maximum total transmit power budget `Q_i` of BS `i`. -/
  maxPower : Fin numBS → ℝ
  /-- Positivity of per-BS power budgets. -/
  maxPower_pos : ∀ i, 0 < maxPower i

namespace MIMOMultiCellNOMA

/-- Type of per-user power allocations `p_{ijm}` for a MIMO-NOMA network. -/
abbrev UserPower (net : MIMOMultiCellNOMA) : Type :=
  (i : Fin net.numBS) → (m : Fin net.numClusters) → Fin (net.usersPerCluster i m) → ℝ

/-- Type of per-BS, per-cluster total transmit powers `q_{im}` for a MIMO-NOMA network. -/
abbrev ClusterPower (net : MIMOMultiCellNOMA) : Type :=
  Fin net.numBS → Fin net.numClusters → ℝ

/-- Effective scalar direct channel gain `v_{ijm}^H h_{ijm}` after receive beamforming. -/
def effectiveDirectGain (net : MIMOMultiCellNOMA) (i : Fin net.numBS) (m : Fin net.numClusters)
    (j : Fin (net.usersPerCluster i m)) : ℂ :=
  inner ℂ (net.detectVec i m j) (net.mimoChannel i i m m j)

/-- Definitional unfolding of `MIMOMultiCellNOMA.effectiveDirectGain`. -/
theorem effectiveDirectGain_def (net : MIMOMultiCellNOMA) :
    net.effectiveDirectGain =
      fun i m j ↦ inner ℂ (net.detectVec i m j) (net.mimoChannel i i m m j) :=
  rfl

/-- Componentwise evaluation of `MIMOMultiCellNOMA.effectiveDirectGain`. -/
@[simp, grind =]
theorem effectiveDirectGain_apply (net : MIMOMultiCellNOMA) (i : Fin net.numBS)
    (m : Fin net.numClusters) (j : Fin (net.usersPerCluster i m)) :
    net.effectiveDirectGain i m j =
      inner ℂ (net.detectVec i m j) (net.mimoChannel i i m m j) :=
  rfl

/-- Strict positivity of the squared effective direct gain `‖v_{ijm}^H h_{ijm}‖ ^ 2`. -/
theorem effectiveDirectGain_norm_sq_pos (net : MIMOMultiCellNOMA)
    (i : Fin net.numBS) (m : Fin net.numClusters)
    (j : Fin (net.usersPerCluster i m)) :
    0 < ‖net.effectiveDirectGain i m j‖ ^ 2 :=
  sq_pos_of_pos (norm_pos_iff.mpr (net.effectiveDirectGain_ne_zero i m j))

/-- Strict positivity of the squared detection vector norm `‖v_{ijm}‖ ^ 2`. -/
theorem detectVec_norm_sq_pos (net : MIMOMultiCellNOMA) (i : Fin net.numBS)
    (m : Fin net.numClusters) (j : Fin (net.usersPerCluster i m)) :
    0 < ‖net.detectVec i m j‖ ^ 2 :=
  sq_pos_of_pos (norm_pos_iff.mpr (net.detectVec_ne_zero i m j))

/-- Total transmit power `q_{im} = ∑ j, p_{ijm}` allocated by BS `i` in cluster `m`. -/
def clusterTotalPower (net : MIMOMultiCellNOMA) (p : net.UserPower)
    (i : Fin net.numBS) (m : Fin net.numClusters) : ℝ :=
  ∑ j, p i m j

/-- Definitional unfolding of `MIMOMultiCellNOMA.clusterTotalPower`. -/
theorem clusterTotalPower_def (net : MIMOMultiCellNOMA) (p : net.UserPower) :
    net.clusterTotalPower p = fun i m ↦ ∑ j, p i m j :=
  rfl

/-- Componentwise evaluation of `MIMOMultiCellNOMA.clusterTotalPower`. -/
@[simp, grind =]
theorem clusterTotalPower_apply (net : MIMOMultiCellNOMA) (p : net.UserPower)
    (i : Fin net.numBS) (m : Fin net.numClusters) :
    net.clusterTotalPower p i m = ∑ j, p i m j :=
  rfl

end MIMOMultiCellNOMA

/-! ### NOMA Effective Interference Kernels -/

/-- Structural predicate characterizing a NOMA effective interference kernel `H q i m j`:
for every nonnegative subchannel/cluster power matrix `q`, `H q i m j` is strictly positive,
monotone in `q`, strictly subhomogeneous under scalar multipliers `1 < c`, and antitone in the
sorted user index `j`. -/
structure IsNOMAInterferenceKernel {I M : ℕ} (N : Fin I → Fin M → ℕ)
    (H : (Fin I → Fin M → ℝ) → (i : Fin I) → (m : Fin M) → Fin (N i m) → ℝ) : Prop where
  /-- Strict positivity on the nonnegative orthant. -/
  pos : ∀ q, (∀ i m, 0 ≤ q i m) → ∀ i m j, 0 < H q i m j
  /-- Monotonicity with respect to the componentwise order on the nonnegative orthant. -/
  mono : ∀ q₁ q₂, (∀ i m, 0 ≤ q₂ i m) → q₂ ≤ q₁ → ∀ i m j, H q₂ i m j ≤ H q₁ i m j
  /-- Strict scalability `H (c • q) i m j < c * H q i m j` for `1 < c` on the nonnegative
  orthant. -/
  scalable : ∀ q c, (∀ i m, 0 ≤ q i m) → 1 < c → ∀ i m j, H (c • q) i m j < c * H q i m j
  /-- Antitonicity `j₁ ≤ j₂ → H q i m j₂ ≤ H q i m j₁` along the SIC decoding order. -/
  antitone_user : ∀ q, (∀ i m, 0 ≤ q i m) → ∀ i m, Antitone (H q i m)

/-- Characterization of `IsNOMAInterferenceKernel` in terms of its four defining axioms. -/
@[simp, grind =]
theorem isNOMAInterferenceKernel_iff {I M : ℕ} (N : Fin I → Fin M → ℕ)
    (H : (Fin I → Fin M → ℝ) → (i : Fin I) → (m : Fin M) → Fin (N i m) → ℝ) :
    IsNOMAInterferenceKernel N H ↔
      (∀ q, (∀ i m, 0 ≤ q i m) → ∀ i m j, 0 < H q i m j) ∧
      (∀ q₁ q₂, (∀ i m, 0 ≤ q₂ i m) → q₂ ≤ q₁ → ∀ i m j, H q₂ i m j ≤ H q₁ i m j) ∧
      (∀ q c, (∀ i m, 0 ≤ q i m) → 1 < c → ∀ i m j, H (c • q) i m j < c * H q i m j) ∧
      (∀ q, (∀ i m, 0 ≤ q i m) → ∀ i m, Antitone (H q i m)) :=
  ⟨fun h ↦ ⟨h.pos, h.mono, h.scalable, h.antitone_user⟩,
    fun ⟨hp, hm, hs, ha⟩ ↦ ⟨hp, hm, hs, ha⟩⟩

namespace MultiCellNOMA

/-- Channel-normalized inter-cell interference plus noise
`(∑ k ≠ i, q_{km} * ‖h_{klm}‖ ^ 2 + σ²) / ‖h_{ilm}‖ ^ 2` experienced at user `l` of BS `i`
on subchannel `m`. -/
def userNormalizedInterference (net : MultiCellNOMA) (q : net.SubchannelPower)
    (i : Fin net.numBS) (m : Fin net.numSubchannels)
    (l : Fin (net.usersPerSubchannel i m)) : ℝ :=
  ((∑ k ∈ Finset.univ.erase i, q k m * ‖net.crossGain k i m l‖ ^ 2) + net.noiseVar) /
    ‖net.directGain i m l‖ ^ 2

/-- Definitional unfolding of `MultiCellNOMA.userNormalizedInterference`. -/
theorem userNormalizedInterference_def (net : MultiCellNOMA) :
    net.userNormalizedInterference = fun q i m l ↦
      ((∑ k ∈ Finset.univ.erase i, q k m * ‖net.crossGain k i m l‖ ^ 2) + net.noiseVar) /
        ‖net.directGain i m l‖ ^ 2 :=
  rfl

/-- Strict positivity of `userNormalizedInterference` on the nonnegative orthant. -/
theorem userNormalizedInterference_pos (net : MultiCellNOMA) {q : net.SubchannelPower}
    (hq : ∀ k t, 0 ≤ q k t) (i : Fin net.numBS) (m : Fin net.numSubchannels)
    (l : Fin (net.usersPerSubchannel i m)) :
    0 < net.userNormalizedInterference q i m l := by
  unfold userNormalizedInterference
  have hsum : 0 ≤ ∑ k ∈ Finset.univ.erase i, q k m * ‖net.crossGain k i m l‖ ^ 2 :=
    Finset.sum_nonneg (fun k _ ↦ mul_nonneg (hq k m) (sq_nonneg _))
  exact div_pos (add_pos_of_nonneg_of_pos hsum net.noiseVar_pos)
    (net.directGain_norm_sq_pos i m l)

/-- Effective worst-case SIC interference term
`H_{ijm} = max_{l ≥ j} (∑ k ≠ i, q_{km} * ‖h_{klm}‖ ^ 2 + σ²) / ‖h_{ilm}‖ ^ 2`
governing user `j` of BS `i` on subchannel `m`. -/
def interferenceTerm (net : MultiCellNOMA) (q : net.SubchannelPower)
    (i : Fin net.numBS) (m : Fin net.numSubchannels)
    (j : Fin (net.usersPerSubchannel i m)) : ℝ :=
  (strongerUsers (net.usersPerSubchannel i m) j).sup' (strongerUsers_nonempty j)
    (fun l ↦ net.userNormalizedInterference q i m l)

/-- Definitional unfolding of `MultiCellNOMA.interferenceTerm`. -/
theorem interferenceTerm_def (net : MultiCellNOMA) :
    net.interferenceTerm = fun q i m j ↦
      (strongerUsers (net.usersPerSubchannel i m) j).sup' (strongerUsers_nonempty j)
        (fun l ↦ net.userNormalizedInterference q i m l) :=
  rfl

/-- Componentwise evaluation of `MultiCellNOMA.interferenceTerm`. -/
@[simp, grind =]
theorem interferenceTerm_apply (net : MultiCellNOMA) (q : net.SubchannelPower)
    (i : Fin net.numBS) (m : Fin net.numSubchannels)
    (j : Fin (net.usersPerSubchannel i m)) :
    net.interferenceTerm q i m j =
      (strongerUsers (net.usersPerSubchannel i m) j).sup' (strongerUsers_nonempty j)
        (fun l ↦ net.userNormalizedInterference q i m l) :=
  rfl

/-- For any SISO multi-cell NOMA network `net`, `net.interferenceTerm` satisfies all four axioms
of `IsNOMAInterferenceKernel`. -/
theorem isNOMAInterferenceKernel (net : MultiCellNOMA) :
    IsNOMAInterferenceKernel net.usersPerSubchannel net.interferenceTerm := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q hq i m j
    have hj : j ∈ strongerUsers (net.usersPerSubchannel i m) j :=
      mem_strongerUsers_iff.mpr le_rfl
    exact lt_of_lt_of_le (net.userNormalizedInterference_pos hq i m j)
      (Finset.le_sup' (fun l ↦ net.userNormalizedInterference q i m l) hj)
  · intro q₁ q₂ _ hle i m j
    refine Finset.sup'_le (strongerUsers_nonempty j) _ (fun l hl ↦ ?_)
    have hnum :
        (∑ k ∈ Finset.univ.erase i, q₂ k m * ‖net.crossGain k i m l‖ ^ 2) + net.noiseVar ≤
          (∑ k ∈ Finset.univ.erase i, q₁ k m * ‖net.crossGain k i m l‖ ^ 2) + net.noiseVar := by
      gcongr with k _
      exact hle k m
    have hdiv :
        net.userNormalizedInterference q₂ i m l ≤ net.userNormalizedInterference q₁ i m l :=
      div_le_div_of_nonneg_right hnum (net.directGain_norm_sq_pos i m l).le
    exact le_trans hdiv (Finset.le_sup' (fun l' ↦ net.userNormalizedInterference q₁ i m l') hl)
  · intro q c _ hc i m j
    rw [interferenceTerm_apply, Finset.sup'_lt_iff (strongerUsers_nonempty j)]
    intro l hl
    have hsc_l :
        net.userNormalizedInterference (c • q) i m l <
          c * net.userNormalizedInterference q i m l := by
      unfold userNormalizedInterference
      have hsum_eq :
          (∑ k ∈ Finset.univ.erase i, (c • q) k m * ‖net.crossGain k i m l‖ ^ 2) =
            c * ∑ k ∈ Finset.univ.erase i, q k m * ‖net.crossGain k i m l‖ ^ 2 := by
        simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun k _ ↦ ?_)
        ring
      have hnoise : net.noiseVar < c * net.noiseVar := by
        calc
          net.noiseVar = 1 * net.noiseVar := (one_mul _).symm
          _ < c * net.noiseVar := mul_lt_mul_of_pos_right hc net.noiseVar_pos
      have hnum :
          (∑ k ∈ Finset.univ.erase i, (c • q) k m * ‖net.crossGain k i m l‖ ^ 2) + net.noiseVar <
            c * ((∑ k ∈ Finset.univ.erase i, q k m * ‖net.crossGain k i m l‖ ^ 2) +
              net.noiseVar) := by
        rw [hsum_eq, mul_add]
        linarith
      calc
        ((∑ k ∈ Finset.univ.erase i, (c • q) k m * ‖net.crossGain k i m l‖ ^ 2) + net.noiseVar) /
            ‖net.directGain i m l‖ ^ 2
          < (c * ((∑ k ∈ Finset.univ.erase i, q k m * ‖net.crossGain k i m l‖ ^ 2) +
              net.noiseVar)) / ‖net.directGain i m l‖ ^ 2 :=
            div_lt_div_of_pos_right hnum (net.directGain_norm_sq_pos i m l)
        _ = c * (((∑ k ∈ Finset.univ.erase i, q k m * ‖net.crossGain k i m l‖ ^ 2) +
              net.noiseVar) / ‖net.directGain i m l‖ ^ 2) := by
            ring
    exact lt_of_lt_of_le hsc_l
      (mul_le_mul_of_nonneg_left
        (Finset.le_sup' (fun l' ↦ net.userNormalizedInterference q i m l') hl)
        (zero_lt_one.trans hc).le)
  · intro q _ i m j₁ j₂ hle
    refine Finset.sup'_le (strongerUsers_nonempty j₂) _ (fun l hl ↦ ?_)
    exact Finset.le_sup' (fun l' ↦ net.userNormalizedInterference q i m l')
      (strongerUsers_subset_of_le hle hl)

end MultiCellNOMA

namespace MIMOMultiCellNOMA

/-- Channel-normalized inter-cell interference plus noise
`(∑ t, ∑ k ≠ i, q_{kt} * ‖v_{ilm}^H h_{klt}‖ ^ 2 + σ² * ‖v_{ilm}‖ ^ 2) / ‖v_{ilm}^H h_{ilm}‖ ^ 2`
experienced at user `l` of BS `i` in cluster `m` after zero-forcing intra-cell inter-cluster
interference. -/
def userNormalizedInterference (net : MIMOMultiCellNOMA) (q : net.ClusterPower)
    (i : Fin net.numBS) (m : Fin net.numClusters)
    (l : Fin (net.usersPerCluster i m)) : ℝ :=
  ((∑ t, ∑ k ∈ Finset.univ.erase i,
      q k t * ‖inner ℂ (net.detectVec i m l) (net.mimoChannel k i t m l)‖ ^ 2) +
    net.noiseVar * ‖net.detectVec i m l‖ ^ 2) /
    ‖net.effectiveDirectGain i m l‖ ^ 2

/-- Definitional unfolding of `MIMOMultiCellNOMA.userNormalizedInterference`. -/
theorem userNormalizedInterference_def (net : MIMOMultiCellNOMA) :
    net.userNormalizedInterference = fun q i m l ↦
      ((∑ t, ∑ k ∈ Finset.univ.erase i,
          q k t * ‖inner ℂ (net.detectVec i m l) (net.mimoChannel k i t m l)‖ ^ 2) +
        net.noiseVar * ‖net.detectVec i m l‖ ^ 2) /
        ‖net.effectiveDirectGain i m l‖ ^ 2 :=
  rfl

/-- Strict positivity of `MIMOMultiCellNOMA.userNormalizedInterference` on the nonnegative
orthant. -/
theorem userNormalizedInterference_pos (net : MIMOMultiCellNOMA) {q : net.ClusterPower}
    (hq : ∀ k t, 0 ≤ q k t) (i : Fin net.numBS) (m : Fin net.numClusters)
    (l : Fin (net.usersPerCluster i m)) :
    0 < net.userNormalizedInterference q i m l := by
  unfold userNormalizedInterference
  have hsum :
      0 ≤ ∑ t, ∑ k ∈ Finset.univ.erase i,
        q k t * ‖inner ℂ (net.detectVec i m l) (net.mimoChannel k i t m l)‖ ^ 2 :=
    Finset.sum_nonneg (fun t _ ↦
      Finset.sum_nonneg (fun k _ ↦ mul_nonneg (hq k t) (sq_nonneg _)))
  have hnoise : 0 < net.noiseVar * ‖net.detectVec i m l‖ ^ 2 :=
    mul_pos net.noiseVar_pos (net.detectVec_norm_sq_pos i m l)
  exact div_pos (add_pos_of_nonneg_of_pos hsum hnoise)
    (net.effectiveDirectGain_norm_sq_pos i m l)

/-- Effective worst-case SIC interference term `H^{\mathrm{MIMO}}_{ijm}` governing user `j` of
BS `i` in cluster `m`. -/
def interferenceTerm (net : MIMOMultiCellNOMA) (q : net.ClusterPower)
    (i : Fin net.numBS) (m : Fin net.numClusters)
    (j : Fin (net.usersPerCluster i m)) : ℝ :=
  (strongerUsers (net.usersPerCluster i m) j).sup' (strongerUsers_nonempty j)
    (fun l ↦ net.userNormalizedInterference q i m l)

/-- Definitional unfolding of `MIMOMultiCellNOMA.interferenceTerm`. -/
theorem interferenceTerm_def (net : MIMOMultiCellNOMA) :
    net.interferenceTerm = fun q i m j ↦
      (strongerUsers (net.usersPerCluster i m) j).sup' (strongerUsers_nonempty j)
        (fun l ↦ net.userNormalizedInterference q i m l) :=
  rfl

/-- Componentwise evaluation of `MIMOMultiCellNOMA.interferenceTerm`. -/
@[simp, grind =]
theorem interferenceTerm_apply (net : MIMOMultiCellNOMA) (q : net.ClusterPower)
    (i : Fin net.numBS) (m : Fin net.numClusters)
    (j : Fin (net.usersPerCluster i m)) :
    net.interferenceTerm q i m j =
      (strongerUsers (net.usersPerCluster i m) j).sup' (strongerUsers_nonempty j)
        (fun l ↦ net.userNormalizedInterference q i m l) :=
  rfl

/-- For any MIMO-NOMA multi-cell network `net`, `net.interferenceTerm` satisfies all four axioms
of `IsNOMAInterferenceKernel`. -/
theorem isNOMAInterferenceKernel (net : MIMOMultiCellNOMA) :
    IsNOMAInterferenceKernel net.usersPerCluster net.interferenceTerm := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q hq i m j
    have hj : j ∈ strongerUsers (net.usersPerCluster i m) j :=
      mem_strongerUsers_iff.mpr le_rfl
    exact lt_of_lt_of_le (net.userNormalizedInterference_pos hq i m j)
      (Finset.le_sup' (fun l ↦ net.userNormalizedInterference q i m l) hj)
  · intro q₁ q₂ _ hle i m j
    refine Finset.sup'_le (strongerUsers_nonempty j) _ (fun l hl ↦ ?_)
    have hnum :
        (∑ t, ∑ k ∈ Finset.univ.erase i,
            q₂ k t * ‖inner ℂ (net.detectVec i m l) (net.mimoChannel k i t m l)‖ ^ 2) +
          net.noiseVar * ‖net.detectVec i m l‖ ^ 2 ≤
        (∑ t, ∑ k ∈ Finset.univ.erase i,
            q₁ k t * ‖inner ℂ (net.detectVec i m l) (net.mimoChannel k i t m l)‖ ^ 2) +
          net.noiseVar * ‖net.detectVec i m l‖ ^ 2 := by
      gcongr with t _ k _
      exact hle k t
    have hdiv :
        net.userNormalizedInterference q₂ i m l ≤ net.userNormalizedInterference q₁ i m l :=
      div_le_div_of_nonneg_right hnum (net.effectiveDirectGain_norm_sq_pos i m l).le
    exact le_trans hdiv (Finset.le_sup' (fun l' ↦ net.userNormalizedInterference q₁ i m l') hl)
  · intro q c _ hc i m j
    rw [interferenceTerm_apply, Finset.sup'_lt_iff (strongerUsers_nonempty j)]
    intro l hl
    have hsc_l :
        net.userNormalizedInterference (c • q) i m l <
          c * net.userNormalizedInterference q i m l := by
      unfold userNormalizedInterference
      have hsum_eq :
          (∑ t, ∑ k ∈ Finset.univ.erase i,
              (c • q) k t * ‖inner ℂ (net.detectVec i m l) (net.mimoChannel k i t m l)‖ ^ 2) =
            c * ∑ t, ∑ k ∈ Finset.univ.erase i,
              q k t * ‖inner ℂ (net.detectVec i m l) (net.mimoChannel k i t m l)‖ ^ 2 := by
        simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun t _ ↦ Finset.sum_congr rfl (fun k _ ↦ ?_))
        ring
      have hnoise_pos : 0 < net.noiseVar * ‖net.detectVec i m l‖ ^ 2 :=
        mul_pos net.noiseVar_pos (net.detectVec_norm_sq_pos i m l)
      have hnoise :
          net.noiseVar * ‖net.detectVec i m l‖ ^ 2 <
            c * (net.noiseVar * ‖net.detectVec i m l‖ ^ 2) := by
        calc
          net.noiseVar * ‖net.detectVec i m l‖ ^ 2 =
              1 * (net.noiseVar * ‖net.detectVec i m l‖ ^ 2) := (one_mul _).symm
          _ < c * (net.noiseVar * ‖net.detectVec i m l‖ ^ 2) :=
              mul_lt_mul_of_pos_right hc hnoise_pos
      have hnum :
          (∑ t, ∑ k ∈ Finset.univ.erase i,
              (c • q) k t * ‖inner ℂ (net.detectVec i m l) (net.mimoChannel k i t m l)‖ ^ 2) +
            net.noiseVar * ‖net.detectVec i m l‖ ^ 2 <
          c * ((∑ t, ∑ k ∈ Finset.univ.erase i,
              q k t * ‖inner ℂ (net.detectVec i m l) (net.mimoChannel k i t m l)‖ ^ 2) +
            net.noiseVar * ‖net.detectVec i m l‖ ^ 2) := by
        rw [hsum_eq, mul_add]
        linarith
      calc
        ((∑ t, ∑ k ∈ Finset.univ.erase i,
              (c • q) k t * ‖inner ℂ (net.detectVec i m l) (net.mimoChannel k i t m l)‖ ^ 2) +
            net.noiseVar * ‖net.detectVec i m l‖ ^ 2) /
            ‖net.effectiveDirectGain i m l‖ ^ 2
          < (c * ((∑ t, ∑ k ∈ Finset.univ.erase i,
              q k t * ‖inner ℂ (net.detectVec i m l) (net.mimoChannel k i t m l)‖ ^ 2) +
            net.noiseVar * ‖net.detectVec i m l‖ ^ 2)) /
            ‖net.effectiveDirectGain i m l‖ ^ 2 :=
            div_lt_div_of_pos_right hnum (net.effectiveDirectGain_norm_sq_pos i m l)
        _ = c * (((∑ t, ∑ k ∈ Finset.univ.erase i,
              q k t * ‖inner ℂ (net.detectVec i m l) (net.mimoChannel k i t m l)‖ ^ 2) +
            net.noiseVar * ‖net.detectVec i m l‖ ^ 2) /
            ‖net.effectiveDirectGain i m l‖ ^ 2) := by
            ring
    exact lt_of_lt_of_le hsc_l
      (mul_le_mul_of_nonneg_left
        (Finset.le_sup' (fun l' ↦ net.userNormalizedInterference q i m l') hl)
        (zero_lt_one.trans hc).le)
  · intro q _ i m j₁ j₂ hle
    refine Finset.sup'_le (strongerUsers_nonempty j₂) _ (fun l hl ↦ ?_)
    exact Finset.le_sup' (fun l' ↦ net.userNormalizedInterference q i m l')
      (strongerUsers_subset_of_le hle hl)

end MIMOMultiCellNOMA

/-! ### SIC Detection Rates, Achievable Rates, and Master Problem Feasibility -/

namespace MultiCellNOMA

/-- Inter-cell interference plus noise `Z_{ijlm} = ∑_{k ≠ i} q_{km} |h_{kjm}|^2 + σ^2` at
decoding user `j` of BS `i` on subchannel `m`. -/
def otherCellInterferencePlusNoise (net : MultiCellNOMA) (q : net.SubchannelPower)
    (i : Fin net.numBS) (m : Fin net.numSubchannels)
    (j : Fin (net.usersPerSubchannel i m)) : ℝ :=
  (∑ k ∈ Finset.univ.erase i, q k m * ‖net.crossGain k i m j‖ ^ 2) + net.noiseVar

/-- Definitional unfolding of `MultiCellNOMA.otherCellInterferencePlusNoise`. -/
theorem otherCellInterferencePlusNoise_def (net : MultiCellNOMA) :
    net.otherCellInterferencePlusNoise = fun q i m j ↦
      (∑ k ∈ Finset.univ.erase i, q k m * ‖net.crossGain k i m j‖ ^ 2) + net.noiseVar :=
  rfl

/-- Achievable rate `r_{ijlm}` at which user `j` of BS `i` on subchannel `m` detects the
message of user `l` (`l ≤ j`). -/
def detectRate (net : MultiCellNOMA) (q : net.SubchannelPower) (p : net.UserPower)
    (i : Fin net.numBS) (m : Fin net.numSubchannels)
    (j l : Fin (net.usersPerSubchannel i m)) : ℝ :=
  net.subchannelBandwidth * Real.logb 2
    (1 + (‖net.directGain i m j‖ ^ 2 * p i m l) /
      (‖net.directGain i m j‖ ^ 2 * (∑ n ∈ Finset.univ.filter (fun n ↦ l < n), p i m n) +
        net.otherCellInterferencePlusNoise q i m j))

/-- Definitional unfolding of `MultiCellNOMA.detectRate`. -/
theorem detectRate_def (net : MultiCellNOMA) :
    net.detectRate = fun q p i m j l ↦
      net.subchannelBandwidth * Real.logb 2
        (1 + (‖net.directGain i m j‖ ^ 2 * p i m l) /
          (‖net.directGain i m j‖ ^ 2 * (∑ n ∈ Finset.univ.filter (fun n ↦ l < n), p i m n) +
            net.otherCellInterferencePlusNoise q i m j)) :=
  rfl

/-- Componentwise evaluation of `MultiCellNOMA.detectRate`. -/
@[simp, grind =]
theorem detectRate_apply (net : MultiCellNOMA) (q : net.SubchannelPower) (p : net.UserPower)
    (i : Fin net.numBS) (m : Fin net.numSubchannels)
    (j l : Fin (net.usersPerSubchannel i m)) :
    net.detectRate q p i m j l =
      net.subchannelBandwidth * Real.logb 2
        (1 + (‖net.directGain i m j‖ ^ 2 * p i m l) /
          (‖net.directGain i m j‖ ^ 2 * (∑ n ∈ Finset.univ.filter (fun n ↦ l < n), p i m n) +
            net.otherCellInterferencePlusNoise q i m j)) :=
  rfl

/-- Effective SIC-achievable rate `r_{ijm}` of user `j` of BS `i` on subchannel `m`, expressed in
terms of the worst-case normalized interference `net.interferenceTerm q i m j`. -/
def achievableRate (net : MultiCellNOMA) (q : net.SubchannelPower) (p : net.UserPower)
    (i : Fin net.numBS) (m : Fin net.numSubchannels)
    (j : Fin (net.usersPerSubchannel i m)) : ℝ :=
  net.subchannelBandwidth * Real.logb 2
    (1 + p i m j /
      ((∑ n ∈ Finset.univ.filter (fun n ↦ j < n), p i m n) + net.interferenceTerm q i m j))

/-- Definitional unfolding of `MultiCellNOMA.achievableRate`. -/
theorem achievableRate_def (net : MultiCellNOMA) :
    net.achievableRate = fun q p i m j ↦
      net.subchannelBandwidth * Real.logb 2
        (1 + p i m j /
          ((∑ n ∈ Finset.univ.filter (fun n ↦ j < n), p i m n) +
            net.interferenceTerm q i m j)) :=
  rfl

/-- Componentwise evaluation of `MultiCellNOMA.achievableRate`. -/
@[simp, grind =]
theorem achievableRate_apply (net : MultiCellNOMA) (q : net.SubchannelPower) (p : net.UserPower)
    (i : Fin net.numBS) (m : Fin net.numSubchannels)
    (j : Fin (net.usersPerSubchannel i m)) :
    net.achievableRate q p i m j =
      net.subchannelBandwidth * Real.logb 2
        (1 + p i m j /
          ((∑ n ∈ Finset.univ.filter (fun n ↦ j < n), p i m n) +
            net.interferenceTerm q i m j)) :=
  rfl

private lemma detectRate_eq_logb_userNormalized (net : MultiCellNOMA)
    (q : net.SubchannelPower) (p : net.UserPower)
    (i : Fin net.numBS) (m : Fin net.numSubchannels)
    (l j : Fin (net.usersPerSubchannel i m)) :
    net.detectRate q p i m l j =
      net.subchannelBandwidth * Real.logb 2
        (1 + p i m j /
          ((∑ n ∈ Finset.univ.filter (fun n ↦ j < n), p i m n) +
            net.userNormalizedInterference q i m l)) := by
  have hg : ‖net.directGain i m l‖ ^ 2 ≠ 0 := (net.directGain_norm_sq_pos i m l).ne'
  simp only [detectRate_apply]
  congr 2
  have hden :
      ‖net.directGain i m l‖ ^ 2 *
        ((∑ n ∈ Finset.univ.filter (fun n ↦ j < n), p i m n) +
          net.userNormalizedInterference q i m l) =
      ‖net.directGain i m l‖ ^ 2 * (∑ n ∈ Finset.univ.filter (fun n ↦ j < n), p i m n) +
        net.otherCellInterferencePlusNoise q i m l := by
    simp only [userNormalizedInterference, otherCellInterferencePlusNoise, mul_add,
      mul_div_cancel₀ _ hg]
  rw [← hden, mul_div_mul_left _ _ hg]

/-- Exact SIC bottleneck identity `r_{ijm} = min_{l ≥ j} r_{iljm}`: for any nonnegative power
allocation `(p, q)`, the effective rate `net.achievableRate q p i m j` equals the minimum over all
stronger users `l ≥ j` of the detection rate `net.detectRate q p i m l j`. -/
theorem achievableRate_eq_inf_detectRate (net : MultiCellNOMA)
    {q : net.SubchannelPower} {p : net.UserPower}
    (hq : ∀ k t, 0 ≤ q k t) (hp : ∀ k t u, 0 ≤ p k t u)
    (i : Fin net.numBS) (m : Fin net.numSubchannels)
    (j : Fin (net.usersPerSubchannel i m)) :
    net.achievableRate q p i m j =
      (Finset.univ.filter (fun l ↦ j ≤ l)).inf' (strongerUsers_nonempty j)
        (fun l ↦ net.detectRate q p i m l j) := by
  let s := Finset.univ.filter (fun l : Fin (net.usersPerSubchannel i m) ↦ j ≤ l)
  have hs : s.Nonempty := strongerUsers_nonempty j
  let S : ℝ := ∑ n ∈ Finset.univ.filter (fun n ↦ j < n), p i m n
  have hS : 0 ≤ S := Finset.sum_nonneg (fun n _ ↦ hp i m n)
  have hP : 0 ≤ p i m j := hp i m j
  have hH_pos : 0 < net.interferenceTerm q i m j :=
    net.isNOMAInterferenceKernel.pos q hq i m j
  have htwo : (1 : ℝ) < 2 := by norm_num
  apply le_antisymm
  · refine Finset.le_inf' hs _ (fun l hl ↦ ?_)
    rw [detectRate_eq_logb_userNormalized, achievableRate_apply]
    have hHl_pos : 0 < net.userNormalizedInterference q i m l :=
      net.userNormalizedInterference_pos hq i m l
    have hHl_le : net.userNormalizedInterference q i m l ≤ net.interferenceTerm q i m j :=
      Finset.le_sup' (fun l' ↦ net.userNormalizedInterference q i m l') hl
    have hden_pos : 0 < S + net.userNormalizedInterference q i m l :=
      add_pos_of_nonneg_of_pos hS hHl_pos
    have hden_le :
        S + net.userNormalizedInterference q i m l ≤ S + net.interferenceTerm q i m j := by
      linarith
    have hdiv_le :
        p i m j / (S + net.interferenceTerm q i m j) ≤
          p i m j / (S + net.userNormalizedInterference q i m l) :=
      div_le_div_of_nonneg_left hP hden_pos hden_le
    have harg_le :
        1 + p i m j / (S + net.interferenceTerm q i m j) ≤
          1 + p i m j / (S + net.userNormalizedInterference q i m l) := by
      linarith
    have harg_pos : 0 < 1 + p i m j / (S + net.interferenceTerm q i m j) :=
      add_pos_of_pos_of_nonneg zero_lt_one
        (div_nonneg hP (add_pos_of_nonneg_of_pos hS hH_pos).le)
    refine mul_le_mul_of_nonneg_left ?_ net.subchannelBandwidth_pos.le
    exact Real.logb_le_logb_of_le htwo harg_pos harg_le
  · obtain ⟨lStar, hlStar, heq⟩ :=
      Finset.exists_mem_eq_sup' hs (fun l ↦ net.userNormalizedInterference q i m l)
    have hinf_le :
        s.inf' hs (fun l ↦ net.detectRate q p i m l j) ≤ net.detectRate q p i m lStar j :=
      Finset.inf'_le (fun l ↦ net.detectRate q p i m l j) hlStar
    rw [detectRate_eq_logb_userNormalized] at hinf_le
    rw [achievableRate_apply, interferenceTerm_apply]
    change s.inf' hs (fun l ↦ net.detectRate q p i m l j) ≤
      net.subchannelBandwidth * Real.logb 2
        (1 + p i m j / (S + s.sup' hs (fun l ↦ net.userNormalizedInterference q i m l)))
    rw [heq]
    exact hinf_le

/-- Linear reformulation of the individual SINR/rate demand `r_{ijm} ≥ R_{ijm}` for a SISO
multi-cell NOMA network. -/
theorem achievableRate_ge_iff (net : MultiCellNOMA)
    {q : net.SubchannelPower} {p : net.UserPower}
    (hq : ∀ k t, 0 ≤ q k t) (hp : ∀ k t u, 0 ≤ p k t u)
    (i : Fin net.numBS) (m : Fin net.numSubchannels)
    (j : Fin (net.usersPerSubchannel i m)) :
    net.achievableRate q p i m j ≥ net.rateDemand i m j ↔
      p i m j ≥ (2 ^ (net.rateDemand i m j / net.subchannelBandwidth) - 1) *
        ((∑ n ∈ Finset.univ.filter (fun n ↦ j < n), p i m n) +
          net.interferenceTerm q i m j) := by
  rw [achievableRate_apply]
  exact logb_rate_ge_iff net.subchannelBandwidth_pos
    (net.isNOMAInterferenceKernel.pos q hq i m j)
    (hp i m j)
    (Finset.sum_nonneg (fun n _ ↦ hp i m n))

end MultiCellNOMA

namespace MIMOMultiCellNOMA

/-- Inter-cell interference plus noise
`Y_{ijlm} = ∑_{t=1}^M ∑_{k ≠ i} q_{kt} |v_{ijm}^H h_{kjt}|^2 + σ^2 |v_{ijm}|^2`
at decoding user `j` of BS `i` in cluster `m`. -/
def otherCellInterferencePlusNoise (net : MIMOMultiCellNOMA) (q : net.ClusterPower)
    (i : Fin net.numBS) (m : Fin net.numClusters)
    (j : Fin (net.usersPerCluster i m)) : ℝ :=
  (∑ t, ∑ k ∈ Finset.univ.erase i,
      q k t * ‖inner ℂ (net.detectVec i m j) (net.mimoChannel k i t m j)‖ ^ 2) +
    net.noiseVar * ‖net.detectVec i m j‖ ^ 2

/-- Achievable rate `r_{ijlm}` at which user `j` of BS `i` in cluster `m` detects the message
of user `l` (`l ≤ j`). -/
def detectRate (net : MIMOMultiCellNOMA) (q : net.ClusterPower) (p : net.UserPower)
    (i : Fin net.numBS) (m : Fin net.numClusters)
    (j l : Fin (net.usersPerCluster i m)) : ℝ :=
  net.subchannelBandwidth * Real.logb 2
    (1 + (‖net.effectiveDirectGain i m j‖ ^ 2 * p i m l) /
      (‖net.effectiveDirectGain i m j‖ ^ 2 *
          (∑ n ∈ Finset.univ.filter (fun n ↦ l < n), p i m n) +
        net.otherCellInterferencePlusNoise q i m j))

/-- Effective SIC-achievable rate `r_{ijm}` of user `j` of BS `i` in cluster `m`. -/
def achievableRate (net : MIMOMultiCellNOMA) (q : net.ClusterPower) (p : net.UserPower)
    (i : Fin net.numBS) (m : Fin net.numClusters)
    (j : Fin (net.usersPerCluster i m)) : ℝ :=
  net.subchannelBandwidth * Real.logb 2
    (1 + p i m j /
      ((∑ n ∈ Finset.univ.filter (fun n ↦ j < n), p i m n) + net.interferenceTerm q i m j))

private lemma detectRate_eq_logb_userNormalized (net : MIMOMultiCellNOMA)
    (q : net.ClusterPower) (p : net.UserPower)
    (i : Fin net.numBS) (m : Fin net.numClusters)
    (l j : Fin (net.usersPerCluster i m)) :
    net.detectRate q p i m l j =
      net.subchannelBandwidth * Real.logb 2
        (1 + p i m j /
          ((∑ n ∈ Finset.univ.filter (fun n ↦ j < n), p i m n) +
            net.userNormalizedInterference q i m l)) := by
  have hg : ‖net.effectiveDirectGain i m l‖ ^ 2 ≠ 0 :=
    (net.effectiveDirectGain_norm_sq_pos i m l).ne'
  simp only [detectRate]
  congr 2
  have hden :
      ‖net.effectiveDirectGain i m l‖ ^ 2 *
        ((∑ n ∈ Finset.univ.filter (fun n ↦ j < n), p i m n) +
          net.userNormalizedInterference q i m l) =
      ‖net.effectiveDirectGain i m l‖ ^ 2 *
          (∑ n ∈ Finset.univ.filter (fun n ↦ j < n), p i m n) +
        net.otherCellInterferencePlusNoise q i m l := by
    simp only [userNormalizedInterference, otherCellInterferencePlusNoise, mul_add,
      mul_div_cancel₀ _ hg]
  rw [← hden, mul_div_mul_left _ _ hg]

/-- Exact SIC bottleneck identity `r_{ijm} = min_{l ≥ j} r_{iljm}` for MIMO-NOMA. -/
theorem achievableRate_eq_inf_detectRate (net : MIMOMultiCellNOMA)
    {q : net.ClusterPower} {p : net.UserPower}
    (hq : ∀ k t, 0 ≤ q k t) (hp : ∀ k t u, 0 ≤ p k t u)
    (i : Fin net.numBS) (m : Fin net.numClusters)
    (j : Fin (net.usersPerCluster i m)) :
    net.achievableRate q p i m j =
      (Finset.univ.filter (fun l ↦ j ≤ l)).inf' (strongerUsers_nonempty j)
        (fun l ↦ net.detectRate q p i m l j) := by
  let s := Finset.univ.filter (fun l : Fin (net.usersPerCluster i m) ↦ j ≤ l)
  have hs : s.Nonempty := strongerUsers_nonempty j
  let S : ℝ := ∑ n ∈ Finset.univ.filter (fun n ↦ j < n), p i m n
  have hS : 0 ≤ S := Finset.sum_nonneg (fun n _ ↦ hp i m n)
  have hP : 0 ≤ p i m j := hp i m j
  have hH_pos : 0 < net.interferenceTerm q i m j :=
    net.isNOMAInterferenceKernel.pos q hq i m j
  have htwo : (1 : ℝ) < 2 := by norm_num
  apply le_antisymm
  · refine Finset.le_inf' hs _ (fun l hl ↦ ?_)
    rw [detectRate_eq_logb_userNormalized, achievableRate]
    have hHl_pos : 0 < net.userNormalizedInterference q i m l :=
      net.userNormalizedInterference_pos hq i m l
    have hHl_le : net.userNormalizedInterference q i m l ≤ net.interferenceTerm q i m j :=
      Finset.le_sup' (fun l' ↦ net.userNormalizedInterference q i m l') hl
    have hden_pos : 0 < S + net.userNormalizedInterference q i m l :=
      add_pos_of_nonneg_of_pos hS hHl_pos
    have hden_le :
        S + net.userNormalizedInterference q i m l ≤ S + net.interferenceTerm q i m j := by
      linarith
    have hdiv_le :
        p i m j / (S + net.interferenceTerm q i m j) ≤
          p i m j / (S + net.userNormalizedInterference q i m l) :=
      div_le_div_of_nonneg_left hP hden_pos hden_le
    have harg_le :
        1 + p i m j / (S + net.interferenceTerm q i m j) ≤
          1 + p i m j / (S + net.userNormalizedInterference q i m l) := by
      linarith
    have harg_pos : 0 < 1 + p i m j / (S + net.interferenceTerm q i m j) :=
      add_pos_of_pos_of_nonneg zero_lt_one
        (div_nonneg hP (add_pos_of_nonneg_of_pos hS hH_pos).le)
    refine mul_le_mul_of_nonneg_left ?_ net.subchannelBandwidth_pos.le
    exact Real.logb_le_logb_of_le htwo harg_pos harg_le
  · obtain ⟨lStar, hlStar, heq⟩ :=
      Finset.exists_mem_eq_sup' hs (fun l ↦ net.userNormalizedInterference q i m l)
    have hinf_le :
        s.inf' hs (fun l ↦ net.detectRate q p i m l j) ≤ net.detectRate q p i m lStar j :=
      Finset.inf'_le (fun l ↦ net.detectRate q p i m l j) hlStar
    rw [detectRate_eq_logb_userNormalized] at hinf_le
    rw [achievableRate, interferenceTerm_apply]
    change s.inf' hs (fun l ↦ net.detectRate q p i m l j) ≤
      net.subchannelBandwidth * Real.logb 2
        (1 + p i m j / (S + s.sup' hs (fun l ↦ net.userNormalizedInterference q i m l)))
    rw [heq]
    exact hinf_le

/-- Linear reformulation of the individual rate demand `r_{ijm} ≥ R_{ijm}` for MIMO-NOMA. -/
theorem achievableRate_ge_iff (net : MIMOMultiCellNOMA)
    {q : net.ClusterPower} {p : net.UserPower}
    (hq : ∀ k t, 0 ≤ q k t) (hp : ∀ k t u, 0 ≤ p k t u)
    (i : Fin net.numBS) (m : Fin net.numClusters)
    (j : Fin (net.usersPerCluster i m)) :
    net.achievableRate q p i m j ≥ net.rateDemand i m j ↔
      p i m j ≥ (2 ^ (net.rateDemand i m j / net.subchannelBandwidth) - 1) *
        ((∑ n ∈ Finset.univ.filter (fun n ↦ j < n), p i m n) +
          net.interferenceTerm q i m j) := by
  rw [achievableRate]
  exact logb_rate_ge_iff net.subchannelBandwidth_pos
    (net.isNOMAInterferenceKernel.pos q hq i m j)
    (hp i m j)
    (Finset.sum_nonneg (fun n _ ↦ hp i m n))

end MIMOMultiCellNOMA

/-! ### Master Power-Control Feasibility -/

/-- Joint feasibility predicate for the multi-cell NOMA power-control master problem:
nonnegative user powers `p ≥ 0` and subchannel/cluster powers `q ≥ 0` satisfy
- `q i m = ∑ j, p i m j` for every BS `i` and subchannel/cluster `m`,
- `p i m j ≥ (2 ^ (R i m j / B) - 1) * (∑ n > j, p i m n + H q i m j)` for every user `(i, m, j)`,
- `∑ m, q i m ≤ Q i` for every BS `i`. -/
def IsMasterFeasible {I M : ℕ} (N : Fin I → Fin M → ℕ) (B : ℝ)
    (R : (i : Fin I) → (m : Fin M) → Fin (N i m) → ℝ)
    (Q : Fin I → ℝ)
    (H : (Fin I → Fin M → ℝ) → (i : Fin I) → (m : Fin M) → Fin (N i m) → ℝ)
    (p : (i : Fin I) → (m : Fin M) → Fin (N i m) → ℝ)
    (q : Fin I → Fin M → ℝ) : Prop :=
  (∀ i m j, 0 ≤ p i m j) ∧
  (∀ i m, 0 ≤ q i m) ∧
  (∀ i m, q i m = ∑ j, p i m j) ∧
  (∀ i m j,
    (2 ^ (R i m j / B) - 1) *
      ((∑ n ∈ Finset.univ.filter (fun n ↦ j < n), p i m n) + H q i m j) ≤ p i m j) ∧
  (∀ i, ∑ m, q i m ≤ Q i)

/-- Definitional unfolding of `IsMasterFeasible`. -/
theorem isMasterFeasible_def {I M : ℕ} (N : Fin I → Fin M → ℕ) (B : ℝ)
    (R : (i : Fin I) → (m : Fin M) → Fin (N i m) → ℝ)
    (Q : Fin I → ℝ)
    (H : (Fin I → Fin M → ℝ) → (i : Fin I) → (m : Fin M) → Fin (N i m) → ℝ) :
    IsMasterFeasible N B R Q H = fun p q ↦
      (∀ i m j, 0 ≤ p i m j) ∧
      (∀ i m, 0 ≤ q i m) ∧
      (∀ i m, q i m = ∑ j, p i m j) ∧
      (∀ i m j,
        (2 ^ (R i m j / B) - 1) *
          ((∑ n ∈ Finset.univ.filter (fun n ↦ j < n), p i m n) + H q i m j) ≤ p i m j) ∧
      (∀ i, ∑ m, q i m ≤ Q i) :=
  rfl

/-- Componentwise characterization of `IsMasterFeasible`. -/
@[simp, grind =]
theorem isMasterFeasible_iff {I M : ℕ} (N : Fin I → Fin M → ℕ) (B : ℝ)
    (R : (i : Fin I) → (m : Fin M) → Fin (N i m) → ℝ)
    (Q : Fin I → ℝ)
    (H : (Fin I → Fin M → ℝ) → (i : Fin I) → (m : Fin M) → Fin (N i m) → ℝ)
    (p : (i : Fin I) → (m : Fin M) → Fin (N i m) → ℝ)
    (q : Fin I → Fin M → ℝ) :
    IsMasterFeasible N B R Q H p q ↔
      (∀ i m j, 0 ≤ p i m j) ∧
      (∀ i m, 0 ≤ q i m) ∧
      (∀ i m, q i m = ∑ j, p i m j) ∧
      (∀ i m j,
        (2 ^ (R i m j / B) - 1) *
          ((∑ n ∈ Finset.univ.filter (fun n ↦ j < n), p i m n) + H q i m j) ≤ p i m j) ∧
      (∀ i, ∑ m, q i m ≤ Q i) :=
  Iff.rfl

/-- Master-problem feasibility for a SISO multi-cell NOMA network `net`. -/
def MultiCellNOMA.IsMasterFeasible (net : MultiCellNOMA)
    (p : net.UserPower) (q : net.SubchannelPower) : Prop :=
  Papers.arxiv_1707_08204.IsMasterFeasible
    net.usersPerSubchannel net.subchannelBandwidth net.rateDemand net.maxPower
    net.interferenceTerm p q

/-- Definitional unfolding of `MultiCellNOMA.IsMasterFeasible`. -/
theorem MultiCellNOMA.isMasterFeasible_def (net : MultiCellNOMA) :
    net.IsMasterFeasible = fun p q ↦
      Papers.arxiv_1707_08204.IsMasterFeasible
        net.usersPerSubchannel net.subchannelBandwidth net.rateDemand net.maxPower
        net.interferenceTerm p q :=
  rfl

/-- Equivalence between `MultiCellNOMA.IsMasterFeasible` and direct SIC rate satisfaction
`net.achievableRate q p i m j ≥ net.rateDemand i m j` alongside nonnegativity, subchannel power
consistency, and per-BS power budgets. -/
theorem MultiCellNOMA.isMasterFeasible_iff_rate (net : MultiCellNOMA)
    (p : net.UserPower) (q : net.SubchannelPower) :
    net.IsMasterFeasible p q ↔
      (∀ i m j, 0 ≤ p i m j) ∧
      (∀ i m, 0 ≤ q i m) ∧
      (∀ i m, q i m = ∑ j, p i m j) ∧
      (∀ i m j, net.achievableRate q p i m j ≥ net.rateDemand i m j) ∧
      (∀ i, ∑ m, q i m ≤ net.maxPower i) := by
  simp only [MultiCellNOMA.IsMasterFeasible, isMasterFeasible_iff]
  constructor
  · rintro ⟨hp, hq, hsum, hrate, hpow⟩
    refine ⟨hp, hq, hsum, fun i m j ↦ ?_, hpow⟩
    exact (net.achievableRate_ge_iff hq hp i m j).2 (hrate i m j)
  · rintro ⟨hp, hq, hsum, hrate, hpow⟩
    refine ⟨hp, hq, hsum, fun i m j ↦ ?_, hpow⟩
    exact (net.achievableRate_ge_iff hq hp i m j).1 (hrate i m j)

/-- Master-problem feasibility for a MIMO-NOMA multi-cell network `net`. -/
def MIMOMultiCellNOMA.IsMasterFeasible (net : MIMOMultiCellNOMA)
    (p : net.UserPower) (q : net.ClusterPower) : Prop :=
  Papers.arxiv_1707_08204.IsMasterFeasible
    net.usersPerCluster net.subchannelBandwidth net.rateDemand net.maxPower
    net.interferenceTerm p q

/-- Definitional unfolding of `MIMOMultiCellNOMA.IsMasterFeasible`. -/
theorem MIMOMultiCellNOMA.isMasterFeasible_def (net : MIMOMultiCellNOMA) :
    net.IsMasterFeasible = fun p q ↦
      Papers.arxiv_1707_08204.IsMasterFeasible
        net.usersPerCluster net.subchannelBandwidth net.rateDemand net.maxPower
        net.interferenceTerm p q :=
  rfl

/-! ### Non-Degenerate Intended-Domain Witnesses -/

/-- Non-degenerate two-cell, two-subchannel, two-user-per-subchannel SISO-NOMA network with
strictly increasing direct gains (`2` and `4`), unit cross-cell interference gains (`1`), unit
bandwidth and noise variance, unit rate demands, and BS power budgets `10`. -/
def sampleTwoCellNetwork : MultiCellNOMA where
  numBS := 2
  numBS_pos := by decide
  numSubchannels := 2
  numSubchannels_pos := by decide
  usersPerSubchannel := fun _ _ ↦ 2
  two_le_users := fun _ _ ↦ le_rfl
  subchannelBandwidth := 1
  subchannelBandwidth_pos := zero_lt_one
  noiseVar := 1
  noiseVar_pos := zero_lt_one
  crossGain := fun k i _ j ↦
    if k = i then (if j = 0 then (2 : ℂ) else (4 : ℂ)) else (1 : ℂ)
  directGain_ne_zero := by
    intro i m j
    fin_cases j <;> norm_num
  directGain_mono := by
    intro i m j₁ j₂ hle
    fin_cases j₁ <;> fin_cases j₂ <;> simp at hle ⊢; norm_num
  rateDemand := fun _ _ _ ↦ 1
  rateDemand_pos := fun _ _ _ ↦ zero_lt_one
  maxPower := fun _ ↦ 10
  maxPower_pos := fun _ ↦ by norm_num

/-- Feasible user power allocation (`p_{i,m,0} = 1/2`, `p_{i,m,1} = 1/10`) for
`sampleTwoCellNetwork`. -/
def sampleTwoCellUserPower : sampleTwoCellNetwork.UserPower :=
  fun _ _ j ↦ if j.val = 0 then (1 / 2 : ℝ) else (1 / 10 : ℝ)

/-- Feasible subchannel total power allocation (`q_{i,m} = 3/5`) for `sampleTwoCellNetwork`. -/
def sampleTwoCellSubchannelPower : sampleTwoCellNetwork.SubchannelPower :=
  fun _ _ ↦ (3 / 5 : ℝ)

private lemma sampleTwoCellNetwork_userNormalizedInterference_eq
    (i : Fin 2) (m : Fin 2) (l : Fin 2) :
    sampleTwoCellNetwork.userNormalizedInterference sampleTwoCellSubchannelPower i m l =
      if l = 0 then (2 / 5 : ℝ) else (1 / 10 : ℝ) := by
  have herase : (Finset.univ.erase i : Finset (Fin 2)) = {1 - i} := by
    fin_cases i <;> decide
  unfold MultiCellNOMA.userNormalizedInterference MultiCellNOMA.directGain
    sampleTwoCellNetwork sampleTwoCellSubchannelPower
  simp only [herase, Finset.sum_singleton]
  fin_cases i <;> fin_cases l <;> norm_num

private lemma sampleTwoCellNetwork_interferenceTerm_eq
    (i : Fin sampleTwoCellNetwork.numBS) (m : Fin sampleTwoCellNetwork.numSubchannels)
    (j : Fin (sampleTwoCellNetwork.usersPerSubchannel i m)) :
    sampleTwoCellNetwork.interferenceTerm sampleTwoCellSubchannelPower i m j =
      if j.val = 0 then (2 / 5 : ℝ) else (1 / 10 : ℝ) := by
  rw [MultiCellNOMA.interferenceTerm_apply]
  have hs0 :
      strongerUsers (sampleTwoCellNetwork.usersPerSubchannel i m) ⟨0, Nat.zero_lt_two⟩ =
        {⟨0, Nat.zero_lt_two⟩, ⟨1, Nat.one_lt_two⟩} := by
    ext x
    have hx : x.val < 2 := x.isLt
    simp only [mem_strongerUsers_iff, Finset.mem_insert, Finset.mem_singleton, Fin.le_def,
      Fin.ext_iff]
    omega
  have hs1 :
      strongerUsers (sampleTwoCellNetwork.usersPerSubchannel i m) ⟨1, Nat.one_lt_two⟩ =
        {⟨1, Nat.one_lt_two⟩} := by
    ext x
    have hx : x.val < 2 := x.isLt
    simp only [mem_strongerUsers_iff, Finset.mem_singleton, Fin.le_def, Fin.ext_iff]
    omega
  have hval : ∀ (l : Fin (sampleTwoCellNetwork.usersPerSubchannel i m)),
      sampleTwoCellNetwork.userNormalizedInterference sampleTwoCellSubchannelPower i m l =
        if l.val = 0 then (2 / 5 : ℝ) else (1 / 10 : ℝ) := by
    intro l
    dsimp only [sampleTwoCellNetwork] at i m l
    simpa using sampleTwoCellNetwork_userNormalizedInterference_eq i m l
  fin_cases j
  · simp [hs0, hval]
    norm_num
  · simp [hs1, hval]

/-- Joint satisfiability witness: `(sampleTwoCellUserPower, sampleTwoCellSubchannelPower)` is
feasible for `sampleTwoCellNetwork`. -/
theorem sampleTwoCellNetwork_isMasterFeasible :
    sampleTwoCellNetwork.IsMasterFeasible
      sampleTwoCellUserPower sampleTwoCellSubchannelPower := by
  unfold MultiCellNOMA.IsMasterFeasible IsMasterFeasible
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i m j
    dsimp only [sampleTwoCellNetwork, sampleTwoCellUserPower] at j ⊢
    fin_cases j <;> norm_num
  · intro i m
    norm_num [sampleTwoCellSubchannelPower]
  · intro i m
    change (3 / 5 : ℝ) = ∑ j : Fin 2, if j.val = 0 then (1 / 2 : ℝ) else (1 / 10 : ℝ)
    rw [Fin.sum_univ_two]
    norm_num
  · intro i m j
    rw [sampleTwoCellNetwork_interferenceTerm_eq]
    dsimp only [sampleTwoCellNetwork] at i m j
    have hfilt0 : Finset.univ.filter (fun n : Fin 2 ↦ (0 : Fin 2) < n) = {1} := by decide
    have hfilt1 : Finset.univ.filter (fun n : Fin 2 ↦ (1 : Fin 2) < n) = ∅ := by decide
    fin_cases j
    · change (2 ^ ((1 : ℝ) / 1) - 1) *
        ((∑ n ∈ Finset.univ.filter (fun n : Fin 2 ↦ (0 : Fin 2) < n),
          if n.val = 0 then (1 / 2 : ℝ) else (1 / 10 : ℝ)) + 2 / 5) ≤ 1 / 2
      rw [hfilt0, Finset.sum_singleton]
      norm_num
    · change (2 ^ ((1 : ℝ) / 1) - 1) *
        ((∑ n ∈ Finset.univ.filter (fun n : Fin 2 ↦ (1 : Fin 2) < n),
          if n.val = 0 then (1 / 2 : ℝ) else (1 / 10 : ℝ)) + 1 / 10) ≤ 1 / 10
      rw [hfilt1, Finset.sum_empty]
      norm_num
  · intro i
    change ∑ m : Fin 2, (3 / 5 : ℝ) ≤ 10
    rw [Fin.sum_univ_two]
    norm_num

/-- Existential non-vacuity theorem establishing that a two-cell, two-subchannel,
two-user-per-subchannel `MultiCellNOMA` network with strictly nonzero cross-cell gains admits a
feasible power allocation for the master power-control problem. -/
theorem exists_feasible_multiCellNOMA :
    ∃ (net : MultiCellNOMA) (p : net.UserPower) (q : net.SubchannelPower),
      net.numBS = 2 ∧
      net.numSubchannels = 2 ∧
      (∀ i m, net.usersPerSubchannel i m = 2) ∧
      (∀ k i m j, net.crossGain k i m j ≠ 0) ∧
      net.IsMasterFeasible p q := by
  refine ⟨sampleTwoCellNetwork, sampleTwoCellUserPower, sampleTwoCellSubchannelPower,
    rfl, rfl, fun _ _ ↦ rfl, ?_, sampleTwoCellNetwork_isMasterFeasible⟩
  intro k i m j
  dsimp only [sampleTwoCellNetwork] at k i m j ⊢
  fin_cases k <;> fin_cases i <;> fin_cases j <;> norm_num

/-- Non-degenerate two-cell, two-cluster, two-antenna, two-user-per-cluster MIMO-NOMA network
with orthogonal cluster detection vectors satisfying the zero-forcing condition and nonzero
inter-cell interference. -/
def sampleTwoCellMIMONetwork : MIMOMultiCellNOMA where
  numBS := 2
  numBS_pos := by decide
  numClusters := 2
  numClusters_pos := by decide
  numUserAntennas := 2
  numClusters_le_userAntennas := le_rfl
  usersPerCluster := fun _ _ ↦ 2
  two_le_users := fun _ _ ↦ le_rfl
  subchannelBandwidth := 1
  subchannelBandwidth_pos := zero_lt_one
  noiseVar := 1
  noiseVar_pos := zero_lt_one
  mimoChannel := fun k i t m j ↦
    if k = i then
      (if t = m then EuclideanSpace.single m (if j = 0 then (2 : ℂ) else (4 : ℂ))
       else EuclideanSpace.single t (1 : ℂ))
    else
      EuclideanSpace.single m (1 : ℂ)
  detectVec := fun _ m _ ↦ EuclideanSpace.single m (1 : ℂ)
  detectVec_ne_zero := by
    intro i m j h
    have h0 := congr_arg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v.ofLp m) h
    simp at h0
  zeroForcing := by
    intro i m j t htm
    simp [htm, EuclideanSpace.inner_single_left]
  effectiveDirectGain_ne_zero := by
    intro i m j
    simp only [EuclideanSpace.inner_single_left, PiLp.ofLp_single, Pi.single_eq_same, ↓reduceIte,
      map_one, one_mul]
    fin_cases j <;> norm_num
  effectiveDirectGain_mono := by
    intro i m j₁ j₂ hle
    simp only [EuclideanSpace.inner_single_left, PiLp.ofLp_single, Pi.single_eq_same, ↓reduceIte,
      map_one, one_mul]
    fin_cases j₁ <;> fin_cases j₂ <;> simp at hle ⊢; norm_num
  rateDemand := fun _ _ _ ↦ 1
  rateDemand_pos := fun _ _ _ ↦ zero_lt_one
  maxPower := fun _ ↦ 10
  maxPower_pos := fun _ ↦ by norm_num

/-- Feasible user power allocation (`p_{i,m,0} = 5/4`, `p_{i,m,1} = 1/4`) for
`sampleTwoCellMIMONetwork`. -/
def sampleTwoCellMIMOUserPower : sampleTwoCellMIMONetwork.UserPower :=
  fun _ _ j ↦ if j.val = 0 then (5 / 4 : ℝ) else (1 / 4 : ℝ)

/-- Feasible cluster total power allocation (`q_{i,m} = 3/2`) for `sampleTwoCellMIMONetwork`. -/
def sampleTwoCellMIMOClusterPower : sampleTwoCellMIMONetwork.ClusterPower :=
  fun _ _ ↦ (3 / 2 : ℝ)

private lemma sampleTwoCellMIMONetwork_userNormalizedInterference_eq
    (i : Fin 2) (m : Fin 2) (l : Fin 2) :
    sampleTwoCellMIMONetwork.userNormalizedInterference sampleTwoCellMIMOClusterPower i m l =
      if l = 0 then (1 : ℝ) else (1 / 4 : ℝ) := by
  have herase : (Finset.univ.erase i : Finset (Fin 2)) = {1 - i} := by
    fin_cases i <;> decide
  have hnorm_detect : ‖EuclideanSpace.single m (1 : ℂ)‖ ^ 2 = 1 := by
    rw [@norm_sq_eq_re_inner ℂ (EuclideanSpace ℂ (Fin 2)) _ _ _]
    simp
  have hnorm_eff : ∀ (c : ℂ),
      ‖inner ℂ (EuclideanSpace.single m (1 : ℂ)) (EuclideanSpace.single m c)‖ ^ 2 = ‖c‖ ^ 2 := by
    intro c
    simp [EuclideanSpace.inner_single_left]
  have hnorm_cross : ∀ (t : Fin 2) (c : ℂ),
      ‖inner ℂ (EuclideanSpace.single m (1 : ℂ))
        (if (1 - i) = i then
          if t = m then EuclideanSpace.single m c else EuclideanSpace.single t (1 : ℂ)
        else EuclideanSpace.single m (1 : ℂ))‖ ^ 2 = 1 := by
    intro t c
    have hki : (1 - i) ≠ i := by fin_cases i <;> decide
    simp [hki]
  unfold MIMOMultiCellNOMA.userNormalizedInterference MIMOMultiCellNOMA.effectiveDirectGain
    sampleTwoCellMIMONetwork sampleTwoCellMIMOClusterPower
  simp only [herase, Finset.sum_singleton, hnorm_cross, Fin.sum_univ_two, hnorm_detect]
  fin_cases l <;> simp only [↓reduceIte, hnorm_eff] <;> norm_num

private lemma sampleTwoCellMIMONetwork_interferenceTerm_eq
    (i : Fin sampleTwoCellMIMONetwork.numBS) (m : Fin sampleTwoCellMIMONetwork.numClusters)
    (j : Fin (sampleTwoCellMIMONetwork.usersPerCluster i m)) :
    sampleTwoCellMIMONetwork.interferenceTerm sampleTwoCellMIMOClusterPower i m j =
      if j.val = 0 then (1 : ℝ) else (1 / 4 : ℝ) := by
  rw [MIMOMultiCellNOMA.interferenceTerm_apply]
  have hs0 :
      strongerUsers (sampleTwoCellMIMONetwork.usersPerCluster i m) ⟨0, Nat.zero_lt_two⟩ =
        {⟨0, Nat.zero_lt_two⟩, ⟨1, Nat.one_lt_two⟩} := by
    ext x
    have hx : x.val < 2 := x.isLt
    simp only [mem_strongerUsers_iff, Finset.mem_insert, Finset.mem_singleton, Fin.le_def,
      Fin.ext_iff]
    omega
  have hs1 :
      strongerUsers (sampleTwoCellMIMONetwork.usersPerCluster i m) ⟨1, Nat.one_lt_two⟩ =
        {⟨1, Nat.one_lt_two⟩} := by
    ext x
    have hx : x.val < 2 := x.isLt
    simp only [mem_strongerUsers_iff, Finset.mem_singleton, Fin.le_def, Fin.ext_iff]
    omega
  have hval : ∀ (l : Fin (sampleTwoCellMIMONetwork.usersPerCluster i m)),
      sampleTwoCellMIMONetwork.userNormalizedInterference sampleTwoCellMIMOClusterPower i m l =
        if l.val = 0 then (1 : ℝ) else (1 / 4 : ℝ) := by
    intro l
    dsimp only [sampleTwoCellMIMONetwork] at i m l
    simpa using sampleTwoCellMIMONetwork_userNormalizedInterference_eq i m l
  fin_cases j
  · simp [hs0, hval]
    norm_num
  · simp [hs1, hval]

/-- Joint satisfiability witness for `sampleTwoCellMIMONetwork`. -/
theorem sampleTwoCellMIMONetwork_isMasterFeasible :
    sampleTwoCellMIMONetwork.IsMasterFeasible
      sampleTwoCellMIMOUserPower sampleTwoCellMIMOClusterPower := by
  unfold MIMOMultiCellNOMA.IsMasterFeasible IsMasterFeasible
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i m j
    dsimp only [sampleTwoCellMIMONetwork, sampleTwoCellMIMOUserPower] at j ⊢
    fin_cases j <;> norm_num
  · intro i m
    norm_num [sampleTwoCellMIMOClusterPower]
  · intro i m
    change (3 / 2 : ℝ) = ∑ j : Fin 2, if j.val = 0 then (5 / 4 : ℝ) else (1 / 4 : ℝ)
    rw [Fin.sum_univ_two]
    norm_num
  · intro i m j
    rw [sampleTwoCellMIMONetwork_interferenceTerm_eq]
    dsimp only [sampleTwoCellMIMONetwork] at i m j
    have hfilt0 : Finset.univ.filter (fun n : Fin 2 ↦ (0 : Fin 2) < n) = {1} := by decide
    have hfilt1 : Finset.univ.filter (fun n : Fin 2 ↦ (1 : Fin 2) < n) = ∅ := by decide
    fin_cases j
    · change (2 ^ ((1 : ℝ) / 1) - 1) *
        ((∑ n ∈ Finset.univ.filter (fun n : Fin 2 ↦ (0 : Fin 2) < n),
          if n.val = 0 then (5 / 4 : ℝ) else (1 / 4 : ℝ)) + 1) ≤ 5 / 4
      rw [hfilt0, Finset.sum_singleton]
      norm_num
    · change (2 ^ ((1 : ℝ) / 1) - 1) *
        ((∑ n ∈ Finset.univ.filter (fun n : Fin 2 ↦ (1 : Fin 2) < n),
          if n.val = 0 then (5 / 4 : ℝ) else (1 / 4 : ℝ)) + 1 / 4) ≤ 1 / 4
      rw [hfilt1, Finset.sum_empty]
      norm_num
  · intro i
    change ∑ m : Fin 2, (3 / 2 : ℝ) ≤ 10
    rw [Fin.sum_univ_two]
    norm_num

end Papers.arxiv_1707_08204
