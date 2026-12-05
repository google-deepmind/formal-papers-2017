module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meysam Masoudi, Cicek Cavdar, "Device vs
   Edge Computing for Mobile Services: Delay-aware Decision Making to Minimize Power
   Consumption", arXiv:1711.03771 (v1), https://arxiv.org/abs/1711.03771. Original paper
   copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.MonotoneOperator.InterferenceFunction.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Cell OFDMA Mobile Edge Computing Network and Power-Delay Models

Formalizes the multi-cell, multi-user OFDMA mobile edge computing (MEC) network model, local
processing and offloading power models, inter-cell interference, SINR (bridged to
`Optimization.InterferenceFunction.sinr`), and transmission/edge delay models from Section II of
Masoudi and Cavdar (`arXiv:1711.03771v1`).

## Main declarations

- `Papers.arxiv_1711_03771.MecNetwork`: Network carrier encoding `N_c` cells, per-cell user
  counts `F_i`, `N` sub-channels, bandwidth `B`, noise variance `σ²`, channel and inter-cell
  interference gains, task bit-lengths `L_{i,j}`, delay thresholds `T_{i,j}`, CPU power constants
  `M_{i,j}` and exponent `m`, amplifier efficiency `η`, circuit power `p_c`, power budget
  `p_max`, and edge processing rate capacities `R_{i,max}^{Proc}`.
- `Papers.arxiv_1711_03771.MecNetwork.localPower`: Local CPU power model
  `M_{i,j} (L_{i,j} / T_{i,j})^m`.
- `Papers.arxiv_1711_03771.MecNetwork.txPower`,
  `Papers.arxiv_1711_03771.MecNetwork.offloadPower`,
  `Papers.arxiv_1711_03771.MecNetwork.userPower`,
  `Papers.arxiv_1711_03771.MecNetwork.totalPower`: Offloading and total power consumption.
- `Papers.arxiv_1711_03771.MecNetwork.interference`,
  `Papers.arxiv_1711_03771.MecNetwork.sinr`,
  `Papers.arxiv_1711_03771.MecNetwork.sinr_eq_interferenceFunction_sinr`: Inter-cell interference
  and uplink SINR.
- `Papers.arxiv_1711_03771.MecNetwork.minNormRate`,
  `Papers.arxiv_1711_03771.MecNetwork.normTxRate`,
  `Papers.arxiv_1711_03771.MecNetwork.txRate`,
  `Papers.arxiv_1711_03771.MecNetwork.txDelay`,
  `Papers.arxiv_1711_03771.MecNetwork.edgeDelay`,
  `Papers.arxiv_1711_03771.MecNetwork.totalOffloadDelay`: Uplink rate and delay expressions.
- `Papers.arxiv_1711_03771.network_nonvacuous_witness`: Non-degenerate 2-cell, 2-user/cell,
  3-subchannel instantiation verifying joint consistency of all standing hypotheses.

## Source correspondence

- `MCCFinalTMC_WithoutColor.tex` Section II:
  - Eq. `\eqref{Local_Power_Consumption_Model}` (line 746): `MecNetwork.localPower`.
  - Eqs. `\eqref{User_Power_Consumption}`, `\eqref{Offloading_Power_Model}` (lines 754-760):
    `MecNetwork.txPower`, `MecNetwork.offloadPower`.
  - Eqs. `\eqref{total_power_consumption_pij}`, `\eqref{p_ij}` (lines 770-775):
    `MecNetwork.userPower`, `MecNetwork.totalPower`.
  - Eqs. `\eqref{SINR}`, `\eqref{Interferenec}` (lines 785-791): `MecNetwork.sinr`,
    `MecNetwork.interference`.
  - Eq. `\eqref{eq:Delay}` (lines 798-804) and Eq. `\eqref{Delay_equivalent}` (line 847):
    `MecNetwork.edgeDelay`, `MecNetwork.totalOffloadDelay`, `MecNetwork.minNormRate`.

## Formalization Notes

- In Eq. `\eqref{Interferenec}` (line 790), the inner sum over users of interfering cell `k` uses
  upper limit `F_i` instead of `F_k`; `MecNetwork.interference` sums over `Fin (net.numUsers k)`.
- In Eq. `\eqref{total_power_consumption}` (line 781), `p_c` appears inside the sub-channel sum
  divided by `η`, contradicting Eqs. `\eqref{Offloading_Power_Model}` and `\eqref{p_ij}`;
  `MecNetwork.totalPower` follows `\eqref{Offloading_Power_Model}` and `\eqref{p_ij}`.
-/

public section

namespace Papers.arxiv_1711_03771

open PaperLib

/-- Multi-cell, multi-user OFDMA mobile edge computing network parameters and standing physical
positivity/nonnegativity assumptions (`MCCFinalTMC_WithoutColor.tex` Section II). -/
structure MecNetwork where
  /-- Number of cells `N_c`. -/
  numCells : ℕ
  /-- Number of active mobile users `F_i` in each cell `i`. -/
  numUsers : Fin numCells → ℕ
  /-- Number of OFDMA sub-channels `N`. -/
  numSubchannels : ℕ
  /-- Sub-channel bandwidth `B > 0`. -/
  bandwidth : ℝ
  bandwidth_pos : 0 < bandwidth
  /-- Thermal noise power `σ² > 0` per sub-channel. -/
  noisePower : ℝ
  noisePower_pos : 0 < noisePower
  /-- Direct uplink channel gain `h_{i,j,n} ≥ 0`. -/
  channelGain : (i : Fin numCells) → Fin (numUsers i) → Fin numSubchannels → ℝ
  channelGain_nonneg : ∀ i j n, 0 ≤ channelGain i j n
  /-- Cross-cell interference gain `h_{k,m,n}^i ≥ 0` from user `(k, m)` to cell `i`. -/
  interfGain : (k : Fin numCells) → Fin (numUsers k) → Fin numCells → Fin numSubchannels → ℝ
  interfGain_nonneg : ∀ k m i n, 0 ≤ interfGain k m i n
  /-- Input bit-stream length `L_{i,j} > 0`. -/
  dataLength : (i : Fin numCells) → Fin (numUsers i) → ℝ
  dataLength_pos : ∀ i j, 0 < dataLength i j
  /-- Delay threshold `T_{i,j} > 0`. -/
  delayThreshold : (i : Fin numCells) → Fin (numUsers i) → ℝ
  delayThreshold_pos : ∀ i j, 0 < delayThreshold i j
  /-- Local CPU power coefficient `M_{i,j} ≥ 0`. -/
  localFactor : (i : Fin numCells) → Fin (numUsers i) → ℝ
  localFactor_nonneg : ∀ i j, 0 ≤ localFactor i j
  /-- CPU frequency/power scaling exponent `m ≥ 0`. -/
  powerExponent : ℝ
  powerExponent_nonneg : 0 ≤ powerExponent
  /-- Power amplifier efficiency `η > 0`. -/
  ampEfficiency : ℝ
  ampEfficiency_pos : 0 < ampEfficiency
  /-- Constant circuit power `p_c ≥ 0`. -/
  circuitPower : ℝ
  circuitPower_nonneg : 0 ≤ circuitPower
  /-- Per-user maximum transmit power `p_max ≥ 0`. -/
  maxTxPower : ℝ
  maxTxPower_nonneg : 0 ≤ maxTxPower
  /-- Edge server normalized rate capacity `R_{i,max}^{Proc} ≥ 0` in cell `i`. -/
  maxProcRate : Fin numCells → ℝ
  maxProcRate_nonneg : ∀ i, 0 ≤ maxProcRate i

namespace MecNetwork

/-- Type of sub-channel assignment matrices `a_{i,j,n}`. -/
abbrev ChannelAlloc (net : MecNetwork) : Type :=
  (i : Fin net.numCells) → Fin (net.numUsers i) → Fin net.numSubchannels → ℝ

/-- Type of transmit power allocation tensors `p_{i,j,n}`. -/
abbrev PowerAlloc (net : MecNetwork) : Type :=
  (i : Fin net.numCells) → Fin (net.numUsers i) → Fin net.numSubchannels → ℝ

/-- Type of offloading decision vectors `s_{i,j}`. -/
abbrev OffloadDec (net : MecNetwork) : Type :=
  (i : Fin net.numCells) → Fin (net.numUsers i) → ℝ

/-- Indexed type of `(cell, user)` pairs in `net`. -/
abbrev UserIdx (net : MecNetwork) : Type :=
  Σ i : Fin net.numCells, Fin (net.numUsers i)

/-- Indexed type of `(cell, user, sub-channel)` triples in `net`. -/
abbrev PowerIdx (net : MecNetwork) : Type :=
  Σ i : Fin net.numCells, Fin (net.numUsers i) × Fin net.numSubchannels

/-! ### Power models -/

/-- Local CPU processing power consumption `M_{i,j} (L_{i,j} / T_{i,j})^m`
(`\eqref{Local_Power_Consumption_Model}`). -/
noncomputable def localPower (net : MecNetwork)
    (i : Fin net.numCells) (j : Fin (net.numUsers i)) : ℝ :=
  net.localFactor i j * (net.dataLength i j / net.delayThreshold i j) ^ net.powerExponent

/-- Definitional characterization of `MecNetwork.localPower`. -/
theorem localPower_def (net : MecNetwork) :
    net.localPower = fun i j ↦
      net.localFactor i j * (net.dataLength i j / net.delayThreshold i j) ^ net.powerExponent := by
  unfold localPower
  rfl

/-- Evaluation formula for `MecNetwork.localPower`. -/
@[simp]
theorem localPower_apply (net : MecNetwork) (i : Fin net.numCells) (j : Fin (net.numUsers i)) :
    net.localPower i j =
      net.localFactor i j * (net.dataLength i j / net.delayThreshold i j) ^ net.powerExponent := by
  unfold localPower
  rfl

/-- Nonnegativity of `MecNetwork.localPower`. -/
theorem localPower_nonneg (net : MecNetwork) (i : Fin net.numCells) (j : Fin (net.numUsers i)) :
    0 ≤ net.localPower i j := by
  rw [localPower_apply]
  exact mul_nonneg (net.localFactor_nonneg i j) (Real.rpow_nonneg
    (div_nonneg (net.dataLength_pos i j).le (net.delayThreshold_pos i j).le) _)

/-- Per-user uplink transmit power `p^{tx}_{i,j} = ∑_n a_{i,j,n} p_{i,j,n}`
(`\eqref{User_Power_Consumption}`). -/
noncomputable def txPower (net : MecNetwork) (a : net.ChannelAlloc) (p : net.PowerAlloc)
    (i : Fin net.numCells) (j : Fin (net.numUsers i)) : ℝ :=
  ∑ n : Fin net.numSubchannels, a i j n * p i j n

/-- Definitional characterization of `MecNetwork.txPower`. -/
theorem txPower_def (net : MecNetwork) (a : net.ChannelAlloc) (p : net.PowerAlloc) :
    net.txPower a p = fun i j ↦ ∑ n : Fin net.numSubchannels, a i j n * p i j n := by
  unfold txPower
  rfl

/-- Evaluation formula for `MecNetwork.txPower`. -/
@[simp]
theorem txPower_apply (net : MecNetwork) (a : net.ChannelAlloc) (p : net.PowerAlloc)
    (i : Fin net.numCells) (j : Fin (net.numUsers i)) :
    net.txPower a p i j = ∑ n : Fin net.numSubchannels, a i j n * p i j n := by
  unfold txPower
  rfl

/-- Nonnegativity of `MecNetwork.txPower` under nonnegative `a` and `p`. -/
theorem txPower_nonneg (net : MecNetwork) {a : net.ChannelAlloc} {p : net.PowerAlloc}
    (ha : ∀ i j n, 0 ≤ a i j n) (hp : ∀ i j n, 0 ≤ p i j n)
    (i : Fin net.numCells) (j : Fin (net.numUsers i)) :
    0 ≤ net.txPower a p i j := by
  rw [txPower_apply]
  exact Finset.sum_nonneg fun n _ ↦ mul_nonneg (ha i j n) (hp i j n)

/-- Total offloading power consumption `P^{Tx}_{i,j} = (1 / η) p^{tx}_{i,j} + p_c`
(`\eqref{Offloading_Power_Model}`). -/
noncomputable def offloadPower (net : MecNetwork) (a : net.ChannelAlloc) (p : net.PowerAlloc)
    (i : Fin net.numCells) (j : Fin (net.numUsers i)) : ℝ :=
  (1 / net.ampEfficiency) * net.txPower a p i j + net.circuitPower

/-- Definitional characterization of `MecNetwork.offloadPower`. -/
theorem offloadPower_def (net : MecNetwork) (a : net.ChannelAlloc) (p : net.PowerAlloc) :
    net.offloadPower a p =
      fun i j ↦ (1 / net.ampEfficiency) * net.txPower a p i j + net.circuitPower := by
  unfold offloadPower
  rfl

/-- Evaluation formula for `MecNetwork.offloadPower`. -/
@[simp]
theorem offloadPower_apply (net : MecNetwork) (a : net.ChannelAlloc) (p : net.PowerAlloc)
    (i : Fin net.numCells) (j : Fin (net.numUsers i)) :
    net.offloadPower a p i j =
      (1 / net.ampEfficiency) * net.txPower a p i j + net.circuitPower := by
  unfold offloadPower
  rfl

/-- Nonnegativity of `MecNetwork.offloadPower` under nonnegative `a` and `p`. -/
theorem offloadPower_nonneg (net : MecNetwork) {a : net.ChannelAlloc} {p : net.PowerAlloc}
    (ha : ∀ i j n, 0 ≤ a i j n) (hp : ∀ i j n, 0 ≤ p i j n)
    (i : Fin net.numCells) (j : Fin (net.numUsers i)) :
    0 ≤ net.offloadPower a p i j := by
  rw [offloadPower_apply]
  exact add_nonneg (mul_nonneg (one_div_nonneg.mpr net.ampEfficiency_pos.le)
    (net.txPower_nonneg ha hp i j)) net.circuitPower_nonneg

/-- Combined power consumption of user `(i, j)`:
`p_{i,j} = s_{i,j} P^{Tx}_{i,j} + (1 - s_{i,j}) p^{Local}_{i,j}` (`\eqref{p_ij}`). -/
noncomputable def userPower (net : MecNetwork) (a : net.ChannelAlloc) (p : net.PowerAlloc)
    (s : net.OffloadDec) (i : Fin net.numCells) (j : Fin (net.numUsers i)) : ℝ :=
  s i j * net.offloadPower a p i j + (1 - s i j) * net.localPower i j

/-- Definitional characterization of `MecNetwork.userPower`. -/
theorem userPower_def (net : MecNetwork) (a : net.ChannelAlloc) (p : net.PowerAlloc)
    (s : net.OffloadDec) :
    net.userPower a p s = fun i j ↦
      s i j * net.offloadPower a p i j + (1 - s i j) * net.localPower i j := by
  unfold userPower
  rfl

/-- Evaluation formula for `MecNetwork.userPower`. -/
@[simp]
theorem userPower_apply (net : MecNetwork) (a : net.ChannelAlloc) (p : net.PowerAlloc)
    (s : net.OffloadDec) (i : Fin net.numCells) (j : Fin (net.numUsers i)) :
    net.userPower a p s i j =
      s i j * net.offloadPower a p i j + (1 - s i j) * net.localPower i j := by
  unfold userPower
  rfl

/-- Nonnegativity of `MecNetwork.userPower` for `0 ≤ a`, `0 ≤ p`, and `s ∈ [0, 1]`. -/
theorem userPower_nonneg (net : MecNetwork) {a : net.ChannelAlloc} {p : net.PowerAlloc}
    {s : net.OffloadDec} (ha : ∀ i j n, 0 ≤ a i j n) (hp : ∀ i j n, 0 ≤ p i j n)
    (hs0 : ∀ i j, 0 ≤ s i j) (hs1 : ∀ i j, s i j ≤ 1)
    (i : Fin net.numCells) (j : Fin (net.numUsers i)) :
    0 ≤ net.userPower a p s i j := by
  rw [userPower_apply]
  exact add_nonneg
    (mul_nonneg (hs0 i j) (net.offloadPower_nonneg ha hp i j))
    (mul_nonneg (sub_nonneg.mpr (hs1 i j)) (net.localPower_nonneg i j))

/-- Network-wide aggregated power consumption `P^{Total} = ∑_i ∑_j p_{i,j}`
(`\eqref{total_power_consumption_pij}`). -/
noncomputable def totalPower (net : MecNetwork) (a : net.ChannelAlloc) (p : net.PowerAlloc)
    (s : net.OffloadDec) : ℝ :=
  ∑ i : Fin net.numCells, ∑ j : Fin (net.numUsers i), net.userPower a p s i j

/-- Definitional characterization of `MecNetwork.totalPower`. -/
theorem totalPower_def (net : MecNetwork) :
    net.totalPower = fun a p s ↦
      ∑ i : Fin net.numCells, ∑ j : Fin (net.numUsers i), net.userPower a p s i j := by
  unfold totalPower
  rfl

/-- Evaluation formula for `MecNetwork.totalPower`. -/
@[simp]
theorem totalPower_apply (net : MecNetwork) (a : net.ChannelAlloc) (p : net.PowerAlloc)
    (s : net.OffloadDec) :
    net.totalPower a p s =
      ∑ i : Fin net.numCells, ∑ j : Fin (net.numUsers i), net.userPower a p s i j := by
  unfold totalPower
  rfl

/-- Nonnegativity of `MecNetwork.totalPower` for `0 ≤ a`, `0 ≤ p`, and `s ∈ [0, 1]`. -/
theorem totalPower_nonneg (net : MecNetwork) {a : net.ChannelAlloc} {p : net.PowerAlloc}
    {s : net.OffloadDec} (ha : ∀ i j n, 0 ≤ a i j n) (hp : ∀ i j n, 0 ≤ p i j n)
    (hs0 : ∀ i j, 0 ≤ s i j) (hs1 : ∀ i j, s i j ≤ 1) :
    0 ≤ net.totalPower a p s := by
  rw [totalPower_apply]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    net.userPower_nonneg ha hp hs0 hs1 i j

/-! ### Inter-cell interference and SINR -/

/-- Inter-cell interference at base station `i` on sub-channel `n` (`\eqref{Interferenec}`):
`I_{i,n} = ∑_{k ≠ i} ∑_m a_{k,m,n} s_{k,m} p_{k,m,n} h_{k,m,n}^i`. -/
noncomputable def interference (net : MecNetwork) (a : net.ChannelAlloc) (p : net.PowerAlloc)
    (s : net.OffloadDec) (i : Fin net.numCells) (n : Fin net.numSubchannels) : ℝ :=
  ∑ k : Fin net.numCells, if k = i then 0 else
    ∑ m : Fin (net.numUsers k), a k m n * s k m * p k m n * net.interfGain k m i n

/-- Definitional characterization of `MecNetwork.interference`. -/
theorem interference_def (net : MecNetwork) (a : net.ChannelAlloc) (p : net.PowerAlloc)
    (s : net.OffloadDec) :
    net.interference a p s = fun i n ↦
      ∑ k : Fin net.numCells, if k = i then 0 else
        ∑ m : Fin (net.numUsers k), a k m n * s k m * p k m n * net.interfGain k m i n := by
  unfold interference
  rfl

/-- Evaluation formula for `MecNetwork.interference`. -/
@[simp]
theorem interference_apply (net : MecNetwork) (a : net.ChannelAlloc) (p : net.PowerAlloc)
    (s : net.OffloadDec) (i : Fin net.numCells) (n : Fin net.numSubchannels) :
    net.interference a p s i n =
      ∑ k : Fin net.numCells, if k = i then 0 else
        ∑ m : Fin (net.numUsers k), a k m n * s k m * p k m n * net.interfGain k m i n := by
  unfold interference
  rfl

/-- Nonnegativity of `MecNetwork.interference`. -/
theorem interference_nonneg (net : MecNetwork) {a : net.ChannelAlloc} {p : net.PowerAlloc}
    {s : net.OffloadDec} (ha : ∀ i j n, 0 ≤ a i j n) (hp : ∀ i j n, 0 ≤ p i j n)
    (hs0 : ∀ i j, 0 ≤ s i j) (i : Fin net.numCells) (n : Fin net.numSubchannels) :
    0 ≤ net.interference a p s i n := by
  rw [interference_apply]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  split_ifs
  · exact le_rfl
  · refine Finset.sum_nonneg fun m _ ↦ ?_
    exact mul_nonneg (mul_nonneg (mul_nonneg (ha k m n) (hs0 k m)) (hp k m n))
      (net.interfGain_nonneg k m i n)

/-- Strict positivity of `σ² + I_{i,n}`. -/
theorem noise_add_interference_pos (net : MecNetwork) {a : net.ChannelAlloc} {p : net.PowerAlloc}
    {s : net.OffloadDec} (ha : ∀ i j n, 0 ≤ a i j n) (hp : ∀ i j n, 0 ≤ p i j n)
    (hs0 : ∀ i j, 0 ≤ s i j) (i : Fin net.numCells) (n : Fin net.numSubchannels) :
    0 < net.noisePower + net.interference a p s i n :=
  add_pos_of_pos_of_nonneg net.noisePower_pos (net.interference_nonneg ha hp hs0 i n)

/-- Uplink SINR `γ_{i,j,n} = (p_{i,j,n} h_{i,j,n}) / (σ² + I_{i,n})` (`\eqref{SINR}`). -/
noncomputable def sinr (net : MecNetwork) (a : net.ChannelAlloc) (p : net.PowerAlloc)
    (s : net.OffloadDec) (i : Fin net.numCells) (j : Fin (net.numUsers i))
    (n : Fin net.numSubchannels) : ℝ :=
  p i j n * net.channelGain i j n / (net.noisePower + net.interference a p s i n)

/-- Definitional characterization of `MecNetwork.sinr`. -/
theorem sinr_def (net : MecNetwork) (a : net.ChannelAlloc) (p : net.PowerAlloc)
    (s : net.OffloadDec) :
    net.sinr a p s = fun i j n ↦
      p i j n * net.channelGain i j n / (net.noisePower + net.interference a p s i n) := by
  unfold sinr
  rfl

/-- Evaluation formula for `MecNetwork.sinr`. -/
@[simp]
theorem sinr_apply (net : MecNetwork) (a : net.ChannelAlloc) (p : net.PowerAlloc)
    (s : net.OffloadDec) (i : Fin net.numCells) (j : Fin (net.numUsers i))
    (n : Fin net.numSubchannels) :
    net.sinr a p s i j n =
      p i j n * net.channelGain i j n / (net.noisePower + net.interference a p s i n) := by
  unfold sinr
  rfl

/-- Nonnegativity of `MecNetwork.sinr`. -/
theorem sinr_nonneg (net : MecNetwork) {a : net.ChannelAlloc} {p : net.PowerAlloc}
    {s : net.OffloadDec} (ha : ∀ i j n, 0 ≤ a i j n) (hp : ∀ i j n, 0 ≤ p i j n)
    (hs0 : ∀ i j, 0 ≤ s i j) (i : Fin net.numCells) (j : Fin (net.numUsers i))
    (n : Fin net.numSubchannels) :
    0 ≤ net.sinr a p s i j n := by
  rw [sinr_apply]
  exact div_nonneg (mul_nonneg (hp i j n) (net.channelGain_nonneg i j n))
    (net.noise_add_interference_pos ha hp hs0 i n).le

/-- Bridge between `MecNetwork.sinr` and `Optimization.InterferenceFunction.sinr` for fixed
channel assignment `a` and offloading vector `s`, expressing received signal power `q` and
denominator `I(q) = σ² + I_{i,n}` over `net.PowerIdx`. -/
theorem sinr_eq_interferenceFunction_sinr (net : MecNetwork)
    (a : net.ChannelAlloc) (p : net.PowerAlloc) (s : net.OffloadDec)
    (i : Fin net.numCells) (j : Fin (net.numUsers i)) (n : Fin net.numSubchannels) :
    net.sinr a p s i j n =
      Optimization.InterferenceFunction.sinr
        (fun _ (idx : net.PowerIdx) ↦
          net.noisePower + net.interference a p s idx.1 idx.2.2)
        (fun idx ↦ p idx.1 idx.2.1 idx.2.2 * net.channelGain idx.1 idx.2.1 idx.2.2)
        ⟨i, j, n⟩ := by
  rw [sinr_apply, Optimization.InterferenceFunction.sinr_apply]

/-! ### Rate and delay models -/

/-- Minimum normalized rate `R_{min,i,j} = L_{i,j} / (T_{i,j} B)` (line 847). -/
noncomputable def minNormRate (net : MecNetwork)
    (i : Fin net.numCells) (j : Fin (net.numUsers i)) : ℝ :=
  net.dataLength i j / (net.delayThreshold i j * net.bandwidth)

/-- Definitional characterization of `MecNetwork.minNormRate`. -/
theorem minNormRate_def (net : MecNetwork) :
    net.minNormRate = fun i j ↦ net.dataLength i j / (net.delayThreshold i j * net.bandwidth) := by
  unfold minNormRate
  rfl

/-- Evaluation formula for `MecNetwork.minNormRate`. -/
@[simp]
theorem minNormRate_apply (net : MecNetwork) (i : Fin net.numCells) (j : Fin (net.numUsers i)) :
    net.minNormRate i j = net.dataLength i j / (net.delayThreshold i j * net.bandwidth) := by
  unfold minNormRate
  rfl

/-- Strict positivity of `MecNetwork.minNormRate`. -/
theorem minNormRate_pos (net : MecNetwork) (i : Fin net.numCells) (j : Fin (net.numUsers i)) :
    0 < net.minNormRate i j := by
  rw [minNormRate_apply]
  exact div_pos (net.dataLength_pos i j)
    (mul_pos (net.delayThreshold_pos i j) net.bandwidth_pos)

/-- Normalized uplink data rate `∑_n a_{i,j,n} log₂(1 + γ_{i,j,n})` of user `(i, j)`. -/
noncomputable def normTxRate (net : MecNetwork) (a : net.ChannelAlloc) (p : net.PowerAlloc)
    (s : net.OffloadDec) (i : Fin net.numCells) (j : Fin (net.numUsers i)) : ℝ :=
  ∑ n : Fin net.numSubchannels, a i j n * Real.logb 2 (1 + net.sinr a p s i j n)

/-- Definitional characterization of `MecNetwork.normTxRate`. -/
theorem normTxRate_def (net : MecNetwork) (a : net.ChannelAlloc) (p : net.PowerAlloc)
    (s : net.OffloadDec) :
    net.normTxRate a p s = fun i j ↦
      ∑ n : Fin net.numSubchannels, a i j n * Real.logb 2 (1 + net.sinr a p s i j n) := by
  unfold normTxRate
  rfl

/-- Evaluation formula for `MecNetwork.normTxRate`. -/
@[simp]
theorem normTxRate_apply (net : MecNetwork) (a : net.ChannelAlloc) (p : net.PowerAlloc)
    (s : net.OffloadDec) (i : Fin net.numCells) (j : Fin (net.numUsers i)) :
    net.normTxRate a p s i j =
      ∑ n : Fin net.numSubchannels, a i j n * Real.logb 2 (1 + net.sinr a p s i j n) := by
  unfold normTxRate
  rfl

/-- Nonnegativity of `MecNetwork.normTxRate`. -/
theorem normTxRate_nonneg (net : MecNetwork) {a : net.ChannelAlloc} {p : net.PowerAlloc}
    {s : net.OffloadDec} (ha : ∀ i j n, 0 ≤ a i j n) (hp : ∀ i j n, 0 ≤ p i j n)
    (hs0 : ∀ i j, 0 ≤ s i j) (i : Fin net.numCells) (j : Fin (net.numUsers i)) :
    0 ≤ net.normTxRate a p s i j := by
  rw [normTxRate_apply]
  refine Finset.sum_nonneg fun n _ ↦ mul_nonneg (ha i j n) ?_
  exact Real.logb_nonneg (by norm_num) (le_add_of_nonneg_right (net.sinr_nonneg ha hp hs0 i j n))

/-- Uplink transmission rate `B * ∑_n a_{i,j,n} log₂(1 + γ_{i,j,n})` of user `(i, j)`. -/
noncomputable def txRate (net : MecNetwork) (a : net.ChannelAlloc) (p : net.PowerAlloc)
    (s : net.OffloadDec) (i : Fin net.numCells) (j : Fin (net.numUsers i)) : ℝ :=
  net.bandwidth * net.normTxRate a p s i j

/-- Definitional characterization of `MecNetwork.txRate`. -/
theorem txRate_def (net : MecNetwork) (a : net.ChannelAlloc) (p : net.PowerAlloc)
    (s : net.OffloadDec) :
    net.txRate a p s = fun i j ↦ net.bandwidth * net.normTxRate a p s i j := by
  unfold txRate
  rfl

/-- Evaluation formula for `MecNetwork.txRate`. -/
@[simp]
theorem txRate_apply (net : MecNetwork) (a : net.ChannelAlloc) (p : net.PowerAlloc)
    (s : net.OffloadDec) (i : Fin net.numCells) (j : Fin (net.numUsers i)) :
    net.txRate a p s i j = net.bandwidth * net.normTxRate a p s i j := by
  unfold txRate
  rfl

/-- Uplink transmission delay `T^{tx,up}_{i,j} = L_{i,j} / txRate_{i,j}`. -/
noncomputable def txDelay (net : MecNetwork) (a : net.ChannelAlloc) (p : net.PowerAlloc)
    (s : net.OffloadDec) (i : Fin net.numCells) (j : Fin (net.numUsers i)) : ℝ :=
  net.dataLength i j / net.txRate a p s i j

/-- Definitional characterization of `MecNetwork.txDelay`. -/
theorem txDelay_def (net : MecNetwork) (a : net.ChannelAlloc) (p : net.PowerAlloc)
    (s : net.OffloadDec) :
    net.txDelay a p s = fun i j ↦ net.dataLength i j / net.txRate a p s i j := by
  unfold txDelay
  rfl

/-- Evaluation formula for `MecNetwork.txDelay`. -/
@[simp]
theorem txDelay_apply (net : MecNetwork) (a : net.ChannelAlloc) (p : net.PowerAlloc)
    (s : net.OffloadDec) (i : Fin net.numCells) (j : Fin (net.numUsers i)) :
    net.txDelay a p s i j = net.dataLength i j / net.txRate a p s i j := by
  unfold txDelay
  rfl

/-- Edge server execution delay `T^{Edge}_{i,j} = L_{i,j} / F^{Edge}` (`\eqref{eq:Delay}`). -/
noncomputable def edgeDelay (net : MecNetwork) (i : Fin net.numCells) (j : Fin (net.numUsers i))
    (edgeFreq : ℝ) : ℝ :=
  net.dataLength i j / edgeFreq

/-- Definitional characterization of `MecNetwork.edgeDelay`. -/
theorem edgeDelay_def (net : MecNetwork) :
    net.edgeDelay = fun i j edgeFreq ↦ net.dataLength i j / edgeFreq := by
  unfold edgeDelay
  rfl

/-- Evaluation formula for `MecNetwork.edgeDelay`. -/
@[simp]
theorem edgeDelay_apply (net : MecNetwork) (i : Fin net.numCells) (j : Fin (net.numUsers i))
    (edgeFreq : ℝ) :
    net.edgeDelay i j edgeFreq = net.dataLength i j / edgeFreq := by
  unfold edgeDelay
  rfl

/-- Total offloading delay `T^{Off}_{i,j} = T^{tx,up}_{i,j} + T^{Edge}_{i,j} + T^{tx,dl}_{i,j}`
(`\eqref{eq:Delay}`). -/
noncomputable def totalOffloadDelay (net : MecNetwork) (a : net.ChannelAlloc) (p : net.PowerAlloc)
    (s : net.OffloadDec) (i : Fin net.numCells) (j : Fin (net.numUsers i))
    (edgeFreq dlDelay : ℝ) : ℝ :=
  net.txDelay a p s i j + net.edgeDelay i j edgeFreq + dlDelay

/-- Definitional characterization of `MecNetwork.totalOffloadDelay`. -/
theorem totalOffloadDelay_def (net : MecNetwork) (a : net.ChannelAlloc) (p : net.PowerAlloc)
    (s : net.OffloadDec) :
    net.totalOffloadDelay a p s = fun i j edgeFreq dlDelay ↦
      net.txDelay a p s i j + net.edgeDelay i j edgeFreq + dlDelay := by
  unfold totalOffloadDelay
  rfl

/-- Evaluation formula for `MecNetwork.totalOffloadDelay`. -/
@[simp]
theorem totalOffloadDelay_apply (net : MecNetwork) (a : net.ChannelAlloc) (p : net.PowerAlloc)
    (s : net.OffloadDec) (i : Fin net.numCells) (j : Fin (net.numUsers i))
    (edgeFreq dlDelay : ℝ) :
    net.totalOffloadDelay a p s i j edgeFreq dlDelay =
      net.txDelay a p s i j + net.edgeDelay i j edgeFreq + dlDelay := by
  unfold totalOffloadDelay
  rfl

end MecNetwork

/-! ### Standing-hypothesis non-vacuity witness -/

/-- Non-degenerate 2-cell, 2-user/cell, 3-subchannel network witnessing joint satisfiability of
all standing `MecNetwork` positivity hypotheses with nontrivial positive local and offloading power
values. -/
theorem network_nonvacuous_witness :
    ∃ net : MecNetwork,
      net.numCells = 2 ∧
      (∀ i, net.numUsers i = 2) ∧
      net.numSubchannels = 3 ∧
      (∀ i j, 0 < net.localPower i j) ∧
      ∃ (a : net.ChannelAlloc) (p : net.PowerAlloc) (s : net.OffloadDec),
        (∀ i j n, a i j n = 0 ∨ a i j n = 1) ∧
        (∀ i j, s i j = 0 ∨ s i j = 1) ∧
        (∀ i j n, 0 ≤ p i j n) ∧
        (∀ i j, net.txPower a p i j ≤ net.maxTxPower) ∧
        (∀ i j, s i j * net.normTxRate a p s i j ≥ s i j * net.minNormRate i j) ∧
        (∀ i, ∑ j : Fin (net.numUsers i), s i j * net.normTxRate a p s i j ≤
          net.maxProcRate i) ∧
        (∀ i n, ∑ j : Fin (net.numUsers i), a i j n ≤ 1) ∧
        (∃ i j, s i j = 1) ∧
        (∃ i j, s i j = 0) := by
  let net : MecNetwork :=
    { numCells := 2
      numUsers := fun _ ↦ 2
      numSubchannels := 3
      bandwidth := 1
      bandwidth_pos := one_pos
      noisePower := 1
      noisePower_pos := one_pos
      channelGain := fun _ _ _ ↦ 4
      channelGain_nonneg := fun _ _ _ ↦ by norm_num
      interfGain := fun _ _ _ _ ↦ 1 / 4
      interfGain_nonneg := fun _ _ _ _ ↦ by norm_num
      dataLength := fun _ _ ↦ 1
      dataLength_pos := fun _ _ ↦ one_pos
      delayThreshold := fun _ _ ↦ 1
      delayThreshold_pos := fun _ _ ↦ one_pos
      localFactor := fun _ _ ↦ 5
      localFactor_nonneg := fun _ _ ↦ by norm_num
      powerExponent := 3
      powerExponent_nonneg := by norm_num
      ampEfficiency := 2 / 5
      ampEfficiency_pos := by norm_num
      circuitPower := 1 / 10
      circuitPower_nonneg := by norm_num
      maxTxPower := 2
      maxTxPower_nonneg := by norm_num
      maxProcRate := fun _ ↦ 10
      maxProcRate_nonneg := fun _ ↦ by norm_num }
  let a : net.ChannelAlloc := fun _ j n ↦ if (j : ℕ) = (n : ℕ) then 1 else 0
  let p : net.PowerAlloc := fun i j n ↦ if i.1 = 0 ∧ j.1 = 0 ∧ n.1 = 0 then 1 else 0
  let s : net.OffloadDec := fun i j ↦ if i.1 = 0 ∧ j.1 = 0 then 1 else 0
  refine ⟨net, rfl, fun _ ↦ rfl, rfl, ?_, a, p, s, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    simp [net]
  · intro i j n
    dsimp [a]
    split_ifs <;> simp
  · intro i j
    dsimp [s]
    split_ifs <;> simp
  · intro i j n
    dsimp [p]
    split_ifs <;> norm_num
  · intro i j
    fin_cases i <;> fin_cases j <;>
      · dsimp [net, a, p]
        rw [MecNetwork.txPower_apply, Fin.sum_univ_three]
        norm_num
  · intro i j
    fin_cases i <;> fin_cases j
    · have hlog : (1 : ℝ) ≤ Real.logb 2 (1 + 4 * (1 : ℝ) / 1) := by
        rw [Real.le_logb_iff_rpow_le (by norm_num) (by norm_num)]
        norm_num
      dsimp [net, a, p, s]
      rw [MecNetwork.normTxRate_apply, Fin.sum_univ_three]
      simp only [MecNetwork.sinr_apply, MecNetwork.interference_apply, Fin.sum_univ_two,
        Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, zero_ne_one, ↓reduceIte,
        OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, one_ne_zero]
      simpa using hlog
    · simp [s]
    · simp [s]
    · simp [s]
  · intro i
    fin_cases i
    · have hlog : Real.logb 2 (1 + 4 * (1 : ℝ) / 1) ≤ 10 := by
        rw [Real.logb_le_iff_le_rpow (by norm_num) (by norm_num)]
        norm_num
      dsimp [net, a, p, s]
      rw [Fin.sum_univ_two, MecNetwork.normTxRate_apply, Fin.sum_univ_three]
      simp only [MecNetwork.sinr_apply, MecNetwork.interference_apply, Fin.sum_univ_two,
        Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, zero_ne_one, ↓reduceIte,
        OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, one_ne_zero]
      simpa using hlog
    · dsimp [net, s]
      rw [Fin.sum_univ_two]
      norm_num
  · intro i n
    fin_cases i <;> fin_cases n <;>
      · dsimp [net, a]
        rw [Fin.sum_univ_two]
        norm_num
  · exact ⟨⟨0, by decide⟩, ⟨0, by decide⟩, rfl⟩
  · exact ⟨⟨1, by decide⟩, ⟨1, by decide⟩, rfl⟩

end Papers.arxiv_1711_03771

end
