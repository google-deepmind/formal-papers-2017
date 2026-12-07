module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meysam Masoudi, Cicek Cavdar, "Device vs
   Edge Computing for Mobile Services: Delay-aware Decision Making to Minimize Power
   Consumption", arXiv:1711.03771 (v2), https://arxiv.org/abs/1711.03771. Original paper
   copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1711_03771.NetworkModel
public import PaperLib.Optimization.BigM.IntervalIndicator

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# MINLP Formulation, Delay-Rate Equivalence, and Baseline Bounds

Formalizes the mixed-integer nonlinear programming (MINLP) problem from Section III
(`\eqref{Original_problem}`), using the canonical `Optimization.IsBinary` predicate from
`PaperLib.Optimization.BigM.IntervalIndicator`, the delay-to-rate constraint equivalence
(`\eqref{Delay_equivalent}` and `\eqref{constraint_C3}`), the algebraic discrepancy in the
expanded objective `\eqref{total_power_consumption}`, and the mathematical all-local upper bound
and interference-free lower bound from Section VI of Masoudi and Cavdar (`arXiv:1711.03771v2`).

## Main declarations

- `Papers.arxiv_1711_03771.MecNetwork.IsOfdmaFeasible`,
  `Papers.arxiv_1711_03771.MecNetwork.IsOfdmaDelayFeasible`: Rate-form and delay-form
  feasibility predicates for `\eqref{Original_problem}` (`C1`–`C6`).
- `Papers.arxiv_1711_03771.MecNetwork.txDelay_le_iff_rate_ge`,
  `Papers.arxiv_1711_03771.MecNetwork.isOfdmaFeasible_iff_delay`: Equivalence of delay
  constraint `T^{tx}_{i,j} ≤ T_{i,j}` and rate constraint `\eqref{constraint_C3}`.
- `Papers.arxiv_1711_03771.MecNetwork.totalPowerErratum`,
  `Papers.arxiv_1711_03771.MecNetwork.totalPowerErratum_sub_totalPower`,
  `Papers.arxiv_1711_03771.totalPowerErratum_discrepancy_witness`: Exact comparison between
  `\eqref{total_power_consumption}` and `\eqref{Offloading_Power_Model}`/`\eqref{p_ij}`.
- `Papers.arxiv_1711_03771.MecNetwork.minlpOptVal`,
  `Papers.arxiv_1711_03771.MecNetwork.allLocal_feasible`,
  `Papers.arxiv_1711_03771.MecNetwork.minlpOptVal_le_allLocal`: All-local upper bound.
- `Papers.arxiv_1711_03771.MecNetwork.IsNoInterferenceFeasible`,
  `Papers.arxiv_1711_03771.MecNetwork.noInterfOptVal`,
  `Papers.arxiv_1711_03771.MecNetwork.noInterference_scaling_feasible`,
  `Papers.arxiv_1711_03771.MecNetwork.noInterfOptVal_le_minlpOptVal`: Interference-free
  relaxation lower bound.

## Source correspondence

- `MCCFinalTMC_WithoutColor.tex` Section III (`\label{SectionIII}`, lines 809–855):
  - Eq. `\eqref{Original_problem}` (lines 813–837): `MecNetwork.IsOfdmaFeasible`,
    `MecNetwork.minlpOptVal`.
  - Eqs. `\eqref{Delay_equivalent}`, `\eqref{constraint_C3}` (lines 842–852):
    `MecNetwork.txDelay_le_iff_rate_ge`, `MecNetwork.isOfdmaFeasible_iff_delay`.
- `MCCFinalTMC_WithoutColor.tex` Section II Eq. `\eqref{total_power_consumption}` (line 781):
  `MecNetwork.totalPowerErratum`, `totalPowerErratum_discrepancy_witness`.
- `MCCFinalTMC_WithoutColor.tex` Section VI (line 1370):
  `MecNetwork.minlpOptVal_le_allLocal`, `MecNetwork.noInterfOptVal_le_minlpOptVal`.

## Formalization Notes

- Eq. `\eqref{total_power_consumption}` (line 781) places `p_c` inside the sub-channel sum and
  divides it by `η`, differing from `\eqref{Offloading_Power_Model}` + `\eqref{p_ij}` by
  `∑ i j, s_{i,j} * (N / η - 1) * p_c` (`totalPowerErratum_discrepancy_witness`).
-/

public section

namespace Papers.arxiv_1711_03771

open Optimization (IsBinary isBinary_iff isBinary_zero isBinary_one)

namespace MecNetwork

/-! ### MINLP Feasibility and Delay-Rate Equivalence -/

/-- Feasibility of `(a, p, s)` for the rate-form MINLP `\eqref{Original_problem}` (`C1`–`C6`). -/
def IsOfdmaFeasible (net : MecNetwork) (a : net.ChannelAlloc) (p : net.PowerAlloc)
    (s : net.OffloadDec) : Prop :=
  (∀ i j n, 0 ≤ p i j n) ∧
  (∀ i j, net.txPower a p i j ≤ net.maxTxPower) ∧
  (∀ i j, s i j * net.minNormRate i j ≤ s i j * net.normTxRate a p s i j) ∧
  (∀ i, ∑ j : Fin (net.numUsers i), s i j * net.normTxRate a p s i j ≤ net.maxProcRate i) ∧
  (∀ i n, ∑ j : Fin (net.numUsers i), a i j n ≤ 1) ∧
  (∀ i j n, IsBinary (a i j n)) ∧
  (∀ i j, IsBinary (s i j))

/-- Definitional characterization of `MecNetwork.IsOfdmaFeasible`. -/
theorem isOfdmaFeasible_def (net : MecNetwork) (a : net.ChannelAlloc) (p : net.PowerAlloc)
    (s : net.OffloadDec) :
    net.IsOfdmaFeasible a p s ↔
      (∀ i j n, 0 ≤ p i j n) ∧
      (∀ i j, net.txPower a p i j ≤ net.maxTxPower) ∧
      (∀ i j, s i j * net.minNormRate i j ≤ s i j * net.normTxRate a p s i j) ∧
      (∀ i, ∑ j : Fin (net.numUsers i), s i j * net.normTxRate a p s i j ≤ net.maxProcRate i) ∧
      (∀ i n, ∑ j : Fin (net.numUsers i), a i j n ≤ 1) ∧
      (∀ i j n, IsBinary (a i j n)) ∧
      (∀ i j, IsBinary (s i j)) := by
  unfold IsOfdmaFeasible
  rfl

/-- Delay-form feasibility for `\eqref{Original_problem}` where `C2` requires positive uplink
rate and `T^{tx}_{i,j} ≤ T_{i,j}` whenever `s_{i,j} = 1`. -/
def IsOfdmaDelayFeasible (net : MecNetwork) (a : net.ChannelAlloc) (p : net.PowerAlloc)
    (s : net.OffloadDec) : Prop :=
  (∀ i j n, 0 ≤ p i j n) ∧
  (∀ i j, net.txPower a p i j ≤ net.maxTxPower) ∧
  (∀ i j, s i j = 1 →
    0 < net.txRate a p s i j ∧ net.txDelay a p s i j ≤ net.delayThreshold i j) ∧
  (∀ i, ∑ j : Fin (net.numUsers i), s i j * net.normTxRate a p s i j ≤ net.maxProcRate i) ∧
  (∀ i n, ∑ j : Fin (net.numUsers i), a i j n ≤ 1) ∧
  (∀ i j n, IsBinary (a i j n)) ∧
  (∀ i j, IsBinary (s i j))

/-- Definitional characterization of `MecNetwork.IsOfdmaDelayFeasible`. -/
theorem isOfdmaDelayFeasible_def (net : MecNetwork) (a : net.ChannelAlloc) (p : net.PowerAlloc)
    (s : net.OffloadDec) :
    net.IsOfdmaDelayFeasible a p s ↔
      (∀ i j n, 0 ≤ p i j n) ∧
      (∀ i j, net.txPower a p i j ≤ net.maxTxPower) ∧
      (∀ i j, s i j = 1 →
        0 < net.txRate a p s i j ∧ net.txDelay a p s i j ≤ net.delayThreshold i j) ∧
      (∀ i, ∑ j : Fin (net.numUsers i), s i j * net.normTxRate a p s i j ≤ net.maxProcRate i) ∧
      (∀ i n, ∑ j : Fin (net.numUsers i), a i j n ≤ 1) ∧
      (∀ i j n, IsBinary (a i j n)) ∧
      (∀ i j, IsBinary (s i j)) := by
  unfold IsOfdmaDelayFeasible
  rfl

/-- Delay-to-rate equivalence (`\eqref{Delay_equivalent}` ↔ `\eqref{constraint_C3}`):
for positive uplink rate `0 < txRate`, `T^{tx}_{i,j} ≤ T_{i,j}` holds iff
`R_{min,i,j} ≤ normTxRate_{i,j}`. -/
theorem txDelay_le_iff_rate_ge (net : MecNetwork) (a : net.ChannelAlloc) (p : net.PowerAlloc)
    (s : net.OffloadDec) (i : Fin net.numCells) (j : Fin (net.numUsers i))
    (hrate : 0 < net.txRate a p s i j) :
    net.txDelay a p s i j ≤ net.delayThreshold i j ↔
      net.minNormRate i j ≤ net.normTxRate a p s i j := by
  rw [txDelay_apply, minNormRate_apply]
  rw [txRate_apply] at hrate ⊢
  have hB : 0 < net.bandwidth := net.bandwidth_pos
  have hT : 0 < net.delayThreshold i j := net.delayThreshold_pos i j
  rw [div_le_iff₀ hrate, div_le_iff₀ (mul_pos hT hB)]
  constructor <;> intro h <;> nlinarith

/-- Full equivalence between rate-form feasibility (`\eqref{constraint_C3}`) and delay-form
feasibility (`\eqref{Original_problem}`) under the standing positivity conditions of
`MecNetwork`. -/
theorem isOfdmaFeasible_iff_delay (net : MecNetwork) (a : net.ChannelAlloc) (p : net.PowerAlloc)
    (s : net.OffloadDec) :
    net.IsOfdmaFeasible a p s ↔ net.IsOfdmaDelayFeasible a p s := by
  rw [isOfdmaFeasible_def, isOfdmaDelayFeasible_def]
  constructor
  · rintro ⟨hp, hc1, hc2, hc3, hc4, hc5, hc6⟩
    refine ⟨hp, hc1, fun i j hs1 ↦ ?_, hc3, hc4, hc5, hc6⟩
    have hmin : net.minNormRate i j ≤ net.normTxRate a p s i j := by
      simpa [hs1] using hc2 i j
    have hpos : 0 < net.txRate a p s i j := by
      rw [txRate_apply]
      exact mul_pos net.bandwidth_pos (lt_of_lt_of_le (net.minNormRate_pos i j) hmin)
    exact ⟨hpos, (net.txDelay_le_iff_rate_ge a p s i j hpos).mpr hmin⟩
  · rintro ⟨hp, hc1, hc2, hc3, hc4, hc5, hc6⟩
    refine ⟨hp, hc1, fun i j ↦ ?_, hc3, hc4, hc5, hc6⟩
    rcases hc6 i j with hs0 | hs1
    · simp [hs0]
    · obtain ⟨hpos, hdel⟩ := hc2 i j hs1
      have hmin := (net.txDelay_le_iff_rate_ge a p s i j hpos).mp hdel
      simpa [hs1] using hmin

/-! ### Aggregated Power Formula Discrepancy (`\eqref{total_power_consumption}`) -/

/-- Literal formula printed in Eq. `\eqref{total_power_consumption}` (line 781), which places
`p_c` inside the sub-channel sum and multiplies by `1 / η`. -/
noncomputable def totalPowerErratum (net : MecNetwork) (a : net.ChannelAlloc) (p : net.PowerAlloc)
    (s : net.OffloadDec) : ℝ :=
  ∑ i : Fin net.numCells, ∑ j : Fin (net.numUsers i),
      ∑ n : Fin net.numSubchannels, s i j * (1 / net.ampEfficiency) *
        (a i j n * p i j n + net.circuitPower) +
    ∑ i : Fin net.numCells, ∑ j : Fin (net.numUsers i), (1 - s i j) * net.localPower i j

/-- Definitional characterization of `MecNetwork.totalPowerErratum`. -/
theorem totalPowerErratum_def (net : MecNetwork) (a : net.ChannelAlloc) (p : net.PowerAlloc)
    (s : net.OffloadDec) :
    net.totalPowerErratum a p s =
      ∑ i : Fin net.numCells, ∑ j : Fin (net.numUsers i),
          ∑ n : Fin net.numSubchannels, s i j * (1 / net.ampEfficiency) *
            (a i j n * p i j n + net.circuitPower) +
        ∑ i : Fin net.numCells, ∑ j : Fin (net.numUsers i), (1 - s i j) * net.localPower i j := by
  unfold totalPowerErratum
  rfl

/-- Exact discrepancy between `\eqref{total_power_consumption}` (line 781) and the consistent
total power `\eqref{Offloading_Power_Model}` + `\eqref{p_ij}` (lines 760, 775). -/
theorem totalPowerErratum_sub_totalPower (net : MecNetwork) (a : net.ChannelAlloc)
    (p : net.PowerAlloc) (s : net.OffloadDec) :
    net.totalPowerErratum a p s - net.totalPower a p s =
      ∑ i : Fin net.numCells, ∑ j : Fin (net.numUsers i),
        s i j * ((net.numSubchannels : ℝ) / net.ampEfficiency - 1) * net.circuitPower := by
  rw [totalPowerErratum_def, totalPower_apply]
  simp only [userPower_apply, offloadPower_apply, txPower_apply, Finset.sum_add_distrib]
  have huser : ∀ i : Fin net.numCells, ∀ j : Fin (net.numUsers i),
      (∑ n : Fin net.numSubchannels,
          s i j * (1 / net.ampEfficiency) * (a i j n * p i j n + net.circuitPower)) -
        s i j * ((1 / net.ampEfficiency) * (∑ n : Fin net.numSubchannels, a i j n * p i j n) +
          net.circuitPower) =
      s i j * ((net.numSubchannels : ℝ) / net.ampEfficiency - 1) * net.circuitPower := by
    intro i j
    simp only [mul_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    ring
  have hsub :
      ((∑ i : Fin net.numCells, ∑ j : Fin (net.numUsers i), ∑ n : Fin net.numSubchannels,
          s i j * (1 / net.ampEfficiency) * (a i j n * p i j n + net.circuitPower)) +
        ∑ i : Fin net.numCells, ∑ j : Fin (net.numUsers i), (1 - s i j) * net.localPower i j) -
        ((∑ i : Fin net.numCells, ∑ j : Fin (net.numUsers i),
            s i j * ((1 / net.ampEfficiency) *
              (∑ n : Fin net.numSubchannels, a i j n * p i j n) + net.circuitPower)) +
          ∑ i : Fin net.numCells, ∑ j : Fin (net.numUsers i), (1 - s i j) * net.localPower i j) =
      ∑ i : Fin net.numCells, ∑ j : Fin (net.numUsers i),
        ((∑ n : Fin net.numSubchannels,
            s i j * (1 / net.ampEfficiency) * (a i j n * p i j n + net.circuitPower)) -
          s i j * ((1 / net.ampEfficiency) * (∑ n : Fin net.numSubchannels, a i j n * p i j n) +
            net.circuitPower)) := by
    rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
  rw [hsub]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ huser i j

/-! ### Optimal Value, All-Local Upper Bound, and Interference-Free Lower Bound -/

/-- Set of achievable total power values for the MINLP `\eqref{Original_problem}`. -/
def feasiblePowerSet (net : MecNetwork) : Set ℝ :=
  {v | ∃ (a : net.ChannelAlloc) (p : net.PowerAlloc) (s : net.OffloadDec),
    net.IsOfdmaFeasible a p s ∧ v = net.totalPower a p s}

/-- Definitional characterization of `MecNetwork.feasiblePowerSet`. -/
theorem feasiblePowerSet_def (net : MecNetwork) :
    net.feasiblePowerSet =
      {v | ∃ (a : net.ChannelAlloc) (p : net.PowerAlloc) (s : net.OffloadDec),
        net.IsOfdmaFeasible a p s ∧ v = net.totalPower a p s} := by
  unfold feasiblePowerSet
  rfl

/-- Membership characterization of `MecNetwork.feasiblePowerSet`. -/
@[simp]
theorem mem_feasiblePowerSet_iff {net : MecNetwork} {v : ℝ} :
    v ∈ net.feasiblePowerSet ↔
      ∃ (a : net.ChannelAlloc) (p : net.PowerAlloc) (s : net.OffloadDec),
        net.IsOfdmaFeasible a p s ∧ v = net.totalPower a p s := by
  rw [feasiblePowerSet_def]
  rfl

/-- Optimal objective value `inf P^{Total}` of the MINLP `\eqref{Original_problem}`. -/
noncomputable def minlpOptVal (net : MecNetwork) : ℝ :=
  sInf net.feasiblePowerSet

/-- Definitional characterization of `MecNetwork.minlpOptVal`. -/
theorem minlpOptVal_def (net : MecNetwork) :
    net.minlpOptVal = sInf net.feasiblePowerSet := by
  unfold minlpOptVal
  rfl

/-- The all-local baseline schedule (`a = 0`, `p = 0`, `s = 0`) is always feasible for
`\eqref{Original_problem}`. -/
theorem allLocal_feasible (net : MecNetwork) :
    net.IsOfdmaFeasible 0 0 0 := by
  rw [isOfdmaFeasible_def]
  refine ⟨fun _ _ _ ↦ le_rfl, fun i j ↦ ?_, fun i j ↦ ?_, fun i ↦ ?_, fun i n ↦ ?_,
    fun _ _ _ ↦ isBinary_zero, fun _ _ ↦ isBinary_zero⟩
  · simpa [txPower_apply] using net.maxTxPower_nonneg
  · simp
  · simpa using net.maxProcRate_nonneg i
  · simp

/-- Total power of the all-local schedule equals `∑ i j, localPower i j`. -/
theorem totalPower_allLocal (net : MecNetwork) :
    net.totalPower 0 0 0 = ∑ i : Fin net.numCells, ∑ j : Fin (net.numUsers i),
      net.localPower i j := by
  simp [totalPower_apply, userPower_apply]

/-- `MecNetwork.feasiblePowerSet` is nonempty (witnessed by the all-local schedule) and bounded
below by `0`. -/
theorem feasiblePowerSet_nonempty_bddBelow (net : MecNetwork) :
    net.feasiblePowerSet.Nonempty ∧ BddBelow net.feasiblePowerSet := by
  refine ⟨⟨net.totalPower 0 0 0, 0, 0, 0, net.allLocal_feasible, rfl⟩, 0, ?_⟩
  rintro v ⟨a, p, s, hfeas, rfl⟩
  rw [isOfdmaFeasible_def] at hfeas
  rcases hfeas with ⟨hp, _, _, _, _, ha, hs⟩
  exact net.totalPower_nonneg (fun i j n ↦ (ha i j n).nonneg) hp
    (fun i j ↦ (hs i j).nonneg) (fun i j ↦ (hs i j).le_one)

/-- Every feasible schedule bounds `minlpOptVal` from below. -/
theorem minlpOptVal_le_totalPower (net : MecNetwork) {a : net.ChannelAlloc} {p : net.PowerAlloc}
    {s : net.OffloadDec} (hfeas : net.IsOfdmaFeasible a p s) :
    net.minlpOptVal ≤ net.totalPower a p s := by
  rw [minlpOptVal_def]
  exact csInf_le net.feasiblePowerSet_nonempty_bddBelow.2 ⟨a, p, s, hfeas, rfl⟩

/-- All-local upper bound (Section VI, line 1370): `minlpOptVal ≤ ∑ i j, localPower i j`. -/
theorem minlpOptVal_le_allLocal (net : MecNetwork) :
    net.minlpOptVal ≤ ∑ i : Fin net.numCells, ∑ j : Fin (net.numUsers i),
      net.localPower i j := by
  rw [← net.totalPower_allLocal]
  exact net.minlpOptVal_le_totalPower net.allLocal_feasible

/-- Interference-free SINR `(p_{i,j,n} h_{i,j,n}) / σ²` (Section VI, line 1370). -/
noncomputable def noInterfSinr (net : MecNetwork) (p : net.PowerAlloc)
    (i : Fin net.numCells) (j : Fin (net.numUsers i)) (n : Fin net.numSubchannels) : ℝ :=
  p i j n * net.channelGain i j n / net.noisePower

/-- Definitional characterization of `MecNetwork.noInterfSinr`. -/
theorem noInterfSinr_def (net : MecNetwork) (p : net.PowerAlloc) :
    net.noInterfSinr p = fun i j n ↦ p i j n * net.channelGain i j n / net.noisePower := by
  unfold noInterfSinr
  rfl

/-- Evaluation formula for `MecNetwork.noInterfSinr`. -/
@[simp]
theorem noInterfSinr_apply (net : MecNetwork) (p : net.PowerAlloc)
    (i : Fin net.numCells) (j : Fin (net.numUsers i)) (n : Fin net.numSubchannels) :
    net.noInterfSinr p i j n = p i j n * net.channelGain i j n / net.noisePower := by
  unfold noInterfSinr
  rfl

/-- Interference-free normalized rate `∑_n a_{i,j,n} log₂(1 + noInterfSinr_{i,j,n})`. -/
noncomputable def noInterfNormTxRate (net : MecNetwork) (a : net.ChannelAlloc)
    (p : net.PowerAlloc) (i : Fin net.numCells) (j : Fin (net.numUsers i)) : ℝ :=
  ∑ n : Fin net.numSubchannels, a i j n * Real.logb 2 (1 + net.noInterfSinr p i j n)

/-- Definitional characterization of `MecNetwork.noInterfNormTxRate`. -/
theorem noInterfNormTxRate_def (net : MecNetwork) (a : net.ChannelAlloc) (p : net.PowerAlloc) :
    net.noInterfNormTxRate a p = fun i j ↦
      ∑ n : Fin net.numSubchannels, a i j n * Real.logb 2 (1 + net.noInterfSinr p i j n) := by
  unfold noInterfNormTxRate
  rfl

/-- Evaluation formula for `MecNetwork.noInterfNormTxRate`. -/
@[simp]
theorem noInterfNormTxRate_apply (net : MecNetwork) (a : net.ChannelAlloc) (p : net.PowerAlloc)
    (i : Fin net.numCells) (j : Fin (net.numUsers i)) :
    net.noInterfNormTxRate a p i j =
      ∑ n : Fin net.numSubchannels, a i j n * Real.logb 2 (1 + net.noInterfSinr p i j n) := by
  unfold noInterfNormTxRate
  rfl

/-- Feasibility for the interference-free relaxation (`I_{i,n} = 0`, Section VI line 1370). -/
def IsNoInterferenceFeasible (net : MecNetwork) (a : net.ChannelAlloc) (p : net.PowerAlloc)
    (s : net.OffloadDec) : Prop :=
  (∀ i j n, 0 ≤ p i j n) ∧
  (∀ i j, net.txPower a p i j ≤ net.maxTxPower) ∧
  (∀ i j, s i j * net.minNormRate i j ≤ s i j * net.noInterfNormTxRate a p i j) ∧
  (∀ i, ∑ j : Fin (net.numUsers i), s i j * net.noInterfNormTxRate a p i j ≤
    net.maxProcRate i) ∧
  (∀ i n, ∑ j : Fin (net.numUsers i), a i j n ≤ 1) ∧
  (∀ i j n, IsBinary (a i j n)) ∧
  (∀ i j, IsBinary (s i j))

/-- Definitional characterization of `MecNetwork.IsNoInterferenceFeasible`. -/
theorem isNoInterferenceFeasible_def (net : MecNetwork) (a : net.ChannelAlloc)
    (p : net.PowerAlloc) (s : net.OffloadDec) :
    net.IsNoInterferenceFeasible a p s ↔
      (∀ i j n, 0 ≤ p i j n) ∧
      (∀ i j, net.txPower a p i j ≤ net.maxTxPower) ∧
      (∀ i j, s i j * net.minNormRate i j ≤ s i j * net.noInterfNormTxRate a p i j) ∧
      (∀ i, ∑ j : Fin (net.numUsers i), s i j * net.noInterfNormTxRate a p i j ≤
        net.maxProcRate i) ∧
      (∀ i n, ∑ j : Fin (net.numUsers i), a i j n ≤ 1) ∧
      (∀ i j n, IsBinary (a i j n)) ∧
      (∀ i j, IsBinary (s i j)) := by
  unfold IsNoInterferenceFeasible
  rfl

/-- Optimal objective value of the interference-free relaxation. -/
noncomputable def noInterfOptVal (net : MecNetwork) : ℝ :=
  sInf {v | ∃ (a : net.ChannelAlloc) (p : net.PowerAlloc) (s : net.OffloadDec),
    net.IsNoInterferenceFeasible a p s ∧ v = net.totalPower a p s}

/-- Definitional characterization of `MecNetwork.noInterfOptVal`. -/
theorem noInterfOptVal_def (net : MecNetwork) :
    net.noInterfOptVal =
      sInf {v | ∃ (a : net.ChannelAlloc) (p : net.PowerAlloc) (s : net.OffloadDec),
        net.IsNoInterferenceFeasible a p s ∧ v = net.totalPower a p s} := by
  unfold noInterfOptVal
  rfl

/-- Rescaling any MINLP-feasible power allocation by `σ² / (σ² + I_{i,n})` produces an
interference-free feasible allocation with identical SINRs and lower or equal total power. -/
theorem noInterference_scaling_feasible (net : MecNetwork) {a : net.ChannelAlloc}
    {p : net.PowerAlloc} {s : net.OffloadDec} (hfeas : net.IsOfdmaFeasible a p s) :
    let p' : net.PowerAlloc := fun i j n ↦
      p i j n * (net.noisePower / (net.noisePower + net.interference a p s i n))
    (∀ i j n, net.noInterfSinr p' i j n = net.sinr a p s i j n) ∧
      net.IsNoInterferenceFeasible a p' s ∧
      net.totalPower a p' s ≤ net.totalPower a p s := by
  intro p'
  rw [isOfdmaFeasible_def] at hfeas
  rcases hfeas with ⟨hp, hc1, hc2, hc3, hc4, hc5, hc6⟩
  have ha0 : ∀ i j n, 0 ≤ a i j n := fun i j n ↦ (hc5 i j n).nonneg
  have hs0 : ∀ i j, 0 ≤ s i j := fun i j ↦ (hc6 i j).nonneg
  have hden : ∀ i n, 0 < net.noisePower + net.interference a p s i n :=
    fun i n ↦ net.noise_add_interference_pos ha0 hp hs0 i n
  have hsinr : ∀ i j n, net.noInterfSinr p' i j n = net.sinr a p s i j n := by
    intro i j n
    rw [noInterfSinr_apply, sinr_apply]
    dsimp [p']
    have hσ : net.noisePower ≠ 0 := net.noisePower_pos.ne'
    have hd : net.noisePower + net.interference a p s i n ≠ 0 := (hden i n).ne'
    field_simp
  have hp'_nonneg : ∀ i j n, 0 ≤ p' i j n := fun i j n ↦
    mul_nonneg (hp i j n) (div_nonneg net.noisePower_pos.le (hden i n).le)
  have hp'_le : ∀ i j n, p' i j n ≤ p i j n := by
    intro i j n
    have hfrac : net.noisePower / (net.noisePower + net.interference a p s i n) ≤ 1 :=
      div_le_one_of_le₀
        (le_add_of_nonneg_right (net.interference_nonneg ha0 hp hs0 i n)) (hden i n).le
    exact mul_le_of_le_one_right (hp i j n) hfrac
  have hrate : ∀ i j, net.noInterfNormTxRate a p' i j = net.normTxRate a p s i j := by
    intro i j
    simp only [noInterfNormTxRate_apply, normTxRate_apply, hsinr]
  have htx_le : ∀ i j, net.txPower a p' i j ≤ net.txPower a p i j := by
    intro i j
    rw [txPower_apply, txPower_apply]
    exact Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_left (hp'_le i j n) (ha0 i j n)
  refine ⟨hsinr, ?_, ?_⟩
  · rw [isNoInterferenceFeasible_def]
    refine ⟨hp'_nonneg, fun i j ↦ (htx_le i j).trans (hc1 i j), ?_, ?_, hc4, hc5, hc6⟩
    · intro i j
      rw [hrate]
      exact hc2 i j
    · intro i
      simp_rw [hrate]
      exact hc3 i
  · rw [totalPower_apply, totalPower_apply]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    simp only [userPower_apply, offloadPower_apply]
    refine add_le_add ?_ le_rfl
    refine mul_le_mul_of_nonneg_left ?_ (hs0 i j)
    refine add_le_add ?_ le_rfl
    exact mul_le_mul_of_nonneg_left (htx_le i j) (one_div_nonneg.mpr net.ampEfficiency_pos.le)

/-- Interference-free lower bound (Section VI, line 1370): `noInterfOptVal ≤ minlpOptVal`. -/
theorem noInterfOptVal_le_minlpOptVal (net : MecNetwork) :
    net.noInterfOptVal ≤ net.minlpOptVal := by
  rw [noInterfOptVal_def, minlpOptVal_def]
  refine le_csInf net.feasiblePowerSet_nonempty_bddBelow.1 ?_
  rintro v ⟨a, p, s, hfeas, rfl⟩
  obtain ⟨_, hnoInt, hle⟩ := net.noInterference_scaling_feasible hfeas
  have hbdd : BddBelow {w | ∃ (a' : net.ChannelAlloc) (p' : net.PowerAlloc)
      (s' : net.OffloadDec),
      net.IsNoInterferenceFeasible a' p' s' ∧ w = net.totalPower a' p' s'} := by
    refine ⟨0, ?_⟩
    rintro w ⟨a', p', s', h', rfl⟩
    rw [isNoInterferenceFeasible_def] at h'
    rcases h' with ⟨hp', _, _, _, _, ha', hs'⟩
    exact net.totalPower_nonneg (fun i j n ↦ (ha' i j n).nonneg) hp'
      (fun i j ↦ (hs' i j).nonneg) (fun i j ↦ (hs' i j).le_one)
  have hmem :
      net.totalPower a (fun i j n ↦
        p i j n * (net.noisePower / (net.noisePower + net.interference a p s i n))) s ∈
      {w | ∃ (a' : net.ChannelAlloc) (p' : net.PowerAlloc) (s' : net.OffloadDec),
        net.IsNoInterferenceFeasible a' p' s' ∧ w = net.totalPower a' p' s'} :=
    ⟨a, _, s, hnoInt, rfl⟩
  exact (csInf_le hbdd hmem).trans hle

end MecNetwork

/-- Concrete witness exhibiting the strict algebraic gap in `\eqref{total_power_consumption}`
(line 781) relative to `\eqref{Offloading_Power_Model}` + `\eqref{p_ij}` when `N = 2`,
`η = 1 / 2`, `p_c = 1`, and `s = 1`. -/
theorem totalPowerErratum_discrepancy_witness :
    ∃ (net : MecNetwork) (a : net.ChannelAlloc) (p : net.PowerAlloc) (s : net.OffloadDec),
      net.IsOfdmaFeasible a p s ∧
      net.totalPower a p s < net.totalPowerErratum a p s := by
  let net : MecNetwork :=
    { numCells := 1
      numUsers := fun _ ↦ 1
      numSubchannels := 2
      bandwidth := 1
      bandwidth_pos := one_pos
      noisePower := 1
      noisePower_pos := one_pos
      channelGain := fun _ _ _ ↦ 2
      channelGain_nonneg := fun _ _ _ ↦ by norm_num
      interfGain := fun _ _ _ _ ↦ 0
      interfGain_nonneg := fun _ _ _ _ ↦ le_rfl
      dataLength := fun _ _ ↦ 1
      dataLength_pos := fun _ _ ↦ one_pos
      delayThreshold := fun _ _ ↦ 1
      delayThreshold_pos := fun _ _ ↦ one_pos
      localFactor := fun _ _ ↦ 1
      localFactor_nonneg := fun _ _ ↦ by norm_num
      powerExponent := 2
      powerExponent_nonneg := by norm_num
      ampEfficiency := 1 / 2
      ampEfficiency_pos := by norm_num
      circuitPower := 1
      circuitPower_nonneg := by norm_num
      maxTxPower := 2
      maxTxPower_nonneg := by norm_num
      maxProcRate := fun _ ↦ 10
      maxProcRate_nonneg := fun _ ↦ by norm_num }
  let a : net.ChannelAlloc := fun _ _ n ↦ if n.1 = 0 then 1 else 0
  let p : net.PowerAlloc := fun _ _ n ↦ if n.1 = 0 then 1 else 0
  let s : net.OffloadDec := fun _ _ ↦ 1
  refine ⟨net, a, p, s, ?_, ?_⟩
  · rw [MecNetwork.isOfdmaFeasible_def]
    refine ⟨fun _ _ n ↦ by dsimp [p]; split_ifs <;> norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i j
      fin_cases i; fin_cases j
      dsimp [net, a, p]
      rw [MecNetwork.txPower_apply, Fin.sum_univ_two]
      norm_num
    · intro i j
      fin_cases i; fin_cases j
      have hlog : (1 : ℝ) ≤ Real.logb 2 (1 + 2 * (1 : ℝ) / 1) := by
        rw [Real.le_logb_iff_rpow_le (by norm_num) (by norm_num)]
        norm_num
      dsimp [net, a, p, s]
      rw [MecNetwork.minNormRate_apply, MecNetwork.normTxRate_apply, Fin.sum_univ_two]
      simp only [MecNetwork.sinr_apply, MecNetwork.interference_apply, Fin.sum_univ_one,
        Fin.isValue, Fin.val_zero, Fin.val_one, ↓reduceIte, one_mul]
      simpa using hlog
    · intro i
      fin_cases i
      have hlog : Real.logb 2 (1 + 2 * (1 : ℝ) / 1) ≤ 10 := by
        rw [Real.logb_le_iff_le_rpow (by norm_num) (by norm_num)]
        norm_num
      dsimp [net, a, p, s]
      rw [Fin.sum_univ_one, MecNetwork.normTxRate_apply, Fin.sum_univ_two]
      simp only [MecNetwork.sinr_apply, MecNetwork.interference_apply, Fin.sum_univ_one,
        Fin.isValue, Fin.val_zero, Fin.val_one, ↓reduceIte, one_mul]
      simpa using hlog
    · intro i n
      fin_cases i; fin_cases n <;>
        · dsimp [net, a]
          simp
    · intro i j n
      dsimp [a]
      split_ifs <;> simp
    · intro _ _
      exact isBinary_one
  · have hdiff := net.totalPowerErratum_sub_totalPower a p s
    have hpos : 0 < net.totalPowerErratum a p s - net.totalPower a p s := by
      rw [hdiff]
      dsimp [net, s]
      rw [Fin.sum_univ_one, Fin.sum_univ_one]
      norm_num
    linarith

end Papers.arxiv_1711_03771

end
