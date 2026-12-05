module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaohui Yang, Cunhua Pan, Wei Xu, Hao Xu,
   Ming Chen, "Joint Time Allocation and Power Control in Multi-Cell Networks with Load
   Coupling: Energy Saving and Rate Improvement", arXiv:1707.00123 (v1),
   https://arxiv.org/abs/1707.00123. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# System Model for TDMA Load-Coupled Multi-Cell and Single-Cell Networks

Core mathematical definitions and basic feasibility/positivity lemmas for downlink TDMA networks
with load coupling, following Sections II–V of Zhaohui Yang, Cunhua Pan, Wei Xu, Hao Xu, and
Ming Chen, *Joint Time Allocation and Power Control in Multi-Cell Networks with Load Coupling:
Energy Saving and Rate Improvement* (`arXiv:1707.00123v1`).

## Main declarations

- `Papers.arxiv_1707_00123.MultiCellNetwork`, `Papers.arxiv_1707_00123.SingleCellNetwork`:
  parameter structures for multi-cell and single-cell downlink TDMA networks.
- `Papers.arxiv_1707_00123.interferenceNoise`, `Papers.arxiv_1707_00123.sinr`,
  `Papers.arxiv_1707_00123.cellRate`, `Papers.arxiv_1707_00123.sumPower`,
  `Papers.arxiv_1707_00123.sumRate`: SINR coupling, achievable user rates, and network
  objectives.
- `Papers.arxiv_1707_00123.IsFeasibleMultiCell`: feasibility of the joint time allocation and
  power control problem (`max1_1`), together with positivity and monotonicity lemmas.
- `Papers.arxiv_1707_00123.singleCellRate`, `Papers.arxiv_1707_00123.singleCellPerspRate`,
  `Papers.arxiv_1707_00123.IsFeasibleSingleCell`,
  `Papers.arxiv_1707_00123.IsFeasibleSingleCellPersp`: single-cell formulations and perspective
  transformation (`OptimizationSingleCell_1`, `OptimizationSingleCell`).
- `Papers.arxiv_1707_00123.reqPowerPerTime`, `Papers.arxiv_1707_00123.IsFeasibleReducedPM`:
  reduced multi-cell sum-power minimization problem (`max1_2`).
- `Papers.arxiv_1707_00123.effectiveGain`, `Papers.arxiv_1707_00123.exclInterferenceNoise`,
  `Papers.arxiv_1707_00123.crossPowerCap`, `Papers.arxiv_1707_00123.effectivePMax`:
  per-base-station effective channel gains and interference-protection power caps
  (`ratemax1_2_2`, `ratemax1_2_3`, `ratemax1_2_4`).

## Source correspondence

Anchored to
`Resource_power_TDMA_systems_20170617_version10_final_2.tex`:
- Section II, Eqs. (1)–(3) (`\label{eq1}`, `\label{eq2}`, `\label{max1_1}`): `MultiCellNetwork`,
  `interferenceNoise`, `sinr`, `cellRate`, `sumPower`, `sumRate`, `IsFeasibleMultiCell`.
- Section III, Eqs. (4)–(10) (`\label{OptimizationSingleCell_1}`, `\label{OptimizationSingleCell}`):
  `SingleCellNetwork`, `singleCellRate`, `singleCellPerspRate`, `IsFeasibleSingleCell`,
  `IsFeasibleSingleCellPersp`.
- Section IV-B, Eqs. (11)–(15) (`\label{eq4_2}`, `\label{max1_2}`): `reqPowerPerTime`,
  `IsFeasibleReducedPM`.
- Section V-A, Eqs. (21)–(23) (`\label{ratemax1_2_2}`, `\label{ratemax1_2_3}`,
  `\label{ratemax1_2_4}`): `effectiveGain`, `exclInterferenceNoise`, `crossPowerCap`,
  `effectivePMax`.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_1707_00123

/-! ### Multi-Cell Network Model -/

/-- A downlink multi-cell TDMA network with base station index type `ι` and per-cell user index
family `κ`, carrying positive bandwidth, positive noise power spectral density, nonnegative channel
gains (strictly positive for direct serving links), positive rate demands, and positive per-cell
maximal average transmit powers. -/
structure MultiCellNetwork {ι : Type*} (κ : ι → Type*)
    [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [∀ i, Fintype (κ i)] [∀ i, Nonempty (κ i)] where
  /-- System bandwidth `B > 0`. -/
  bandwidth : ℝ
  /-- Noise power spectral density `σ² > 0`. -/
  noise : ℝ
  /-- Channel gain `g k ⟨i, j⟩` from base station `k` to user `j` served by base station `i`. -/
  gain : ι → (Σ i, κ i) → ℝ
  /-- Minimal rate demand `D_{ij} > 0` for user `j` in cell `i`. -/
  rateDemand : ∀ i, κ i → ℝ
  /-- Maximal average transmit power `P_i^{\max} > 0` of base station `i`. -/
  pMax : ι → ℝ
  /-- Positivity of system bandwidth. -/
  bandwidth_pos : 0 < bandwidth
  /-- Positivity of noise power spectral density. -/
  noise_pos : 0 < noise
  /-- Strict positivity of direct serving channel gains `g_{ij} > 0`. -/
  directGain_pos : ∀ i j, 0 < gain i ⟨i, j⟩
  /-- Nonnegativity of all channel gains `g_{kj} ≥ 0`. -/
  crossGain_nonneg : ∀ k i j, 0 ≤ gain k ⟨i, j⟩
  /-- Strict positivity of user rate demands `D_{ij} > 0`. -/
  rateDemand_pos : ∀ i j, 0 < rateDemand i j
  /-- Strict positivity of base station power budgets `P_i^{\max} > 0`. -/
  pMax_pos : ∀ i, 0 < pMax i

section SumDefs

variable {ι : Type*} {κ : ι → Type*} [Fintype ι] [∀ i, Fintype (κ i)]

/-- Total network sum transmit power `∑_{i} ∑_{j ∈ κ i} m_{ij} p_{ij}`. -/
def sumPower (m p : ∀ i, κ i → ℝ) : ℝ :=
  ∑ i : ι, ∑ j : κ i, m i j * p i j

/-- Definitional unfolding of `sumPower`. -/
theorem sumPower_def (m p : ∀ i, κ i → ℝ) :
    sumPower m p = ∑ i : ι, ∑ j : κ i, m i j * p i j :=
  rfl

end SumDefs

section MultiCellDefs

variable {ι : Type*} {κ : ι → Type*}
  [Fintype ι] [Nonempty ι] [DecidableEq ι]
  [∀ i, Fintype (κ i)] [∀ i, Nonempty (κ i)]

/-- Total inter-cell interference plus noise power
`(∑_{k ≠ i} ∑_{l ∈ κ k} m_{kl} p_{kl} g_{kj}) + σ²` experienced by user `j` served by BS `i`. -/
noncomputable def interferenceNoise (net : MultiCellNetwork κ)
    (m p : ∀ i, κ i → ℝ) (i : ι) (j : κ i) : ℝ :=
  (∑ k ∈ Finset.univ.erase i, ∑ l : κ k, m k l * p k l * net.gain k ⟨i, j⟩) + net.noise

/-- Definitional unfolding of `interferenceNoise`. -/
theorem interferenceNoise_def (net : MultiCellNetwork κ) (m p : ∀ i, κ i → ℝ) (i : ι) (j : κ i) :
    interferenceNoise net m p i j =
      (∑ k ∈ Finset.univ.erase i, ∑ l : κ k, m k l * p k l * net.gain k ⟨i, j⟩) + net.noise :=
  rfl

/-- Strict positivity of `interferenceNoise` when `m` and `p` are entrywise nonnegative. -/
theorem interferenceNoise_pos (net : MultiCellNetwork κ) {m p : ∀ i, κ i → ℝ}
    (hm : ∀ i j, 0 ≤ m i j) (hp : ∀ i j, 0 ≤ p i j) (i : ι) (j : κ i) :
    0 < interferenceNoise net m p i j := by
  unfold interferenceNoise
  have hsum : 0 ≤ ∑ k ∈ Finset.univ.erase i, ∑ l : κ k, m k l * p k l * net.gain k ⟨i, j⟩ := by
    refine Finset.sum_nonneg (fun k _ ↦ Finset.sum_nonneg (fun l _ ↦ ?_))
    exact mul_nonneg (mul_nonneg (hm k l) (hp k l)) (net.crossGain_nonneg k i j)
  linarith [net.noise_pos]

/-- Decreasing other cells' average powers `m_{kl} p_{kl}` does not increase `interferenceNoise`. -/
theorem interferenceNoise_le_of_cellPower_le (net : MultiCellNetwork κ)
    {m₁ p₁ m₂ p₂ : ∀ i, κ i → ℝ} (i : ι) (j : κ i)
    (hle : ∀ k, k ≠ i → ∑ l : κ k, m₁ k l * p₁ k l ≤ ∑ l : κ k, m₂ k l * p₂ k l) :
    interferenceNoise net m₁ p₁ i j ≤ interferenceNoise net m₂ p₂ i j := by
  unfold interferenceNoise
  have hsum :
      (∑ k ∈ Finset.univ.erase i, ∑ l : κ k, m₁ k l * p₁ k l * net.gain k ⟨i, j⟩) ≤
        ∑ k ∈ Finset.univ.erase i, ∑ l : κ k, m₂ k l * p₂ k l * net.gain k ⟨i, j⟩ := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hki : k ≠ i := (Finset.mem_erase.mp hk).1
    calc
      ∑ l : κ k, m₁ k l * p₁ k l * net.gain k ⟨i, j⟩
        = (∑ l : κ k, m₁ k l * p₁ k l) * net.gain k ⟨i, j⟩ := by rw [Finset.sum_mul]
      _ ≤ (∑ l : κ k, m₂ k l * p₂ k l) * net.gain k ⟨i, j⟩ :=
        mul_le_mul_of_nonneg_right (hle k hki) (net.crossGain_nonneg k i j)
      _ = ∑ l : κ k, m₂ k l * p₂ k l * net.gain k ⟨i, j⟩ := by rw [Finset.sum_mul]
  linarith

/-- Average signal-to-interference-plus-noise ratio `η_{ij}` of user `j` in cell `i` (Eq. (1)). -/
noncomputable def sinr (net : MultiCellNetwork κ)
    (m p : ∀ i, κ i → ℝ) (i : ι) (j : κ i) : ℝ :=
  (p i j * net.gain i ⟨i, j⟩) / interferenceNoise net m p i j

/-- Definitional unfolding of `sinr`. -/
theorem sinr_def (net : MultiCellNetwork κ) (m p : ∀ i, κ i → ℝ) (i : ι) (j : κ i) :
    sinr net m p i j = (p i j * net.gain i ⟨i, j⟩) / interferenceNoise net m p i j :=
  rfl

/-- Nonnegativity of `sinr` for nonnegative `m` and `p`. -/
theorem sinr_nonneg (net : MultiCellNetwork κ) {m p : ∀ i, κ i → ℝ}
    (hm : ∀ i j, 0 ≤ m i j) (hp : ∀ i j, 0 ≤ p i j) (i : ι) (j : κ i) :
    0 ≤ sinr net m p i j := by
  unfold sinr
  exact div_nonneg (mul_nonneg (hp i j) (net.directGain_pos i j).le)
    (interferenceNoise_pos net hm hp i j).le

/-- Achievable rate `f_{ij}(m, p) = B m_{ij} log₂(1 + η_{ij}(m, p))` of user `j` in cell `i`
(Eq. (2)). -/
noncomputable def cellRate (net : MultiCellNetwork κ)
    (m p : ∀ i, κ i → ℝ) (i : ι) (j : κ i) : ℝ :=
  net.bandwidth * m i j * (Real.log (1 + sinr net m p i j) / Real.log 2)

/-- Definitional unfolding of `cellRate`. -/
theorem cellRate_def (net : MultiCellNetwork κ) (m p : ∀ i, κ i → ℝ) (i : ι) (j : κ i) :
    cellRate net m p i j =
      net.bandwidth * m i j * (Real.log (1 + sinr net m p i j) / Real.log 2) :=
  rfl

/-- Total network sum achievable rate `∑_{i} ∑_{j ∈ κ i} f_{ij}(m, p)`. -/
noncomputable def sumRate (net : MultiCellNetwork κ) (m p : ∀ i, κ i → ℝ) : ℝ :=
  ∑ i : ι, ∑ j : κ i, cellRate net m p i j

/-- Definitional unfolding of `sumRate`. -/
theorem sumRate_def (net : MultiCellNetwork κ) (m p : ∀ i, κ i → ℝ) :
    sumRate net m p = ∑ i : ι, ∑ j : κ i, cellRate net m p i j :=
  rfl

/-- Feasibility predicate for the multi-cell joint time allocation and power control problem
(Problem (3), `\label{max1_1}`). -/
structure IsFeasibleMultiCell (net : MultiCellNetwork κ)
    (m p r : ∀ i, κ i → ℝ) : Prop where
  /-- Nonnegative time fractions `m_{ij} ≥ 0`. -/
  m_nonneg : ∀ i j, 0 ≤ m i j
  /-- Nonnegative power spectral densities `p_{ij} ≥ 0`. -/
  p_nonneg : ∀ i j, 0 ≤ p i j
  /-- Nonnegative rates `r_{ij} ≥ 0`. -/
  r_nonneg : ∀ i j, 0 ≤ r i j
  /-- Rate coupling equations `r_{ij} = f_{ij}(m, p)`. -/
  rate_eq : ∀ i j, r i j = cellRate net m p i j
  /-- Per-BS average transmit power constraints `∑_{j} m_{ij} p_{ij} ≤ P_i^{\max}`. -/
  power_le : ∀ i, ∑ j : κ i, m i j * p i j ≤ net.pMax i
  /-- Per-BS time-division resource limits `∑_{j} m_{ij} ≤ 1`. -/
  time_le : ∀ i, ∑ j : κ i, m i j ≤ 1
  /-- Minimal user rate demand constraints `D_{ij} ≤ r_{ij}`. -/
  demand_le : ∀ i j, net.rateDemand i j ≤ r i j

/-- In any feasible multi-cell allocation, every user has strictly positive time share `m_{ij} > 0`
because `D_{ij} > 0`. -/
theorem IsFeasibleMultiCell.m_pos {net : MultiCellNetwork κ} {m p r : ∀ i, κ i → ℝ}
    (h : IsFeasibleMultiCell net m p r) (i : ι) (j : κ i) :
    0 < m i j := by
  by_contra hm
  have hm0 : m i j = 0 := le_antisymm (not_lt.mp hm) (h.m_nonneg i j)
  have hr0 : r i j = 0 := by
    rw [h.rate_eq i j, cellRate_def, hm0]
    ring
  linarith [h.demand_le i j, net.rateDemand_pos i j]

/-- In any feasible multi-cell allocation, every user has strictly positive power spectral density
`p_{ij} > 0` because `D_{ij} > 0`. -/
theorem IsFeasibleMultiCell.p_pos {net : MultiCellNetwork κ} {m p r : ∀ i, κ i → ℝ}
    (h : IsFeasibleMultiCell net m p r) (i : ι) (j : κ i) :
    0 < p i j := by
  by_contra hp
  have hp0 : p i j = 0 := le_antisymm (not_lt.mp hp) (h.p_nonneg i j)
  have hr0 : r i j = 0 := by
    rw [h.rate_eq i j, cellRate_def, sinr_def, hp0]
    simp
  linarith [h.demand_le i j, net.rateDemand_pos i j]

end MultiCellDefs

/-! ### Single-Cell Network Model and Perspective Reformulation -/

/-- A downlink single-cell TDMA network with user index type `J`, positive bandwidth, positive
noise power spectral density, positive user channel gains, positive minimal rate demands, and
positive maximal transmit power budget. -/
structure SingleCellNetwork (J : Type*) [Fintype J] [Nonempty J] where
  /-- System bandwidth `B > 0`. -/
  bandwidth : ℝ
  /-- Noise power spectral density `σ² > 0`. -/
  noise : ℝ
  /-- Channel gains `g_j > 0`. -/
  gain : J → ℝ
  /-- Minimal rate demands `D_j > 0`. -/
  rateDemand : J → ℝ
  /-- Maximal average transmit power budget `P_{\max} > 0`. -/
  pMax : ℝ
  /-- Positivity of system bandwidth. -/
  bandwidth_pos : 0 < bandwidth
  /-- Positivity of noise power spectral density. -/
  noise_pos : 0 < noise
  /-- Strict positivity of user channel gains. -/
  gain_pos : ∀ j, 0 < gain j
  /-- Strict positivity of user rate demands. -/
  rateDemand_pos : ∀ j, 0 < rateDemand j
  /-- Strict positivity of maximal transmit power budget. -/
  pMax_pos : 0 < pMax

section SingleCellDefs

variable {J : Type*} [Fintype J] [Nonempty J]

/-- Achievable rate `B m_j log₂(1 + p_j g_j / σ²)` of user `j` in a single-cell network
(Eq. (5)). -/
noncomputable def singleCellRate (sc : SingleCellNetwork J) (m p : J → ℝ) (j : J) : ℝ :=
  sc.bandwidth * m j * (Real.log (1 + p j * sc.gain j / sc.noise) / Real.log 2)

/-- Definitional unfolding of `singleCellRate`. -/
theorem singleCellRate_def (sc : SingleCellNetwork J) (m p : J → ℝ) (j : J) :
    singleCellRate sc m p j =
      sc.bandwidth * m j * (Real.log (1 + p j * sc.gain j / sc.noise) / Real.log 2) :=
  rfl

/-- Perspective achievable rate `B m_j log₂(1 + g_j \bar p_j / (σ² m_j))` in terms of average
power `\bar p_j = m_j p_j`, evaluating to `0` at `m_j = 0` (Eq. (8)). -/
noncomputable def singleCellPerspRate (sc : SingleCellNetwork J) (m pBar : J → ℝ) (j : J) : ℝ :=
  sc.bandwidth * m j * (Real.log (1 + sc.gain j * pBar j / (sc.noise * m j)) / Real.log 2)

/-- Definitional unfolding of `singleCellPerspRate`. -/
theorem singleCellPerspRate_def (sc : SingleCellNetwork J) (m pBar : J → ℝ) (j : J) :
    singleCellPerspRate sc m pBar j =
      sc.bandwidth * m j * (Real.log (1 + sc.gain j * pBar j / (sc.noise * m j)) / Real.log 2) :=
  rfl

/-- At `m_j = 0`, the perspective achievable rate evaluates to `0` as specified after Eq. (8). -/
@[simp]
theorem singleCellPerspRate_zero_of_m_zero (sc : SingleCellNetwork J) {m pBar : J → ℝ} {j : J}
    (hm : m j = 0) :
    singleCellPerspRate sc m pBar j = 0 := by
  simp [singleCellPerspRate_def, hm]

/-- When `m_j ≠ 0`, `singleCellPerspRate sc m (fun k ↦ m k * p k) j = singleCellRate sc m p j`. -/
theorem singleCellPerspRate_mul_eq_singleCellRate (sc : SingleCellNetwork J)
    {m p : J → ℝ} {j : J} (hm : m j ≠ 0) :
    singleCellPerspRate sc m (fun k ↦ m k * p k) j = singleCellRate sc m p j := by
  simp only [singleCellPerspRate_def, singleCellRate_def]
  have hratio : sc.gain j * (m j * p j) / (sc.noise * m j) = p j * sc.gain j / sc.noise := by
    field_simp [hm]
  rw [hratio]

/-- Feasibility predicate for the original nonconvex single-cell problem (Problem (7),
`\label{OptimizationSingleCell_1}`). -/
structure IsFeasibleSingleCell (sc : SingleCellNetwork J) (m p : J → ℝ) : Prop where
  /-- Nonnegative time fractions `m_j ≥ 0`. -/
  m_nonneg : ∀ j, 0 ≤ m j
  /-- Nonnegative power spectral densities `p_j ≥ 0`. -/
  p_nonneg : ∀ j, 0 ≤ p j
  /-- Minimal rate requirements `D_j ≤ B m_j log₂(1 + g_j p_j / σ²)`. -/
  demand_le : ∀ j, sc.rateDemand j ≤ singleCellRate sc m p j
  /-- Total time-division limit `∑_j m_j ≤ 1`. -/
  time_le : ∑ j : J, m j ≤ 1
  /-- Total average transmit power limit `∑_j m_j p_j ≤ P_{\max}`. -/
  power_le : ∑ j : J, m j * p j ≤ sc.pMax

/-- Feasibility predicate for the convex perspective single-cell problem (Problem (8),
`\label{OptimizationSingleCell}`). -/
structure IsFeasibleSingleCellPersp (sc : SingleCellNetwork J) (m pBar : J → ℝ) : Prop where
  /-- Nonnegative time fractions `m_j ≥ 0`. -/
  m_nonneg : ∀ j, 0 ≤ m j
  /-- Nonnegative average user powers `\bar p_j ≥ 0`. -/
  pBar_nonneg : ∀ j, 0 ≤ pBar j
  /-- Minimal rate requirements `D_j ≤ B m_j log₂(1 + g_j \bar p_j / (σ² m_j))`. -/
  demand_le : ∀ j, sc.rateDemand j ≤ singleCellPerspRate sc m pBar j
  /-- Total time-division limit `∑_j m_j ≤ 1`. -/
  time_le : ∑ j : J, m j ≤ 1
  /-- Total average transmit power limit `∑_j \bar p_j ≤ P_{\max}`. -/
  power_le : ∑ j : J, pBar j ≤ sc.pMax

/-- In any feasible single-cell allocation, `0 < m_j` for all `j`. -/
theorem IsFeasibleSingleCell.m_pos {sc : SingleCellNetwork J} {m p : J → ℝ}
    (h : IsFeasibleSingleCell sc m p) (j : J) : 0 < m j := by
  by_contra hm
  have hm0 : m j = 0 := le_antisymm (not_lt.mp hm) (h.m_nonneg j)
  have hr0 : singleCellRate sc m p j = 0 := by simp [singleCellRate_def, hm0]
  linarith [h.demand_le j, sc.rateDemand_pos j]

/-- In any feasible perspective single-cell allocation, `0 < m_j` for all `j`. -/
theorem IsFeasibleSingleCellPersp.m_pos {sc : SingleCellNetwork J} {m pBar : J → ℝ}
    (h : IsFeasibleSingleCellPersp sc m pBar) (j : J) : 0 < m j := by
  by_contra hm
  have hm0 : m j = 0 := le_antisymm (not_lt.mp hm) (h.m_nonneg j)
  have hr0 : singleCellPerspRate sc m pBar j = 0 := singleCellPerspRate_zero_of_m_zero sc hm0
  linarith [h.demand_le j, sc.rateDemand_pos j]

/-- Equivalence between Problem (7) (`IsFeasibleSingleCell`) and Problem (8)
(`IsFeasibleSingleCellPersp`) under `\bar p_j = m_j p_j`. -/
theorem singleCellFeasible_to_persp {sc : SingleCellNetwork J} {m p : J → ℝ}
    (h : IsFeasibleSingleCell sc m p) :
    IsFeasibleSingleCellPersp sc m (fun j ↦ m j * p j) where
  m_nonneg := h.m_nonneg
  pBar_nonneg j := mul_nonneg (h.m_nonneg j) (h.p_nonneg j)
  demand_le j := by
    rw [singleCellPerspRate_mul_eq_singleCellRate sc (h.m_pos j).ne']
    exact h.demand_le j
  time_le := h.time_le
  power_le := h.power_le

/-- Inverse transformation from Problem (8) (`IsFeasibleSingleCellPersp`) back to Problem (7)
(`IsFeasibleSingleCell`) via `p_j = \bar p_j / m_j`. -/
theorem singleCellPersp_to_feasible {sc : SingleCellNetwork J} {m pBar : J → ℝ}
    (h : IsFeasibleSingleCellPersp sc m pBar) :
    IsFeasibleSingleCell sc m (fun j ↦ pBar j / m j) where
  m_nonneg := h.m_nonneg
  p_nonneg j := div_nonneg (h.pBar_nonneg j) (h.m_pos j).le
  demand_le j := by
    have hmul : (fun k ↦ m k * (pBar k / m k)) = pBar := by
      ext k
      exact mul_div_cancel₀ (pBar k) (h.m_pos k).ne'
    have h1 := h.demand_le j
    rw [← hmul, singleCellPerspRate_mul_eq_singleCellRate sc (h.m_pos j).ne'] at h1
    exact h1
  time_le := h.time_le
  power_le := by
    have hmul : ∀ j, m j * (pBar j / m j) = pBar j :=
      fun j ↦ mul_div_cancel₀ (pBar j) (h.m_pos j).ne'
    simp_rw [hmul]
    exact h.power_le

end SingleCellDefs

/-! ### Reduced Multi-Cell Sum Power Minimization Definitions (Section IV-B) -/

section MultiCellPowerMinDefs

variable {ι : Type*} {κ : ι → Type*}
  [Fintype ι] [Nonempty ι] [DecidableEq ι]
  [∀ i, Fintype (κ i)] [∀ i, Nonempty (κ i)]

/-- Required power spectral density `h_{ij}(m_{ij}, q, D_{ij})` to achieve rate demand `D_{ij}`
when BSs have average powers `q` and user `(i, j)` has time fraction `m_{ij} > 0` (Eq. (13)). -/
noncomputable def reqPowerPerTime (net : MultiCellNetwork κ)
    (m : ∀ i, κ i → ℝ) (q : ι → ℝ) (i : ι) (j : κ i) : ℝ :=
  (((∑ k ∈ Finset.univ.erase i, q k * net.gain k ⟨i, j⟩) + net.noise) / net.gain i ⟨i, j⟩) *
    (Real.exp (Real.log 2 * net.rateDemand i j / (net.bandwidth * m i j)) - 1)

/-- Definitional unfolding of `reqPowerPerTime`. -/
theorem reqPowerPerTime_def (net : MultiCellNetwork κ)
    (m : ∀ i, κ i → ℝ) (q : ι → ℝ) (i : ι) (j : κ i) :
    reqPowerPerTime net m q i j =
      (((∑ k ∈ Finset.univ.erase i, q k * net.gain k ⟨i, j⟩) + net.noise) / net.gain i ⟨i, j⟩) *
        (Real.exp (Real.log 2 * net.rateDemand i j / (net.bandwidth * m i j)) - 1) :=
  rfl

/-- Strict positivity of `reqPowerPerTime` when `m_{ij} > 0` and `q ≥ 0`. -/
theorem reqPowerPerTime_pos (net : MultiCellNetwork κ) {m : ∀ i, κ i → ℝ} {q : ι → ℝ}
    {i : ι} {j : κ i} (hm : 0 < m i j) (hq : ∀ k, 0 ≤ q k) :
    0 < reqPowerPerTime net m q i j := by
  unfold reqPowerPerTime
  have hnum : 0 < (∑ k ∈ Finset.univ.erase i, q k * net.gain k ⟨i, j⟩) + net.noise := by
    have hsum : 0 ≤ ∑ k ∈ Finset.univ.erase i, q k * net.gain k ⟨i, j⟩ :=
      Finset.sum_nonneg (fun k _ ↦ mul_nonneg (hq k) (net.crossGain_nonneg k i j))
    linarith [net.noise_pos]
  have hexp_arg : 0 < Real.log 2 * net.rateDemand i j / (net.bandwidth * m i j) := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    exact div_pos (mul_pos hlog2 (net.rateDemand_pos i j)) (mul_pos net.bandwidth_pos hm)
  have hexp : 0 < Real.exp (Real.log 2 * net.rateDemand i j / (net.bandwidth * m i j)) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr hexp_arg)
  exact mul_pos (div_pos hnum (net.directGain_pos i j)) hexp

/-- Feasibility predicate for the reduced sum-power minimization problem (Problem (15),
`\label{max1_2}`), with strict positivity `m_{ij} > 0` on time shares. -/
structure IsFeasibleReducedPM (net : MultiCellNetwork κ)
    (m : ∀ i, κ i → ℝ) (q : ι → ℝ) : Prop where
  /-- Strict positivity of time fractions `m_{ij} > 0`. -/
  m_pos : ∀ i j, 0 < m i j
  /-- Nonnegativity of average BS powers `q_i ≥ 0`. -/
  q_nonneg : ∀ i, 0 ≤ q i
  /-- Maximal BS average power bounds `q_i ≤ P_i^{\max}`. -/
  q_le_pMax : ∀ i, q i ≤ net.pMax i
  /-- Coupling power inequalities `∑_{j} m_{ij} h_{ij}(m_{ij}, q, D_{ij}) ≤ q_i`. -/
  coupling_le : ∀ i, ∑ j : κ i, m i j * reqPowerPerTime net m q i j ≤ q i
  /-- Per-BS time-division limits `∑_{j} m_{ij} ≤ 1`. -/
  time_le : ∀ i, ∑ j : κ i, m i j ≤ 1

/-! ### Per-BS Effective Channel Gains and Power Caps for Sum Rate Maximization (Section V-A) -/

/-- Effective channel gain `\bar g_{ij} = g_{ij} / interferenceNoise(m, p, i, j)` of user `j` in
cell `i` given other cells' allocations (Section V-A, after Problem (21)). -/
noncomputable def effectiveGain (net : MultiCellNetwork κ)
    (m p : ∀ i, κ i → ℝ) (i : ι) (j : κ i) : ℝ :=
  net.gain i ⟨i, j⟩ / interferenceNoise net m p i j

/-- Definitional unfolding of `effectiveGain`. -/
theorem effectiveGain_def (net : MultiCellNetwork κ) (m p : ∀ i, κ i → ℝ) (i : ι) (j : κ i) :
    effectiveGain net m p i j = net.gain i ⟨i, j⟩ / interferenceNoise net m p i j :=
  rfl

/-- Strict positivity of `effectiveGain` for nonnegative `m` and `p`. -/
theorem effectiveGain_pos (net : MultiCellNetwork κ) {m p : ∀ i, κ i → ℝ}
    (hm : ∀ i j, 0 ≤ m i j) (hp : ∀ i j, 0 ≤ p i j) (i : ι) (j : κ i) :
    0 < effectiveGain net m p i j :=
  div_pos (net.directGain_pos i j) (interferenceNoise_pos net hm hp i j)

/-- Background interference plus noise `E_{kli}` at user `(k, l)` excluding both BS `k` and
BS `i` (Section V-A, after Problem (21)). -/
noncomputable def exclInterferenceNoise (net : MultiCellNetwork κ)
    (m p : ∀ i, κ i → ℝ) (k : ι) (l : κ k) (i : ι) : ℝ :=
  (∑ s ∈ (Finset.univ.erase k).erase i, ∑ t : κ s, m s t * p s t * net.gain s ⟨k, l⟩) + net.noise

/-- Definitional unfolding of `exclInterferenceNoise`. -/
theorem exclInterferenceNoise_def (net : MultiCellNetwork κ)
    (m p : ∀ i, κ i → ℝ) (k : ι) (l : κ k) (i : ι) :
    exclInterferenceNoise net m p k l i =
      (∑ s ∈ (Finset.univ.erase k).erase i, ∑ t : κ s, m s t * p s t * net.gain s ⟨k, l⟩) +
        net.noise :=
  rfl

/-- Decomposition of `interferenceNoise net m p k l` into `exclInterferenceNoise` plus BS `i`'s
contribution when `i ≠ k`. -/
theorem interferenceNoise_eq_excl_add (net : MultiCellNetwork κ)
    (m p : ∀ i, κ i → ℝ) {k i : ι} (hik : i ≠ k) (l : κ k) :
    interferenceNoise net m p k l =
      exclInterferenceNoise net m p k l i +
        (∑ j : κ i, m i j * p i j) * net.gain i ⟨k, l⟩ := by
  unfold interferenceNoise exclInterferenceNoise
  have hi_mem : i ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hik, Finset.mem_univ i⟩
  rw [← Finset.add_sum_erase (Finset.univ.erase k) _ hi_mem, Finset.sum_mul]
  ring

/-- Cross-cell interference power cap `\bar P_{kli}^{\max}` imposed on BS `i` by user `(k, l)`'s
rate threshold `r_{kl}` (Eq. (23), `\label{ratemax1_2_4}`). -/
noncomputable def crossPowerCap (net : MultiCellNetwork κ)
    (m p r : ∀ i, κ i → ℝ) (k : ι) (l : κ k) (i : ι) : ℝ :=
  (p k l * net.gain k ⟨k, l⟩) /
      (net.gain i ⟨k, l⟩ * (Real.exp (Real.log 2 * r k l / (net.bandwidth * m k l)) - 1)) -
    exclInterferenceNoise net m p k l i / net.gain i ⟨k, l⟩

/-- Definitional unfolding of `crossPowerCap`. -/
theorem crossPowerCap_def (net : MultiCellNetwork κ)
    (m p r : ∀ i, κ i → ℝ) (k : ι) (l : κ k) (i : ι) :
    crossPowerCap net m p r k l i =
      (p k l * net.gain k ⟨k, l⟩) /
          (net.gain i ⟨k, l⟩ * (Real.exp (Real.log 2 * r k l / (net.bandwidth * m k l)) - 1)) -
        exclInterferenceNoise net m p k l i / net.gain i ⟨k, l⟩ :=
  rfl

/-- At any state where `r_{kl} = cellRate net m p k l` with `m_{kl} > 0`, `p_{kl} > 0`, and
`g_{il} > 0`, `crossPowerCap net m p r k l i` equals BS `i`'s current average power
`∑_{j ∈ κ i} m_{ij} p_{ij}`. -/
theorem crossPowerCap_eq_cellPower (net : MultiCellNetwork κ)
    {m p r : ∀ i, κ i → ℝ}
    (hm : ∀ s t, 0 ≤ m s t) (hp : ∀ s t, 0 ≤ p s t)
    {k i : ι} (hik : i ≠ k) {l : κ k}
    (hmkl : 0 < m k l) (hpkl : 0 < p k l) (hgil : 0 < net.gain i ⟨k, l⟩)
    (hrkl : r k l = cellRate net m p k l) :
    crossPowerCap net m p r k l i = ∑ j : κ i, m i j * p i j := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hI_pos : 0 < interferenceNoise net m p k l := interferenceNoise_pos net hm hp k l
  have hsinr_pos : 0 < sinr net m p k l :=
    div_pos (mul_pos hpkl (net.directGain_pos k l)) hI_pos
  have harg : Real.log 2 * r k l / (net.bandwidth * m k l) = Real.log (1 + sinr net m p k l) := by
    rw [hrkl, cellRate_def]
    have hB : net.bandwidth ≠ 0 := net.bandwidth_pos.ne'
    have hm_ne : m k l ≠ 0 := hmkl.ne'
    have hl2 : Real.log 2 ≠ 0 := hlog2.ne'
    field_simp [hB, hm_ne, hl2]
  have hexp : Real.exp (Real.log 2 * r k l / (net.bandwidth * m k l)) - 1 =
      sinr net m p k l := by
    rw [harg, Real.exp_log (by linarith)]
    ring
  unfold crossPowerCap
  rw [hexp, sinr_def, interferenceNoise_eq_excl_add net m p hik l]
  have hgkl : net.gain k ⟨k, l⟩ ≠ 0 := (net.directGain_pos k l).ne'
  have hgil_ne : net.gain i ⟨k, l⟩ ≠ 0 := hgil.ne'
  field_simp [hpkl.ne', hgkl, hgil_ne]
  ring

/-- Effective maximal average power `\bar P_i^{\max}` for BS `i`'s rate-maximization subproblem
(Section V-A, Problem (22) and Eq. (23)). -/
noncomputable def effectivePMax (net : MultiCellNetwork κ)
    (m p r : ∀ i, κ i → ℝ) (i : ι) : ℝ :=
  let otherCaps : Finset ℝ :=
    (Finset.univ.erase i).biUnion fun k ↦
      (Finset.univ.filter fun l : κ k ↦ 0 < net.gain i ⟨k, l⟩).image fun l ↦
        crossPowerCap net m p r k l i
  if h : otherCaps.Nonempty then
    min (net.pMax i) (otherCaps.inf' h id)
  else
    net.pMax i

/-- Definitional unfolding of `effectivePMax`. -/
theorem effectivePMax_def (net : MultiCellNetwork κ)
    (m p r : ∀ i, κ i → ℝ) (i : ι) :
    effectivePMax net m p r i =
      let otherCaps : Finset ℝ :=
        (Finset.univ.erase i).biUnion fun k ↦
          (Finset.univ.filter fun l : κ k ↦ 0 < net.gain i ⟨k, l⟩).image fun l ↦
            crossPowerCap net m p r k l i
      if h : otherCaps.Nonempty then
        min (net.pMax i) (otherCaps.inf' h id)
      else
        net.pMax i :=
  rfl

/-- At any feasible multi-cell state `(m, p, r)`, `∑_{j ∈ κ i} m_{ij} p_{ij} ≤ effectivePMax`. -/
theorem cellPower_le_effectivePMax_of_feasible (net : MultiCellNetwork κ)
    {m p r : ∀ i, κ i → ℝ} (hfeas : IsFeasibleMultiCell net m p r) (i : ι) :
    ∑ j : κ i, m i j * p i j ≤ effectivePMax net m p r i := by
  unfold effectivePMax
  dsimp only
  split_ifs with hne
  · refine le_min (hfeas.power_le i) ?_
    rw [Finset.le_inf'_iff]
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨k, hk, hxl⟩
    rcases Finset.mem_image.mp hxl with ⟨l, hl, rfl⟩
    have hik : i ≠ k := (Finset.mem_erase.mp hk).1.symm
    have hgil : 0 < net.gain i ⟨k, l⟩ := (Finset.mem_filter.mp hl).2
    simp only [id_eq]
    rw [crossPowerCap_eq_cellPower net hfeas.m_nonneg hfeas.p_nonneg hik
      (hfeas.m_pos k l) (hfeas.p_pos k l) hgil (hfeas.rate_eq k l)]
  · exact hfeas.power_le i

/-- Strict positivity of `effectivePMax net m p r i` at any feasible multi-cell state. -/
theorem effectivePMax_pos_of_feasible (net : MultiCellNetwork κ)
    {m p r : ∀ i, κ i → ℝ} (hfeas : IsFeasibleMultiCell net m p r) (i : ι) :
    0 < effectivePMax net m p r i := by
  have hcell_pos : 0 < ∑ j : κ i, m i j * p i j := by
    obtain ⟨j₀⟩ : Nonempty (κ i) := inferInstance
    exact Finset.sum_pos' (fun j _ ↦ mul_nonneg (hfeas.m_nonneg i j) (hfeas.p_nonneg i j))
      ⟨j₀, Finset.mem_univ j₀, mul_pos (hfeas.m_pos i j₀) (hfeas.p_pos i j₀)⟩
  exact lt_of_lt_of_le hcell_pos (cellPower_le_effectivePMax_of_feasible net hfeas i)

end MultiCellPowerMinDefs

end Papers.arxiv_1707_00123
