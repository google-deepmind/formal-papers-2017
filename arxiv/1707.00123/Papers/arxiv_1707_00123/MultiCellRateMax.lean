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

public import Papers.arxiv_1707_00123.Defs
public import Papers.arxiv_1707_00123.LambertInverse
public import Papers.arxiv_1707_00123.SingleCell
public import Papers.arxiv_1707_00123.MultiCellPowerMin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Order.Filter.AtTopBot.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Multi-Cell Sum Rate Maximization and Algorithm DTAPC-RM (Section V & Appendix G)

Complete formalization of Section V and Appendix G of Zhaohui Yang, Cunhua Pan, Wei Xu, Hao Xu,
and Ming Chen, *Joint Time Allocation and Power Control in Multi-Cell Networks with Load Coupling:
Energy Saving and Rate Improvement* (`arXiv:1707.00123v1`), covering the per-BS rate-maximization
subproblems, Theorem 5 (`\label{theoremmulticellrate}`), Algorithm 2 (`DTAPC-RM`), and Theorem 6
(`\label{rate_convergence}`).

## Main declarations

- `Papers.arxiv_1707_00123.IsFeasibleBSRateSubproblem`,
  `Papers.arxiv_1707_00123.IsFeasibleBSRatePerspSubproblem`:
  per-BS subproblems Problem (21) (`\label{ratemax1_2_2}`) and Problem (22)
  (`\label{ratemax1_2_3}`), with equivalence bridge lemmas to `SingleCellNetwork`.
- `Papers.arxiv_1707_00123.theorem5_multicell_rate_optimality`:
  Theorem 5 (`\label{theoremmulticellrate}`) proving full time-resource optimality
  `∑_{j ∈ κ i} m_{ij}^* = 1` globally for Problem (3) and the best-effective-channel power
  allocation property for each BS subproblem.
- `Papers.arxiv_1707_00123.IsOptimalBSRateSolver`, `Papers.arxiv_1707_00123.IsSubproblemOnlySolver`,
  `Papers.arxiv_1707_00123.exists_subproblemOnly_optimalBSRateSolver`,
  `Papers.arxiv_1707_00123.exists_optimalBSRateSolver`:
  admissible optimal per-BS solvers for Problem (22).
- `Papers.arxiv_1707_00123.dtapcRMStep`, `Papers.arxiv_1707_00123.dtapcRMList`,
  `Papers.arxiv_1707_00123.dtapcRMSweep`, `Papers.arxiv_1707_00123.dtapcRMIter`:
  sequential Gauss-Seidel BS update (Algorithm 2, `DTAPC-RM`), feasibility preservation,
  and monotone non-decreasing sum rates.
- `Papers.arxiv_1707_00123.theorem6_dtapcRM_sumRate_converges`:
  Theorem 6 (`\label{rate_convergence}` & Appendix G) proving monotone sum-rate convergence for
  any admissible optimal solver. Full interference invariance and iterate-vector convergence
  (`theorem6_dtapcRM_converges`, `theorem6_dtapcRM_converges_of_subproblemOnly`) are proved in
  `MultiCellRateMaxConvergence.lean`.

## Source correspondence

Anchored to
`Resource_power_TDMA_systems_20170617_version10_final_2.tex`:
- Section V-A, Eqs. (21)–(23) (`\label{ratemax1_2_2}`, `\label{ratemax1_2_3}`,
  `\label{ratemax1_2_4}`, lines 652–705): `IsFeasibleBSRateSubproblem`,
  `IsFeasibleBSRatePerspSubproblem`, `bsRateNetwork`, `bsSubproblem_to_persp`,
  `bsPersp_to_subproblem`, `bsPersp_iff_singleCellPersp`.
- Section V-A, Theorem 5 (`\label{theoremmulticellrate}`, lines 706–714):
  `theorem5_multicell_rate_optimality`.
- Section V-A, Algorithm 2 (`DTAPC-RM`, lines 717–738; referred to as "Algorithm 3" in the
  preceding prose on line 716): `dtapcRMStep`, `dtapcRMList`, `dtapcRMSweep`, `dtapcRMIter`.
- Section V-B & Appendix G, Theorem 6 (`\label{rate_convergence}`, lines 741–746, 1602–1620):
  `sumRate_le_upperBound_of_feasible`, `theorem6_dtapcRM_sumRate_converges`,
  `theorem6_dtapcRM_converges`, `theorem6_dtapcRM_converges_of_subproblemOnly`.
-/

@[expose] public section

open Filter Set
open scoped BigOperators Topology

namespace Papers.arxiv_1707_00123

section MultiCellRateMax

variable {ι : Type*} {κ : ι → Type*}
  [Fintype ι] [Nonempty ι] [DecidableEq ι]
  [∀ i, Fintype (κ i)] [∀ i, Nonempty (κ i)]

/-! ### Per-BS Rate-Maximization Subproblems (21) and (22) -/

/-- Feasibility predicate for BS `i`'s nonconvex rate-maximization subproblem Problem (21)
(`\label{ratemax1_2_2}`, Section V-A, lines 652–674) given the allocations `(m, p, r)` of all
other BSs `k ≠ i`. -/
structure IsFeasibleBSRateSubproblem (net : MultiCellNetwork κ)
    (m p r : ∀ s, κ s → ℝ) (i : ι) (m_i p_i : κ i → ℝ) : Prop where
  /-- Nonnegative time fractions `m_{ij} ≥ 0`. -/
  m_nonneg : ∀ j, 0 ≤ m_i j
  /-- Nonnegative power spectral densities `p_{ij} ≥ 0`. -/
  p_nonneg : ∀ j, 0 ≤ p_i j
  /-- Minimal rate demands `D_{ij} ≤ B m_{ij} log₂(1 + p_{ij} \bar g_{ij})`. -/
  demand_le : ∀ j, net.rateDemand i j ≤
    net.bandwidth * m_i j *
      (Real.log (1 + p_i j * effectiveGain net m p i j) / Real.log 2)
  /-- Cross-cell interference protection constraints on all other cells `k ≠ i`. -/
  other_rate_le : ∀ k, k ≠ i → ∀ l : κ k,
    r k l ≤ net.bandwidth * m k l *
      (Real.log (1 + p k l * net.gain k ⟨k, l⟩ /
        (exclInterferenceNoise net m p k l i +
          (∑ j : κ i, m_i j * p_i j) * net.gain i ⟨k, l⟩)) / Real.log 2)
  /-- Maximal BS average transmit power constraint `∑_j m_{ij} p_{ij} ≤ P_i^{\max}`. -/
  power_le : ∑ j : κ i, m_i j * p_i j ≤ net.pMax i
  /-- Total time-division limit `∑_j m_{ij} ≤ 1`. -/
  time_le : ∑ j : κ i, m_i j ≤ 1

/-- In any feasible allocation of Problem (21), every user `j ∈ κ i` has strictly positive time
share `0 < m_{ij}` because `D_{ij} > 0`. -/
theorem IsFeasibleBSRateSubproblem.m_pos {net : MultiCellNetwork κ}
    {m p r : ∀ s, κ s → ℝ} {i : ι} {m_i p_i : κ i → ℝ}
    (h : IsFeasibleBSRateSubproblem net m p r i m_i p_i) (j : κ i) :
    0 < m_i j := by
  by_contra hm
  have hm0 : m_i j = 0 := le_antisymm (not_lt.mp hm) (h.m_nonneg j)
  have hdem := h.demand_le j
  rw [hm0] at hdem
  simp only [mul_zero, zero_mul] at hdem
  linarith [net.rateDemand_pos i j]

/-- Feasibility predicate for BS `i`'s convex perspective subproblem Problem (22)
(`\label{ratemax1_2_3}`, Section V-A, lines 678–696). -/
structure IsFeasibleBSRatePerspSubproblem (net : MultiCellNetwork κ)
    (m p r : ∀ s, κ s → ℝ) (i : ι) (m_i pBar_i : κ i → ℝ) : Prop where
  /-- Nonnegative time fractions `m_{ij} ≥ 0`. -/
  m_nonneg : ∀ j, 0 ≤ m_i j
  /-- Nonnegative average user powers `\bar p_{ij} ≥ 0`. -/
  pBar_nonneg : ∀ j, 0 ≤ pBar_i j
  /-- Minimal rate demands `D_{ij} ≤ B m_{ij} log₂(1 + \bar p_{ij} \bar g_{ij} / m_{ij})`. -/
  demand_le : ∀ j, net.rateDemand i j ≤
    net.bandwidth * m_i j *
      (Real.log (1 + pBar_i j * effectiveGain net m p i j / m_i j) / Real.log 2)
  /-- Effective maximal average power bound `∑_j \bar p_{ij} ≤ \bar P_i^{\max}`. -/
  power_le : ∑ j : κ i, pBar_i j ≤ effectivePMax net m p r i
  /-- Total time-division limit `∑_j m_{ij} ≤ 1`. -/
  time_le : ∑ j : κ i, m_i j ≤ 1

/-- In any feasible allocation of Problem (22), every user `j ∈ κ i` has strictly positive time
share `0 < m_{ij}` because `D_{ij} > 0`. -/
theorem IsFeasibleBSRatePerspSubproblem.m_pos {net : MultiCellNetwork κ}
    {m p r : ∀ s, κ s → ℝ} {i : ι} {m_i pBar_i : κ i → ℝ}
    (h : IsFeasibleBSRatePerspSubproblem net m p r i m_i pBar_i) (j : κ i) :
    0 < m_i j := by
  by_contra hm
  have hm0 : m_i j = 0 := le_antisymm (not_lt.mp hm) (h.m_nonneg j)
  have hdem := h.demand_le j
  rw [hm0] at hdem
  simp only [mul_zero, zero_mul] at hdem
  linarith [net.rateDemand_pos i j]

/-- Equivalence of the cross-cell interference constraint `(21c)` and the effective power cap
`∑_j \bar p_{ij} ≤ \bar P_i^{\max}` when `(m, p, r)` is feasible for Problem (3). -/
private lemma other_rate_le_iff_power_le_effectivePMax (net : MultiCellNetwork κ)
    {m p r : ∀ s, κ s → ℝ} (hfeas : IsFeasibleMultiCell net m p r)
    (i : ι) (q_i : ℝ) (hq_nn : 0 ≤ q_i) :
    (q_i ≤ net.pMax i ∧ ∀ k, k ≠ i → ∀ l : κ k,
      r k l ≤ net.bandwidth * m k l *
        (Real.log (1 + p k l * net.gain k ⟨k, l⟩ /
          (exclInterferenceNoise net m p k l i + q_i * net.gain i ⟨k, l⟩)) / Real.log 2)) ↔
      q_i ≤ effectivePMax net m p r i := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hE_pos : ∀ k, k ≠ i → ∀ l : κ k, 0 < exclInterferenceNoise net m p k l i := by
    intro k _ l
    rw [exclInterferenceNoise_def]
    have hsum : 0 ≤ ∑ s ∈ (Finset.univ.erase k).erase i,
        ∑ t : κ s, m s t * p s t * net.gain s ⟨k, l⟩ :=
      Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun t _ ↦
        mul_nonneg (mul_nonneg (hfeas.m_nonneg s t) (hfeas.p_nonneg s t))
          (net.crossGain_nonneg s k l)
    linarith [net.noise_pos]
  have hcross_eq : ∀ k, k ≠ i → ∀ l : κ k, 0 < net.gain i ⟨k, l⟩ →
      (r k l ≤ net.bandwidth * m k l *
        (Real.log (1 + p k l * net.gain k ⟨k, l⟩ /
          (exclInterferenceNoise net m p k l i + q_i * net.gain i ⟨k, l⟩)) / Real.log 2) ↔
        q_i ≤ crossPowerCap net m p r k l i) := by
    intro k hki l hgil
    have hBm : 0 < net.bandwidth * m k l := mul_pos net.bandwidth_pos (hfeas.m_pos k l)
    have hden_pos : 0 < exclInterferenceNoise net m p k l i + q_i * net.gain i ⟨k, l⟩ := by
      have h1 := hE_pos k hki l
      have h2 := mul_nonneg hq_nn hgil.le
      linarith
    have hr_pos : 0 < r k l := (net.rateDemand_pos k l).trans_le (hfeas.demand_le k l)
    have hexp_gt1 : 1 < Real.exp (Real.log 2 * r k l / (net.bandwidth * m k l)) :=
      Real.one_lt_exp_iff.mpr (div_pos (mul_pos hlog2 hr_pos) hBm)
    have hexp_sub_pos : 0 < Real.exp (Real.log 2 * r k l / (net.bandwidth * m k l)) - 1 :=
      sub_pos.mpr hexp_gt1
    have h1 :
        r k l ≤ net.bandwidth * m k l *
          (Real.log (1 + p k l * net.gain k ⟨k, l⟩ /
            (exclInterferenceNoise net m p k l i + q_i * net.gain i ⟨k, l⟩)) / Real.log 2) ↔
        Real.log 2 * r k l / (net.bandwidth * m k l) ≤
          Real.log (1 + p k l * net.gain k ⟨k, l⟩ /
            (exclInterferenceNoise net m p k l i + q_i * net.gain i ⟨k, l⟩)) := by
      rw [div_le_iff₀ hBm]
      constructor
      · intro h
        have hmul := mul_le_mul_of_nonneg_left h hlog2.le
        have hident : Real.log 2 * (net.bandwidth * m k l *
            (Real.log (1 + p k l * net.gain k ⟨k, l⟩ /
              (exclInterferenceNoise net m p k l i + q_i * net.gain i ⟨k, l⟩)) /
              Real.log 2)) =
            Real.log (1 + p k l * net.gain k ⟨k, l⟩ /
              (exclInterferenceNoise net m p k l i + q_i * net.gain i ⟨k, l⟩)) *
              (net.bandwidth * m k l) := by
          field_simp [hlog2.ne']
        linarith
      · intro h
        have hmul := mul_le_mul_of_nonneg_right h (inv_pos.mpr hlog2).le
        have hident : Real.log 2 * r k l * (Real.log 2)⁻¹ = r k l := by
          field_simp [hlog2.ne']
        have hident2 :
            Real.log (1 + p k l * net.gain k ⟨k, l⟩ /
              (exclInterferenceNoise net m p k l i + q_i * net.gain i ⟨k, l⟩)) *
              (net.bandwidth * m k l) * (Real.log 2)⁻¹ =
            net.bandwidth * m k l *
              (Real.log (1 + p k l * net.gain k ⟨k, l⟩ /
                (exclInterferenceNoise net m p k l i + q_i * net.gain i ⟨k, l⟩)) /
                Real.log 2) := by ring
        linarith
    have hlog_arg_pos :
        0 < 1 + p k l * net.gain k ⟨k, l⟩ /
          (exclInterferenceNoise net m p k l i + q_i * net.gain i ⟨k, l⟩) := by
      have hnum_nn := mul_nonneg (hfeas.p_nonneg k l) (net.directGain_pos k l).le
      linarith [div_nonneg hnum_nn hden_pos.le]
    have h2 :
        Real.log 2 * r k l / (net.bandwidth * m k l) ≤
          Real.log (1 + p k l * net.gain k ⟨k, l⟩ /
            (exclInterferenceNoise net m p k l i + q_i * net.gain i ⟨k, l⟩)) ↔
        Real.exp (Real.log 2 * r k l / (net.bandwidth * m k l)) - 1 ≤
          p k l * net.gain k ⟨k, l⟩ /
            (exclInterferenceNoise net m p k l i + q_i * net.gain i ⟨k, l⟩) := by
      rw [← Real.exp_le_exp, Real.exp_log hlog_arg_pos]
      constructor <;> intro h <;> linarith
    have h3 :
        Real.exp (Real.log 2 * r k l / (net.bandwidth * m k l)) - 1 ≤
          p k l * net.gain k ⟨k, l⟩ /
            (exclInterferenceNoise net m p k l i + q_i * net.gain i ⟨k, l⟩) ↔
        q_i ≤ crossPowerCap net m p r k l i := by
      rw [le_div_iff₀ hden_pos, crossPowerCap_def]
      constructor
      · intro h
        have hmul := mul_le_mul_of_nonneg_right h
          (inv_pos.mpr (mul_pos hgil hexp_sub_pos)).le
        have hident :
            (Real.exp (Real.log 2 * r k l / (net.bandwidth * m k l)) - 1) *
              (exclInterferenceNoise net m p k l i + q_i * net.gain i ⟨k, l⟩) *
              (net.gain i ⟨k, l⟩ *
                (Real.exp (Real.log 2 * r k l / (net.bandwidth * m k l)) - 1))⁻¹ =
            exclInterferenceNoise net m p k l i / net.gain i ⟨k, l⟩ + q_i := by
          field_simp [hgil.ne', hexp_sub_pos.ne']
        have hident2 :
            p k l * net.gain k ⟨k, l⟩ *
              (net.gain i ⟨k, l⟩ *
                (Real.exp (Real.log 2 * r k l / (net.bandwidth * m k l)) - 1))⁻¹ =
            p k l * net.gain k ⟨k, l⟩ /
              (net.gain i ⟨k, l⟩ *
                (Real.exp (Real.log 2 * r k l / (net.bandwidth * m k l)) - 1)) := by
          ring
        linarith
      · intro h
        have h1' : exclInterferenceNoise net m p k l i / net.gain i ⟨k, l⟩ + q_i ≤
            p k l * net.gain k ⟨k, l⟩ /
              (net.gain i ⟨k, l⟩ *
                (Real.exp (Real.log 2 * r k l / (net.bandwidth * m k l)) - 1)) := by
          linarith
        have hmul := mul_le_mul_of_nonneg_right h1' (mul_pos hgil hexp_sub_pos).le
        have hident :
            (exclInterferenceNoise net m p k l i / net.gain i ⟨k, l⟩ + q_i) *
              (net.gain i ⟨k, l⟩ *
                (Real.exp (Real.log 2 * r k l / (net.bandwidth * m k l)) - 1)) =
            (Real.exp (Real.log 2 * r k l / (net.bandwidth * m k l)) - 1) *
              (exclInterferenceNoise net m p k l i + q_i * net.gain i ⟨k, l⟩) := by
          field_simp [hgil.ne']
        have hident2 :
            p k l * net.gain k ⟨k, l⟩ /
              (net.gain i ⟨k, l⟩ *
                (Real.exp (Real.log 2 * r k l / (net.bandwidth * m k l)) - 1)) *
              (net.gain i ⟨k, l⟩ *
                (Real.exp (Real.log 2 * r k l / (net.bandwidth * m k l)) - 1)) =
            p k l * net.gain k ⟨k, l⟩ := by
          field_simp [hgil.ne', hexp_sub_pos.ne']
        linarith
    exact h1.trans (h2.trans h3)
  have hzero_hold : ∀ k, k ≠ i → ∀ l : κ k, net.gain i ⟨k, l⟩ ≤ 0 →
      r k l ≤ net.bandwidth * m k l *
        (Real.log (1 + p k l * net.gain k ⟨k, l⟩ /
          (exclInterferenceNoise net m p k l i + q_i * net.gain i ⟨k, l⟩)) / Real.log 2) := by
    intro k hki l hgil_le
    have hgil0 : net.gain i ⟨k, l⟩ = 0 :=
      le_antisymm hgil_le (net.crossGain_nonneg i k l)
    have hI_eq : interferenceNoise net m p k l = exclInterferenceNoise net m p k l i := by
      rw [interferenceNoise_eq_excl_add net m p hki.symm l, hgil0, mul_zero, add_zero]
    rw [hgil0, mul_zero, add_zero, ← hI_eq, ← sinr_def, ← cellRate_def, ← hfeas.rate_eq k l]
  rw [effectivePMax_def]
  dsimp only
  split_ifs with hne
  · constructor
    · rintro ⟨hq_pMax, hother⟩
      refine le_min hq_pMax ?_
      rw [Finset.le_inf'_iff]
      intro x hx
      rcases Finset.mem_biUnion.mp hx with ⟨k, hk, hxl⟩
      rcases Finset.mem_image.mp hxl with ⟨l, hl, rfl⟩
      have hki : k ≠ i := (Finset.mem_erase.mp hk).1
      have hgil : 0 < net.gain i ⟨k, l⟩ := (Finset.mem_filter.mp hl).2
      exact (hcross_eq k hki l hgil).mp (hother k hki l)
    · intro hle
      have hq_pMax : q_i ≤ net.pMax i := hle.trans (min_le_left _ _)
      refine ⟨hq_pMax, fun k hki l ↦ ?_⟩
      by_cases hgil : 0 < net.gain i ⟨k, l⟩
      · refine (hcross_eq k hki l hgil).mpr ?_
        refine (hle.trans (min_le_right _ _)).trans ?_
        have hmem : crossPowerCap net m p r k l i ∈
            (Finset.univ.erase i).biUnion fun k ↦
              (Finset.univ.filter fun l : κ k ↦ 0 < net.gain i ⟨k, l⟩).image fun l ↦
                crossPowerCap net m p r k l i := by
          refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩, ?_⟩
          exact Finset.mem_image.mpr ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ l, hgil⟩, rfl⟩
        exact Finset.inf'_le id hmem
      · exact hzero_hold k hki l (not_lt.mp hgil)
  · constructor
    · intro h
      exact h.1
    · intro hq_pMax
      refine ⟨hq_pMax, fun k hki l ↦ ?_⟩
      have hgil_le : net.gain i ⟨k, l⟩ ≤ 0 := by
        by_contra hlt
        have hgil := not_le.mp hlt
        apply hne
        refine ⟨crossPowerCap net m p r k l i, Finset.mem_biUnion.mpr ⟨k,
          Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩, ?_⟩⟩
        exact Finset.mem_image.mpr ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ l, hgil⟩, rfl⟩
      exact hzero_hold k hki l hgil_le

/-- Forward bridge from Problem (21) to Problem (22) under `\bar p_{ij} = m_{ij} p_{ij}`. -/
theorem bsSubproblem_to_persp (net : MultiCellNetwork κ)
    {m p r : ∀ s, κ s → ℝ} (hfeas : IsFeasibleMultiCell net m p r)
    {i : ι} {m_i p_i : κ i → ℝ} (hsub : IsFeasibleBSRateSubproblem net m p r i m_i p_i) :
    IsFeasibleBSRatePerspSubproblem net m p r i m_i (fun j ↦ m_i j * p_i j) := by
  refine
    { m_nonneg := hsub.m_nonneg
      pBar_nonneg := fun j ↦ mul_nonneg (hsub.m_nonneg j) (hsub.p_nonneg j)
      demand_le := fun j ↦ ?_
      power_le := ?_
      time_le := hsub.time_le }
  · have hm_pos := hsub.m_pos j
    have hdem := hsub.demand_le j
    have hmul : (m_i j * p_i j) * effectiveGain net m p i j / m_i j =
        p_i j * effectiveGain net m p i j := by
      field_simp [hm_pos.ne']
    rwa [hmul]
  · have hq_nn : 0 ≤ ∑ j : κ i, m_i j * p_i j :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (hsub.m_nonneg j) (hsub.p_nonneg j)
    exact (other_rate_le_iff_power_le_effectivePMax net hfeas i _ hq_nn).mp
      ⟨hsub.power_le, hsub.other_rate_le⟩

/-- Inverse bridge from Problem (22) back to Problem (21) under `p_{ij} = \bar p_{ij} / m_{ij}`. -/
theorem bsPersp_to_subproblem (net : MultiCellNetwork κ)
    {m p r : ∀ s, κ s → ℝ} (hfeas : IsFeasibleMultiCell net m p r)
    {i : ι} {m_i pBar_i : κ i → ℝ}
    (hpersp : IsFeasibleBSRatePerspSubproblem net m p r i m_i pBar_i) :
    let p_i : κ i → ℝ := fun j ↦ pBar_i j / m_i j
    IsFeasibleBSRateSubproblem net m p r i m_i p_i ∧
      (∀ j, m_i j * p_i j = pBar_i j) := by
  intro p_i
  have hm_pos := hpersp.m_pos
  have hmul : ∀ j, m_i j * p_i j = pBar_i j := fun j ↦ mul_div_cancel₀ _ (hm_pos j).ne'
  have hq_nn : 0 ≤ ∑ j : κ i, m_i j * p_i j := by
    simp_rw [hmul]
    exact Finset.sum_nonneg fun j _ ↦ hpersp.pBar_nonneg j
  have hiff := (other_rate_le_iff_power_le_effectivePMax net hfeas i _ hq_nn).mpr (by
    simp_rw [hmul]
    exact hpersp.power_le)
  refine ⟨?_, hmul⟩
  refine
    { m_nonneg := hpersp.m_nonneg
      p_nonneg := fun j ↦ div_nonneg (hpersp.pBar_nonneg j) (hm_pos j).le
      demand_le := fun j ↦ ?_
      other_rate_le := hiff.2
      power_le := hiff.1
      time_le := hpersp.time_le }
  have hdem := hpersp.demand_le j
  have heq : p_i j * effectiveGain net m p i j = pBar_i j * effectiveGain net m p i j / m_i j := by
    dsimp only [p_i]
    ring
  rwa [heq]

/-- Effective single-cell network instance (`SingleCellNetwork (κ i)`) representing BS `i`'s
perspective rate-maximization subproblem Problem (22) (`\label{ratemax1_2_3}`). -/
noncomputable def bsRateNetwork (net : MultiCellNetwork κ)
    {m p r : ∀ s, κ s → ℝ} (hfeas : IsFeasibleMultiCell net m p r) (i : ι) :
    SingleCellNetwork (κ i) where
  bandwidth := net.bandwidth
  noise := 1
  gain j := effectiveGain net m p i j
  rateDemand j := net.rateDemand i j
  pMax := effectivePMax net m p r i
  bandwidth_pos := net.bandwidth_pos
  noise_pos := zero_lt_one
  gain_pos j := effectiveGain_pos net hfeas.m_nonneg hfeas.p_nonneg i j
  rateDemand_pos j := net.rateDemand_pos i j
  pMax_pos := effectivePMax_pos_of_feasible net hfeas i

/-- Exact equivalence between Problem (22) (`IsFeasibleBSRatePerspSubproblem`) and the canonical
single-cell perspective problem `IsFeasibleSingleCellPersp (bsRateNetwork net hfeas i)`. -/
theorem bsPersp_iff_singleCellPersp (net : MultiCellNetwork κ)
    {m p r : ∀ s, κ s → ℝ} (hfeas : IsFeasibleMultiCell net m p r) (i : ι)
    (m_i pBar_i : κ i → ℝ) :
    IsFeasibleBSRatePerspSubproblem net m p r i m_i pBar_i ↔
      IsFeasibleSingleCellPersp (bsRateNetwork net hfeas i) m_i pBar_i := by
  have hrate_eq : ∀ j,
      net.bandwidth * m_i j *
        (Real.log (1 + pBar_i j * effectiveGain net m p i j / m_i j) / Real.log 2) =
      singleCellPerspRate (bsRateNetwork net hfeas i) m_i pBar_i j := by
    intro j
    rw [singleCellPerspRate_def]
    dsimp only [bsRateNetwork]
    congr 3
    ring
  constructor
  · intro h
    refine
      { m_nonneg := h.m_nonneg
        pBar_nonneg := h.pBar_nonneg
        demand_le := fun j ↦ (hrate_eq j) ▸ h.demand_le j
        time_le := h.time_le
        power_le := h.power_le }
  · intro h
    refine
      { m_nonneg := h.m_nonneg
        pBar_nonneg := h.pBar_nonneg
        demand_le := fun j ↦ (hrate_eq j).symm ▸ h.demand_le j
        power_le := h.power_le
        time_le := h.time_le }

/-- Exact equality between BS `i`'s multi-cell rate expression and `singleCellPerspRate` on
`bsRateNetwork net hfeas i`. -/
theorem bsPersp_rate_eq_singleCellPerspRate (net : MultiCellNetwork κ)
    {m p r : ∀ s, κ s → ℝ} (hfeas : IsFeasibleMultiCell net m p r) (i : ι)
    (m_i pBar_i : κ i → ℝ) (j : κ i) :
    net.bandwidth * m_i j *
        (Real.log (1 + pBar_i j * effectiveGain net m p i j / m_i j) / Real.log 2) =
      singleCellPerspRate (bsRateNetwork net hfeas i) m_i pBar_i j := by
  rw [singleCellPerspRate_def]
  dsimp only [bsRateNetwork]
  congr 3
  ring

/-- Current cell `i` allocation `(m_i, j ↦ m_{ij} p_{ij})` is feasible for `bsRateNetwork`. -/
theorem current_feasible_bsRateNetwork (net : MultiCellNetwork κ)
    {m p r : ∀ s, κ s → ℝ} (hfeas : IsFeasibleMultiCell net m p r) (i : ι) :
    IsFeasibleSingleCellPersp (bsRateNetwork net hfeas i) (m i) (fun j ↦ m i j * p i j) := by
  rw [← bsPersp_iff_singleCellPersp]
  refine bsSubproblem_to_persp net hfeas ?_
  refine
    { m_nonneg := hfeas.m_nonneg i
      p_nonneg := hfeas.p_nonneg i
      demand_le := fun j ↦ ?_
      other_rate_le := fun k hki l ↦ ?_
      power_le := hfeas.power_le i
      time_le := hfeas.time_le i }
  · have hdem := hfeas.demand_le i j
    rw [hfeas.rate_eq i j, cellRate_def, sinr_def] at hdem
    have hassoc : p i j * effectiveGain net m p i j =
        p i j * net.gain i ⟨i, j⟩ / interferenceNoise net m p i j := by
      rw [effectiveGain_def]
      ring
    rwa [hassoc]
  · rw [hfeas.rate_eq k l, cellRate_def, sinr_def,
      interferenceNoise_eq_excl_add net m p hki.symm l]

/-! ### Theorem 5: Optimal Conditions for Multi-Cell Sum Rate Maximization -/

/-- **Theorem 5** (`\label{theoremmulticellrate}`, Section V-A, lines 706–714):
1. For any globally optimal solution `(m^*, p^*, r^*)` of the multi-cell sum-rate maximization
   Problem (3), every BS transmits with full time resources `∑_{j ∈ κ i} m_{ij}^* = 1`.
2. For each BS `i` fixing all other BSs' feasible allocations `(m_{-i}, p_{-i}, r_{-i})`, if `j₀`
   has the strictly largest effective channel gain `\bar g_{ij₀} > \bar g_{ij}` (`j ≠ j₀`), then
   the per-BS subproblem Problem (21) / Problem (22) attains its global maximum at a full-time,
   full-effective-power solution `(m_i^*, p_i^*)` that sets every user `j ≠ j₀` to its minimal
   rate demand `D_{ij}` and allocates all excess effective power to `j₀`. -/
theorem theorem5_multicell_rate_optimality (net : MultiCellNetwork κ) :
    (∀ mStar pStar rStar, IsFeasibleMultiCell net mStar pStar rStar →
      (∀ m p r, IsFeasibleMultiCell net m p r → sumRate net m p ≤ sumRate net mStar pStar) →
      ∀ i, ∑ j : κ i, mStar i j = 1) ∧
    (∀ m p r : ∀ s, κ s → ℝ, IsFeasibleMultiCell net m p r →
      ∀ i : ι, ∀ j₀ : κ i,
      (∀ j, j ≠ j₀ → effectiveGain net m p i j < effectiveGain net m p i j₀) →
      ∃ m_i p_i : κ i → ℝ,
        IsFeasibleBSRateSubproblem net m p r i m_i p_i ∧
        (∑ j : κ i, m_i j = 1) ∧
        (∑ j : κ i, m_i j * p_i j = effectivePMax net m p r i) ∧
        (∀ j, j ≠ j₀ →
          net.bandwidth * m_i j *
            (Real.log (1 + p_i j * effectiveGain net m p i j) / Real.log 2) =
            net.rateDemand i j) ∧
        (∀ m_i' p_i', IsFeasibleBSRateSubproblem net m p r i m_i' p_i' →
          ∑ j : κ i, net.bandwidth * m_i' j *
            (Real.log (1 + p_i' j * effectiveGain net m p i j) / Real.log 2) ≤
          ∑ j : κ i, net.bandwidth * m_i j *
            (Real.log (1 + p_i j * effectiveGain net m p i j) / Real.log 2))) := by
  constructor
  · intro mStar pStar rStar hfeas hopt i₀
    by_contra hsum_ne
    have hsum_lt : ∑ j : κ i₀, mStar i₀ j < 1 := lt_of_le_of_ne (hfeas.time_le i₀) hsum_ne
    have hsum_pos : 0 < ∑ j : κ i₀, mStar i₀ j :=
      Finset.sum_pos (fun j _ ↦ hfeas.m_pos i₀ j) Finset.univ_nonempty
    let alpha : ℝ := 1 / ∑ j : κ i₀, mStar i₀ j
    have halpha_gt1 : 1 < alpha := (one_lt_div hsum_pos).mpr hsum_lt
    have halpha_pos : 0 < alpha := zero_lt_one.trans halpha_gt1
    let mNew : ∀ i, κ i → ℝ := fun i j ↦
      if h : i = i₀ then alpha * mStar i₀ (h ▸ j) else mStar i j
    let pNew : ∀ i, κ i → ℝ := fun i j ↦
      if h : i = i₀ then pStar i₀ (h ▸ j) / alpha else pStar i j
    let rNew : ∀ i, κ i → ℝ := fun i j ↦ cellRate net mNew pNew i j
    have hm_other : ∀ k, k ≠ i₀ → mNew k = mStar k := by
      intro k hk
      ext l
      simp [mNew, hk]
    have hp_other : ∀ k, k ≠ i₀ → pNew k = pStar k := by
      intro k hk
      ext l
      simp [pNew, hk]
    have hprod_eq : ∀ i j, mNew i j * pNew i j = mStar i j * pStar i j := by
      intro i j
      dsimp only [mNew, pNew]
      split_ifs with h
      · subst h
        field_simp [halpha_pos.ne']
      · rfl
    have hI_eq : ∀ i j, interferenceNoise net mNew pNew i j =
        interferenceNoise net mStar pStar i j := by
      intro i j
      rw [interferenceNoise_def, interferenceNoise_def]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      rw [hprod_eq k l]
    have hrate_i₀_lt : ∀ j : κ i₀,
        cellRate net mStar pStar i₀ j < cellRate net mNew pNew i₀ j := by
      intro j
      rw [cellRate_def, cellRate_def, sinr_def, sinr_def, hI_eq i₀ j]
      simp only [mNew, pNew, ↓reduceDIte]
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hc_pos : 0 < pStar i₀ j * net.gain i₀ ⟨i₀, j⟩ /
          interferenceNoise net mStar pStar i₀ j := by
        refine div_pos (mul_pos (hfeas.p_pos i₀ j) (net.directGain_pos i₀ j))
          (interferenceNoise_pos net hfeas.m_nonneg hfeas.p_nonneg i₀ j)
      have hm1_pos : 0 < mStar i₀ j := hfeas.m_pos i₀ j
      have hm_lt : mStar i₀ j < alpha * mStar i₀ j := by nlinarith
      have hc_m : 0 < (pStar i₀ j * net.gain i₀ ⟨i₀, j⟩ /
          interferenceNoise net mStar pStar i₀ j) * mStar i₀ j :=
        mul_pos hc_pos hm1_pos
      have hmono := perspLog_strictMono_left hc_m hm1_pos hm_lt
      have hdiv_self :
          (pStar i₀ j * net.gain i₀ ⟨i₀, j⟩ / interferenceNoise net mStar pStar i₀ j) *
            mStar i₀ j / mStar i₀ j =
          pStar i₀ j * net.gain i₀ ⟨i₀, j⟩ / interferenceNoise net mStar pStar i₀ j := by
        field_simp [hm1_pos.ne']
      have hdiv_new :
          (pStar i₀ j * net.gain i₀ ⟨i₀, j⟩ / interferenceNoise net mStar pStar i₀ j) *
            mStar i₀ j / (alpha * mStar i₀ j) =
          pStar i₀ j / alpha * net.gain i₀ ⟨i₀, j⟩ / interferenceNoise net mStar pStar i₀ j := by
        field_simp [hm1_pos.ne', halpha_pos.ne']
      rw [hdiv_self, hdiv_new] at hmono
      have hfactor : 0 < net.bandwidth / Real.log 2 := div_pos net.bandwidth_pos hlog2
      have hmul := mul_lt_mul_of_pos_left hmono hfactor
      have heq_lhs : net.bandwidth * mStar i₀ j *
          (Real.log (1 + pStar i₀ j * net.gain i₀ ⟨i₀, j⟩ /
            interferenceNoise net mStar pStar i₀ j) / Real.log 2) =
          net.bandwidth / Real.log 2 *
            (mStar i₀ j * Real.log (1 + pStar i₀ j * net.gain i₀ ⟨i₀, j⟩ /
              interferenceNoise net mStar pStar i₀ j)) := by ring
      have heq_rhs : net.bandwidth * (alpha * mStar i₀ j) *
          (Real.log (1 + pStar i₀ j / alpha * net.gain i₀ ⟨i₀, j⟩ /
            interferenceNoise net mStar pStar i₀ j) / Real.log 2) =
          net.bandwidth / Real.log 2 *
            (alpha * mStar i₀ j * Real.log (1 + pStar i₀ j / alpha * net.gain i₀ ⟨i₀, j⟩ /
              interferenceNoise net mStar pStar i₀ j)) := by ring
      rw [heq_lhs, heq_rhs]
      exact hmul
    have hrate_other_eq : ∀ k, k ≠ i₀ → ∀ l : κ k,
        cellRate net mNew pNew k l = cellRate net mStar pStar k l := by
      intro k hk l
      have hm_eq : mNew k l = mStar k l := congr_fun (hm_other k hk) l
      have hp_eq : pNew k l = pStar k l := congr_fun (hp_other k hk) l
      rw [cellRate_def, cellRate_def, sinr_def, sinr_def, hm_eq, hp_eq, hI_eq k l]
    have hdem_new : ∀ i j, net.rateDemand i j ≤ rNew i j := by
      intro i j
      dsimp only [rNew]
      by_cases hi : i = i₀
      · subst hi
        exact (hfeas.demand_le i j).trans ((hfeas.rate_eq i j).le.trans (hrate_i₀_lt j).le)
      · rw [hrate_other_eq i hi j, ← hfeas.rate_eq i j]
        exact hfeas.demand_le i j
    have htime_i₀ : ∑ j : κ i₀, mNew i₀ j = 1 := by
      simp only [mNew, ↓reduceDIte, ← Finset.mul_sum, alpha]
      exact one_div_mul_cancel hsum_pos.ne'
    have hfeas_new : IsFeasibleMultiCell net mNew pNew rNew :=
      { m_nonneg := fun i j ↦ by
          dsimp only [mNew]
          split_ifs with h
          · subst h
            exact mul_nonneg halpha_pos.le (hfeas.m_nonneg i j)
          · exact hfeas.m_nonneg i j
        p_nonneg := fun i j ↦ by
          dsimp only [pNew]
          split_ifs with h
          · subst h
            exact div_nonneg (hfeas.p_nonneg i j) halpha_pos.le
          · exact hfeas.p_nonneg i j
        r_nonneg := fun i j ↦ (net.rateDemand_pos i j).le.trans (hdem_new i j)
        rate_eq := fun _ _ ↦ rfl
        power_le := fun i ↦ by
          simp_rw [hprod_eq i]
          exact hfeas.power_le i
        time_le := fun i ↦ by
          by_cases hi : i = i₀
          · subst hi
            exact htime_i₀.le
          · simp_rw [congr_fun (hm_other i hi)]
            exact hfeas.time_le i
        demand_le := hdem_new }
    have hsum_rate_lt : sumRate net mStar pStar < sumRate net mNew pNew := by
      rw [sumRate_def, sumRate_def]
      refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
      · by_cases hi : i = i₀
        · subst hi
          exact Finset.sum_le_sum fun j _ ↦ (hrate_i₀_lt j).le
        · exact Finset.sum_le_sum fun j _ ↦ (hrate_other_eq i hi j).ge
      · exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦ hrate_i₀_lt j
    linarith [hopt mNew pNew rNew hfeas_new]
  · intro m p r hfeas i j₀ hbest
    let sc := bsRateNetwork net hfeas i
    have hsc_feas : ∃ m_i pBar_i, IsFeasibleSingleCellPersp sc m_i pBar_i :=
      ⟨m i, fun j ↦ m i j * p i j, current_feasible_bsRateNetwork net hfeas i⟩
    have hbest_sc : ∀ j, j ≠ j₀ → sc.gain j < sc.gain j₀ := hbest
    obtain ⟨mStar, pBarStar, hfeas_sc, hsum_m, hsum_p, hrate_other, hmax⟩ :=
      exists_rmOpt_singleCell sc ((isFeasibleSingleCellPersp_iff sc).mp hsc_feas) j₀ hbest_sc
    have hpersp : IsFeasibleBSRatePerspSubproblem net m p r i mStar pBarStar :=
      (bsPersp_iff_singleCellPersp net hfeas i mStar pBarStar).mpr hfeas_sc
    obtain ⟨hsub, hmul⟩ := bsPersp_to_subproblem net hfeas hpersp
    let pStar : κ i → ℝ := fun j ↦ pBarStar j / mStar j
    refine ⟨mStar, pStar, hsub, hsum_m, ?_, fun j hj ↦ ?_, ?_⟩
    · have hmul' : ∀ j, mStar j * pStar j = pBarStar j := fun j ↦ hmul j
      simp_rw [hmul']
      exact hsum_p
    · have heq_arg : pStar j * effectiveGain net m p i j =
          pBarStar j * effectiveGain net m p i j / mStar j := by
        dsimp only [pStar]
        ring
      rw [heq_arg, bsPersp_rate_eq_singleCellPerspRate net hfeas i mStar pBarStar j]
      exact hrate_other j hj
    · intro m_i' p_i' hsub'
      have hpersp' := bsSubproblem_to_persp net hfeas hsub'
      have hsc' := (bsPersp_iff_singleCellPersp net hfeas i _ _).mp hpersp'
      have hmax' := hmax _ _ hsc'
      have hlhs :
          ∑ j : κ i, net.bandwidth * m_i' j *
            (Real.log (1 + p_i' j * effectiveGain net m p i j) / Real.log 2) =
          ∑ j : κ i, singleCellPerspRate sc m_i' (fun k ↦ m_i' k * p_i' k) j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hm' := hsub'.m_pos j
        have heq_arg : p_i' j * effectiveGain net m p i j =
            (m_i' j * p_i' j) * effectiveGain net m p i j / m_i' j := by
          field_simp [hm'.ne']
        rw [heq_arg]
        exact bsPersp_rate_eq_singleCellPerspRate net hfeas i m_i' (fun k ↦ m_i' k * p_i' k) j
      have hrhs :
          ∑ j : κ i, net.bandwidth * mStar j *
            (Real.log (1 + pStar j * effectiveGain net m p i j) / Real.log 2) =
          ∑ j : κ i, singleCellPerspRate sc mStar pBarStar j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have heq_arg : pStar j * effectiveGain net m p i j =
            pBarStar j * effectiveGain net m p i j / mStar j := by
          dsimp only [pStar]
          ring
        rw [heq_arg]
        exact bsPersp_rate_eq_singleCellPerspRate net hfeas i mStar pBarStar j
      rw [hlhs, hrhs]
      exact hmax'

/-! ### Algorithm 2 (`DTAPC-RM`): Existence of Optimal Solver, Updates, and Theorem 6 -/

/-- State bundle `(m, p, r)` representing a multi-cell allocation in Algorithm 2 (`DTAPC-RM`). -/
structure AllocationState {ι : Type*} (κ : ι → Type*) where
  /-- Time-division resource allocation `m_{ij}`. -/
  m : ∀ i, κ i → ℝ
  /-- Power spectral densities `p_{ij}`. -/
  p : ∀ i, κ i → ℝ
  /-- Achievable user rates `r_{ij}`. -/
  r : ∀ i, κ i → ℝ

/-- Feasibility predicate for an `AllocationState` in Problem (3). -/
def AllocationState.IsFeasible (net : MultiCellNetwork κ) (s : AllocationState κ) : Prop :=
  IsFeasibleMultiCell net s.m s.p s.r

/-- Unfolding lemma for `AllocationState.IsFeasible`. -/
theorem AllocationState.isFeasible_def (net : MultiCellNetwork κ) (s : AllocationState κ) :
    s.IsFeasible net ↔ IsFeasibleMultiCell net s.m s.p s.r :=
  Iff.rfl

/-- Elementary bound `Real.log (1 + u) ≤ 2 * Real.sqrt u` for all `u ≥ 0`. -/
private lemma log_one_add_le_two_sqrt {u : ℝ} (hu : 0 ≤ u) :
    Real.log (1 + u) ≤ 2 * Real.sqrt u := by
  have hsq : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu
  have h1 : 1 + u ≤ (1 + Real.sqrt u) ^ 2 := by
    have hnn : 0 ≤ Real.sqrt u := Real.sqrt_nonneg u
    nlinarith
  have h2 : 1 + Real.sqrt u ≤ Real.exp (Real.sqrt u) := by
    linarith [Real.add_one_le_exp (Real.sqrt u)]
  have h3 : (1 + Real.sqrt u) ^ 2 ≤ (Real.exp (Real.sqrt u)) ^ 2 := by nlinarith
  have h4 : (Real.exp (Real.sqrt u)) ^ 2 = Real.exp (2 * Real.sqrt u) := by
    rw [sq, ← Real.exp_add]
    ring_nf
  have hle : 1 + u ≤ Real.exp (2 * Real.sqrt u) := by linarith
  have hpos : 0 < 1 + u := by linarith
  calc
    Real.log (1 + u) ≤ Real.log (Real.exp (2 * Real.sqrt u)) := Real.log_le_log hpos hle
    _ = 2 * Real.sqrt u := Real.log_exp _

/-- Every feasible allocation of `SingleCellNetwork` admits a positive uniform lower bound on
the time allocation `m_j ≥ mMin sc j > 0`. -/
private lemma singleCellPersp_m_ge_lower {J : Type*} [Fintype J] [Nonempty J]
    (sc : SingleCellNetwork J) {m pBar : J → ℝ}
    (h : IsFeasibleSingleCellPersp sc m pBar) (j : J) :
    (Real.log 2 * sc.rateDemand j /
      (2 * sc.bandwidth * Real.sqrt (sc.gain j * sc.pMax / sc.noise))) ^ 2 ≤ m j := by
  have hm_pos := h.m_pos j
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hB := sc.bandwidth_pos
  have hn := sc.noise_pos
  have hg := sc.gain_pos j
  have hp_le : pBar j ≤ sc.pMax :=
    le_trans (Finset.single_le_sum (fun k _ ↦ h.pBar_nonneg k) (Finset.mem_univ j)) h.power_le
  let C : ℝ := sc.gain j * sc.pMax / sc.noise
  have hC_pos : 0 < C := div_pos (mul_pos hg sc.pMax_pos) hn
  have harg_le : sc.gain j * pBar j / (sc.noise * m j) ≤ C / m j := by
    dsimp only [C]
    have h1 : sc.gain j * pBar j ≤ sc.gain j * sc.pMax := mul_le_mul_of_nonneg_left hp_le hg.le
    rw [div_div]
    exact div_le_div_of_nonneg_right h1 (mul_pos hn hm_pos).le
  have harg_nn : 0 ≤ sc.gain j * pBar j / (sc.noise * m j) :=
    div_nonneg (mul_nonneg hg.le (h.pBar_nonneg j)) (mul_pos hn hm_pos).le
  have hdem : sc.rateDemand j ≤ singleCellPerspRate sc m pBar j := h.demand_le j
  rw [singleCellPerspRate_def] at hdem
  have hlog_le1 : Real.log (1 + sc.gain j * pBar j / (sc.noise * m j)) ≤
      Real.log (1 + C / m j) :=
    Real.log_le_log (by linarith) (by linarith)
  have hlog_le2 : Real.log (1 + C / m j) ≤ 2 * Real.sqrt (C / m j) :=
    log_one_add_le_two_sqrt (div_nonneg hC_pos.le hm_pos.le)
  have hlog_le3 : Real.log (1 + sc.gain j * pBar j / (sc.noise * m j)) ≤
      2 * Real.sqrt (C / m j) := hlog_le1.trans hlog_le2
  have hmul_log : sc.bandwidth * m j * (2 * Real.sqrt (C / m j)) / Real.log 2 ≥
      sc.rateDemand j := by
    have h1 : sc.bandwidth * m j *
        (Real.log (1 + sc.gain j * pBar j / (sc.noise * m j)) / Real.log 2) ≤
        sc.bandwidth * m j * (2 * Real.sqrt (C / m j)) / Real.log 2 := by
      have hdiv := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hlog_le3 (mul_pos hB hm_pos).le) hlog2.le
      have heq : sc.bandwidth * m j *
          (Real.log (1 + sc.gain j * pBar j / (sc.noise * m j)) / Real.log 2) =
          (sc.bandwidth * m j * Real.log (1 + sc.gain j * pBar j / (sc.noise * m j))) /
            Real.log 2 := by ring
      linarith
    exact hdem.trans h1
  have hsqrt_id : m j * Real.sqrt (C / m j) = Real.sqrt C * Real.sqrt (m j) := by
    rw [Real.sqrt_div hC_pos.le]
    have hsq_m : m j = Real.sqrt (m j) * Real.sqrt (m j) := (Real.mul_self_sqrt hm_pos.le).symm
    have hrt_pos : 0 < Real.sqrt (m j) := Real.sqrt_pos.mpr hm_pos
    calc
      m j * (Real.sqrt C / Real.sqrt (m j))
        = (Real.sqrt (m j) * Real.sqrt (m j)) * (Real.sqrt C / Real.sqrt (m j)) := by rw [← hsq_m]
      _ = Real.sqrt C * Real.sqrt (m j) := by field_simp [hrt_pos.ne']
  have hbound : Real.log 2 * sc.rateDemand j / (2 * sc.bandwidth * Real.sqrt C) ≤
      Real.sqrt (m j) := by
    have hden_pos : 0 < 2 * sc.bandwidth * Real.sqrt C :=
      mul_pos (mul_pos (by norm_num) hB) (Real.sqrt_pos.mpr hC_pos)
    rw [div_le_iff₀ hden_pos]
    have h1 : Real.log 2 * sc.rateDemand j ≤
        sc.bandwidth * m j * (2 * Real.sqrt (C / m j)) := by
      have hmul := mul_le_mul_of_nonneg_left hmul_log hlog2.le
      have heq : Real.log 2 * (sc.bandwidth * m j * (2 * Real.sqrt (C / m j)) / Real.log 2) =
          sc.bandwidth * m j * (2 * Real.sqrt (C / m j)) := by
        field_simp [hlog2.ne']
      linarith
    have heq2 : sc.bandwidth * m j * (2 * Real.sqrt (C / m j)) =
        Real.sqrt (m j) * (2 * sc.bandwidth * Real.sqrt C) := by
      calc
        sc.bandwidth * m j * (2 * Real.sqrt (C / m j))
          = 2 * sc.bandwidth * (m j * Real.sqrt (C / m j)) := by ring
        _ = 2 * sc.bandwidth * (Real.sqrt C * Real.sqrt (m j)) := by rw [hsqrt_id]
        _ = Real.sqrt (m j) * (2 * sc.bandwidth * Real.sqrt C) := by ring
    linarith
  have hlhs_nn : 0 ≤ Real.log 2 * sc.rateDemand j / (2 * sc.bandwidth * Real.sqrt C) := by
    exact div_nonneg (mul_nonneg hlog2.le (sc.rateDemand_pos j).le)
      (mul_nonneg (mul_nonneg (by norm_num) hB.le) (Real.sqrt_nonneg C))
  calc
    (Real.log 2 * sc.rateDemand j / (2 * sc.bandwidth * Real.sqrt C)) ^ 2
      ≤ (Real.sqrt (m j)) ^ 2 := pow_le_pow_left₀ hlhs_nn hbound 2
    _ = m j := Real.sq_sqrt hm_pos.le

/-- A `solver` is admissible for Algorithm 2 (`DTAPC-RM`) if, on every feasible state `s` and
BS `i`, it returns a feasible maximizer `(m_i^*, \bar p_i^*)` of BS `i`'s perspective subproblem
Problem (22) (`IsFeasibleBSRatePerspSubproblem`). -/
def IsOptimalBSRateSolver (net : MultiCellNetwork κ)
    (solver : (s : AllocationState κ) → (i : ι) → (κ i → ℝ) × (κ i → ℝ)) : Prop :=
  ∀ s : AllocationState κ, s.IsFeasible net → ∀ i : ι,
    let m_i := (solver s i).1
    let pBar_i := (solver s i).2
    IsFeasibleBSRatePerspSubproblem net s.m s.p s.r i m_i pBar_i ∧
      ∀ m_i' pBar_i', IsFeasibleBSRatePerspSubproblem net s.m s.p s.r i m_i' pBar_i' →
        ∑ j : κ i, net.bandwidth * m_i' j *
          (Real.log (1 + pBar_i' j * effectiveGain net s.m s.p i j / m_i' j) / Real.log 2) ≤
        ∑ j : κ i, net.bandwidth * m_i j *
          (Real.log (1 + pBar_i j * effectiveGain net s.m s.p i j / m_i j) / Real.log 2)

/-- A `solver` is subproblem-only (deterministic in BS `i`'s Problem (22) data) if, whenever two
feasible states `s₁` and `s₂` present identical effective channel gains `\bar g_{ij}` and
effective power cap `\bar P_i^{\max}` to BS `i`, the solver returns the same allocation
`(m_i, \bar p_i)`. -/
def IsSubproblemOnlySolver (net : MultiCellNetwork κ)
    (solver : (s : AllocationState κ) → (i : ι) → (κ i → ℝ) × (κ i → ℝ)) : Prop :=
  ∀ s₁ s₂ : AllocationState κ, s₁.IsFeasible net → s₂.IsFeasible net → ∀ i : ι,
    (∀ j : κ i, effectiveGain net s₁.m s₁.p i j = effectiveGain net s₂.m s₂.p i j) →
    effectivePMax net s₁.m s₁.p s₁.r i = effectivePMax net s₂.m s₂.p s₂.r i →
    solver s₁ i = solver s₂ i

/-- Continuity of finite sums on a set `t`. -/
private lemma continuousOn_sum_mem {X : Type*} {J : Type*} [TopologicalSpace X]
    {s : Finset J} {f : J → X → ℝ} {t : Set X}
    (hf : ∀ j ∈ s, ContinuousOn (f j) t) :
    ContinuousOn (fun x ↦ ∑ j ∈ s, f j x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a s ha ih =>
    have h1 : (fun x ↦ ∑ j ∈ insert a s, f j x) = fun x ↦ f a x + ∑ j ∈ s, f j x := by
      ext x
      exact Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Continuity of global finite sums. -/
private lemma continuous_sum_univ {X : Type*} {J : Type*} [TopologicalSpace X]
    [Fintype J] {f : J → X → ℝ}
    (hf : ∀ j, Continuous (f j)) :
    Continuous (fun x ↦ ∑ j : J, f j x) :=
  continuous_iff_continuousAt.mpr fun _ ↦
    (continuousOn_sum_mem (s := Finset.univ) (t := Set.univ)
      fun j _ ↦ (hf j).continuousOn).continuousAt Filter.univ_mem

/-- Existence of a global maximizer for any feasible single-cell perspective rate-maximization
problem, proved by compactness of the feasible set (using `singleCellPersp_m_ge_lower`) and the
Weierstrass extreme value theorem (`IsCompact.exists_isMaxOn`). -/
private lemma exists_singleCell_rmOpt {J : Type*} [Fintype J] [Nonempty J]
    (sc : SingleCellNetwork J) (hfeas : ∃ m pBar, IsFeasibleSingleCellPersp sc m pBar) :
    ∃ mStar pBarStar : J → ℝ,
      IsFeasibleSingleCellPersp sc mStar pBarStar ∧
      ∀ m' pBar', IsFeasibleSingleCellPersp sc m' pBar' →
        ∑ j : J, singleCellPerspRate sc m' pBar' j ≤
          ∑ j : J, singleCellPerspRate sc mStar pBarStar j := by
  classical
  let mMin : J → ℝ := fun j ↦
    (Real.log 2 * sc.rateDemand j /
      (2 * sc.bandwidth * Real.sqrt (sc.gain j * sc.pMax / sc.noise))) ^ 2
  have hmMin_pos : ∀ j, 0 < mMin j := by
    intro j
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hC_pos : 0 < sc.gain j * sc.pMax / sc.noise :=
      div_pos (mul_pos (sc.gain_pos j) sc.pMax_pos) sc.noise_pos
    exact sq_pos_of_pos (div_pos (mul_pos hlog2 (sc.rateDemand_pos j))
      (mul_pos (mul_pos (by norm_num) sc.bandwidth_pos) (Real.sqrt_pos.mpr hC_pos)))
  let Bbox : Set ((J → ℝ) × (J → ℝ)) :=
    (Set.pi Set.univ fun j ↦ Icc (mMin j) 1) ×ˢ
      (Set.pi Set.univ fun _ ↦ Icc (0 : ℝ) sc.pMax)
  let K : Set ((J → ℝ) × (J → ℝ)) :=
    { xy | IsFeasibleSingleCellPersp sc xy.1 xy.2 }
  have hK_nonempty : K.Nonempty := by
    rcases hfeas with ⟨m₀, pBar₀, h₀⟩
    exact ⟨(m₀, pBar₀), h₀⟩
  have hK_sub_Bbox : K ⊆ Bbox := by
    rintro ⟨m_i, pBar_i⟩ h
    refine ⟨fun j _ ↦ ⟨singleCellPersp_m_ge_lower sc h j, ?_⟩,
      fun j _ ↦ ⟨h.pBar_nonneg j, ?_⟩⟩
    · exact le_trans (Finset.single_le_sum (fun k _ ↦ h.m_nonneg k) (Finset.mem_univ j))
        h.time_le
    · exact le_trans (Finset.single_le_sum (fun k _ ↦ h.pBar_nonneg k) (Finset.mem_univ j))
        h.power_le
  have hRate_cont : ∀ j : J, ContinuousOn
      (fun xy : (J → ℝ) × (J → ℝ) ↦ singleCellPerspRate sc xy.1 xy.2 j) Bbox := by
    intro j
    simp_rw [singleCellPerspRate_def]
    have hm_cont : ContinuousOn (fun xy : (J → ℝ) × (J → ℝ) ↦ xy.1 j) Bbox :=
      ((continuous_apply j).comp continuous_fst).continuousOn
    have hp_cont : ContinuousOn (fun xy : (J → ℝ) × (J → ℝ) ↦ xy.2 j) Bbox :=
      ((continuous_apply j).comp continuous_snd).continuousOn
    have harg_cont : ContinuousOn
        (fun xy : (J → ℝ) × (J → ℝ) ↦
          1 + sc.gain j * xy.2 j / (sc.noise * xy.1 j)) Bbox := by
      refine continuousOn_const.add ((continuousOn_const.mul hp_cont).div
        (continuousOn_const.mul hm_cont) ?_)
      rintro ⟨m_i, pBar_i⟩ ⟨hm_mem, _⟩
      have hm_pos : 0 < m_i j := lt_of_lt_of_le (hmMin_pos j) (hm_mem j (Set.mem_univ j)).1
      exact (mul_pos sc.noise_pos hm_pos).ne'
    have hlog_cont : ContinuousOn
        (fun xy : (J → ℝ) × (J → ℝ) ↦
          Real.log (1 + sc.gain j * xy.2 j / (sc.noise * xy.1 j))) Bbox := by
      refine ContinuousOn.log harg_cont ?_
      rintro ⟨m_i, pBar_i⟩ ⟨hm_mem, hp_mem⟩
      have hm_pos : 0 < m_i j := lt_of_lt_of_le (hmMin_pos j) (hm_mem j (Set.mem_univ j)).1
      have hp_nn : 0 ≤ pBar_i j := (hp_mem j (Set.mem_univ j)).1
      have hdiv_nn : 0 ≤ sc.gain j * pBar_i j / (sc.noise * m_i j) :=
        div_nonneg (mul_nonneg (sc.gain_pos j).le hp_nn) (mul_pos sc.noise_pos hm_pos).le
      linarith
    exact (continuousOn_const.mul hm_cont).mul (hlog_cont.div_const _)
  have hBbox_compact : IsCompact Bbox :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
      (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have hK_eq_inter : K = Bbox ∩
      ({ xy : (J → ℝ) × (J → ℝ) |
          ∀ j, sc.rateDemand j ≤ singleCellPerspRate sc xy.1 xy.2 j } ∩
       { xy : (J → ℝ) × (J → ℝ) | ∑ j : J, xy.1 j ≤ 1 } ∩
       { xy : (J → ℝ) × (J → ℝ) | ∑ j : J, xy.2 j ≤ sc.pMax }) := by
    ext ⟨m_i, pBar_i⟩
    constructor
    · intro h
      refine ⟨hK_sub_Bbox h, ⟨⟨h.demand_le, h.time_le⟩, h.power_le⟩⟩
    · rintro ⟨⟨hm_mem, hp_mem⟩, ⟨⟨hdem, htime⟩, hpow⟩⟩
      refine
        { m_nonneg := fun j ↦ (hmMin_pos j).le.trans (hm_mem j (Set.mem_univ j)).1
          pBar_nonneg := fun j ↦ (hp_mem j (Set.mem_univ j)).1
          demand_le := hdem
          time_le := htime
          power_le := hpow }
  have hK_compact : IsCompact K := by
    have hdem_closed : IsClosed
        (Bbox ∩ { xy : (J → ℝ) × (J → ℝ) |
          ∀ j, sc.rateDemand j ≤ singleCellPerspRate sc xy.1 xy.2 j }) := by
      have heq :
          (Bbox ∩ { xy : (J → ℝ) × (J → ℝ) |
            ∀ j, sc.rateDemand j ≤ singleCellPerspRate sc xy.1 xy.2 j }) =
          ⋂ j : J, (Bbox ∩ { xy | sc.rateDemand j ≤ singleCellPerspRate sc xy.1 xy.2 j }) := by
        ext xy
        simp [forall_and]
      rw [heq]
      refine isClosed_iInter fun j ↦ ?_
      have heq_pre :
          (Bbox ∩ { xy | sc.rateDemand j ≤ singleCellPerspRate sc xy.1 xy.2 j }) =
          Bbox ∩ (fun xy ↦ singleCellPerspRate sc xy.1 xy.2 j) ⁻¹' Ici (sc.rateDemand j) :=
        rfl
      rw [heq_pre]
      exact (hRate_cont j).preimage_isClosed_of_isClosed hBbox_compact.isClosed isClosed_Ici
    have htime_closed : IsClosed { xy : (J → ℝ) × (J → ℝ) | ∑ j : J, xy.1 j ≤ 1 } :=
      isClosed_le (continuous_sum_univ fun j ↦ (continuous_apply j).comp continuous_fst)
        continuous_const
    have hpow_closed : IsClosed { xy : (J → ℝ) × (J → ℝ) | ∑ j : J, xy.2 j ≤ sc.pMax } :=
      isClosed_le (continuous_sum_univ fun j ↦ (continuous_apply j).comp continuous_snd)
        continuous_const
    have hK_eq2 : K =
        (Bbox ∩ { xy | ∀ j, sc.rateDemand j ≤ singleCellPerspRate sc xy.1 xy.2 j }) ∩
        { xy | ∑ j : J, xy.1 j ≤ 1 } ∩
        { xy | ∑ j : J, xy.2 j ≤ sc.pMax } := by
      rw [hK_eq_inter]
      ext xy
      simp [and_assoc]
    rw [hK_eq2]
    exact hBbox_compact.of_isClosed_subset ((hdem_closed.inter htime_closed).inter hpow_closed)
      (fun xy hxy ↦ by
        have hmem :
            xy ∈ Bbox ∩ { xy | ∀ j, sc.rateDemand j ≤ singleCellPerspRate sc xy.1 xy.2 j } :=
          hxy.1.1
        exact hmem.1)
  let obj : (J → ℝ) × (J → ℝ) → ℝ := fun xy ↦
    ∑ j : J, singleCellPerspRate sc xy.1 xy.2 j
  have hobj_cont : ContinuousOn obj K :=
    (continuousOn_sum_mem fun j _ ↦ hRate_cont j).mono hK_sub_Bbox
  obtain ⟨⟨mStar, pBarStar⟩, hmem_K, hmax⟩ := hK_compact.exists_isMaxOn hK_nonempty hobj_cont
  exact ⟨mStar, pBarStar, hmem_K, fun m' pBar' h' ↦ hmax (show (m', pBar') ∈ K from h')⟩

/-- Canonical single-cell sum-rate maximizer depending solely on the `SingleCellNetwork` data. -/
private noncomputable def canonicalSingleCellRMSolver {J : Type*} [Fintype J] [Nonempty J]
    (sc : SingleCellNetwork J) : (J → ℝ) × (J → ℝ) :=
  by
    classical
    exact
      if h : ∃ m pBar, IsFeasibleSingleCellPersp sc m pBar then
        ((exists_singleCell_rmOpt sc h).choose, (exists_singleCell_rmOpt sc h).choose_spec.choose)
      else
        (fun _ ↦ 0, fun _ ↦ 0)

/-- Existence of a canonical subproblem-only admissible optimal solver for Algorithm 2 (`DTAPC-RM`)
on any multi-cell network, proved by compactness of the feasible set of Problem (22) and
Weierstrass extreme value theorem (`IsCompact.exists_isMaxOn`). -/
theorem exists_subproblemOnly_optimalBSRateSolver (net : MultiCellNetwork κ) :
    ∃ solver : (s : AllocationState κ) → (i : ι) → (κ i → ℝ) × (κ i → ℝ),
      IsOptimalBSRateSolver net solver ∧ IsSubproblemOnlySolver net solver := by
  classical
  refine ⟨fun s i ↦
    if h : s.IsFeasible net then
      canonicalSingleCellRMSolver (bsRateNetwork net h i)
    else
      (s.m i, fun j ↦ s.m i j * s.p i j), ?_, ?_⟩
  · intro s hs i
    simp only [hs, ↓reduceDIte]
    let sc := bsRateNetwork net hs i
    have hfeas_sc : ∃ m pBar, IsFeasibleSingleCellPersp sc m pBar :=
      ⟨s.m i, fun j ↦ s.m i j * s.p i j, current_feasible_bsRateNetwork net hs i⟩
    have hspec := (exists_singleCell_rmOpt sc hfeas_sc).choose_spec.choose_spec
    have hval : canonicalSingleCellRMSolver sc =
        ((exists_singleCell_rmOpt sc hfeas_sc).choose,
          (exists_singleCell_rmOpt sc hfeas_sc).choose_spec.choose) := by
      unfold canonicalSingleCellRMSolver
      simp only [hfeas_sc, ↓reduceDIte]
    rw [hval]
    refine ⟨(bsPersp_iff_singleCellPersp net hs i _ _).mpr hspec.1, fun m_i' pBar_i' hpersp' ↦ ?_⟩
    have hsc' := (bsPersp_iff_singleCellPersp net hs i m_i' pBar_i').mp hpersp'
    have hle := hspec.2 m_i' pBar_i' hsc'
    have hlhs :
        ∑ j : κ i, net.bandwidth * m_i' j *
          (Real.log (1 + pBar_i' j * effectiveGain net s.m s.p i j / m_i' j) / Real.log 2) =
        ∑ j : κ i, singleCellPerspRate sc m_i' pBar_i' j :=
      Finset.sum_congr rfl fun j _ ↦ bsPersp_rate_eq_singleCellPerspRate net hs i _ _ j
    have hrhs :
        ∑ j : κ i, net.bandwidth * (exists_singleCell_rmOpt sc hfeas_sc).choose j *
          (Real.log (1 + (exists_singleCell_rmOpt sc hfeas_sc).choose_spec.choose j *
            effectiveGain net s.m s.p i j / (exists_singleCell_rmOpt sc hfeas_sc).choose j) /
            Real.log 2) =
        ∑ j : κ i, singleCellPerspRate sc (exists_singleCell_rmOpt sc hfeas_sc).choose
          (exists_singleCell_rmOpt sc hfeas_sc).choose_spec.choose j :=
      Finset.sum_congr rfl fun j _ ↦ bsPersp_rate_eq_singleCellPerspRate net hs i _ _ j
    rw [hlhs, hrhs]
    exact hle
  · intro s₁ s₂ hs₁ hs₂ i hgain hpmax
    simp only [hs₁, hs₂, ↓reduceDIte]
    have hsc_eq : bsRateNetwork net hs₁ i = bsRateNetwork net hs₂ i := by
      unfold bsRateNetwork
      have hgain_fn : (fun j ↦ effectiveGain net s₁.m s₁.p i j) =
          fun j ↦ effectiveGain net s₂.m s₂.p i j := funext hgain
      congr 1
    rw [hsc_eq]

/-- Existence of a canonical admissible optimal solver for Algorithm 2 (`DTAPC-RM`) on any
multi-cell network. -/
theorem exists_optimalBSRateSolver (net : MultiCellNetwork κ) :
    ∃ solver : (s : AllocationState κ) → (i : ι) → (κ i → ℝ) × (κ i → ℝ),
      IsOptimalBSRateSolver net solver := by
  obtain ⟨solver, hopt, _⟩ := exists_subproblemOnly_optimalBSRateSolver net
  exact ⟨solver, hopt⟩

/-- Single BS `i` update in Algorithm 2 (`DTAPC-RM`, lines 723–732): replace cell `i`'s `(m_i, p_i)`
using `(solver s i)` (`p_{ij} = \bar p_{ij} / m_{ij}`), hold all other cells `k ≠ i` fixed, and
recompute all users' coupled rates via `cellRate`. -/
noncomputable def dtapcRMStep (net : MultiCellNetwork κ)
    (solver : (s : AllocationState κ) → (i : ι) → (κ i → ℝ) × (κ i → ℝ))
    (s : AllocationState κ) (i : ι) : AllocationState κ :=
  let mNew : ∀ k, κ k → ℝ := fun k l ↦
    if h : k = i then (h ▸ (solver s i).1) l else s.m k l
  let pNew : ∀ k, κ k → ℝ := fun k l ↦
    if h : k = i then (h ▸ fun j ↦ (solver s i).2 j / (solver s i).1 j) l else s.p k l
  { m := mNew
    p := pNew
    r := fun k l ↦ cellRate net mNew pNew k l }

/-- Definitional unfolding of `dtapcRMStep`. -/
theorem dtapcRMStep_def (net : MultiCellNetwork κ)
    (solver : (s : AllocationState κ) → (i : ι) → (κ i → ℝ) × (κ i → ℝ))
    (s : AllocationState κ) (i : ι) :
    dtapcRMStep net solver s i =
      let mNew : ∀ k, κ k → ℝ := fun k l ↦
        if h : k = i then (h ▸ (solver s i).1) l else s.m k l
      let pNew : ∀ k, κ k → ℝ := fun k l ↦
        if h : k = i then (h ▸ fun j ↦ (solver s i).2 j / (solver s i).1 j) l else s.p k l
      { m := mNew
        p := pNew
        r := fun k l ↦ cellRate net mNew pNew k l } :=
  rfl

/-- Time component of `dtapcRMStep net solver s i` at the updated cell `i`. -/
theorem dtapcRMStep_m_self (net : MultiCellNetwork κ)
    (solver : (s : AllocationState κ) → (i : ι) → (κ i → ℝ) × (κ i → ℝ))
    (s : AllocationState κ) (i : ι) :
    (dtapcRMStep net solver s i).m i = (solver s i).1 := by
  ext j
  simp [dtapcRMStep]

/-- Time component of `dtapcRMStep net solver s i` at every other cell `k ≠ i`. -/
theorem dtapcRMStep_m_ne (net : MultiCellNetwork κ)
    (solver : (s : AllocationState κ) → (i : ι) → (κ i → ℝ) × (κ i → ℝ))
    (s : AllocationState κ) {i k : ι} (hk : k ≠ i) :
    (dtapcRMStep net solver s i).m k = s.m k := by
  ext l
  simp [dtapcRMStep, hk]

/-- Power spectral density component of `dtapcRMStep net solver s i` at the updated cell `i`. -/
theorem dtapcRMStep_p_self (net : MultiCellNetwork κ)
    (solver : (s : AllocationState κ) → (i : ι) → (κ i → ℝ) × (κ i → ℝ))
    (s : AllocationState κ) (i : ι) :
    (dtapcRMStep net solver s i).p i = fun j ↦ (solver s i).2 j / (solver s i).1 j := by
  ext j
  simp [dtapcRMStep]

/-- Power spectral density component of `dtapcRMStep net solver s i` at every other cell
`k ≠ i`. -/
theorem dtapcRMStep_p_ne (net : MultiCellNetwork κ)
    (solver : (s : AllocationState κ) → (i : ι) → (κ i → ℝ) × (κ i → ℝ))
    (s : AllocationState κ) {i k : ι} (hk : k ≠ i) :
    (dtapcRMStep net solver s i).p k = s.p k := by
  ext l
  simp [dtapcRMStep, hk]

/-- Rate component of `dtapcRMStep net solver s i` equals `cellRate` at the updated state. -/
theorem dtapcRMStep_r (net : MultiCellNetwork κ)
    (solver : (s : AllocationState κ) → (i : ι) → (κ i → ℝ) × (κ i → ℝ))
    (s : AllocationState κ) (i : ι) (k : ι) (l : κ k) :
    (dtapcRMStep net solver s i).r k l =
      cellRate net (dtapcRMStep net solver s i).m (dtapcRMStep net solver s i).p k l :=
  rfl

/-- A single `dtapcRMStep` by an admissible optimal solver preserves `AllocationState.IsFeasible`
and never decreases `sumRate`. -/
theorem dtapcRMStep_feasible_and_monotone (net : MultiCellNetwork κ)
    {solver : (s : AllocationState κ) → (i : ι) → (κ i → ℝ) × (κ i → ℝ)}
    (hsol : IsOptimalBSRateSolver net solver)
    {s : AllocationState κ} (hs : s.IsFeasible net) (i : ι) :
    (dtapcRMStep net solver s i).IsFeasible net ∧
      sumRate net s.m s.p ≤
        sumRate net (dtapcRMStep net solver s i).m (dtapcRMStep net solver s i).p := by
  obtain ⟨hpersp, hmax⟩ := hsol s hs i
  obtain ⟨hsub, _⟩ := bsPersp_to_subproblem net hs hpersp
  let m_i := (solver s i).1
  let pBar_i := (solver s i).2
  let p_i : κ i → ℝ := fun j ↦ pBar_i j / m_i j
  let s' := dtapcRMStep net solver s i
  have hm_other : ∀ k, k ≠ i → s'.m k = s.m k := fun k hk ↦ dtapcRMStep_m_ne net solver s hk
  have hp_other : ∀ k, k ≠ i → s'.p k = s.p k := fun k hk ↦ dtapcRMStep_p_ne net solver s hk
  have hm_i_eq : s'.m i = m_i := dtapcRMStep_m_self net solver s i
  have hp_i_eq : s'.p i = p_i := dtapcRMStep_p_self net solver s i
  have hI_i_eq : ∀ j : κ i,
      interferenceNoise net s'.m s'.p i j = interferenceNoise net s.m s.p i j := by
    intro j
    rw [interferenceNoise_def, interferenceNoise_def]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_ne := (Finset.mem_erase.mp hk).1
    rw [hm_other k hk_ne, hp_other k hk_ne]
  have hI_other_eq : ∀ k, k ≠ i → ∀ l : κ k,
      interferenceNoise net s'.m s'.p k l =
        exclInterferenceNoise net s.m s.p k l i +
          (∑ j : κ i, m_i j * p_i j) * net.gain i ⟨k, l⟩ := by
    intro k hk l
    rw [interferenceNoise_eq_excl_add net s'.m s'.p hk.symm l]
    congr 1
    · rw [exclInterferenceNoise_def, exclInterferenceNoise_def]
      congr 1
      refine Finset.sum_congr rfl fun t htm ↦ ?_
      have hti : t ≠ i := (Finset.mem_erase.mp htm).1
      rw [hm_other t hti, hp_other t hti]
    · simp_rw [hm_i_eq, hp_i_eq]
  have hrate_i_eq : ∀ j : κ i,
      cellRate net s'.m s'.p i j =
        net.bandwidth * m_i j *
          (Real.log (1 + p_i j * effectiveGain net s.m s.p i j) / Real.log 2) := by
    intro j
    rw [cellRate_def, sinr_def, hm_i_eq, hp_i_eq, hI_i_eq j, effectiveGain_def]
    congr 3
    ring
  have hrate_other_ge : ∀ k, k ≠ i → ∀ l : κ k,
      cellRate net s.m s.p k l ≤ cellRate net s'.m s'.p k l := by
    intro k hk l
    have hdem := hsub.other_rate_le k hk l
    rw [hs.rate_eq k l] at hdem
    have hrhs : cellRate net s'.m s'.p k l =
        net.bandwidth * s.m k l *
          (Real.log (1 + s.p k l * net.gain k ⟨k, l⟩ /
            (exclInterferenceNoise net s.m s.p k l i +
              (∑ j : κ i, m_i j * p_i j) * net.gain i ⟨k, l⟩)) / Real.log 2) := by
      rw [cellRate_def, sinr_def, congr_fun (hm_other k hk) l, congr_fun (hp_other k hk) l,
        hI_other_eq k hk l]
    rw [hrhs]
    exact hdem
  have hfeas' : s'.IsFeasible net :=
    { m_nonneg := fun k l ↦ by
        by_cases hk : k = i
        · subst hk
          rw [hm_i_eq]
          exact hsub.m_nonneg l
        · rw [congr_fun (hm_other k hk) l]
          exact hs.m_nonneg k l
      p_nonneg := fun k l ↦ by
        by_cases hk : k = i
        · subst hk
          rw [hp_i_eq]
          exact hsub.p_nonneg l
        · rw [congr_fun (hp_other k hk) l]
          exact hs.p_nonneg k l
      r_nonneg := fun k l ↦ by
        by_cases hk : k = i
        · subst hk
          change 0 ≤ cellRate net s'.m s'.p k l
          rw [hrate_i_eq l]
          exact (net.rateDemand_pos k l).le.trans (hsub.demand_le l)
        · change 0 ≤ cellRate net s'.m s'.p k l
          exact (net.rateDemand_pos k l).le.trans
            ((hs.demand_le k l).trans ((hs.rate_eq k l).le.trans (hrate_other_ge k hk l)))
      rate_eq := fun _ _ ↦ rfl
      power_le := fun k ↦ by
        by_cases hk : k = i
        · subst hk
          simp_rw [hm_i_eq, hp_i_eq]
          exact hsub.power_le
        · simp_rw [hm_other k hk, hp_other k hk]
          exact hs.power_le k
      time_le := fun k ↦ by
        by_cases hk : k = i
        · subst hk
          simp_rw [hm_i_eq]
          exact hsub.time_le
        · simp_rw [hm_other k hk]
          exact hs.time_le k
      demand_le := fun k l ↦ by
        by_cases hk : k = i
        · subst hk
          change net.rateDemand k l ≤ cellRate net s'.m s'.p k l
          rw [hrate_i_eq l]
          exact hsub.demand_le l
        · change net.rateDemand k l ≤ cellRate net s'.m s'.p k l
          exact (hs.demand_le k l).trans ((hs.rate_eq k l).le.trans (hrate_other_ge k hk l)) }
  refine ⟨hfeas', ?_⟩
  have hcell_i_le :
      ∑ j : κ i, cellRate net s.m s.p i j ≤ ∑ j : κ i, cellRate net s'.m s'.p i j := by
    have hcur_persp := (bsPersp_iff_singleCellPersp net hs i _ _).mpr
      (current_feasible_bsRateNetwork net hs i)
    have hmax_cur := hmax (s.m i) (fun j ↦ s.m i j * s.p i j) hcur_persp
    have hlhs : ∑ j : κ i, cellRate net s.m s.p i j =
        ∑ j : κ i, net.bandwidth * s.m i j *
          (Real.log (1 + (s.m i j * s.p i j) * effectiveGain net s.m s.p i j / s.m i j) /
            Real.log 2) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [cellRate_def, sinr_def, effectiveGain_def]
      have hm_pos := hs.m_pos i j
      have hdiv : (s.m i j * s.p i j) * (net.gain i ⟨i, j⟩ / interferenceNoise net s.m s.p i j) /
          s.m i j = s.p i j * net.gain i ⟨i, j⟩ / interferenceNoise net s.m s.p i j := by
        field_simp [hm_pos.ne']
      rw [hdiv]
    have hrhs : ∑ j : κ i, cellRate net s'.m s'.p i j =
        ∑ j : κ i, net.bandwidth * m_i j *
          (Real.log (1 + pBar_i j * effectiveGain net s.m s.p i j / m_i j) / Real.log 2) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hrate_i_eq j]
      have heq : p_i j * effectiveGain net s.m s.p i j =
          pBar_i j * effectiveGain net s.m s.p i j / m_i j := by
        dsimp only [p_i]
        ring
      rw [heq]
    rw [hlhs, hrhs]
    exact hmax_cur
  rw [sumRate_def, sumRate_def]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  by_cases hk : k = i
  · subst hk
    exact hcell_i_le
  · exact Finset.sum_le_sum fun l _ ↦ hrate_other_ge k hk l

/-- Sequential sweep over an arbitrary list `order : List ι` of base stations in `DTAPC-RM`. -/
noncomputable def dtapcRMList (net : MultiCellNetwork κ)
    (solver : (s : AllocationState κ) → (i : ι) → (κ i → ℝ) × (κ i → ℝ))
    (order : List ι) (s : AllocationState κ) : AllocationState κ :=
  order.foldl (dtapcRMStep net solver) s

/-- Definitional unfolding of `dtapcRMList`. -/
theorem dtapcRMList_def (net : MultiCellNetwork κ)
    (solver : (s : AllocationState κ) → (i : ι) → (κ i → ℝ) × (κ i → ℝ))
    (order : List ι) (s : AllocationState κ) :
    dtapcRMList net solver order s = order.foldl (dtapcRMStep net solver) s :=
  rfl

/-- `dtapcRMList` preserves feasibility and never decreases `sumRate`. -/
theorem dtapcRMList_feasible_and_monotone (net : MultiCellNetwork κ)
    {solver : (s : AllocationState κ) → (i : ι) → (κ i → ℝ) × (κ i → ℝ)}
    (hsol : IsOptimalBSRateSolver net solver)
    (order : List ι) {s : AllocationState κ} (hs : s.IsFeasible net) :
    (dtapcRMList net solver order s).IsFeasible net ∧
      sumRate net s.m s.p ≤
        sumRate net (dtapcRMList net solver order s).m (dtapcRMList net solver order s).p := by
  induction order generalizing s with
  | nil => exact ⟨hs, le_rfl⟩
  | cons i rest ih =>
    have hstep := dtapcRMStep_feasible_and_monotone net hsol hs i
    have hrest := ih hstep.1
    exact ⟨hrest.1, hstep.2.trans hrest.2⟩

/-- One outer iteration sweep over all BSs `0, 1, ..., N - 1` of Algorithm 2 (`DTAPC-RM`,
lines 723–732). -/
noncomputable def dtapcRMSweep {N : ℕ} [NeZero N] {κ : Fin N → Type*}
    [∀ i, Fintype (κ i)] [∀ i, Nonempty (κ i)]
    (net : MultiCellNetwork κ)
    (solver : (s : AllocationState κ) → (i : Fin N) → (κ i → ℝ) × (κ i → ℝ))
    (s : AllocationState κ) : AllocationState κ :=
  dtapcRMList net solver (List.finRange N) s

/-- Definitional unfolding of `dtapcRMSweep`. -/
theorem dtapcRMSweep_def {N : ℕ} [NeZero N] {κ : Fin N → Type*}
    [∀ i, Fintype (κ i)] [∀ i, Nonempty (κ i)]
    (net : MultiCellNetwork κ)
    (solver : (s : AllocationState κ) → (i : Fin N) → (κ i → ℝ) × (κ i → ℝ))
    (s : AllocationState κ) :
    dtapcRMSweep net solver s = dtapcRMList net solver (List.finRange N) s :=
  rfl

/-- Sequence of iterates `(m^{(n)}, p^{(n)}, r^{(n)})` generated by `n` sweeps of `DTAPC-RM`
along `order : List ι` starting from initial state `s₀`. -/
noncomputable def dtapcRMIter (net : MultiCellNetwork κ)
    (solver : (s : AllocationState κ) → (i : ι) → (κ i → ℝ) × (κ i → ℝ))
    (order : List ι) (s₀ : AllocationState κ) (n : ℕ) : AllocationState κ :=
  (dtapcRMList net solver order)^[n] s₀

/-- Definitional unfolding of `dtapcRMIter`. -/
theorem dtapcRMIter_def (net : MultiCellNetwork κ)
    (solver : (s : AllocationState κ) → (i : ι) → (κ i → ℝ) × (κ i → ℝ))
    (order : List ι) (s₀ : AllocationState κ) (n : ℕ) :
    dtapcRMIter net solver order s₀ n = (dtapcRMList net solver order)^[n] s₀ :=
  rfl

/-- Explicit interference-free network sum-rate upper bound for any feasible allocation of
Problem (3):
`sumRate net m p ≤ ∑ i, ∑ j, B log₂(1 + P_i^{\max} g_{ij} / σ²)`. -/
theorem sumRate_le_upperBound_of_feasible (net : MultiCellNetwork κ)
    {m p r : ∀ i, κ i → ℝ} (hfeas : IsFeasibleMultiCell net m p r) :
    sumRate net m p ≤
      ∑ i : ι, ∑ j : κ i,
        net.bandwidth *
          (Real.log (1 + net.pMax i * net.gain i ⟨i, j⟩ / net.noise) / Real.log 2) := by
  rw [sumRate_def]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hm_pos := hfeas.m_pos i j
  have hm_le_one : m i j ≤ 1 :=
    le_trans (Finset.single_le_sum (fun l _ ↦ hfeas.m_nonneg i l) (Finset.mem_univ j))
      (hfeas.time_le i)
  have hp_bar_le : m i j * p i j ≤ net.pMax i :=
    le_trans (Finset.single_le_sum (fun l _ ↦ mul_nonneg (hfeas.m_nonneg i l) (hfeas.p_nonneg i l))
      (Finset.mem_univ j)) (hfeas.power_le i)
  have hI_ge : net.noise ≤ interferenceNoise net m p i j := by
    rw [interferenceNoise_def]
    have hsum : 0 ≤ ∑ k ∈ Finset.univ.erase i,
        ∑ l : κ k, m k l * p k l * net.gain k ⟨i, j⟩ :=
      Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun l _ ↦
        mul_nonneg (mul_nonneg (hfeas.m_nonneg k l) (hfeas.p_nonneg k l))
          (net.crossGain_nonneg k i j)
    linarith
  have hc_pos : 0 < net.pMax i * net.gain i ⟨i, j⟩ / net.noise :=
    div_pos (mul_pos (net.pMax_pos i) (net.directGain_pos i j)) net.noise_pos
  have hsinr_le : sinr net m p i j ≤ (net.pMax i * net.gain i ⟨i, j⟩ / net.noise) / m i j := by
    rw [sinr_def]
    have h1 : p i j * net.gain i ⟨i, j⟩ / interferenceNoise net m p i j ≤
        p i j * net.gain i ⟨i, j⟩ / net.noise :=
      div_le_div_of_nonneg_left
        (mul_nonneg (hfeas.p_nonneg i j) (net.directGain_pos i j).le) net.noise_pos hI_ge
    have h2 : p i j * net.gain i ⟨i, j⟩ / net.noise =
        (m i j * p i j * net.gain i ⟨i, j⟩ / net.noise) / m i j := by
      field_simp [hm_pos.ne']
    have h3 : (m i j * p i j * net.gain i ⟨i, j⟩ / net.noise) / m i j ≤
        (net.pMax i * net.gain i ⟨i, j⟩ / net.noise) / m i j := by
      refine div_le_div_of_nonneg_right ?_ hm_pos.le
      refine div_le_div_of_nonneg_right ?_ net.noise_pos.le
      exact mul_le_mul_of_nonneg_right hp_bar_le (net.directGain_pos i j).le
    exact h1.trans (h2.le.trans h3)
  have hlog_le : m i j * Real.log (1 + sinr net m p i j) ≤
      Real.log (1 + net.pMax i * net.gain i ⟨i, j⟩ / net.noise) := by
    have hlog1 : m i j * Real.log (1 + sinr net m p i j) ≤
        m i j * Real.log (1 + (net.pMax i * net.gain i ⟨i, j⟩ / net.noise) / m i j) :=
      mul_le_mul_of_nonneg_left
        (Real.log_le_log (by linarith [sinr_nonneg net hfeas.m_nonneg hfeas.p_nonneg i j])
          (by linarith)) hm_pos.le
    have hlog2_le :
        m i j * Real.log (1 + (net.pMax i * net.gain i ⟨i, j⟩ / net.noise) / m i j) ≤
        1 * Real.log (1 + (net.pMax i * net.gain i ⟨i, j⟩ / net.noise) / 1) := by
      rcases hm_le_one.eq_or_lt with hm1 | hlt
      · rw [hm1]
      · exact (perspLog_strictMono_left hc_pos hm_pos hlt).le
    rw [one_mul, div_one] at hlog2_le
    exact hlog1.trans hlog2_le
  rw [cellRate_def]
  have hcoeff : 0 ≤ net.bandwidth / Real.log 2 := div_nonneg net.bandwidth_pos.le hlog2.le
  have heq1 : net.bandwidth * m i j * (Real.log (1 + sinr net m p i j) / Real.log 2) =
      (net.bandwidth / Real.log 2) * (m i j * Real.log (1 + sinr net m p i j)) := by ring
  have heq2 : net.bandwidth * (Real.log (1 + net.pMax i * net.gain i ⟨i, j⟩ / net.noise) /
      Real.log 2) =
      (net.bandwidth / Real.log 2) * Real.log (1 + net.pMax i * net.gain i ⟨i, j⟩ / net.noise) := by
    ring
  rw [heq1, heq2]
  exact mul_le_mul_of_nonneg_left hlog_le hcoeff

/-- **Theorem 6 (Sum-Rate Convergence)** (`\label{rate_convergence}`, Section V-B & Appendix G,
lines 741–746, 1602–1620): for any feasible initial state `s₀` and any admissible optimal BS
solver `solver` of Algorithm 2 (`DTAPC-RM`), all iterates `s^{(n)}`
(`dtapcRMIter net solver order s₀ n`) remain feasible, their sum rates
`sumRate net (s^{(n)}).m (s^{(n)}).p` are monotonically non-decreasing and bounded above, and the
sum-rate sequence converges to a finite limit `R^*`.
For full iterate-vector convergence `(m^{(n)}, p^{(n)}, r^{(n)})`, see
`MultiCellRateMaxConvergence.lean` (`theorem6_dtapcRM_converges` and
`theorem6_dtapcRM_converges_of_subproblemOnly`). -/
theorem theorem6_dtapcRM_sumRate_converges (net : MultiCellNetwork κ)
    {solver : (s : AllocationState κ) → (i : ι) → (κ i → ℝ) × (κ i → ℝ)}
    (hsol : IsOptimalBSRateSolver net solver)
    (order : List ι) {s₀ : AllocationState κ} (hs₀ : s₀.IsFeasible net) :
    (∀ n : ℕ, (dtapcRMIter net solver order s₀ n).IsFeasible net) ∧
    Monotone (fun n : ℕ ↦
      sumRate net (dtapcRMIter net solver order s₀ n).m
        (dtapcRMIter net solver order s₀ n).p) ∧
    ∃ RStar : ℝ,
      Tendsto (fun n : ℕ ↦
        sumRate net (dtapcRMIter net solver order s₀ n).m
          (dtapcRMIter net solver order s₀ n).p) atTop (𝓝 RStar) := by
  have hfeas_all : ∀ n : ℕ, (dtapcRMIter net solver order s₀ n).IsFeasible net := by
    intro n
    induction n with
    | zero => exact hs₀
    | succ k ih =>
      rw [dtapcRMIter_def, Function.iterate_succ_apply']
      exact (dtapcRMList_feasible_and_monotone net hsol order ih).1
  have hmono : Monotone (fun n : ℕ ↦
      sumRate net (dtapcRMIter net solver order s₀ n).m
        (dtapcRMIter net solver order s₀ n).p) := by
    refine monotone_nat_of_le_succ fun n ↦ ?_
    have hstep_eq : dtapcRMIter net solver order s₀ (n + 1) =
        dtapcRMList net solver order (dtapcRMIter net solver order s₀ n) := by
      rw [dtapcRMIter_def, dtapcRMIter_def, Function.iterate_succ_apply']
    rw [hstep_eq]
    exact (dtapcRMList_feasible_and_monotone net hsol order (hfeas_all n)).2
  let U : ℝ := ∑ i : ι, ∑ j : κ i,
    net.bandwidth * (Real.log (1 + net.pMax i * net.gain i ⟨i, j⟩ / net.noise) / Real.log 2)
  have hbdd : BddAbove (Set.range fun n : ℕ ↦
      sumRate net (dtapcRMIter net solver order s₀ n).m
        (dtapcRMIter net solver order s₀ n).p) := by
    refine ⟨U, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact sumRate_le_upperBound_of_feasible net (hfeas_all n)
  exact ⟨hfeas_all, hmono, _, tendsto_atTop_ciSup hmono hbdd⟩

end MultiCellRateMax

end Papers.arxiv_1707_00123
