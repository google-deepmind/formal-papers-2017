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
public import Papers.arxiv_1707_00123.MultiCellPowerMin
public import Papers.arxiv_1707_00123.MultiCellRateMax
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Theorem 6 Tie-Breaking Caveat and Non-Vacuity Domain Witnesses

Constructive verification that:
1. All standing multi-cell optimization hypotheses are jointly non-vacuous on an explicit
   two-cell four-user network (`exists_nontrivial_multicell_witness`) with non-zero cross-cell
   interference, unequal direct channel gains, heterogeneous rate demands, and finite BS power
   budgets, jointly satisfying `theorem2_pm_optimal_conditions`,
   `theorem3_pm_problem_equivalence`, `dtapcPM_converges_and_optimal`,
   `theorem5_multicell_rate_optimality`, `theorem6_dtapcRM_sumRate_converges`, and
   `theorem6_dtapcRM_converges`.
2. Without Appendix B's distinct-effective-gain convention and without restricting the solver
   to depend only on BS `i`'s Problem (22) subproblem data (`IsSubproblemOnlySolver`), an
   admissible optimal solver `IsOptimalBSRateSolver` for Algorithm 2 (`DTAPC-RM`) can fail to
   converge in iterate vectors `(m^{(n)}, p^{(n)}, r^{(n)})`: on a symmetric two-cell network
   where BS 0 serves two identical-gain users with identical rate demands and zero cross-cell
   interference, infinitely many allocations attain BS 0's global maximum, so a state-dependent
   solver inspecting `s.m 0 0` outside Problem (22) can alternate between two optimal allocations
   on consecutive sweeps, producing a feasible period-2 sequence with constant sum rate whose
   `m`-vector diverges. By contrast, `theorem6_dtapcRM_converges` (under distinct best effective
   gains) and `theorem6_dtapcRM_converges_of_subproblemOnly` (for any subproblem-only solver)
   establish full iterate-vector convergence in `MultiCellRateMaxConvergence.lean`.

## Main declarations

- `Papers.arxiv_1707_00123.theorem6_vector_nonconvergence_counterexample`:
  explicit two-cell symmetric equal-gain network, state-dependent admissible
  `IsOptimalBSRateSolver`, and feasible initial state whose `dtapcRMIter` sequence alternates
  with period 2 (`(s^{(2k)}).m 0 0 ≠ (s^{(2k+1)}).m 0 0`) and admits no limit.
- `Papers.arxiv_1707_00123.exists_nontrivial_multicell_witness`:
  concrete non-vacuous two-cell, four-user network satisfying every hypothesis of the paper's
  power-minimization and rate-maximization theorems simultaneously.

## Source correspondence

Anchored to
`Resource_power_TDMA_systems_20170617_version10_final_2.tex`:
- Section V-B & Appendix G, Theorem 6 (`\label{rate_convergence}`, lines 741–746, 1602–1620):
  boundary caveat showing why either Appendix B's distinct-effective-gain convention or a
  subproblem-only deterministic tie-breaking rule is needed for iterate-vector convergence of
  Algorithm 2 (`DTAPC-RM`).
-/

@[expose] public section

open Filter Set
open scoped BigOperators Topology

namespace Papers.arxiv_1707_00123

section Theorem6Counterexample

private abbrev ceKappa : Fin 2 → Type := fun i ↦ Fin (if i = 0 then 2 else 1)

/-- Two-cell counterexample network (`ceNet`):
- BS `0` serves 2 users (`Fin 2`); BS `1` serves 1 user (`Fin 1`).
- Bandwidth `B = 1`, noise `σ² = 1`, direct gains `1`, cross-cell gains `0` (so `effectivePMax`
  equals `pMax` and `effectiveGain = 1`).
- Rate demands `D = 1/2`; power caps `pMax 0 = 3`, `pMax 1 = 1`. -/
private noncomputable def ceNet : MultiCellNetwork ceKappa where
  bandwidth := 1
  noise := 1
  gain k ij := if k = ij.1 then 1 else 0
  rateDemand _ _ := 1 / 2
  pMax i := if i = 0 then 3 else 1
  bandwidth_pos := zero_lt_one
  noise_pos := zero_lt_one
  directGain_pos _ _ := by simp
  crossGain_nonneg k i _ := by
    split_ifs <;> norm_num
  rateDemand_pos _ _ := by norm_num
  pMax_pos i := by
    split_ifs <;> norm_num

private noncomputable def ceM (m00 m01 : ℝ) : ∀ i, ceKappa i → ℝ := fun i j ↦
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ => m00
  | ⟨0, _⟩, ⟨1, _⟩ => m01
  | ⟨1, _⟩, ⟨0, _⟩ => 1

private noncomputable def ceP (p00 p01 : ℝ) : ∀ i, ceKappa i → ℝ := fun i j ↦
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ => p00
  | ⟨0, _⟩, ⟨1, _⟩ => p01
  | ⟨1, _⟩, ⟨0, _⟩ => 1

private noncomputable def ceState (m00 p00 m01 p01 : ℝ) : AllocationState ceKappa :=
  { m := ceM m00 m01
    p := ceP p00 p01
    r := fun i j ↦ cellRate ceNet (ceM m00 m01) (ceP p00 p01) i j }

private lemma ceNet_interference_eq_one {m p : ∀ i, ceKappa i → ℝ} (i : Fin 2) (j : ceKappa i) :
    interferenceNoise ceNet m p i j = 1 := by
  rw [interferenceNoise_def]
  have hsum :
      ∑ k ∈ Finset.univ.erase i, ∑ l : ceKappa k, m k l * p k l * ceNet.gain k ⟨i, j⟩ = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ Finset.sum_eq_zero fun l _ ↦ ?_
    have hki : k ≠ i := (Finset.mem_erase.mp hk).1
    have hgain : ceNet.gain k ⟨i, j⟩ = 0 := by
      dsimp only [ceNet]
      split_ifs with h
      · exact (hki h).elim
      · rfl
    rw [hgain, mul_zero]
  rw [hsum, zero_add]
  rfl

private lemma ceNet_effectiveGain_eq_one {m p : ∀ i, ceKappa i → ℝ} (i : Fin 2) (j : ceKappa i) :
    effectiveGain ceNet m p i j = 1 := by
  rw [effectiveGain_def, ceNet_interference_eq_one]
  dsimp only [ceNet]
  simp

private lemma ceNet_effectivePMax_eq {m p r : ∀ i, ceKappa i → ℝ} (i : Fin 2) :
    effectivePMax ceNet m p r i = ceNet.pMax i := by
  rw [effectivePMax_def]
  dsimp only
  have hempty : ((Finset.univ.erase i).biUnion fun k ↦
      (Finset.univ.filter fun l : ceKappa k ↦ 0 < ceNet.gain i ⟨k, l⟩).image fun l ↦
        crossPowerCap ceNet m p r k l i) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨k, hk, hxl⟩
    rcases Finset.mem_image.mp hxl with ⟨l, hl, _⟩
    have hki : k ≠ i := (Finset.mem_erase.mp hk).1
    have hpos : 0 < ceNet.gain i ⟨k, l⟩ := (Finset.mem_filter.mp hl).2
    have hzero : ceNet.gain i ⟨k, l⟩ = 0 := by
      dsimp only [ceNet]
      split_ifs with h
      · exact (hki h.symm).elim
      · rfl
    linarith
  split_ifs with h
  · exfalso
    exact h.ne_empty hempty
  · rfl

private lemma bs0_persp_upper_bound {m0 m1 p0 p1 : ℝ}
    (hm0 : 0 < m0) (hm1 : 0 < m1) (hm_sum : m0 + m1 ≤ 1)
    (hp0 : 0 ≤ p0) (hp1 : 0 ≤ p1) (hp_sum : p0 + p1 ≤ 3) :
    m0 * Real.log (1 + p0 / m0) + m1 * Real.log (1 + p1 / m1) ≤ Real.log 4 := by
  have hm0_nn : 0 ≤ m0 := hm0.le
  have hm1_nn : 0 ≤ m1 := hm1.le
  have htan0 : m0 * Real.log (1 + p0 / m0) ≤
      m0 * ((1 + p0 / m0) / 4 - 1 + Real.log 4) := by
    refine mul_le_mul_of_nonneg_left ?_ hm0_nn
    have hpos : 0 < (1 + p0 / m0) / 4 := by positivity
    have hlog_div : Real.log ((1 + p0 / m0) / 4) = Real.log (1 + p0 / m0) - Real.log 4 :=
      Real.log_div (by positivity) (by norm_num)
    have hle := Real.log_le_sub_one_of_pos hpos
    linarith
  have htan1 : m1 * Real.log (1 + p1 / m1) ≤
      m1 * ((1 + p1 / m1) / 4 - 1 + Real.log 4) := by
    refine mul_le_mul_of_nonneg_left ?_ hm1_nn
    have hpos : 0 < (1 + p1 / m1) / 4 := by positivity
    have hlog_div : Real.log ((1 + p1 / m1) / 4) = Real.log (1 + p1 / m1) - Real.log 4 :=
      Real.log_div (by positivity) (by norm_num)
    have hle := Real.log_le_sub_one_of_pos hpos
    linarith
  have hsum_eq0 : m0 * ((1 + p0 / m0) / 4 - 1 + Real.log 4) =
      (m0 + p0) / 4 - m0 + m0 * Real.log 4 := by
    field_simp [hm0.ne']
  have hsum_eq1 : m1 * ((1 + p1 / m1) / 4 - 1 + Real.log 4) =
      (m1 + p1) / 4 - m1 + m1 * Real.log 4 := by
    field_simp [hm1.ne']
  have hlog4_ge : 1 ≤ Real.log 4 := by
    have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by
      have hexp := Real.add_one_le_exp (-((1 : ℝ) / 2))
      have hle : Real.exp (1 / 2) ≤ 2 := by
        have hmul := mul_le_mul_of_nonneg_left hexp (Real.exp_pos (1 / 2)).le
        have heid : Real.exp (1 / 2) * Real.exp (-((1 : ℝ) / 2)) = 1 := by
          rw [← Real.exp_add]
          simp
        linarith
      rw [← Real.log_exp (1 / 2)]
      exact Real.log_le_log (Real.exp_pos _) hle
    have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [h4, Real.log_pow]
    norm_num
    linarith
  have hm_nonpos : (m0 + m1 - 1) * (Real.log 4 - 3 / 4) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  nlinarith

private lemma bs1_persp_upper_bound {m0 p0 : ℝ}
    (hm0 : 0 < m0) (hm_le : m0 ≤ 1) (hp0 : 0 ≤ p0) (hp_le : p0 ≤ 1) :
    m0 * Real.log (1 + p0 / m0) ≤ Real.log 2 := by
  have h1 : m0 * Real.log (1 + p0 / m0) ≤ m0 * Real.log (1 + 1 / m0) := by
    refine mul_le_mul_of_nonneg_left ?_ hm0.le
    exact Real.log_le_log (by positivity) (by linarith [div_le_div_of_nonneg_right hp_le hm0.le])
  have h2 : m0 * Real.log (1 + 1 / m0) ≤ 1 * Real.log (1 + 1 / 1) := by
    rcases hm_le.eq_or_lt with rfl | hlt
    · simp
    · exact (perspLog_strictMono_left zero_lt_one hm0 hlt).le
  have h3 : 1 * Real.log (1 + 1 / 1) = Real.log 2 := by norm_num
  linarith

private lemma log4_div_log2 : Real.log 4 / Real.log 2 = 2 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [h4, Real.log_pow]
    norm_num
  rw [hlog4]
  field_simp [hlog2_pos.ne']

private lemma fin2_sum_eq (f : Fin 2 → ℝ) : ∑ j : Fin 2, f j = f 0 + f 1 :=
  Fin.sum_univ_two f

private lemma fin1_sum_eq (f : Fin 1 → ℝ) : ∑ j : Fin 1, f j = f 0 :=
  Fin.sum_univ_one f

private lemma ceState_feasible {m00 m01 : ℝ} (hm00 : 1 / 4 ≤ m00) (hm01 : 1 / 4 ≤ m01)
    (hm_sum : m00 + m01 = 1) :
    (ceState m00 3 m01 3).IsFeasible ceNet := by
  rw [AllocationState.isFeasible_def]
  have hm00_pos : 0 < m00 := by linarith
  have hm01_pos : 0 < m01 := by linarith
  refine
    { m_nonneg := fun i j ↦ by
        fin_cases i <;> fin_cases j <;> dsimp [ceState, ceM] <;> linarith
      p_nonneg := fun i j ↦ by
        fin_cases i <;> fin_cases j <;> dsimp [ceState, ceP] <;> norm_num
      r_nonneg := fun i j ↦ by
        dsimp [ceState]
        rw [cellRate_def, sinr_def, ceNet_interference_eq_one]
        fin_cases i <;> fin_cases j <;> dsimp [ceNet, ceM, ceP]
        · have h13 : (1 : ℝ) + 3 * 1 / 1 = 4 := by norm_num
          rw [one_mul, h13, log4_div_log2]
          linarith
        · have h13 : (1 : ℝ) + 3 * 1 / 1 = 4 := by norm_num
          rw [one_mul, h13, log4_div_log2]
          linarith
        · have h11 : (1 : ℝ) + 1 / 1 = 2 := by norm_num
          have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
          rw [one_mul, h11, div_self hlog2.ne']
          norm_num
      rate_eq := fun _ _ ↦ rfl
      power_le := fun i ↦ by
        fin_cases i
        · change ∑ j : Fin 2, ceM m00 m01 0 j * ceP 3 3 0 j ≤ ceNet.pMax 0
          rw [fin2_sum_eq]
          dsimp [ceNet, ceM, ceP]
          linarith
        · change ∑ j : Fin 1, ceM m00 m01 1 j * ceP 3 3 1 j ≤ ceNet.pMax 1
          rw [fin1_sum_eq]
          dsimp [ceNet, ceM, ceP]
          norm_num
      time_le := fun i ↦ by
        fin_cases i
        · change ∑ j : Fin 2, ceM m00 m01 0 j ≤ 1
          rw [fin2_sum_eq]
          dsimp [ceM]
          linarith
        · change ∑ j : Fin 1, ceM m00 m01 1 j ≤ 1
          rw [fin1_sum_eq]
          dsimp [ceM]
          norm_num
      demand_le := fun i j ↦ by
        dsimp [ceState]
        rw [cellRate_def, sinr_def, ceNet_interference_eq_one]
        fin_cases i <;> fin_cases j <;> dsimp [ceNet, ceM, ceP]
        · have h13 : (1 : ℝ) + 3 * 1 / 1 = 4 := by norm_num
          rw [one_mul, h13, log4_div_log2]
          linarith
        · have h13 : (1 : ℝ) + 3 * 1 / 1 = 4 := by norm_num
          rw [one_mul, h13, log4_div_log2]
          linarith
        · have h11 : (1 : ℝ) + 1 / 1 = 2 := by norm_num
          have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
          rw [one_mul, h11, div_self hlog2.ne']
          norm_num }

private lemma ce_bs0_persp_opt (s : AllocationState ceKappa) {m0 m1 : ℝ}
    (hm0 : 1 / 4 ≤ m0) (hm1 : 1 / 4 ≤ m1) (hm_sum : m0 + m1 = 1) :
    let m_0 : Fin 2 → ℝ := fun j ↦ if j = 0 then m0 else m1
    let pBar_0 : Fin 2 → ℝ := fun j ↦ if j = 0 then 3 * m0 else 3 * m1
    IsFeasibleBSRatePerspSubproblem ceNet s.m s.p s.r 0 m_0 pBar_0 ∧
      ∀ m_0' pBar_0' : Fin 2 → ℝ, IsFeasibleBSRatePerspSubproblem ceNet s.m s.p s.r 0 m_0' pBar_0' →
        ∑ j : Fin 2, ceNet.bandwidth * m_0' j *
          (Real.log (1 + pBar_0' j * effectiveGain ceNet s.m s.p 0 j / m_0' j) /
            Real.log 2) ≤
        ∑ j : Fin 2, ceNet.bandwidth * m_0 j *
          (Real.log (1 + pBar_0 j * effectiveGain ceNet s.m s.p 0 j / m_0 j) /
            Real.log 2) := by
  intro m_0 pBar_0
  have hm0_pos : 0 < m0 := by linarith
  have hm1_pos : 0 < m1 := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpersp : IsFeasibleBSRatePerspSubproblem ceNet s.m s.p s.r 0 m_0 pBar_0 :=
    { m_nonneg := fun j ↦ by
        fin_cases j <;> dsimp [m_0] <;> linarith
      pBar_nonneg := fun j ↦ by
        fin_cases j <;> dsimp [pBar_0] <;> linarith
      demand_le := fun j ↦ by
        rw [ceNet_effectiveGain_eq_one]
        fin_cases j <;> dsimp [ceNet, m_0, pBar_0]
        · have harg : 1 + (3 * m0) * 1 / m0 = 4 := by
            field_simp [hm0_pos.ne']
            ring
          rw [one_mul, harg, log4_div_log2]
          linarith
        · have harg : 1 + (3 * m1) * 1 / m1 = 4 := by
            field_simp [hm1_pos.ne']
            ring
          rw [one_mul, harg, log4_div_log2]
          linarith
      power_le := by
        rw [ceNet_effectivePMax_eq]
        change ∑ j : Fin 2, pBar_0 j ≤ ceNet.pMax 0
        rw [fin2_sum_eq]
        dsimp [ceNet, pBar_0]
        linarith
      time_le := by
        change ∑ j : Fin 2, m_0 j ≤ 1
        rw [fin2_sum_eq]
        dsimp [m_0]
        linarith }
  refine ⟨hpersp, fun m_0' pBar_0' hpersp' ↦ ?_⟩
  have hobj_rhs :
      ∑ j : Fin 2, ceNet.bandwidth * m_0 j *
        (Real.log (1 + pBar_0 j * effectiveGain ceNet s.m s.p 0 j / m_0 j) / Real.log 2) = 2 := by
    rw [fin2_sum_eq, ceNet_effectiveGain_eq_one, ceNet_effectiveGain_eq_one]
    dsimp [ceNet, m_0, pBar_0]
    have h0 : 1 + (3 * m0) * 1 / m0 = 4 := by field_simp [hm0_pos.ne']; ring
    have h1 : 1 + (3 * m1) * 1 / m1 = 4 := by field_simp [hm1_pos.ne']; ring
    rw [one_mul, h0, one_mul, h1, log4_div_log2]
    linarith
  rw [hobj_rhs]
  simp_rw [ceNet_effectiveGain_eq_one]
  rw [fin2_sum_eq]
  dsimp [ceNet]
  have hm0' := hpersp'.m_pos 0
  have hm1' := hpersp'.m_pos 1
  have htime' : ∑ j : Fin 2, m_0' j ≤ 1 := hpersp'.time_le
  rw [fin2_sum_eq] at htime'
  have hpow' : ∑ j : Fin 2, pBar_0' j ≤ effectivePMax ceNet s.m s.p s.r 0 := hpersp'.power_le
  rw [ceNet_effectivePMax_eq, fin2_sum_eq] at hpow'
  dsimp [ceNet] at hpow'
  have hbd := bs0_persp_upper_bound hm0' hm1' htime'
    (hpersp'.pBar_nonneg 0) (hpersp'.pBar_nonneg 1) hpow'
  have heq :
      1 * m_0' 0 * (Real.log (1 + pBar_0' 0 * 1 / m_0' 0) / Real.log 2) +
        1 * m_0' 1 * (Real.log (1 + pBar_0' 1 * 1 / m_0' 1) / Real.log 2) =
      (m_0' 0 * Real.log (1 + pBar_0' 0 / m_0' 0) +
        m_0' 1 * Real.log (1 + pBar_0' 1 / m_0' 1)) / Real.log 2 := by ring
  rw [heq]
  have hlog4 : Real.log 4 / Real.log 2 = 2 := log4_div_log2
  calc
    (m_0' 0 * Real.log (1 + pBar_0' 0 / m_0' 0) +
        m_0' 1 * Real.log (1 + pBar_0' 1 / m_0' 1)) / Real.log 2
      ≤ Real.log 4 / Real.log 2 := div_le_div_of_nonneg_right hbd hlog2_pos.le
    _ = 2 := hlog4

private lemma ce_bs1_persp_opt (s : AllocationState ceKappa) :
    let m_1 : Fin 1 → ℝ := fun _ ↦ 1
    let pBar_1 : Fin 1 → ℝ := fun _ ↦ 1
    IsFeasibleBSRatePerspSubproblem ceNet s.m s.p s.r 1 m_1 pBar_1 ∧
      ∀ m_1' pBar_1' : Fin 1 → ℝ, IsFeasibleBSRatePerspSubproblem ceNet s.m s.p s.r 1 m_1' pBar_1' →
        ∑ j : Fin 1, ceNet.bandwidth * m_1' j *
          (Real.log (1 + pBar_1' j * effectiveGain ceNet s.m s.p 1 j / m_1' j) /
            Real.log 2) ≤
        ∑ j : Fin 1, ceNet.bandwidth * m_1 j *
          (Real.log (1 + pBar_1 j * effectiveGain ceNet s.m s.p 1 j / m_1 j) /
            Real.log 2) := by
  intro m_1 pBar_1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpersp : IsFeasibleBSRatePerspSubproblem ceNet s.m s.p s.r 1 m_1 pBar_1 :=
    { m_nonneg := fun _ ↦ zero_le_one
      pBar_nonneg := fun _ ↦ zero_le_one
      demand_le := fun j ↦ by
        rw [ceNet_effectiveGain_eq_one]
        dsimp [ceNet, m_1, pBar_1]
        have h11 : (1 : ℝ) + 1 / 1 = 2 := by norm_num
        rw [one_mul, one_mul, h11, div_self hlog2_pos.ne']
        norm_num
      power_le := by
        rw [ceNet_effectivePMax_eq]
        change ∑ j : Fin 1, pBar_1 j ≤ ceNet.pMax 1
        rw [fin1_sum_eq]
        dsimp [ceNet, pBar_1]
        norm_num
      time_le := by
        change ∑ j : Fin 1, m_1 j ≤ 1
        rw [fin1_sum_eq] }
  refine ⟨hpersp, fun m_1' pBar_1' hpersp' ↦ ?_⟩
  rw [fin1_sum_eq, fin1_sum_eq]
  simp_rw [ceNet_effectiveGain_eq_one]
  dsimp [ceNet, m_1, pBar_1]
  have h11 : (1 : ℝ) + 1 * 1 / 1 = 2 := by norm_num
  rw [h11, div_self hlog2_pos.ne', one_mul, one_mul, mul_one]
  have hm' := hpersp'.m_pos 0
  have htime' : ∑ j : Fin 1, m_1' j ≤ 1 := hpersp'.time_le
  rw [fin1_sum_eq] at htime'
  have hpow' : ∑ j : Fin 1, pBar_1' j ≤ effectivePMax ceNet s.m s.p s.r 1 := hpersp'.power_le
  rw [ceNet_effectivePMax_eq, fin1_sum_eq] at hpow'
  dsimp [ceNet] at hpow'
  have hbd := bs1_persp_upper_bound hm' htime' (hpersp'.pBar_nonneg 0) hpow'
  have heq : m_1' 0 * (Real.log (1 + pBar_1' 0 / m_1' 0) / Real.log 2) =
      (m_1' 0 * Real.log (1 + pBar_1' 0 / m_1' 0)) / Real.log 2 := by ring
  have h1_eq : (1 : ℝ) * 1 = 1 := one_mul 1
  rw [heq, h1_eq]
  exact (div_le_one hlog2_pos).mpr hbd

private noncomputable def ceSolver :
    (s : AllocationState ceKappa) → (i : Fin 2) → (ceKappa i → ℝ) × (ceKappa i → ℝ)
  | s, ⟨0, _⟩ =>
    if s.m 0 0 = 1 / 4 then
      (fun j ↦ if j = 0 then 3 / 4 else 1 / 4, fun j ↦ if j = 0 then 9 / 4 else 3 / 4)
    else
      (fun j ↦ if j = 0 then 1 / 4 else 3 / 4, fun j ↦ if j = 0 then 3 / 4 else 9 / 4)
  | _, ⟨1, _⟩ => (fun _ ↦ 1, fun _ ↦ 1)

private lemma ceSolver_isOptimal : IsOptimalBSRateSolver ceNet ceSolver := by
  intro s _ i
  rcases i with ⟨_ | _ | n, hn⟩
  · by_cases hm : s.m 0 0 = 1 / 4
    · have hopt := ce_bs0_persp_opt s (by norm_num : (1 : ℝ) / 4 ≤ 3 / 4)
        (by norm_num : (1 : ℝ) / 4 ≤ 1 / 4) (by norm_num : (3 : ℝ) / 4 + 1 / 4 = 1)
      have hsol_eq : ceSolver s ⟨0, hn⟩ =
          (fun j : Fin 2 ↦ if j = 0 then 3 / 4 else 1 / 4,
           fun j : Fin 2 ↦ if j = 0 then 9 / 4 else 3 / 4) :=
        ite_eq_left_iff.mpr fun h ↦ (h hm).elim
      have hm_eq : (ceSolver s ⟨0, hn⟩).1 = fun j : Fin 2 ↦ if j = 0 then 3 / 4 else 1 / 4 :=
        congr_arg Prod.fst hsol_eq
      have hp_eq : (ceSolver s ⟨0, hn⟩).2 =
          fun j : Fin 2 ↦ if j = 0 then (3 : ℝ) * (3 / 4) else 3 * (1 / 4) := by
        rw [congr_arg Prod.snd hsol_eq]
        ext (j : Fin 2)
        by_cases hj : j = 0 <;> simp [hj] <;> norm_num
      change IsFeasibleBSRatePerspSubproblem ceNet s.m s.p s.r 0
          (ceSolver s ⟨0, hn⟩).1 (ceSolver s ⟨0, hn⟩).2 ∧
        ∀ m_i' pBar_i' : Fin 2 → ℝ,
          IsFeasibleBSRatePerspSubproblem ceNet s.m s.p s.r 0 m_i' pBar_i' →
          ∑ j : Fin 2, ceNet.bandwidth * m_i' j *
            (Real.log (1 + pBar_i' j * effectiveGain ceNet s.m s.p 0 j / m_i' j) /
              Real.log 2) ≤
          ∑ j : Fin 2, ceNet.bandwidth * (ceSolver s ⟨0, hn⟩).1 j *
            (Real.log (1 + (ceSolver s ⟨0, hn⟩).2 j * effectiveGain ceNet s.m s.p 0 j /
              (ceSolver s ⟨0, hn⟩).1 j) / Real.log 2)
      rw [hm_eq, hp_eq]
      exact hopt
    · have hopt := ce_bs0_persp_opt s (by norm_num : (1 : ℝ) / 4 ≤ 1 / 4)
        (by norm_num : (1 : ℝ) / 4 ≤ 3 / 4) (by norm_num : (1 : ℝ) / 4 + 3 / 4 = 1)
      have hsol_eq : ceSolver s ⟨0, hn⟩ =
          (fun j : Fin 2 ↦ if j = 0 then 1 / 4 else 3 / 4,
           fun j : Fin 2 ↦ if j = 0 then 3 / 4 else 9 / 4) :=
        ite_eq_right_iff.mpr fun h ↦ (hm h).elim
      have hm_eq : (ceSolver s ⟨0, hn⟩).1 = fun j : Fin 2 ↦ if j = 0 then 1 / 4 else 3 / 4 :=
        congr_arg Prod.fst hsol_eq
      have hp_eq : (ceSolver s ⟨0, hn⟩).2 =
          fun j : Fin 2 ↦ if j = 0 then (3 : ℝ) * (1 / 4) else 3 * (3 / 4) := by
        rw [congr_arg Prod.snd hsol_eq]
        ext (j : Fin 2)
        by_cases hj : j = 0 <;> simp [hj] <;> norm_num
      change IsFeasibleBSRatePerspSubproblem ceNet s.m s.p s.r 0
          (ceSolver s ⟨0, hn⟩).1 (ceSolver s ⟨0, hn⟩).2 ∧
        ∀ m_i' pBar_i' : Fin 2 → ℝ,
          IsFeasibleBSRatePerspSubproblem ceNet s.m s.p s.r 0 m_i' pBar_i' →
          ∑ j : Fin 2, ceNet.bandwidth * m_i' j *
            (Real.log (1 + pBar_i' j * effectiveGain ceNet s.m s.p 0 j / m_i' j) /
              Real.log 2) ≤
          ∑ j : Fin 2, ceNet.bandwidth * (ceSolver s ⟨0, hn⟩).1 j *
            (Real.log (1 + (ceSolver s ⟨0, hn⟩).2 j * effectiveGain ceNet s.m s.p 0 j /
              (ceSolver s ⟨0, hn⟩).1 j) / Real.log 2)
      rw [hm_eq, hp_eq]
      exact hopt
  · exact ce_bs1_persp_opt s
  · omega

private lemma ceStep_01_eq_1 :
    dtapcRMList ceNet ceSolver [0, 1] (ceState (1 / 4) 3 (3 / 4) 3) =
      ceState (3 / 4) 3 (1 / 4) 3 := by
  have hm0 : (ceState (1 / 4) 3 (3 / 4) 3).m 0 0 = 1 / 4 := rfl
  let s1 := dtapcRMStep ceNet ceSolver (ceState (1 / 4) 3 (3 / 4) 3) 0
  let s2 := dtapcRMStep ceNet ceSolver s1 1
  have hs2_eq : dtapcRMList ceNet ceSolver [0, 1] (ceState (1 / 4) 3 (3 / 4) 3) = s2 := by
    rw [dtapcRMList_def]
    rfl
  rw [hs2_eq]
  have hm_eq : s2.m = ceM (3 / 4) (1 / 4) := by
    ext i j
    fin_cases i
    · have hne : (0 : Fin 2) ≠ 1 := by decide
      change (dtapcRMStep ceNet ceSolver s1 1).m 0 j = ceM (3 / 4) (1 / 4) 0 j
      rw [dtapcRMStep_m_ne ceNet ceSolver s1 hne]
      change (dtapcRMStep ceNet ceSolver (ceState (1 / 4) 3 (3 / 4) 3) 0).m 0 j = _
      rw [dtapcRMStep_m_self]
      dsimp only [ceSolver]
      rw [ite_eq_left_iff.mpr fun h ↦ (h hm0).elim]
      fin_cases j <;> norm_num [ceM]
    · change (dtapcRMStep ceNet ceSolver s1 1).m 1 j = ceM (3 / 4) (1 / 4) 1 j
      rw [dtapcRMStep_m_self]
      fin_cases j
      rfl
  have hp_eq : s2.p = ceP 3 3 := by
    ext i j
    fin_cases i
    · have hne : (0 : Fin 2) ≠ 1 := by decide
      change (dtapcRMStep ceNet ceSolver s1 1).p 0 j = ceP 3 3 0 j
      rw [dtapcRMStep_p_ne ceNet ceSolver s1 hne]
      change (dtapcRMStep ceNet ceSolver (ceState (1 / 4) 3 (3 / 4) 3) 0).p 0 j = _
      rw [dtapcRMStep_p_self]
      dsimp only [ceSolver]
      rw [ite_eq_left_iff.mpr fun h ↦ (h hm0).elim]
      fin_cases j <;> norm_num [ceP]
    · change (dtapcRMStep ceNet ceSolver s1 1).p 1 j = ceP 3 3 1 j
      rw [dtapcRMStep_p_self]
      fin_cases j
      norm_num [ceSolver, ceP]
  have hr_eq : s2.r = fun i j ↦ cellRate ceNet (ceM (3 / 4) (1 / 4)) (ceP 3 3) i j := by
    ext i j
    change (dtapcRMStep ceNet ceSolver s1 1).r i j = _
    rw [dtapcRMStep_r]
    change cellRate ceNet s2.m s2.p i j = _
    rw [hm_eq, hp_eq]
  rcases s2 with ⟨m2, p2, r2⟩
  dsimp only at hm_eq hp_eq hr_eq
  subst hm_eq hp_eq hr_eq
  rfl

private lemma ceStep_10_eq_0 :
    dtapcRMList ceNet ceSolver [0, 1] (ceState (3 / 4) 3 (1 / 4) 3) =
      ceState (1 / 4) 3 (3 / 4) 3 := by
  have hm0 : (ceState (3 / 4) 3 (1 / 4) 3).m 0 0 ≠ 1 / 4 := by
    change (3 : ℝ) / 4 ≠ 1 / 4
    norm_num
  let s1 := dtapcRMStep ceNet ceSolver (ceState (3 / 4) 3 (1 / 4) 3) 0
  let s2 := dtapcRMStep ceNet ceSolver s1 1
  have hs2_eq : dtapcRMList ceNet ceSolver [0, 1] (ceState (3 / 4) 3 (1 / 4) 3) = s2 := by
    rw [dtapcRMList_def]
    rfl
  rw [hs2_eq]
  have hm_eq : s2.m = ceM (1 / 4) (3 / 4) := by
    ext i j
    fin_cases i
    · have hne : (0 : Fin 2) ≠ 1 := by decide
      change (dtapcRMStep ceNet ceSolver s1 1).m 0 j = ceM (1 / 4) (3 / 4) 0 j
      rw [dtapcRMStep_m_ne ceNet ceSolver s1 hne]
      change (dtapcRMStep ceNet ceSolver (ceState (3 / 4) 3 (1 / 4) 3) 0).m 0 j = _
      rw [dtapcRMStep_m_self]
      dsimp only [ceSolver]
      rw [ite_eq_right_iff.mpr fun h ↦ (hm0 h).elim]
      fin_cases j <;> norm_num [ceM]
    · change (dtapcRMStep ceNet ceSolver s1 1).m 1 j = ceM (1 / 4) (3 / 4) 1 j
      rw [dtapcRMStep_m_self]
      fin_cases j
      rfl
  have hp_eq : s2.p = ceP 3 3 := by
    ext i j
    fin_cases i
    · have hne : (0 : Fin 2) ≠ 1 := by decide
      change (dtapcRMStep ceNet ceSolver s1 1).p 0 j = ceP 3 3 0 j
      rw [dtapcRMStep_p_ne ceNet ceSolver s1 hne]
      change (dtapcRMStep ceNet ceSolver (ceState (3 / 4) 3 (1 / 4) 3) 0).p 0 j = _
      rw [dtapcRMStep_p_self]
      dsimp only [ceSolver]
      rw [ite_eq_right_iff.mpr fun h ↦ (hm0 h).elim]
      fin_cases j <;> norm_num [ceP]
    · change (dtapcRMStep ceNet ceSolver s1 1).p 1 j = ceP 3 3 1 j
      rw [dtapcRMStep_p_self]
      fin_cases j
      norm_num [ceSolver, ceP]
  have hr_eq : s2.r = fun i j ↦ cellRate ceNet (ceM (1 / 4) (3 / 4)) (ceP 3 3) i j := by
    ext i j
    change (dtapcRMStep ceNet ceSolver s1 1).r i j = _
    rw [dtapcRMStep_r]
    change cellRate ceNet s2.m s2.p i j = _
    rw [hm_eq, hp_eq]
  rcases s2 with ⟨m2, p2, r2⟩
  dsimp only at hm_eq hp_eq hr_eq
  subst hm_eq hp_eq hr_eq
  rfl

/-- **Theorem 6 tie-breaking caveat** (`\label{rate_convergence}`, Section V-B & Appendix G,
lines 741–746, 1602–1620): while `theorem6_dtapcRM_converges` establishes full iterate-vector
convergence under Appendix B's distinct-effective-gain convention and
`theorem6_dtapcRM_converges_of_subproblemOnly` establishes full iterate-vector convergence for any
subproblem-only deterministic solver, both assumptions are genuinely needed for vector convergence.
On a feasible 2-cell network whose cell `0` has equal effective channel gains
(`g_{00} = g_{01} = 1`, violating Appendix B's distinct-gain convention), a state-dependent
admissible `IsOptimalBSRateSolver` that inspects `s.m 0 0` outside Problem (22) keeps all iterates
feasible with constant sum rate `3`, yet `(s^{(n)}).m 0 0` alternates between `1/4` (for even `n`)
and `3/4` (for odd `n`) and therefore admits no limit. -/
theorem theorem6_vector_nonconvergence_counterexample :
    ∃ (κ : Fin 2 → Type) (_ : ∀ i, Fintype (κ i)) (_ : ∀ i, Nonempty (κ i))
      (net : MultiCellNetwork κ)
      (solver : (s : AllocationState κ) → (i : Fin 2) → (κ i → ℝ) × (κ i → ℝ))
      (s₀ : AllocationState κ) (j₀ : κ 0),
      IsOptimalBSRateSolver net solver ∧
      s₀.IsFeasible net ∧
      (∀ n : ℕ, (dtapcRMIter net solver (List.finRange 2) s₀ n).IsFeasible net) ∧
      (∀ k : ℕ,
        (dtapcRMIter net solver (List.finRange 2) s₀ (2 * k)).m 0 j₀ ≠
        (dtapcRMIter net solver (List.finRange 2) s₀ (2 * k + 1)).m 0 j₀) ∧
      ¬ ∃ lim : ℝ,
        Tendsto (fun n ↦ (dtapcRMIter net solver (List.finRange 2) s₀ n).m 0 j₀)
          atTop (𝓝 lim) := by
  let sA := ceState (1 / 4) 3 (3 / 4) 3
  let sB := ceState (3 / 4) 3 (1 / 4) 3
  have hsA_feas : sA.IsFeasible ceNet :=
    ceState_feasible (by norm_num) (by norm_num) (by norm_num)
  have hfin2 : List.finRange 2 = [0, 1] := rfl
  have hperiod : ∀ k : ℕ,
      dtapcRMIter ceNet ceSolver (List.finRange 2) sA (2 * k) = sA ∧
      dtapcRMIter ceNet ceSolver (List.finRange 2) sA (2 * k + 1) = sB := by
    intro k
    induction k with
    | zero =>
      refine ⟨rfl, ?_⟩
      rw [dtapcRMIter_def, hfin2]
      exact ceStep_01_eq_1
    | succ k ih =>
      have heven : dtapcRMIter ceNet ceSolver (List.finRange 2) sA (2 * (k + 1)) = sA := by
        rw [dtapcRMIter_def, show 2 * (k + 1) = (2 * k + 1) + 1 by ring,
          Function.iterate_succ_apply', ← dtapcRMIter_def, ih.2, hfin2]
        exact ceStep_10_eq_0
      have hodd : dtapcRMIter ceNet ceSolver (List.finRange 2) sA (2 * (k + 1) + 1) = sB := by
        rw [dtapcRMIter_def, Function.iterate_succ_apply', ← dtapcRMIter_def, heven, hfin2]
        exact ceStep_01_eq_1
      exact ⟨heven, hodd⟩
  refine ⟨ceKappa, inferInstance, inferInstance, ceNet, ceSolver, sA,
    (⟨0, by decide⟩ : ceKappa 0), ceSolver_isOptimal, hsA_feas, ?_, ?_, ?_⟩
  · exact (theorem6_dtapcRM_sumRate_converges ceNet ceSolver_isOptimal
      (List.finRange 2) hsA_feas).1
  · intro k
    rw [(hperiod k).1, (hperiod k).2]
    change (1 : ℝ) / 4 ≠ 3 / 4
    norm_num
  · rintro ⟨lim, hlim⟩
    have heven_lim : Tendsto
        (fun k ↦ (dtapcRMIter ceNet ceSolver (List.finRange 2) sA (2 * k)).m 0
          (⟨0, by decide⟩ : ceKappa 0))
        atTop (𝓝 lim) :=
      hlim.comp (tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun k hk ↦ by omega⟩)
    have hodd_lim : Tendsto
        (fun k ↦ (dtapcRMIter ceNet ceSolver (List.finRange 2) sA (2 * k + 1)).m 0
          (⟨0, by decide⟩ : ceKappa 0))
        atTop (𝓝 lim) :=
      hlim.comp (tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun k hk ↦ by omega⟩)
    have heven_const :
        (fun k ↦ (dtapcRMIter ceNet ceSolver (List.finRange 2) sA (2 * k)).m 0
          (⟨0, by decide⟩ : ceKappa 0)) =
        fun _ ↦ (1 : ℝ) / 4 := by
      ext k
      rw [(hperiod k).1]
      rfl
    have hodd_const :
        (fun k ↦ (dtapcRMIter ceNet ceSolver (List.finRange 2) sA (2 * k + 1)).m 0
          (⟨0, by decide⟩ : ceKappa 0)) =
        fun _ ↦ (3 : ℝ) / 4 := by
      ext k
      rw [(hperiod k).2]
      rfl
    rw [heven_const] at heven_lim
    rw [hodd_const] at hodd_lim
    have h14 : (1 : ℝ) / 4 = lim := tendsto_const_nhds_iff.mp heven_lim
    have h34 : (3 : ℝ) / 4 = lim := tendsto_const_nhds_iff.mp hodd_lim
    linarith

end Theorem6Counterexample

section NonVacuityWitness

/-- Explicit 2-cell, 4-user domain network (`witNet`) with non-zero asymmetric cross-cell
interference (`gain k ⟨i, j⟩ > 0` for `k ≠ i`), heterogeneous user channel gains inside every
cell, heterogeneous rate demands, and finite BS power budgets:
- `B = 1`, `σ² = 1`
- Direct gains: `(0, 0) ↦ 2`, `(0, 1) ↦ 1`, `(1, 0) ↦ 3`, `(1, 1) ↦ 1`
- Cross gains: `1` between cell `0` and cell `1`
- Rate demands: `(0, 0) ↦ 1/2`, `(0, 1) ↦ 1/4`, `(1, 0) ↦ 1/2`, `(1, 1) ↦ 1/4`
- Power budgets: `pMax 0 = 10`, `pMax 1 = 10` -/
private noncomputable def witNet : MultiCellNetwork (fun _ : Fin 2 ↦ Fin 2) where
  bandwidth := 1
  noise := 1
  gain k ij :=
    match k, ij.1, ij.2 with
    | 0, 0, 0 => 2
    | 0, 0, 1 => 1
    | 1, 1, 0 => 3
    | 1, 1, 1 => 1
    | _, _, _ => 1
  rateDemand _ j := if j = 0 then 1 / 2 else 1 / 4
  pMax _ := 10
  bandwidth_pos := zero_lt_one
  noise_pos := zero_lt_one
  directGain_pos i j := by
    fin_cases i <;> fin_cases j <;> norm_num
  crossGain_nonneg k i j := by
    fin_cases k <;> fin_cases i <;> fin_cases j <;> norm_num
  rateDemand_pos _ j := by
    split_ifs <;> norm_num
  pMax_pos _ := by norm_num

/-- **Joint Non-Vacuity Domain Witness**: constructs an explicit non-degenerate multi-cell network
`witNet` (2 cells, 2 users per cell, non-zero cross-cell interference, strictly distinct intra-cell
channel gains `g_{0,0} = 2 > 1 = g_{0,1}` and `g_{1,0} = 3 > 1 = g_{1,1}`, heterogeneous rate
demands, finite power budgets) together with a concrete feasible allocation `(m₀, p₀, r₀)`,
verifying that ALL hypotheses of the paper's main theorems hold simultaneously:
1. Feasibility of Problem (3) (`IsFeasibleMultiCell`) and Problem (15) (`IsFeasibleReducedPM`);
2. Global optimality and convergence of Algorithm 1 (`DTAPC-PM`:
   `dtapcPM_converges_and_optimal`);
3. Existence of an admissible optimal solver for Algorithm 2 (`DTAPC-RM`:
   `exists_optimalBSRateSolver`) and monotone convergence of its iterates from `s₀`
   (`theorem6_dtapcRM_sumRate_converges` and `theorem6_dtapcRM_converges`);
4. Strict best-effective-channel separation in Theorem 5 (`effectiveGain witNet m₀ p₀ i 1 <
   effectiveGain witNet m₀ p₀ i 0`) and its per-BS optimality conclusion. -/
theorem exists_nontrivial_multicell_witness :
    ∃ (net : MultiCellNetwork (fun _ : Fin 2 ↦ Fin 2))
      (m₀ p₀ r₀ : Fin 2 → Fin 2 → ℝ),
      (∃ k i j, k ≠ i ∧ 0 < net.gain k ⟨i, j⟩) ∧
      IsFeasibleMultiCell net m₀ p₀ r₀ ∧
      (∀ i : Fin 2, effectiveGain net m₀ p₀ i 1 < effectiveGain net m₀ p₀ i 0) ∧
      (∃ qStar : Fin 2 → ℝ,
        powerMinInterference net qStar = qStar ∧
        Tendsto (dtapcPMIter net) atTop (𝓝 qStar)) ∧
      (∃ solver, IsOptimalBSRateSolver net solver ∧
        ∃ RStar : ℝ,
          Tendsto (fun n ↦
            sumRate net (dtapcRMIter net solver (List.finRange 2)
              { m := m₀, p := p₀, r := r₀ } n).m
              (dtapcRMIter net solver (List.finRange 2)
              { m := m₀, p := p₀, r := r₀ } n).p) atTop (𝓝 RStar)) := by
  let m₀ : ∀ i : Fin 2, Fin 2 → ℝ := fun _ _ ↦ 1 / 2
  let p₀ : ∀ i : Fin 2, Fin 2 → ℝ := fun i j ↦
    match i, j with
    | 0, 0 => 2
    | 0, 1 => 4
    | 1, 0 => 3 / 2
    | 1, 1 => 4
  let r₀ : ∀ i : Fin 2, Fin 2 → ℝ := fun i j ↦ cellRate witNet m₀ p₀ i j
  have hcell_pow0 : ∑ l : Fin 2, m₀ 0 l * p₀ 0 l = 3 := by
    rw [Fin.sum_univ_two]
    dsimp [m₀, p₀]
    norm_num
  have hcell_pow1 : ∑ l : Fin 2, m₀ 1 l * p₀ 1 l = 11 / 4 := by
    rw [Fin.sum_univ_two]
    dsimp [m₀, p₀]
    norm_num
  have hI00 : interferenceNoise witNet m₀ p₀ 0 0 = 15 / 4 := by
    rw [interferenceNoise_def]
    have h0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
    rw [h0, Finset.sum_singleton, Fin.sum_univ_two]
    dsimp [witNet, m₀, p₀]
    norm_num
  have hI01 : interferenceNoise witNet m₀ p₀ 0 1 = 15 / 4 := by
    rw [interferenceNoise_def]
    have h0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
    rw [h0, Finset.sum_singleton, Fin.sum_univ_two]
    dsimp [witNet, m₀, p₀]
    norm_num
  have hI10 : interferenceNoise witNet m₀ p₀ 1 0 = 4 := by
    rw [interferenceNoise_def]
    have h1 : Finset.univ.erase (1 : Fin 2) = {0} := by decide
    rw [h1, Finset.sum_singleton, Fin.sum_univ_two]
    dsimp [witNet, m₀, p₀]
    norm_num
  have hI11 : interferenceNoise witNet m₀ p₀ 1 1 = 4 := by
    rw [interferenceNoise_def]
    have h1 : Finset.univ.erase (1 : Fin 2) = {0} := by decide
    rw [h1, Finset.sum_singleton, Fin.sum_univ_two]
    dsimp [witNet, m₀, p₀]
    norm_num
  have hsinr_ge1 : ∀ i j, 1 ≤ sinr witNet m₀ p₀ i j := by
    intro i j
    rw [sinr_def]
    fin_cases i
    · fin_cases j
      · change 1 ≤ p₀ ((fun x ↦ x) ⟨0, by decide⟩) ((fun x ↦ x) ⟨0, by decide⟩) *
            witNet.gain ((fun x ↦ x) ⟨0, by decide⟩)
              ⟨(fun x ↦ x) ⟨0, by decide⟩, (fun x ↦ x) ⟨0, by decide⟩⟩ /
          interferenceNoise witNet m₀ p₀ ((fun x ↦ x) ⟨0, by decide⟩) ((fun x ↦ x) ⟨0, by decide⟩)
        have hI : interferenceNoise witNet m₀ p₀ ((fun x ↦ x) ⟨0, by decide⟩)
            ((fun x ↦ x) ⟨0, by decide⟩) = 15 / 4 := hI00
        have hp_val : p₀ ((fun x ↦ x) ⟨0, by decide⟩) ((fun x ↦ x) ⟨0, by decide⟩) = 2 := rfl
        have hg_val : witNet.gain ((fun x ↦ x) ⟨0, by decide⟩)
            ⟨(fun x ↦ x) ⟨0, by decide⟩, (fun x ↦ x) ⟨0, by decide⟩⟩ = 2 := rfl
        rw [hI, hp_val, hg_val]
        linarith
      · change 1 ≤ p₀ ((fun x ↦ x) ⟨0, by decide⟩) ((fun x ↦ x) ⟨1, by decide⟩) *
            witNet.gain ((fun x ↦ x) ⟨0, by decide⟩)
              ⟨(fun x ↦ x) ⟨0, by decide⟩, (fun x ↦ x) ⟨1, by decide⟩⟩ /
          interferenceNoise witNet m₀ p₀ ((fun x ↦ x) ⟨0, by decide⟩) ((fun x ↦ x) ⟨1, by decide⟩)
        have hI : interferenceNoise witNet m₀ p₀ ((fun x ↦ x) ⟨0, by decide⟩)
            ((fun x ↦ x) ⟨1, by decide⟩) = 15 / 4 := hI01
        have hp_val : p₀ ((fun x ↦ x) ⟨0, by decide⟩) ((fun x ↦ x) ⟨1, by decide⟩) = 4 := rfl
        have hg_val : witNet.gain ((fun x ↦ x) ⟨0, by decide⟩)
            ⟨(fun x ↦ x) ⟨0, by decide⟩, (fun x ↦ x) ⟨1, by decide⟩⟩ = 1 := rfl
        rw [hI, hp_val, hg_val]
        linarith
    · fin_cases j
      · change 1 ≤ p₀ ((fun x ↦ x) ⟨1, by decide⟩) ((fun x ↦ x) ⟨0, by decide⟩) *
            witNet.gain ((fun x ↦ x) ⟨1, by decide⟩)
              ⟨(fun x ↦ x) ⟨1, by decide⟩, (fun x ↦ x) ⟨0, by decide⟩⟩ /
          interferenceNoise witNet m₀ p₀ ((fun x ↦ x) ⟨1, by decide⟩) ((fun x ↦ x) ⟨0, by decide⟩)
        have hI : interferenceNoise witNet m₀ p₀ ((fun x ↦ x) ⟨1, by decide⟩)
            ((fun x ↦ x) ⟨0, by decide⟩) = 4 := hI10
        have hp_val : p₀ ((fun x ↦ x) ⟨1, by decide⟩) ((fun x ↦ x) ⟨0, by decide⟩) = 3 / 2 := rfl
        have hg_val : witNet.gain ((fun x ↦ x) ⟨1, by decide⟩)
            ⟨(fun x ↦ x) ⟨1, by decide⟩, (fun x ↦ x) ⟨0, by decide⟩⟩ = 3 := rfl
        rw [hI, hp_val, hg_val]
        linarith
      · change 1 ≤ p₀ ((fun x ↦ x) ⟨1, by decide⟩) ((fun x ↦ x) ⟨1, by decide⟩) *
            witNet.gain ((fun x ↦ x) ⟨1, by decide⟩)
              ⟨(fun x ↦ x) ⟨1, by decide⟩, (fun x ↦ x) ⟨1, by decide⟩⟩ /
          interferenceNoise witNet m₀ p₀ ((fun x ↦ x) ⟨1, by decide⟩) ((fun x ↦ x) ⟨1, by decide⟩)
        have hI : interferenceNoise witNet m₀ p₀ ((fun x ↦ x) ⟨1, by decide⟩)
            ((fun x ↦ x) ⟨1, by decide⟩) = 4 := hI11
        have hp_val : p₀ ((fun x ↦ x) ⟨1, by decide⟩) ((fun x ↦ x) ⟨1, by decide⟩) = 4 := rfl
        have hg_val : witNet.gain ((fun x ↦ x) ⟨1, by decide⟩)
            ⟨(fun x ↦ x) ⟨1, by decide⟩, (fun x ↦ x) ⟨1, by decide⟩⟩ = 1 := rfl
        rw [hI, hp_val, hg_val]
        linarith
  have hdem : ∀ i j, witNet.rateDemand i j ≤ r₀ i j := by
    intro i j
    dsimp only [r₀]
    rw [cellRate_def]
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog_ge : Real.log 2 ≤ Real.log (1 + sinr witNet m₀ p₀ i j) :=
      Real.log_le_log (by norm_num) (by linarith [hsinr_ge1 i j])
    have hlog2_ge1 : 1 ≤ Real.log (1 + sinr witNet m₀ p₀ i j) / Real.log 2 :=
      (one_le_div hlog2_pos).mpr hlog_ge
    fin_cases j
    · have hm : m₀ i ((fun x ↦ x) ⟨0, by decide⟩) = 1 / 2 := rfl
      have hB : witNet.bandwidth = 1 := rfl
      have hD : witNet.rateDemand i ((fun x ↦ x) ⟨0, by decide⟩) = 1 / 2 := rfl
      rw [hm, hB, hD]
      have hpos : (0 : ℝ) ≤ 1 * (1 / 2) := by norm_num
      have hmul := mul_le_mul_of_nonneg_left hlog2_ge1 hpos
      linarith
    · have hm : m₀ i ((fun x ↦ x) ⟨1, by decide⟩) = 1 / 2 := rfl
      have hB : witNet.bandwidth = 1 := rfl
      have hD : witNet.rateDemand i ((fun x ↦ x) ⟨1, by decide⟩) = 1 / 4 := rfl
      rw [hm, hB, hD]
      have hpos : (0 : ℝ) ≤ 1 * (1 / 2) := by norm_num
      have hmul := mul_le_mul_of_nonneg_left hlog2_ge1 hpos
      linarith
  have hfeas : IsFeasibleMultiCell witNet m₀ p₀ r₀ :=
    { m_nonneg := fun _ _ ↦ by dsimp [m₀]; norm_num
      p_nonneg := fun i j ↦ by
        fin_cases i <;> fin_cases j <;> dsimp [p₀] <;> norm_num
      r_nonneg := fun i j ↦ (witNet.rateDemand_pos i j).le.trans (hdem i j)
      rate_eq := fun _ _ ↦ rfl
      power_le := fun i ↦ by
        fin_cases i
        · change ∑ l : Fin 2, m₀ 0 l * p₀ 0 l ≤ witNet.pMax 0
          dsimp [witNet]; linarith [hcell_pow0]
        · change ∑ l : Fin 2, m₀ 1 l * p₀ 1 l ≤ witNet.pMax 1
          dsimp [witNet]; linarith [hcell_pow1]
      time_le := fun i ↦ by
        rw [Fin.sum_univ_two]
        dsimp [m₀]
        norm_num
      demand_le := hdem }
  have hgain_sep : ∀ i : Fin 2,
      effectiveGain witNet m₀ p₀ i 1 < effectiveGain witNet m₀ p₀ i 0 := by
    intro i
    rw [effectiveGain_def, effectiveGain_def]
    fin_cases i
    · change witNet.gain 0 ⟨0, 1⟩ / interferenceNoise witNet m₀ p₀ 0 1 <
        witNet.gain 0 ⟨0, 0⟩ / interferenceNoise witNet m₀ p₀ 0 0
      rw [hI00, hI01]; dsimp [witNet]; norm_num
    · change witNet.gain 1 ⟨1, 1⟩ / interferenceNoise witNet m₀ p₀ 1 1 <
        witNet.gain 1 ⟨1, 0⟩ / interferenceNoise witNet m₀ p₀ 1 0
      rw [hI10, hI11]; dsimp [witNet]; norm_num
  obtain ⟨qStar, _, hfix, htend_pm, _⟩ := dtapcPM_converges_and_optimal witNet ⟨m₀, p₀, r₀, hfeas⟩
  obtain ⟨solver, hsol⟩ := exists_optimalBSRateSolver witNet
  let s₀ : AllocationState (fun _ : Fin 2 ↦ Fin 2) := { m := m₀, p := p₀, r := r₀ }
  have hs₀_feas : s₀.IsFeasible witNet := hfeas
  obtain ⟨_, _, RStar, htend_rm⟩ :=
    theorem6_dtapcRM_sumRate_converges witNet hsol (List.finRange 2) hs₀_feas
  refine ⟨witNet, m₀, p₀, r₀, ⟨0, 1, 0, by decide, by dsimp [witNet]; norm_num⟩,
    hfeas, hgain_sep, ⟨qStar, hfix, htend_pm⟩, ⟨solver, hsol, RStar, htend_rm⟩⟩

end NonVacuityWitness

end Papers.arxiv_1707_00123
