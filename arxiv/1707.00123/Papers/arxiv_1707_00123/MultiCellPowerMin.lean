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

public import PaperLib.Optimization.MonotoneOperator.StandardInterference
public import Papers.arxiv_1707_00123.Defs
public import Papers.arxiv_1707_00123.LambertInverse
public import Papers.arxiv_1707_00123.SingleCell
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field

/-!
# Multi-Cell Sum Power Minimization and Algorithm DTAPC-PM (Section IV & Appendices C–F)

Complete formalization of Section IV and Appendices C, D, E, and F of Zhaohui Yang, Cunhua Pan,
Wei Xu, Hao Xu, and Ming Chen, *Joint Time Allocation and Power Control in Multi-Cell Networks
with Load Coupling: Energy Saving and Rate Improvement* (`arXiv:1707.00123v1`), covering
Theorems 2, 3, and 4, Corollaries 1–4, and the convergence and global optimality of the
Distributed Time Allocation and Power Control for Power Minimization (`DTAPC-PM`) algorithm.

## Main declarations

- `Papers.arxiv_1707_00123.theorem2_pm_optimal_conditions`:
  Theorem 2 (`\label{theoremopcmp}`) proving that every global sum-power minimizer of Problem (3)
  satisfies `r^* = net.rateDemand` and `∑_{j} m_{ij}^* = 1` for every cell `i`.
- `Papers.arxiv_1707_00123.cellPMNetwork`, `Papers.arxiv_1707_00123.powerMinInterference`,
  `Papers.arxiv_1707_00123.powerMinOptTime`:
  per-BS convex subproblem Problem (18) (`\label{max1_3}`) and induced interference map `v(q)`.
- `Papers.arxiv_1707_00123.theorem4_isStandardInterference`:
  Theorem 4 (`\label{theorempower1}`) and Appendix D proving `Optimization.IsStandardInterference`
  for `powerMinInterference net`.
- `Papers.arxiv_1707_00123.corollary1_dtapcPM_converges_of_subinvariant`,
  `Papers.arxiv_1707_00123.corollary2_feasible_iff_exists_fixedPoint`,
  `Papers.arxiv_1707_00123.corollary3_unique_optimal_solution`,
  `Papers.arxiv_1707_00123.corollary4_componentwise_minimum`:
  Corollaries 1–4 and Appendices E–F.
- `Papers.arxiv_1707_00123.theorem3_pm_problem_equivalence`:
  Theorem 3 and Appendix C establishing equivalence between Problem (3) (`IsFeasibleMultiCell`)
  and the reduced problem Problem (15) (`IsFeasibleReducedPM`).
- `Papers.arxiv_1707_00123.dtapcPMIter`,
  `Papers.arxiv_1707_00123.dtapcPM_converges_and_optimal`:
  Algorithm 1 (`DTAPC-PM`) initialized at `q^{(0)} = net.pMax` and its convergence to the unique
  global optimal solution of Problem (3).

## Source correspondence

Anchored to
`Resource_power_TDMA_systems_20170617_version10_final_2.tex`:
- Section IV-A, Theorem 2 (`\label{theoremopcmp}`, lines 321–323): `theorem2_pm_optimal_conditions`.
- Section IV-B & Appendix C, Theorem 3 (`\label{max1_2}`, lines 361–382, 1406–1437):
  `feasibleMultiCell_to_reducedPM`, `reducedPM_tight_of_optimal`,
  `reducedPM_tight_to_feasibleMultiCell`, `theorem3_pm_problem_equivalence`.
- Section IV-B, Eqs. (18)–(20) & Algorithm 1 (`\label{max1_3}`, `\label{eq11}`, lines 437–503):
  `cellPMNetwork`, `powerMinInterference`, `powerMinOptTime`, `dtapcPMIter`.
- Section IV-C & Appendix D, Theorem 4 (`\label{theorempower1}`, lines 533–535, 1438–1536):
  `theorem4_isStandardInterference`.
- Section IV-C & Appendices E–F, Corollaries 1–4 (lines 541–567, 1537–1594):
  `corollary1_dtapcPM_converges_of_subinvariant`, `corollary2_feasible_iff_exists_fixedPoint`,
  `corollary3_unique_optimal_solution`, `corollary4_componentwise_minimum`,
  `dtapcPM_converges_and_optimal`.
-/

@[expose] public section

open Filter Set Optimization
open scoped BigOperators Topology

namespace Papers.arxiv_1707_00123

section MultiCellPowerMin

variable {ι : Type*} {κ : ι → Type*}
  [Fintype ι] [Nonempty ι] [DecidableEq ι]
  [∀ i, Fintype (κ i)] [∀ i, Nonempty (κ i)]

/-! ### Helper Bridges Between `cellRate` and `reqPowerPerTime` -/

/-- Exact rate identity: when `m_{ij} > 0`, `q ≥ 0` satisfies `q_k = ∑_l m_{kl} p_{kl}` for all
`k ≠ i`, and `p_{ij} = reqPowerPerTime net m q i j`, user `(i, j)` achieves exact rate demand
`cellRate net m p i j = net.rateDemand i j`. -/
theorem cellRate_eq_rateDemand_of_reqPowerPerTime (net : MultiCellNetwork κ)
    {m p : ∀ i, κ i → ℝ} {q : ι → ℝ} {i : ι} {j : κ i}
    (hm_pos : 0 < m i j) (hq_nn : ∀ k, 0 ≤ q k)
    (hq_eq : ∀ k, k ≠ i → q k = ∑ l : κ k, m k l * p k l)
    (hp_eq : p i j = reqPowerPerTime net m q i j) :
    cellRate net m p i j = net.rateDemand i j := by
  have hI_eq : interferenceNoise net m p i j =
      (∑ k ∈ Finset.univ.erase i, q k * net.gain k ⟨i, j⟩) + net.noise := by
    rw [interferenceNoise_def]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hki : k ≠ i := (Finset.mem_erase.mp hk).1
    rw [hq_eq k hki, Finset.sum_mul]
  have hI_pos : 0 < (∑ k ∈ Finset.univ.erase i, q k * net.gain k ⟨i, j⟩) + net.noise := by
    have hsum : 0 ≤ ∑ k ∈ Finset.univ.erase i, q k * net.gain k ⟨i, j⟩ :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (hq_nn k) (net.crossGain_nonneg k i j)
    linarith [net.noise_pos]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hB := net.bandwidth_pos
  have hg := net.directGain_pos i j
  rw [cellRate_def, sinr_def, hI_eq, hp_eq, reqPowerPerTime_def]
  have hsinr :
      ((∑ k ∈ Finset.univ.erase i, q k * net.gain k ⟨i, j⟩ + net.noise) / net.gain i ⟨i, j⟩ *
        (Real.exp (Real.log 2 * net.rateDemand i j / (net.bandwidth * m i j)) - 1) *
          net.gain i ⟨i, j⟩) /
        (∑ k ∈ Finset.univ.erase i, q k * net.gain k ⟨i, j⟩ + net.noise) =
      Real.exp (Real.log 2 * net.rateDemand i j / (net.bandwidth * m i j)) - 1 := by
    field_simp [hg.ne', hI_pos.ne']
  rw [hsinr]
  have h1 : 1 + (Real.exp (Real.log 2 * net.rateDemand i j / (net.bandwidth * m i j)) - 1) =
      Real.exp (Real.log 2 * net.rateDemand i j / (net.bandwidth * m i j)) := by ring
  rw [h1, Real.log_exp]
  field_simp [hB.ne', hm_pos.ne', hlog2.ne']

/-- Lower bound on `p_{ij}` from `D_{ij} ≤ cellRate net m p i j`: when `q_k = ∑_l m_{kl} p_{kl}`,
`reqPowerPerTime net m q i j ≤ p_{ij}`, with equality iff `cellRate net m p i j = D_{ij}`. -/
theorem reqPowerPerTime_le_of_demand_le (net : MultiCellNetwork κ)
    {m p : ∀ i, κ i → ℝ} {i : ι} {j : κ i}
    (hm_nn : ∀ s t, 0 ≤ m s t) (hp_nn : ∀ s t, 0 ≤ p s t)
    (hm_pos : 0 < m i j)
    (hdem : net.rateDemand i j ≤ cellRate net m p i j) :
    reqPowerPerTime net m (fun k ↦ ∑ l : κ k, m k l * p k l) i j ≤ p i j ∧
      (reqPowerPerTime net m (fun k ↦ ∑ l : κ k, m k l * p k l) i j = p i j ↔
        cellRate net m p i j = net.rateDemand i j) := by
  let q : ι → ℝ := fun k ↦ ∑ l : κ k, m k l * p k l
  have hq_nn : ∀ k, 0 ≤ q k := fun k ↦
    Finset.sum_nonneg fun l _ ↦ mul_nonneg (hm_nn k l) (hp_nn k l)
  have hI_eq : interferenceNoise net m p i j =
      (∑ k ∈ Finset.univ.erase i, q k * net.gain k ⟨i, j⟩) + net.noise := by
    rw [interferenceNoise_def]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [q]
    rw [Finset.sum_mul]
  have hI_pos : 0 < interferenceNoise net m p i j := interferenceNoise_pos net hm_nn hp_nn i j
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hB := net.bandwidth_pos
  have hg := net.directGain_pos i j
  have hsinr_nn : 0 ≤ sinr net m p i j := sinr_nonneg net hm_nn hp_nn i j
  have hBm : 0 < net.bandwidth * m i j := mul_pos hB hm_pos
  have hlog_ge : Real.log 2 * net.rateDemand i j / (net.bandwidth * m i j) ≤
      Real.log (1 + sinr net m p i j) := by
    rw [cellRate_def] at hdem
    rw [div_le_iff₀ hBm]
    have hmul := mul_le_mul_of_nonneg_left hdem hlog2.le
    have hident : Real.log 2 * (net.bandwidth * m i j *
        (Real.log (1 + sinr net m p i j) / Real.log 2)) =
        Real.log (1 + sinr net m p i j) * (net.bandwidth * m i j) := by
      field_simp [hlog2.ne']
    linarith
  have hexp_ge : Real.exp (Real.log 2 * net.rateDemand i j / (net.bandwidth * m i j)) - 1 ≤
      sinr net m p i j := by
    have h1 := Real.exp_le_exp.mpr hlog_ge
    rw [Real.exp_log (by linarith)] at h1
    linarith
  have hle : reqPowerPerTime net m q i j ≤ p i j := by
    rw [reqPowerPerTime_def, ← hI_eq]
    rw [sinr_def] at hexp_ge
    have hmul := mul_le_mul_of_nonneg_left hexp_ge (div_pos hI_pos hg).le
    have hident : interferenceNoise net m p i j / net.gain i ⟨i, j⟩ *
        (p i j * net.gain i ⟨i, j⟩ / interferenceNoise net m p i j) = p i j := by
      field_simp [hI_pos.ne', hg.ne']
    linarith
  refine ⟨hle, ?_⟩
  constructor
  · intro heq
    exact cellRate_eq_rateDemand_of_reqPowerPerTime net hm_pos hq_nn (fun _ _ ↦ rfl) heq.symm
  · intro hrate_eq
    have harg : Real.log 2 * net.rateDemand i j / (net.bandwidth * m i j) =
        Real.log (1 + sinr net m p i j) := by
      rw [← hrate_eq, cellRate_def]
      field_simp [hB.ne', hm_pos.ne', hlog2.ne']
    rw [reqPowerPerTime_def, ← hI_eq, harg, Real.exp_log (by linarith)]
    rw [sinr_def]
    field_simp [hI_pos.ne', hg.ne']
    ring

/-- Monotonicity of `cellRate` when one cell's total average power decreases and all other cells'
allocations are unchanged. -/
private lemma cellRate_ge_of_other_cellPower_le (net : MultiCellNetwork κ)
    {m₁ p₁ m₂ p₂ : ∀ i, κ i → ℝ}
    (hm₁ : ∀ i j, 0 ≤ m₁ i j) (hp₁ : ∀ i j, 0 ≤ p₁ i j)
    (hm₂ : ∀ i j, 0 ≤ m₂ i j) (hp₂ : ∀ i j, 0 ≤ p₂ i j)
    {i₀ : ι}
    (hm_other : ∀ k, k ≠ i₀ → m₁ k = m₂ k)
    (hp_other : ∀ k, k ≠ i₀ → p₁ k = p₂ k)
    (hpow_le : ∑ j : κ i₀, m₁ i₀ j * p₁ i₀ j ≤ ∑ j : κ i₀, m₂ i₀ j * p₂ i₀ j)
    {k : ι} (hk : k ≠ i₀) (l : κ k) :
    cellRate net m₂ p₂ k l ≤ cellRate net m₁ p₁ k l := by
  have hI_le : interferenceNoise net m₁ p₁ k l ≤ interferenceNoise net m₂ p₂ k l := by
    refine interferenceNoise_le_of_cellPower_le net k l fun s hs ↦ ?_
    by_cases hsi : s = i₀
    · subst hsi
      exact hpow_le
    · rw [hm_other s hsi, hp_other s hsi]
  have hm_eq : m₁ k l = m₂ k l := congr_fun (hm_other k hk) l
  have hp_eq : p₁ k l = p₂ k l := congr_fun (hp_other k hk) l
  rw [cellRate_def, cellRate_def, hm_eq]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcoeff_nn : 0 ≤ net.bandwidth * m₂ k l := mul_nonneg net.bandwidth_pos.le (hm₂ k l)
  have hsinr_le : sinr net m₂ p₂ k l ≤ sinr net m₁ p₁ k l := by
    rw [sinr_def, sinr_def, hp_eq]
    exact div_le_div_of_nonneg_left
      (mul_nonneg (hp₂ k l) (net.directGain_pos k l).le)
      (interferenceNoise_pos net hm₁ hp₁ k l) hI_le
  have hsinr2_nn : 0 ≤ sinr net m₂ p₂ k l := sinr_nonneg net hm₂ hp₂ k l
  have hlog_le : Real.log (1 + sinr net m₂ p₂ k l) ≤ Real.log (1 + sinr net m₁ p₁ k l) :=
    Real.log_le_log (by linarith) (by linarith)
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlog_le hlog2.le) hcoeff_nn

/-! ### Theorem 2: Optimal Rate and Time Conditions for Sum Power Minimization -/

/-- **Theorem 2** (`\label{theoremopcmp}`, Section IV-A, lines 321–323): for any globally optimal
solution `(m^*, p^*, r^*)` of the sum power minimization Problem (3), every user achieves its
minimal rate requirement `r_{ij}^* = D_{ij}` and every BS uses full time resources
`∑_{j ∈ κ i} m_{ij}^* = 1`. -/
theorem theorem2_pm_optimal_conditions (net : MultiCellNetwork κ)
    {mStar pStar rStar : ∀ i, κ i → ℝ}
    (hfeas : IsFeasibleMultiCell net mStar pStar rStar)
    (hopt : ∀ m p r, IsFeasibleMultiCell net m p r → sumPower mStar pStar ≤ sumPower m p) :
    rStar = net.rateDemand ∧ ∀ i, ∑ j : κ i, mStar i j = 1 := by
  classical
  have hr_eq_D : rStar = net.rateDemand := by
    ext i₀ j₀
    by_contra hne
    have hgt_r : net.rateDemand i₀ j₀ < rStar i₀ j₀ :=
      lt_of_le_of_ne (hfeas.demand_le i₀ j₀) (Ne.symm hne)
    rw [hfeas.rate_eq i₀ j₀] at hgt_r
    let qStar : ι → ℝ := fun k ↦ ∑ l : κ k, mStar k l * pStar k l
    have hq_nn : ∀ k, 0 ≤ qStar k := fun k ↦
      Finset.sum_nonneg fun l _ ↦ mul_nonneg (hfeas.m_nonneg k l) (hfeas.p_nonneg k l)
    have hreq := reqPowerPerTime_le_of_demand_le net hfeas.m_nonneg hfeas.p_nonneg
      (hfeas.m_pos i₀ j₀) (hgt_r.le)
    have hp_lt : reqPowerPerTime net mStar qStar i₀ j₀ < pStar i₀ j₀ := by
      refine lt_of_le_of_ne hreq.1 fun heq ↦ ?_
      exact hgt_r.ne' (hreq.2.mp heq)
    let pNew : ∀ i, κ i → ℝ := fun i j ↦
      if h : i = i₀ then
        if h ▸ j = j₀ then reqPowerPerTime net mStar qStar i₀ j₀ else pStar i j
      else pStar i j
    let rNew : ∀ i, κ i → ℝ := fun i j ↦ cellRate net mStar pNew i j
    have hpNew_pos : ∀ i j, 0 < pNew i j := by
      intro i j
      dsimp only [pNew]
      split_ifs with hi hj
      · exact reqPowerPerTime_pos net (hfeas.m_pos i₀ j₀) hq_nn
      · exact hfeas.p_pos i j
      · exact hfeas.p_pos i j
    have hpNew_le : ∀ i j, pNew i j ≤ pStar i j := by
      intro i j
      dsimp only [pNew]
      split_ifs with hi hj
      · subst hi
        dsimp only at hj
        subst hj
        exact hp_lt.le
      · exact le_rfl
      · exact le_rfl
    have hpNew_i₀_j₀ : pNew i₀ j₀ = reqPowerPerTime net mStar qStar i₀ j₀ := by
      simp [pNew]
    have hpNew_other_cell : ∀ k, k ≠ i₀ → pNew k = pStar k := by
      intro k hk
      ext l
      simp [pNew, hk]
    have hcell_pow_lt :
        ∑ j : κ i₀, mStar i₀ j * pNew i₀ j < ∑ j : κ i₀, mStar i₀ j * pStar i₀ j := by
      refine Finset.sum_lt_sum (fun j _ ↦
        mul_le_mul_of_nonneg_left (hpNew_le i₀ j) (hfeas.m_nonneg i₀ j)) ?_
      refine ⟨j₀, Finset.mem_univ j₀, ?_⟩
      rw [hpNew_i₀_j₀]
      exact mul_lt_mul_of_pos_left hp_lt (hfeas.m_pos i₀ j₀)
    have hsum_pow_lt : sumPower mStar pNew < sumPower mStar pStar := by
      rw [sumPower_def, sumPower_def]
      refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, hcell_pow_lt⟩
      exact Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left (hpNew_le i j) (hfeas.m_nonneg i j)
    have hdem_new : ∀ i j, net.rateDemand i j ≤ rNew i j := by
      intro i j
      dsimp only [rNew]
      by_cases hi : i = i₀
      · subst hi
        by_cases hj : j = j₀
        · subst hj
          have hceq := cellRate_eq_rateDemand_of_reqPowerPerTime net
            (hfeas.m_pos i j) hq_nn (fun k hk ↦ by rw [hpNew_other_cell k hk]) hpNew_i₀_j₀
          exact hceq.ge
        · have hI_eq : interferenceNoise net mStar pNew i j =
              interferenceNoise net mStar pStar i j := by
            rw [interferenceNoise_def, interferenceNoise_def]
            congr 1
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            rw [hpNew_other_cell k (Finset.mem_erase.mp hk).1]
          have hp_eq : pNew i j = pStar i j := by simp [pNew, hj]
          have hr_eq : cellRate net mStar pNew i j = cellRate net mStar pStar i j := by
            simp only [cellRate_def, sinr_def, hp_eq, hI_eq]
          rw [hr_eq, ← hfeas.rate_eq i j]
          exact hfeas.demand_le i j
      · have hge := cellRate_ge_of_other_cellPower_le net
          hfeas.m_nonneg (fun s t ↦ (hpNew_pos s t).le) hfeas.m_nonneg hfeas.p_nonneg
          (fun _ _ ↦ rfl) hpNew_other_cell hcell_pow_lt.le hi j
        exact (hfeas.demand_le i j).trans ((hfeas.rate_eq i j).le.trans hge)
    have hfeas_new : IsFeasibleMultiCell net mStar pNew rNew :=
      { m_nonneg := hfeas.m_nonneg
        p_nonneg := fun i j ↦ (hpNew_pos i j).le
        r_nonneg := fun i j ↦ (net.rateDemand_pos i j).le.trans (hdem_new i j)
        rate_eq := fun _ _ ↦ rfl
        power_le := fun i ↦ le_trans
          (Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (hpNew_le i j) (hfeas.m_nonneg i j))
          (hfeas.power_le i)
        time_le := hfeas.time_le
        demand_le := hdem_new }
    linarith [hopt mStar pNew rNew hfeas_new]
  refine ⟨hr_eq_D, fun i₀ ↦ ?_⟩
  by_contra hsum_ne
  have hsum_lt : ∑ j : κ i₀, mStar i₀ j < 1 := lt_of_le_of_ne (hfeas.time_le i₀) hsum_ne
  let delta : ℝ := 1 - ∑ j : κ i₀, mStar i₀ j
  have hdelta_pos : 0 < delta := sub_pos.mpr hsum_lt
  obtain ⟨j₀⟩ : Nonempty (κ i₀) := inferInstance
  let qStar : ι → ℝ := fun k ↦ ∑ l : κ k, mStar k l * pStar k l
  have hq_nn : ∀ k, 0 ≤ qStar k := fun k ↦
    Finset.sum_nonneg fun l _ ↦ mul_nonneg (hfeas.m_nonneg k l) (hfeas.p_nonneg k l)
  let mNew : ∀ i, κ i → ℝ := fun i j ↦
    if h : i = i₀ then
      if h ▸ j = j₀ then mStar i₀ j₀ + delta else mStar i j
    else mStar i j
  let pNew : ∀ i, κ i → ℝ := fun i j ↦
    if h : i = i₀ then
      if h ▸ j = j₀ then reqPowerPerTime net mNew qStar i₀ j₀ else pStar i j
    else pStar i j
  let rNew : ∀ i, κ i → ℝ := fun i j ↦ cellRate net mNew pNew i j
  have hmNew_i₀_j₀ : mNew i₀ j₀ = mStar i₀ j₀ + delta := by simp [mNew]
  have hpNew_i₀_j₀ : pNew i₀ j₀ = reqPowerPerTime net mNew qStar i₀ j₀ := by simp [pNew]
  have hmNew_pos : ∀ i j, 0 < mNew i j := by
    intro i j
    dsimp only [mNew]
    split_ifs with hi hj
    · linarith [hfeas.m_pos i₀ j₀]
    · exact hfeas.m_pos i j
    · exact hfeas.m_pos i j
  have hpNew_pos : ∀ i j, 0 < pNew i j := by
    intro i j
    dsimp only [pNew]
    split_ifs with hi hj
    · exact reqPowerPerTime_pos net (by rw [hmNew_i₀_j₀]; linarith [hfeas.m_pos i₀ j₀]) hq_nn
    · exact hfeas.p_pos i j
    · exact hfeas.p_pos i j
  have hm_other : ∀ k, k ≠ i₀ → mNew k = mStar k := by
    intro k hk
    ext l
    simp [mNew, hk]
  have hp_other : ∀ k, k ≠ i₀ → pNew k = pStar k := by
    intro k hk
    ext l
    simp [pNew, hk]
  have hprod_lt : mNew i₀ j₀ * pNew i₀ j₀ < mStar i₀ j₀ * pStar i₀ j₀ := by
    have hpStar_eq : pStar i₀ j₀ = reqPowerPerTime net mStar qStar i₀ j₀ := by
      have hds : net.rateDemand i₀ j₀ ≤ cellRate net mStar pStar i₀ j₀ := by
        rw [← hfeas.rate_eq i₀ j₀]
        exact hfeas.demand_le i₀ j₀
      have hreq := reqPowerPerTime_le_of_demand_le net hfeas.m_nonneg hfeas.p_nonneg
        (hfeas.m_pos i₀ j₀) hds
      have hr_eq : cellRate net mStar pStar i₀ j₀ = net.rateDemand i₀ j₀ := by
        rw [← hfeas.rate_eq i₀ j₀, hr_eq_D]
      exact (hreq.2.mpr hr_eq).symm
    rw [hpNew_i₀_j₀, hpStar_eq, reqPowerPerTime_def, reqPowerPerTime_def]
    let A : ℝ := ((∑ k ∈ Finset.univ.erase i₀, qStar k * net.gain k ⟨i₀, j₀⟩) + net.noise) /
      net.gain i₀ ⟨i₀, j₀⟩
    have hA_pos : 0 < A := by
      refine div_pos ?_ (net.directGain_pos i₀ j₀)
      have hsum : 0 ≤ ∑ k ∈ Finset.univ.erase i₀, qStar k * net.gain k ⟨i₀, j₀⟩ :=
        Finset.sum_nonneg fun k _ ↦ mul_nonneg (hq_nn k) (net.crossGain_nonneg k i₀ j₀)
      linarith [net.noise_pos]
    let b : ℝ := Real.log 2 * net.rateDemand i₀ j₀ / net.bandwidth
    have hb_pos : 0 < b := div_pos
      (mul_pos (Real.log_pos (by norm_num)) (net.rateDemand_pos i₀ j₀)) net.bandwidth_pos
    have hm_lt : mStar i₀ j₀ < mNew i₀ j₀ := by
      rw [hmNew_i₀_j₀]
      linarith
    have hanti := perspExp_strictAnti hb_pos (hfeas.m_pos i₀ j₀) hm_lt
    have hdiv1 : Real.log 2 * net.rateDemand i₀ j₀ / (net.bandwidth * mNew i₀ j₀) =
        b / mNew i₀ j₀ := by
      dsimp only [b]
      rw [div_div]
    have hdiv2 : Real.log 2 * net.rateDemand i₀ j₀ / (net.bandwidth * mStar i₀ j₀) =
        b / mStar i₀ j₀ := by
      dsimp only [b]
      rw [div_div]
    rw [hdiv1, hdiv2]
    change mNew i₀ j₀ * (A * (Real.exp (b / mNew i₀ j₀) - 1)) <
      mStar i₀ j₀ * (A * (Real.exp (b / mStar i₀ j₀) - 1))
    have hmul := mul_lt_mul_of_pos_left hanti hA_pos
    linarith
  have hcell_pow_lt :
      ∑ j : κ i₀, mNew i₀ j * pNew i₀ j < ∑ j : κ i₀, mStar i₀ j * pStar i₀ j := by
    refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨j₀, Finset.mem_univ j₀, hprod_lt⟩
    by_cases hj : j = j₀
    · subst hj
      exact hprod_lt.le
    · have hm_eq : mNew i₀ j = mStar i₀ j := by simp [mNew, hj]
      have hp_eq : pNew i₀ j = pStar i₀ j := by simp [pNew, hj]
      rw [hm_eq, hp_eq]
  have hsum_pow_lt : sumPower mNew pNew < sumPower mStar pStar := by
    rw [sumPower_def, sumPower_def]
    refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, hcell_pow_lt⟩
    by_cases hi : i = i₀
    · subst hi
      exact hcell_pow_lt.le
    · rw [hm_other i hi, hp_other i hi]
  have htime_i₀ : ∑ j : κ i₀, mNew i₀ j = 1 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀), hmNew_i₀_j₀]
    have herase_eq : ∑ j ∈ Finset.univ.erase j₀, mNew i₀ j =
        ∑ j ∈ Finset.univ.erase j₀, mStar i₀ j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_ne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
      simp [mNew, hj_ne]
    rw [herase_eq]
    have htot : mStar i₀ j₀ + ∑ j ∈ Finset.univ.erase j₀, mStar i₀ j =
        ∑ j : κ i₀, mStar i₀ j :=
      Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)
    dsimp only [delta]
    linarith
  have hdem_new : ∀ i j, net.rateDemand i j ≤ rNew i j := by
    intro i j
    dsimp only [rNew]
    by_cases hi : i = i₀
    · subst hi
      by_cases hj : j = j₀
      · subst hj
        have hceq := cellRate_eq_rateDemand_of_reqPowerPerTime net
          (hmNew_pos i j) hq_nn (fun k hk ↦ by rw [hm_other k hk, hp_other k hk]) hpNew_i₀_j₀
        exact hceq.ge
      · have hI_eq : interferenceNoise net mNew pNew i j =
            interferenceNoise net mStar pStar i j := by
          rw [interferenceNoise_def, interferenceNoise_def]
          congr 1
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hk_ne := (Finset.mem_erase.mp hk).1
          rw [hm_other k hk_ne, hp_other k hk_ne]
        have hm_eq : mNew i j = mStar i j := by simp [mNew, hj]
        have hp_eq : pNew i j = pStar i j := by simp [pNew, hj]
        have hr_eq : cellRate net mNew pNew i j = cellRate net mStar pStar i j := by
          simp only [cellRate_def, sinr_def, hm_eq, hp_eq, hI_eq]
        rw [hr_eq, ← hfeas.rate_eq i j]
        exact hfeas.demand_le i j
    · have hge := cellRate_ge_of_other_cellPower_le net
        (fun s t ↦ (hmNew_pos s t).le) (fun s t ↦ (hpNew_pos s t).le)
        hfeas.m_nonneg hfeas.p_nonneg hm_other hp_other hcell_pow_lt.le hi j
      exact (hfeas.demand_le i j).trans ((hfeas.rate_eq i j).le.trans hge)
  have hfeas_new : IsFeasibleMultiCell net mNew pNew rNew :=
    { m_nonneg := fun i j ↦ (hmNew_pos i j).le
      p_nonneg := fun i j ↦ (hpNew_pos i j).le
      r_nonneg := fun i j ↦ (net.rateDemand_pos i j).le.trans (hdem_new i j)
      rate_eq := fun _ _ ↦ rfl
      power_le := fun i ↦ by
        by_cases hi : i = i₀
        · subst hi
          exact hcell_pow_lt.le.trans (hfeas.power_le i)
        · rw [hm_other i hi, hp_other i hi]
          exact hfeas.power_le i
      time_le := fun i ↦ by
        by_cases hi : i = i₀
        · subst hi
          exact htime_i₀.le
        · rw [hm_other i hi]
          exact hfeas.time_le i
      demand_le := hdem_new }
  linarith [hopt mNew pNew rNew hfeas_new]

/-! ### Per-Cell Subproblem Problem (18) and Standard Interference Function `v(q)` -/

/-- Effective interference-plus-noise numerator `∑_{k ≠ i} max(q_k, 0) g_{kj} + σ² > 0` for BS
`i`'s single-cell power-minimization subproblem Problem (18), coinciding with
`∑_{k ≠ i} q_k g_{kj} + σ²` on the nonnegative orthant `q ≥ 0`. -/
noncomputable def cellInterference (net : MultiCellNetwork κ) (q : ι → ℝ) (i : ι) (j : κ i) : ℝ :=
  (∑ k ∈ Finset.univ.erase i, max (q k) 0 * net.gain k ⟨i, j⟩) + net.noise

/-- On the nonnegative orthant `q ≥ 0`, `cellInterference` equals
`(∑_{k ≠ i} q_k g_{kj}) + σ²`. -/
theorem cellInterference_of_nonneg (net : MultiCellNetwork κ) {q : ι → ℝ}
    (hq : ∀ k, 0 ≤ q k) (i : ι) (j : κ i) :
    cellInterference net q i j =
      (∑ k ∈ Finset.univ.erase i, q k * net.gain k ⟨i, j⟩) + net.noise := by
  unfold cellInterference
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [max_eq_left (hq k)]

/-- Strict positivity of `cellInterference` for arbitrary `q : ι → ℝ`. -/
theorem cellInterference_pos (net : MultiCellNetwork κ) (q : ι → ℝ) (i : ι) (j : κ i) :
    0 < cellInterference net q i j := by
  unfold cellInterference
  have hsum : 0 ≤ ∑ k ∈ Finset.univ.erase i, max (q k) 0 * net.gain k ⟨i, j⟩ :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (le_max_right _ _) (net.crossGain_nonneg k i j)
  linarith [net.noise_pos]

/-- Single-cell network model for BS `i`'s convex subproblem Problem (18) (`\label{max1_3}`) given
power vector `q : ι → ℝ`, with unit noise `1` and effective gain
`g_{ij} / cellInterference(q, i, j)`, so that `scCoeffA = cellInterference / g_{ij} = a_{ij}(q)`
and `scCoeffB = (ln 2) D_{ij} / B = b_{ij}`. -/
noncomputable def cellPMNetwork (net : MultiCellNetwork κ) (q : ι → ℝ) (i : ι) :
    SingleCellNetwork (κ i) where
  bandwidth := net.bandwidth
  noise := 1
  gain j := net.gain i ⟨i, j⟩ / cellInterference net q i j
  rateDemand j := net.rateDemand i j
  pMax := net.pMax i
  bandwidth_pos := net.bandwidth_pos
  noise_pos := zero_lt_one
  gain_pos j := div_pos (net.directGain_pos i j) (cellInterference_pos net q i j)
  rateDemand_pos j := net.rateDemand_pos i j
  pMax_pos := net.pMax_pos i

/-- Coefficient identity `scCoeffA (cellPMNetwork net q i) j = a_{ij}(q)` for `q ≥ 0`
(Section IV-B, line 449). -/
theorem scCoeffA_cellPMNetwork (net : MultiCellNetwork κ) {q : ι → ℝ}
    (hq : ∀ k, 0 ≤ q k) (i : ι) (j : κ i) :
    scCoeffA (cellPMNetwork net q i) j =
      ((∑ k ∈ Finset.univ.erase i, q k * net.gain k ⟨i, j⟩) + net.noise) / net.gain i ⟨i, j⟩ := by
  rw [scCoeffA_def]
  dsimp only [cellPMNetwork]
  rw [one_div_div, cellInterference_of_nonneg net hq i j]

/-- Coefficient identity `scCoeffB (cellPMNetwork net q i) j = (ln 2) D_{ij} / B`. -/
theorem scCoeffB_cellPMNetwork (net : MultiCellNetwork κ) (q : ι → ℝ) (i : ι) (j : κ i) :
    scCoeffB (cellPMNetwork net q i) j = Real.log 2 * net.rateDemand i j / net.bandwidth :=
  rfl

/-- Connection between `reqPowerPerTime` and the single-cell objective term for `q ≥ 0`. -/
theorem mul_reqPowerPerTime_eq_scTerm (net : MultiCellNetwork κ) {q : ι → ℝ}
    (hq : ∀ k, 0 ≤ q k) (m : ∀ i, κ i → ℝ) (i : ι) (j : κ i) :
    m i j * reqPowerPerTime net m q i j =
      scCoeffA (cellPMNetwork net q i) j * m i j *
        (Real.exp (scCoeffB (cellPMNetwork net q i) j / m i j) - 1) := by
  rw [reqPowerPerTime_def, scCoeffA_cellPMNetwork net hq i j, scCoeffB_cellPMNetwork, div_div]
  ring

/-- Per-BS minimal power interference map `v_i(q) = pmMinPower (cellPMNetwork net q i)` solving
Problem (18) (`\label{max1_3}`, Section IV-C, line 531). -/
noncomputable def powerMinInterference (net : MultiCellNetwork κ) (q : ι → ℝ) (i : ι) : ℝ :=
  pmMinPower (cellPMNetwork net q i)

/-- Per-BS optimal time allocation `m_{ij}^*(q) = pmOptTime (cellPMNetwork net q i) j` solving
Problem (18) (`\label{max1_3}`, Eq. (20)). -/
noncomputable def powerMinOptTime (net : MultiCellNetwork κ) (q : ι → ℝ) (i : ι) (j : κ i) : ℝ :=
  pmOptTime (cellPMNetwork net q i) j

/-- Variational optimality and uniqueness of `(powerMinOptTime net q i)` for Problem (18) when
`q ≥ 0`: for any `m_i : κ i → ℝ` with `m_{ij} > 0` and `∑_j m_{ij} ≤ 1`,
`powerMinInterference net q i ≤ ∑_j a_{ij}(q) m_{ij} (e^{b_{ij} / m_{ij}} - 1)`, with equality
iff `m_i = powerMinOptTime net q i`. -/
theorem powerMinInterference_le_and_eq_iff (net : MultiCellNetwork κ) {q : ι → ℝ}
    (hq : ∀ k, 0 ≤ q k) (i : ι) {m_i : κ i → ℝ}
    (hm_pos : ∀ j, 0 < m_i j) (htime : ∑ j : κ i, m_i j ≤ 1) :
    let sc := cellPMNetwork net q i
    let pBar : κ i → ℝ := fun j ↦
      scCoeffA sc j * m_i j * (Real.exp (scCoeffB sc j / m_i j) - 1)
    powerMinInterference net q i ≤ ∑ j : κ i, pBar j ∧
      (∑ j : κ i, pBar j = powerMinInterference net q i ↔ m_i = powerMinOptTime net q i) := by
  intro sc pBar
  have _ := hq
  have hpBar_nn : ∀ j, 0 ≤ pBar j := by
    intro j
    dsimp only [pBar]
    have hexp : 0 ≤ Real.exp (scCoeffB sc j / m_i j) - 1 :=
      sub_nonneg.mpr (Real.one_le_exp (div_pos (scCoeffB_pos sc j) (hm_pos j)).le)
    exact mul_nonneg (mul_nonneg (scCoeffA_pos sc j).le (hm_pos j).le) hexp
  have hdem : ∀ j, sc.rateDemand j ≤ singleCellPerspRate sc m_i pBar j := by
    intro j
    rw [singleCellPerspRate_def]
    dsimp only [pBar]
    rw [scCoeffA_def, scCoeffB_def]
    have hm := (hm_pos j).ne'
    have hg := (sc.gain_pos j).ne'
    have hn := sc.noise_pos.ne'
    have hB := sc.bandwidth_pos.ne'
    have hl2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    have hratio :
        1 + sc.gain j * ((sc.noise / sc.gain j) * m_i j *
          (Real.exp (Real.log 2 * sc.rateDemand j / sc.bandwidth / m_i j) - 1)) /
          (sc.noise * m_i j) =
        Real.exp (Real.log 2 * sc.rateDemand j / (sc.bandwidth * m_i j)) := by
      field_simp [hg, hn, hm, hB]
      ring
    rw [hratio, Real.log_exp]
    have heq : sc.bandwidth * m_i j *
        (Real.log 2 * sc.rateDemand j / (sc.bandwidth * m_i j) / Real.log 2) =
        sc.rateDemand j := by
      field_simp [hB, hm, hl2]
    exact heq.ge
  have hlb := pmOpt_lower_bound sc (fun j ↦ (hm_pos j).le) hpBar_nn hdem htime
  refine ⟨hlb.1, ?_⟩
  constructor
  · intro heq
    exact (hlb.2.mp heq).1
  · intro hm_eq
    subst hm_eq
    exact hlb.2.mpr ⟨rfl, rfl⟩

/-- At `m = powerMinOptTime net q` (`q ≥ 0`), `∑_j m_{ij} h_{ij}(m_{ij}, q, D_{ij}) = v_i(q)`. -/
theorem sum_powerMinOptTime_reqPowerPerTime (net : MultiCellNetwork κ) {q : ι → ℝ}
    (hq : ∀ k, 0 ≤ q k) (i : ι) :
    ∑ j : κ i, powerMinOptTime net q i j *
        reqPowerPerTime net (powerMinOptTime net q) q i j =
      powerMinInterference net q i := by
  have heq : ∀ j : κ i,
      powerMinOptTime net q i j * reqPowerPerTime net (powerMinOptTime net q) q i j =
        pmOptPerspPower (cellPMNetwork net q i) j := by
    intro j
    rw [mul_reqPowerPerTime_eq_scTerm net hq (powerMinOptTime net q) i j]
    rfl
  simp_rw [heq]
  rfl

/-! ### Theorem 4: `v(q)` Is a Standard Interference Function (Appendix D) -/

/-- **Theorem 4** (`\label{theorempower1}`, Section IV-C & Appendix D, lines 533–535, 1438–1536):
the multi-cell minimal-power operator `powerMinInterference net` (`v(q)`) is a standard
interference function (`Optimization.IsStandardInterference`) in the sense of Yates (1995),
satisfying positivity, monotonicity, and scalability on the nonnegative orthant. -/
theorem theorem4_isStandardInterference (net : MultiCellNetwork κ) :
    IsStandardInterference (powerMinInterference net) where
  pos q _ i := pmMinPower_pos (cellPMNetwork net q i)
  mono q₁ q₂ hq₂ hle i := by
    have hq₁ : ∀ k, 0 ≤ q₁ k := fun k ↦ (hq₂ k).trans (hle k)
    let sc₁ := cellPMNetwork net q₁ i
    let sc₂ := cellPMNetwork net q₂ i
    let m₁ := pmOptTime sc₁
    have hm₁_pos : ∀ j, 0 < m₁ j := pmOptTime_pos sc₁
    have hm₁_sum : ∑ j : κ i, m₁ j = 1 := sum_pmOptTime sc₁
    have hopt₂ := (powerMinInterference_le_and_eq_iff net hq₂ i hm₁_pos hm₁_sum.le).1
    have ha_le : ∀ j, scCoeffA sc₂ j ≤ scCoeffA sc₁ j := by
      intro j
      dsimp only [sc₁, sc₂]
      rw [scCoeffA_cellPMNetwork net hq₂ i j, scCoeffA_cellPMNetwork net hq₁ i j]
      refine div_le_div_of_nonneg_right ?_ (net.directGain_pos i j).le
      have hsum : ∑ k ∈ Finset.univ.erase i, q₂ k * net.gain k ⟨i, j⟩ ≤
          ∑ k ∈ Finset.univ.erase i, q₁ k * net.gain k ⟨i, j⟩ :=
        Finset.sum_le_sum fun k _ ↦
          mul_le_mul_of_nonneg_right (hle k) (net.crossGain_nonneg k i j)
      linarith
    have hb_eq : ∀ j, scCoeffB sc₂ j = scCoeffB sc₁ j := fun _ ↦ rfl
    refine le_trans hopt₂ ?_
    change ∑ j : κ i, scCoeffA sc₂ j * m₁ j * (Real.exp (scCoeffB sc₂ j / m₁ j) - 1) ≤
      ∑ j : κ i, pmOptPerspPower sc₁ j
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [hb_eq j]
    change scCoeffA sc₂ j * m₁ j * (Real.exp (scCoeffB sc₁ j / m₁ j) - 1) ≤
      scCoeffA sc₁ j * m₁ j * (Real.exp (scCoeffB sc₁ j / m₁ j) - 1)
    have hexp_nn : 0 ≤ Real.exp (scCoeffB sc₁ j / m₁ j) - 1 :=
      sub_nonneg.mpr (Real.one_le_exp (div_pos (scCoeffB_pos sc₁ j) (hm₁_pos j)).le)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (ha_le j) (hm₁_pos j).le) hexp_nn
  scalable q c hq hc i := by
    have hcq : ∀ k, 0 ≤ (c • q) k := fun k ↦ mul_nonneg (zero_lt_one.trans hc).le (hq k)
    let sc := cellPMNetwork net q i
    let sc' := cellPMNetwork net (c • q) i
    let m := pmOptTime sc
    have hm_pos : ∀ j, 0 < m j := pmOptTime_pos sc
    have hm_sum : ∑ j : κ i, m j = 1 := sum_pmOptTime sc
    have hopt' := (powerMinInterference_le_and_eq_iff net hcq i hm_pos hm_sum.le).1
    have ha_lt : ∀ j, scCoeffA sc' j < c * scCoeffA sc j := by
      intro j
      dsimp only [sc, sc']
      rw [scCoeffA_cellPMNetwork net hcq i j, scCoeffA_cellPMNetwork net hq i j]
      have hnum : (∑ k ∈ Finset.univ.erase i, (c • q) k * net.gain k ⟨i, j⟩) + net.noise <
          c * ((∑ k ∈ Finset.univ.erase i, q k * net.gain k ⟨i, j⟩) + net.noise) := by
        have hsum_eq : ∑ k ∈ Finset.univ.erase i, (c • q) k * net.gain k ⟨i, j⟩ =
            c * ∑ k ∈ Finset.univ.erase i, q k * net.gain k ⟨i, j⟩ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [Pi.smul_apply, smul_eq_mul]
          ring
        rw [hsum_eq]
        nlinarith [net.noise_pos]
      rw [← mul_div_assoc]
      exact div_lt_div_of_pos_right hnum (net.directGain_pos i j)
    have hb_eq : ∀ j, scCoeffB sc' j = scCoeffB sc j := fun _ ↦ rfl
    refine lt_of_le_of_lt hopt' ?_
    change ∑ j : κ i, scCoeffA sc' j * m j * (Real.exp (scCoeffB sc' j / m j) - 1) <
      c * ∑ j : κ i, pmOptPerspPower sc j
    rw [Finset.mul_sum]
    refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦ ?_
    rw [hb_eq j]
    change scCoeffA sc' j * m j * (Real.exp (scCoeffB sc j / m j) - 1) <
      c * (scCoeffA sc j * m j * (Real.exp (scCoeffB sc j / m j) - 1))
    have hexp_pos : 0 < Real.exp (scCoeffB sc j / m j) - 1 :=
      sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos (scCoeffB_pos sc j) (hm_pos j)))
    have h1 : scCoeffA sc' j * m j * (Real.exp (scCoeffB sc j / m j) - 1) <
        (c * scCoeffA sc j) * m j * (Real.exp (scCoeffB sc j / m j) - 1) :=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (ha_lt j) (hm_pos j)) hexp_pos
    linarith

/-! ### Corollaries 1–4 and Theorem 3 Equivalence (Section IV-C & Appendices C, E, F) -/

/-- **Corollary 1** (Section IV-C, lines 541–547): if there exists a nonnegative vector `q` such
that `powerMinInterference net q ≤ q`, then from any nonnegative initial point `q₀`, the
fixed-point iteration `q^{(t+1)} = v(q^{(t)})` converges to the unique nonnegative fixed point
`q^* = v(q^*)`. -/
theorem corollary1_dtapcPM_converges_of_subinvariant (net : MultiCellNetwork κ)
    (hsub : ∃ q, (∀ i, 0 ≤ q i) ∧ powerMinInterference net q ≤ q)
    {q₀ : ι → ℝ} (hq₀ : ∀ i, 0 ≤ q₀ i) :
    ∃ qStar : ι → ℝ,
      (∀ i, 0 < qStar i) ∧
      powerMinInterference net qStar = qStar ∧
      (∀ q', (∀ i, 0 ≤ q' i) → powerMinInterference net q' = q' → q' = qStar) ∧
      Tendsto (fun t ↦ (powerMinInterference net)^[t] q₀) atTop (𝓝 qStar) := by
  have hSIF := theorem4_isStandardInterference net
  obtain ⟨qStar, hpos, hfix, htendsto⟩ := hSIF.iterate_tendsto hsub hq₀
  refine ⟨qStar, hpos, hfix, ?_, htendsto⟩
  intro q' hq' hfix'
  exact hSIF.fixedPoint_unique hq' (fun i ↦ (hpos i).le) hfix' hfix

/-- Any `(m, q)` satisfying `m > 0`, `q ≥ 0`, `∑_j m_{ij} h_{ij}(m_{ij}, q, D_{ij}) ≤ q_i`, and
`∑_j m_{ij} ≤ 1` satisfies the subinvariance inequality `v(q) ≤ q`. -/
theorem powerMinInterference_le_of_coupling (net : MultiCellNetwork κ)
    {m : ∀ i, κ i → ℝ} {q : ι → ℝ}
    (hm_pos : ∀ i j, 0 < m i j) (hq_nn : ∀ i, 0 ≤ q i)
    (hcoupl : ∀ i, ∑ j : κ i, m i j * reqPowerPerTime net m q i j ≤ q i)
    (htime : ∀ i, ∑ j : κ i, m i j ≤ 1) :
    powerMinInterference net q ≤ q := by
  intro i
  have hopt := (powerMinInterference_le_and_eq_iff net hq_nn i (hm_pos i) (htime i)).1
  have hsum_eq : ∑ j : κ i,
      scCoeffA (cellPMNetwork net q i) j * m i j *
        (Real.exp (scCoeffB (cellPMNetwork net q i) j / m i j) - 1) =
      ∑ j : κ i, m i j * reqPowerPerTime net m q i j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact (mul_reqPowerPerTime_eq_scTerm net hq_nn m i j).symm
  exact hopt.trans (hsum_eq.le.trans (hcoupl i))

/-- Any nonnegative vector `q` satisfying `v(q) ≤ q` and `q ≤ net.pMax` induces a feasible
pair `(powerMinOptTime net q, q)` of Problem (15) (`IsFeasibleReducedPM`). -/
theorem isFeasibleReducedPM_of_subinvariant (net : MultiCellNetwork κ)
    {q : ι → ℝ} (hq_nn : ∀ i, 0 ≤ q i)
    (hsub : powerMinInterference net q ≤ q) (hle_pMax : q ≤ net.pMax) :
    IsFeasibleReducedPM net (powerMinOptTime net q) q where
  m_pos i j := pmOptTime_pos (cellPMNetwork net q i) j
  q_nonneg := hq_nn
  q_le_pMax := hle_pMax
  coupling_le i := by
    rw [sum_powerMinOptTime_reqPowerPerTime net hq_nn i]
    exact hsub i
  time_le i := (sum_pmOptTime (cellPMNetwork net q i)).le

/-- **Corollary 2** (Section IV-C & Appendix E, lines 548–553, 1537–1558): Problem (15)
(`IsFeasibleReducedPM`) is feasible if and only if there exists a nonnegative fixed point
`q^* = v(q^*)` satisfying `q^* ≤ net.pMax`. -/
theorem corollary2_feasible_iff_exists_fixedPoint (net : MultiCellNetwork κ) :
    (∃ m q, IsFeasibleReducedPM net m q) ↔
      ∃ qStar : ι → ℝ,
        (∀ i, 0 ≤ qStar i) ∧ powerMinInterference net qStar = qStar ∧ qStar ≤ net.pMax := by
  have hSIF := theorem4_isStandardInterference net
  have hantitone : ∀ q₁ q₂ : ι → ℝ, (∀ i, 0 ≤ q₁ i) → q₁ ≤ q₂ →
      q₂ ≤ net.pMax → q₁ ≤ net.pMax :=
    fun _ _ _ h12 h2 ↦ h12.trans h2
  rw [← hSIF.feasible_iff_exists_fixedPoint hantitone]
  constructor
  · rintro ⟨m, q, h⟩
    exact ⟨q, h.q_nonneg,
      powerMinInterference_le_of_coupling net h.m_pos h.q_nonneg h.coupling_le h.time_le,
      h.q_le_pMax⟩
  · rintro ⟨q, hq_nn, hsub, hle⟩
    exact ⟨powerMinOptTime net q, q, isFeasibleReducedPM_of_subinvariant net hq_nn hsub hle⟩

/-- **Corollary 4** (Section IV-C, lines 560–567): if Problem (15) is feasible, the fixed point
`q^* = v(q^*)` is componentwise minimum among all `(m', q')` satisfying `m' > 0`, `q' ≥ 0`,
`∑_j m'_{ij} h_{ij}(m'_{ij}, q', D_{ij}) ≤ q'_i`, and `∑_j m'_{ij} ≤ 1`. -/
theorem corollary4_componentwise_minimum (net : MultiCellNetwork κ)
    (hfeas : ∃ m q, IsFeasibleReducedPM net m q) :
    ∃ qStar : ι → ℝ,
      (∀ i, 0 < qStar i) ∧
      powerMinInterference net qStar = qStar ∧
      qStar ≤ net.pMax ∧
      ∀ m' q', (∀ i j, 0 < m' i j) → (∀ i, 0 ≤ q' i) →
        (∀ i, ∑ j : κ i, m' i j * reqPowerPerTime net m' q' i j ≤ q' i) →
        (∀ i, ∑ j : κ i, m' i j ≤ 1) →
        qStar ≤ q' := by
  obtain ⟨m₀, q₀, h₀⟩ := hfeas
  have hSIF := theorem4_isStandardInterference net
  have hsub₀ := powerMinInterference_le_of_coupling net
    h₀.m_pos h₀.q_nonneg h₀.coupling_le h₀.time_le
  obtain ⟨qStar, hpos, hfix, hmin⟩ :=
    hSIF.exists_fixedPoint_le_of_subinvariant ⟨q₀, h₀.q_nonneg, hsub₀⟩
  refine ⟨qStar, hpos, hfix, (hmin q₀ h₀.q_nonneg hsub₀).trans h₀.q_le_pMax, ?_⟩
  intro m' q' hm' hq' hcoupl' htime'
  exact hmin q' hq' (powerMinInterference_le_of_coupling net hm' hq' hcoupl' htime')

/-- Forward direction of Theorem 3 (Appendix C, lines 1407–1411): any feasible solution `(m, p, r)`
of Problem (3) induces a feasible solution `(m, q)` of Problem (15) (`IsFeasibleReducedPM`) via
`q_i = ∑_j m_{ij} p_{ij}` with identical objective `∑_i q_i = sumPower m p`. -/
theorem feasibleMultiCell_to_reducedPM (net : MultiCellNetwork κ)
    {m p r : ∀ i, κ i → ℝ} (hfeas : IsFeasibleMultiCell net m p r) :
    let q : ι → ℝ := fun i ↦ ∑ j : κ i, m i j * p i j
    IsFeasibleReducedPM net m q ∧ ∑ i : ι, q i = sumPower m p := by
  intro q
  refine ⟨?_, rfl⟩
  refine
    { m_pos := hfeas.m_pos
      q_nonneg := fun i ↦ Finset.sum_nonneg fun j _ ↦
        mul_nonneg (hfeas.m_nonneg i j) (hfeas.p_nonneg i j)
      q_le_pMax := hfeas.power_le
      coupling_le := fun i ↦ ?_
      time_le := hfeas.time_le }
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hdem : net.rateDemand i j ≤ cellRate net m p i j := by
    rw [← hfeas.rate_eq i j]
    exact hfeas.demand_le i j
  have hreq := reqPowerPerTime_le_of_demand_le net hfeas.m_nonneg hfeas.p_nonneg
    (hfeas.m_pos i j) hdem
  exact mul_le_mul_of_nonneg_left hreq.1 (hfeas.m_nonneg i j)

/-- Tightness at optimality for Problem (15) (Appendix C, Eq. (54), lines 1413–1433): if `(m, q)`
is globally optimal for Problem (15), then `q_i = ∑_j m_{ij} h_{ij}(m_{ij}, q, D_{ij})` for every
cell `i`. -/
theorem reducedPM_tight_of_optimal (net : MultiCellNetwork κ)
    {m : ∀ i, κ i → ℝ} {q : ι → ℝ}
    (hfeas : IsFeasibleReducedPM net m q)
    (hopt : ∀ m' q', IsFeasibleReducedPM net m' q' → ∑ i : ι, q i ≤ ∑ i : ι, q' i) :
    ∀ i, q i = ∑ j : κ i, m i j * reqPowerPerTime net m q i j := by
  intro n
  by_contra hne
  have hgt : ∑ j : κ n, m n j * reqPowerPerTime net m q n j < q n :=
    lt_of_le_of_ne (hfeas.coupling_le n) (Ne.symm hne)
  let qn' : ℝ := ∑ j : κ n, m n j * reqPowerPerTime net m q n j
  let q' : ι → ℝ := fun i ↦ if i = n then qn' else q i
  have hqn'_nn : 0 ≤ qn' := Finset.sum_nonneg fun j _ ↦
    mul_nonneg (hfeas.m_pos n j).le (reqPowerPerTime_pos net (hfeas.m_pos n j) hfeas.q_nonneg).le
  have hq'_nn : ∀ i, 0 ≤ q' i := by
    intro i
    dsimp only [q']
    split_ifs
    · exact hqn'_nn
    · exact hfeas.q_nonneg i
  have hq'_le : ∀ i, q' i ≤ q i := by
    intro i
    dsimp only [q']
    split_ifs with hi
    · subst hi
      exact hgt.le
    · exact le_rfl
  have hreq_le : ∀ i j, reqPowerPerTime net m q' i j ≤ reqPowerPerTime net m q i j := by
    intro i j
    rw [reqPowerPerTime_def, reqPowerPerTime_def]
    have hexp_pos : 0 ≤ Real.exp (Real.log 2 * net.rateDemand i j / (net.bandwidth * m i j)) - 1 :=
      sub_nonneg.mpr (Real.one_le_exp (div_nonneg
        (mul_nonneg (Real.log_pos (by norm_num)).le (net.rateDemand_pos i j).le)
        (mul_pos net.bandwidth_pos (hfeas.m_pos i j)).le))
    refine mul_le_mul_of_nonneg_right ?_ hexp_pos
    refine div_le_div_of_nonneg_right ?_ (net.directGain_pos i j).le
    have hsum : ∑ k ∈ Finset.univ.erase i, q' k * net.gain k ⟨i, j⟩ ≤
        ∑ k ∈ Finset.univ.erase i, q k * net.gain k ⟨i, j⟩ :=
      Finset.sum_le_sum fun k _ ↦
        mul_le_mul_of_nonneg_right (hq'_le k) (net.crossGain_nonneg k i j)
    linarith
  have hfeas' : IsFeasibleReducedPM net m q' :=
    { m_pos := hfeas.m_pos
      q_nonneg := hq'_nn
      q_le_pMax := fun i ↦ (hq'_le i).trans (hfeas.q_le_pMax i)
      coupling_le := fun i ↦ by
        dsimp only [q']
        split_ifs with hi
        · subst hi
          have heq_req : ∀ j, reqPowerPerTime net m q' i j = reqPowerPerTime net m q i j := by
            intro j
            rw [reqPowerPerTime_def, reqPowerPerTime_def]
            congr 3
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hk_ne : k ≠ i := (Finset.mem_erase.mp hk).1
            dsimp only [q']
            simp only [hk_ne, ↓reduceIte]
          have hsum_eq_qn :
              ∑ j : κ i, m i j * reqPowerPerTime net m q' i j = qn' := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [heq_req j]
          exact hsum_eq_qn.le
        · refine le_trans ?_ (hfeas.coupling_le i)
          exact Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (hreq_le i j) (hfeas.m_pos i j).le
      time_le := hfeas.time_le }
  have hqn_lt : q' n < q n := by
    dsimp only [q']
    simp only [↓reduceIte]
    exact hgt
  have hsum_lt : ∑ i : ι, q' i < ∑ i : ι, q i :=
    Finset.sum_lt_sum (fun i _ ↦ hq'_le i) ⟨n, Finset.mem_univ n, hqn_lt⟩
  linarith [hopt m q' hfeas']

/-- Reverse direction of Theorem 3 (Appendix C, lines 1433–1436): any tight feasible pair `(m, q)`
of Problem (15) induces a feasible `(m, p, net.rateDemand)` of Problem (3) via
`p_{ij} = reqPowerPerTime net m q i j` with `sumPower m p = ∑_i q_i`. -/
theorem reducedPM_tight_to_feasibleMultiCell (net : MultiCellNetwork κ)
    {m : ∀ i, κ i → ℝ} {q : ι → ℝ}
    (hfeas : IsFeasibleReducedPM net m q)
    (htight : ∀ i, q i = ∑ j : κ i, m i j * reqPowerPerTime net m q i j) :
    let p : ∀ i, κ i → ℝ := fun i j ↦ reqPowerPerTime net m q i j
    IsFeasibleMultiCell net m p net.rateDemand ∧ sumPower m p = ∑ i : ι, q i := by
  intro p
  have hp_pos : ∀ i j, 0 < p i j := fun i j ↦
    reqPowerPerTime_pos net (hfeas.m_pos i j) hfeas.q_nonneg
  have hsum_eq : sumPower m p = ∑ i : ι, q i := by
    rw [sumPower_def]
    exact Finset.sum_congr rfl fun i _ ↦ (htight i).symm
  refine ⟨?_, hsum_eq⟩
  refine
    { m_nonneg := fun i j ↦ (hfeas.m_pos i j).le
      p_nonneg := fun i j ↦ (hp_pos i j).le
      r_nonneg := fun i j ↦ (net.rateDemand_pos i j).le
      rate_eq := fun i j ↦ (cellRate_eq_rateDemand_of_reqPowerPerTime net
        (hfeas.m_pos i j) hfeas.q_nonneg (fun k _ ↦ htight k) rfl).symm
      power_le := fun i ↦ by
        rw [← htight i]
        exact hfeas.q_le_pMax i
      time_le := hfeas.time_le
      demand_le := fun _ _ ↦ le_rfl }

/-- **Corollary 3** (Section IV-C & Appendix F, lines 554–559, 1559–1594): if Problem (15) is
feasible, it admits a unique globally optimal solution `(m^*, q^*)`, where `q^*` is the unique
nonnegative fixed point `q^* = v(q^*)` and `m^* = powerMinOptTime net q^*`. -/
theorem corollary3_unique_optimal_solution (net : MultiCellNetwork κ)
    (hfeas : ∃ m q, IsFeasibleReducedPM net m q) :
    ∃ qStar : ι → ℝ,
      let mStar := powerMinOptTime net qStar
      IsFeasibleReducedPM net mStar qStar ∧
      powerMinInterference net qStar = qStar ∧
      (∀ m' q', IsFeasibleReducedPM net m' q' → ∑ i : ι, qStar i ≤ ∑ i : ι, q' i) ∧
      (∀ m' q', IsFeasibleReducedPM net m' q' →
        (∀ m'' q'', IsFeasibleReducedPM net m'' q'' → ∑ i : ι, q' i ≤ ∑ i : ι, q'' i) →
        m' = mStar ∧ q' = qStar) := by
  obtain ⟨qStar, hpos, hfix, hle_pMax, hmin⟩ := corollary4_componentwise_minimum net hfeas
  have hqStar_nn : ∀ i, 0 ≤ qStar i := fun i ↦ (hpos i).le
  let mStar := powerMinOptTime net qStar
  have hfeas_star : IsFeasibleReducedPM net mStar qStar :=
    isFeasibleReducedPM_of_subinvariant net hqStar_nn hfix.le hle_pMax
  have hopt_star : ∀ m' q', IsFeasibleReducedPM net m' q' → ∑ i : ι, qStar i ≤ ∑ i : ι, q' i := by
    intro m' q' h'
    have hle := hmin m' q' h'.m_pos h'.q_nonneg h'.coupling_le h'.time_le
    exact Finset.sum_le_sum fun i _ ↦ hle i
  refine ⟨qStar, hfeas_star, hfix, hopt_star, ?_⟩
  intro m' q' hfeas' hopt'
  have hle_q : qStar ≤ q' :=
    hmin m' q' hfeas'.m_pos hfeas'.q_nonneg hfeas'.coupling_le hfeas'.time_le
  have hsum_le : ∑ i : ι, q' i ≤ ∑ i : ι, qStar i := hopt' mStar qStar hfeas_star
  have hq_eq : q' = qStar := by
    ext i
    by_contra hne
    have hlt : qStar i < q' i := lt_of_le_of_ne (hle_q i) (Ne.symm hne)
    have hsum_lt : ∑ k : ι, qStar k < ∑ k : ι, q' k :=
      Finset.sum_lt_sum (fun k _ ↦ hle_q k) ⟨i, Finset.mem_univ i, hlt⟩
    linarith
  have htight := reducedPM_tight_of_optimal net hfeas' hopt'
  refine ⟨?_, hq_eq⟩
  ext i j
  have htight_i := htight i
  rw [hq_eq] at htight_i
  have hiff := (powerMinInterference_le_and_eq_iff net hqStar_nn i
    (hfeas'.m_pos i) (hfeas'.time_le i)).2
  have hsum_eq :
      ∑ j' : κ i, scCoeffA (cellPMNetwork net qStar i) j' * m' i j' *
        (Real.exp (scCoeffB (cellPMNetwork net qStar i) j' / m' i j') - 1) =
      powerMinInterference net qStar i := by
    have h1 : ∀ j' : κ i,
        scCoeffA (cellPMNetwork net qStar i) j' * m' i j' *
          (Real.exp (scCoeffB (cellPMNetwork net qStar i) j' / m' i j') - 1) =
        m' i j' * reqPowerPerTime net m' qStar i j' :=
      fun j' ↦ (mul_reqPowerPerTime_eq_scTerm net hqStar_nn m' i j').symm
    simp_rw [h1, ← htight_i, hfix]
  exact congr_fun (hiff.mp hsum_eq) j

/-- **Theorem 3** (Section IV-B & Appendix C, lines 361–382, 1406–1437): equivalence between
sum power minimization Problem (3) (`IsFeasibleMultiCell`) and reduced Problem (15)
(`IsFeasibleReducedPM`), both for feasibility and for global minimum sum power. -/
theorem theorem3_pm_problem_equivalence (net : MultiCellNetwork κ) :
    ((∃ m p r, IsFeasibleMultiCell net m p r) ↔ ∃ m q, IsFeasibleReducedPM net m q) ∧
    (∀ mStar qStar, IsFeasibleReducedPM net mStar qStar →
      (∀ m' q', IsFeasibleReducedPM net m' q' → ∑ i : ι, qStar i ≤ ∑ i : ι, q' i) →
      let pStar := fun i j ↦ reqPowerPerTime net mStar qStar i j
      IsFeasibleMultiCell net mStar pStar net.rateDemand ∧
        sumPower mStar pStar = ∑ i : ι, qStar i ∧
        ∀ m p r, IsFeasibleMultiCell net m p r → sumPower mStar pStar ≤ sumPower m p) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨m, p, r, h⟩
    exact ⟨m, _, (feasibleMultiCell_to_reducedPM net h).1⟩
  · intro hred_ex
    obtain ⟨qStar, hpos, hfix, hle_pMax, _⟩ := corollary4_componentwise_minimum net hred_ex
    have hq_nn : ∀ i, 0 ≤ qStar i := fun i ↦ (hpos i).le
    have hfeas_star := isFeasibleReducedPM_of_subinvariant net hq_nn hfix.le hle_pMax
    have htight : ∀ i,
        qStar i = ∑ j : κ i, powerMinOptTime net qStar i j *
          reqPowerPerTime net (powerMinOptTime net qStar) qStar i j := by
      intro i
      rw [sum_powerMinOptTime_reqPowerPerTime net hq_nn i, hfix]
    exact ⟨powerMinOptTime net qStar, _, net.rateDemand,
      (reducedPM_tight_to_feasibleMultiCell net hfeas_star htight).1⟩
  · intro mStar qStar hfeas hopt pStar
    have htight := reducedPM_tight_of_optimal net hfeas hopt
    obtain ⟨hfeas_mc, hsum_eq⟩ := reducedPM_tight_to_feasibleMultiCell net hfeas htight
    refine ⟨hfeas_mc, hsum_eq, fun m p r hmc ↦ ?_⟩
    obtain ⟨hred, hred_sum⟩ := feasibleMultiCell_to_reducedPM net hmc
    rw [hsum_eq, ← hred_sum]
    exact hopt m _ hred

/-! ### Algorithm 1 (`DTAPC-PM`): Convergence and Global Optimality -/

/-- Power vector sequence `q^{(n)} = (powerMinInterference net)^[n] net.pMax` generated by
Algorithm 1 (`DTAPC-PM`, lines 484–503) initialized at `q_i^{(0)} = P_i^{\max}`. -/
noncomputable def dtapcPMIter (net : MultiCellNetwork κ) (n : ℕ) : ι → ℝ :=
  (powerMinInterference net)^[n] net.pMax

/-- Convergence and global optimality of Algorithm 1 (`DTAPC-PM`, Section IV-B & IV-C):
whenever Problem (3) (`IsFeasibleMultiCell`) is feasible, the iterate sequence `dtapcPMIter net n`
converges as `n → ∞` to a unique fixed point `q^* = v(q^*)`, and the induced allocation
`m^* = powerMinOptTime net q^*`, `p_{ij}^* = reqPowerPerTime net m^* q^* i j`, `r^* = D` is the
unique globally optimal solution of sum power minimization Problem (3). -/
theorem dtapcPM_converges_and_optimal (net : MultiCellNetwork κ)
    (hfeas : ∃ m p r, IsFeasibleMultiCell net m p r) :
    ∃ qStar : ι → ℝ,
      let mStar := powerMinOptTime net qStar
      let pStar := fun i j ↦ reqPowerPerTime net mStar qStar i j
      (∀ i, 0 < qStar i) ∧
      powerMinInterference net qStar = qStar ∧
      Tendsto (dtapcPMIter net) atTop (𝓝 qStar) ∧
      IsFeasibleMultiCell net mStar pStar net.rateDemand ∧
      sumPower mStar pStar = ∑ i : ι, qStar i ∧
      (∀ m p r, IsFeasibleMultiCell net m p r → sumPower mStar pStar ≤ sumPower m p) ∧
      (∀ m p r, IsFeasibleMultiCell net m p r → sumPower m p = sumPower mStar pStar →
        m = mStar ∧ p = pStar ∧ r = net.rateDemand) := by
  have hred_ex : ∃ m q, IsFeasibleReducedPM net m q :=
    (theorem3_pm_problem_equivalence net).1.mp hfeas
  rcases hred_ex with ⟨m₀, q₀, h₀⟩
  have hsub₀ : ∃ q, (∀ i, 0 ≤ q i) ∧ powerMinInterference net q ≤ q :=
    ⟨q₀, h₀.q_nonneg, powerMinInterference_le_of_coupling net
      h₀.m_pos h₀.q_nonneg h₀.coupling_le h₀.time_le⟩
  obtain ⟨qStar, hpos, hfix, huniq_fix, htendsto⟩ :=
    corollary1_dtapcPM_converges_of_subinvariant net hsub₀ (fun i ↦ (net.pMax_pos i).le)
  obtain ⟨qStar', hfeas_red', hfix', hopt_red', huniq_red'⟩ :=
    corollary3_unique_optimal_solution net ⟨m₀, q₀, h₀⟩
  have hq_eq : qStar' = qStar := huniq_fix qStar' hfeas_red'.q_nonneg hfix'
  have hfeas_red : IsFeasibleReducedPM net (powerMinOptTime net qStar) qStar :=
    hq_eq ▸ hfeas_red'
  have hopt_red : ∀ m' q', IsFeasibleReducedPM net m' q' → ∑ i : ι, qStar i ≤ ∑ i : ι, q' i :=
    hq_eq ▸ hopt_red'
  let mStar := powerMinOptTime net qStar
  let pStar := fun i j ↦ reqPowerPerTime net mStar qStar i j
  have hthm3 := (theorem3_pm_problem_equivalence net).2 mStar qStar hfeas_red hopt_red
  refine ⟨qStar, hpos, hfix, htendsto, hthm3.1, hthm3.2.1, hthm3.2.2, ?_⟩
  intro m p r hmc heq_pow
  have hmc_opt : ∀ m' p' r', IsFeasibleMultiCell net m' p' r' → sumPower m p ≤ sumPower m' p' := by
    intro m' p' r' hmc'
    rw [heq_pow]
    exact hthm3.2.2 m' p' r' hmc'
  have hr_eq : r = net.rateDemand := (theorem2_pm_optimal_conditions net hmc hmc_opt).1
  obtain ⟨hred_m, hred_sum⟩ := feasibleMultiCell_to_reducedPM net hmc
  let q_m : ι → ℝ := fun i ↦ ∑ j : κ i, m i j * p i j
  have hq_m_opt : ∀ m'' q'', IsFeasibleReducedPM net m'' q'' →
      ∑ i : ι, q_m i ≤ ∑ i : ι, q'' i := by
    intro m'' q'' h''
    have hsum_eq : ∑ i : ι, q_m i = ∑ i : ι, qStar i := by
      dsimp only [q_m]
      rw [hred_sum, heq_pow, hthm3.2.1]
    rw [hsum_eq]
    exact hopt_red m'' q'' h''
  obtain ⟨hm_eq', hq_m_eq'⟩ := huniq_red' m q_m hred_m hq_m_opt
  have hm_eq : m = mStar := by
    dsimp only [mStar]
    rw [hm_eq', hq_eq]
  have hq_m_eq : q_m = qStar := hq_m_eq'.trans hq_eq
  refine ⟨hm_eq, ?_, hr_eq⟩
  ext i j
  have hdem : net.rateDemand i j ≤ cellRate net m p i j := by
    rw [← hmc.rate_eq i j]
    exact hmc.demand_le i j
  have hreq := reqPowerPerTime_le_of_demand_le net hmc.m_nonneg hmc.p_nonneg (hmc.m_pos i j) hdem
  have hrate_eq : cellRate net m p i j = net.rateDemand i j := by
    rw [← hmc.rate_eq i j, hr_eq]
  have hp_eq := (hreq.2.mpr hrate_eq).symm
  change p i j = reqPowerPerTime net mStar qStar i j
  rw [hp_eq]
  change reqPowerPerTime net m q_m i j = reqPowerPerTime net mStar qStar i j
  rw [hm_eq, hq_m_eq]

end MultiCellPowerMin

end Papers.arxiv_1707_00123
