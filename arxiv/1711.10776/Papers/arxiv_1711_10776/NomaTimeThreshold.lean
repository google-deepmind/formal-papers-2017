module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaohui Yang, Wei Xu, Yijin Pan, Cunhua
   Pan, Ming Chen, "Energy Efficient Resource Allocation in Machine-to-Machine Communications
   with Multiple Access and Energy Harvesting for IoT", arXiv:1711.10776 (v1),
   https://arxiv.org/abs/1711.10776, DOI: https://doi.org/10.1109/JIOT.2017.2778766. Original
   paper copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1711_10776.Model
public import Papers.arxiv_1711_10776.NomaOptimality
public import Papers.arxiv_1711_10776.NomaAlgorithm
public import Papers.arxiv_1711_10776.TdmaAnalysis

import PaperLib.Optimization.LinearProgramming.StrongDuality
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic

/-!
# Global NOMA Existence, Deadline Threshold Regimes, and Intended-Domain Witnesses

Formalization of global NOMA minimizer existence, the small-deadline and large-deadline time
allocation regimes of Section III-A and Appendix C of Yang–Xu–Pan–Pan–Chen (`arXiv:1711.10776v1`),
and non-degenerate multi-cluster multi-user witnesses verified under standard Lean axioms:

1. **Global NOMA optimum existence**: `NetworkModel.exists_isNomaOptimal_of_feasible` proves via
   compactness of each fixed-set feasible region and finiteness of active-harvesting configurations
   that any feasible NOMA problem admits a global minimizer.
2. **Small-deadline full-time optimality**: `NetworkModel.noma_opt_time_sum_eq_T` (for `0 < PC` and
   `T ≤ max_i min_j T_{ij}^*`) and `NetworkModel.noma_opt_time_sum_eq_T_of_PC_zero` (for `PC = 0`
   and arbitrary `T > 0`) prove that every optimal NOMA plan exhausts the full deadline `T`.
3. **Large-deadline strict-slack threshold and linear subproblem**:
   `NetworkModel.IsAppenCLPFeasible`, `NetworkModel.appenCLPObj`, `NetworkModel.IsAppenCLPOptimal`,
   `NetworkModel.nomaTimeUpperBound`, `NetworkModel.nomaAppenCOptTau`, and
   `NetworkModel.nomaUpperThreshold`, together with LP solvability
   `NetworkModel.exists_isAppenCLPOptimal` via strong linear-programming duality and the repaired
   inactive-deadline theorems `NetworkModel.noma_opt_time_sum_lt_T_of_lpFeasible` and
   `NetworkModel.noma_opt_time_sum_lt_T`.
4. **Counterexample and intended-domain non-vacuity**: budget invariance `NetworkModel.withBudgets`,
   the peak-power counterexample `exists_theorem2_part2_counterexample`, and the 2-cluster,
   4-MTCG, 8-MTCD joint witnesses `exists_intended_domain_joint_witness` and
   `exists_intended_domain_small_T_witness`.

## Main declarations

- `Papers.arxiv_1711_10776.NetworkModel.exists_isNomaOptimal_of_feasible`
- `Papers.arxiv_1711_10776.NetworkModel.noma_opt_time_sum_eq_T`
- `Papers.arxiv_1711_10776.NetworkModel.noma_opt_time_sum_eq_T_of_PC_zero`
- `Papers.arxiv_1711_10776.NetworkModel.IsAppenCLPFeasible`
- `Papers.arxiv_1711_10776.NetworkModel.appenCLPObj`
- `Papers.arxiv_1711_10776.NetworkModel.IsAppenCLPOptimal`
- `Papers.arxiv_1711_10776.NetworkModel.IsNomaFeasible.exists_qmax_ge_P0`
- `Papers.arxiv_1711_10776.NetworkModel.exists_isAppenCLPOptimal`
- `Papers.arxiv_1711_10776.NetworkModel.nomaMinClusterSize`
- `Papers.arxiv_1711_10776.NetworkModel.nomaEhTimeRatio`
- `Papers.arxiv_1711_10776.NetworkModel.nomaTimeUpperBound`
- `Papers.arxiv_1711_10776.NetworkModel.nomaAppenCOptTau`
- `Papers.arxiv_1711_10776.NetworkModel.nomaUpperThreshold`
- `Papers.arxiv_1711_10776.NetworkModel.noma_opt_time_sum_lt_T_of_lpFeasible`
- `Papers.arxiv_1711_10776.NetworkModel.noma_opt_time_sum_lt_T`
- `Papers.arxiv_1711_10776.NetworkModel.withBudgets`
- `Papers.arxiv_1711_10776.exists_theorem2_part2_counterexample`
- `Papers.arxiv_1711_10776.exists_intended_domain_joint_witness`
- `Papers.arxiv_1711_10776.exists_intended_domain_small_T_witness`

## Source correspondence

- `EE_M2M_NOMA_EH_yzh.tex` (`arXiv:1711.10776v1`): Section III-A Theorem 2 (Eqs. (25), (26))
  and Appendix C (problem (C.2), Eqs. (C.3), (C.4), (C.7), (C.8), (C.11), (C.12)).

## Formalization Notes

- In Theorem 2 Part 2 (Eq. (26)) and Appendix C (problem (C.2)), setting `\tilde t_i = T_i^*`
  omits the MTCD peak-power constraint `\tilde p_j ≤ P_j` (constraint (19f)): when
  `p_j^*(T_i^*) > P_j`, all feasible plans can be forced to exhaust `T` even for
  `T ≥ T_{\mathrm{Upp}}` (`exists_theorem2_part2_counterexample`). Moreover, Appendix C uses
  `P^{\mathrm{C}} > 0`, `Q^{\mathrm{C}} > 0`, and wireless energy conservation, Eq. (10).
- Display (C.2a) writes `t_{N+1}` and `J_k` for `t_{N+k}` and `I_k`, display (C.2b) writes
  `t_{N+i}` for `t_{N+k}`, and Eq. (C.7) step (a) writes `\sum_{i=1}^{N+1} \tilde E_i` for
  `\sum_{i=1}^N \tilde E_i`.
-/

public section

open Filter Set Real
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_1711_10776

namespace NetworkModel

/-! ### 1. Existence of Global NOMA Optimum -/

private noncomputable def nomaMtcdTimeLower (net : NetworkModel) (i : net.MTCG) : ℝ :=
  let j₀ : Fin (net.m i) := ⟨0, net.m_pos i⟩
  net.rateCoeff i j₀ / Real.log (1 + net.gainMTCD i j₀ * net.Pmax i j₀ / net.σSq)

private lemma nomaMtcdTimeLower_pos (net : NetworkModel) (i : net.MTCG) :
    0 < nomaMtcdTimeLower net i := by
  dsimp [nomaMtcdTimeLower]
  have hfrac : 0 < net.gainMTCD i ⟨0, net.m_pos i⟩ * net.Pmax i ⟨0, net.m_pos i⟩ / net.σSq :=
    div_pos (mul_pos (net.gainMTCD_pos _ _) (net.Pmax_pos _ _)) net.σSq_pos
  exact div_pos (net.rateCoeff_pos _ _) (Real.log_pos (by linarith))

private noncomputable def nomaMtcgTimeLower (net : NetworkModel) (k : Fin net.K) : ℝ :=
  let r₀ : Fin (net.c k) := ⟨0, net.c_pos k⟩
  (Real.log 2 * net.mtcgPayload ⟨k, r₀⟩) /
    (net.B * Real.log (1 + net.gainBS k r₀ * net.Qmax ⟨k, r₀⟩ / net.σSq))

private lemma nomaMtcgTimeLower_pos (net : NetworkModel) (k : Fin net.K) :
    0 < nomaMtcgTimeLower net k := by
  dsimp [nomaMtcgTimeLower]
  have hfrac : 0 < net.gainBS k ⟨0, net.c_pos k⟩ * net.Qmax ⟨k, ⟨0, net.c_pos k⟩⟩ / net.σSq :=
    div_pos (mul_pos (net.gainBS_pos _ _) (net.Qmax_pos _)) net.σSq_pos
  exact div_pos (mul_pos (Real.log_pos one_lt_two) (net.mtcgPayload_pos _))
    (mul_pos net.B_pos (Real.log_pos (by linarith)))

private lemma IsNomaFixedFeasible.mem_compact_bounds {net : NetworkModel}
    {S : net.MTCD → Finset (Fin net.K)} {q tMTCD : net.MTCG → ℝ} {tMTCG : Fin net.K → ℝ}
    (h : net.IsNomaFixedFeasible S q tMTCD tMTCG) :
    (∀ i, q i ∈ Icc 0 (net.Qmax i)) ∧
      (∀ i, tMTCD i ∈ Icc (nomaMtcdTimeLower net i) net.T) ∧
      (∀ k, tMTCG k ∈ Icc (nomaMtcgTimeLower net k) net.T) := by
  have hsum_mtcd_pos : 0 ≤ ∑ i : net.MTCG, tMTCD i :=
    Finset.sum_nonneg fun i _ ↦ (h.tMTCD_pos i).le
  have hsum_mtcg_pos : 0 ≤ ∑ k : Fin net.K, tMTCG k :=
    Finset.sum_nonneg fun k _ ↦ (h.tMTCG_pos k).le
  refine ⟨fun i ↦ h.2.2.2.2.2.1 i, fun i ↦ ⟨?_, ?_⟩, fun k ↦ ⟨?_, ?_⟩⟩
  · let j₀ : Fin (net.m i) := ⟨0, net.m_pos i⟩
    have ht : 0 < tMTCD i := h.tMTCD_pos i
    have hp := h.2.2.2.2.1 i j₀
    rw [nomaMtcdOptPower_eq_telescoping] at hp
    have htail : 1 ≤ Real.exp ((∑ l ∈ Finset.Ioi j₀, net.rateCoeff i l) / tMTCD i) :=
      Real.one_le_exp (div_nonneg
        (Finset.sum_nonneg fun l _ ↦ (net.rateCoeff_pos i l).le) ht.le)
    have hc : 0 < net.σSq / net.gainMTCD i j₀ := div_pos net.σSq_pos (net.gainMTCD_pos i j₀)
    have hexp_pos : 0 < Real.exp (net.rateCoeff i j₀ / tMTCD i) - 1 :=
      sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos (net.rateCoeff_pos i j₀) ht))
    have hle1 : (net.σSq / net.gainMTCD i j₀) * (Real.exp (net.rateCoeff i j₀ / tMTCD i) - 1) ≤
        net.Pmax i j₀ :=
      (le_mul_of_one_le_right (mul_pos hc hexp_pos).le htail).trans hp
    have hle2 : Real.exp (net.rateCoeff i j₀ / tMTCD i) ≤
        1 + net.gainMTCD i j₀ * net.Pmax i j₀ / net.σSq := by
      have hg := net.gainMTCD_pos i j₀
      have hs := net.σSq_pos
      have h3 : Real.exp (net.rateCoeff i j₀ / tMTCD i) - 1 ≤
          net.Pmax i j₀ / (net.σSq / net.gainMTCD i j₀) := (le_div_iff₀ hc).mpr (by linarith)
      rw [show net.Pmax i j₀ / (net.σSq / net.gainMTCD i j₀) =
          net.gainMTCD i j₀ * net.Pmax i j₀ / net.σSq by field_simp [hg.ne', hs.ne']] at h3
      linarith
    have hpos_m : 0 < net.gainMTCD i j₀ * net.Pmax i j₀ / net.σSq :=
      div_pos (mul_pos (net.gainMTCD_pos i j₀) (net.Pmax_pos i j₀)) net.σSq_pos
    have hlog_pos : 0 < Real.log (1 + net.gainMTCD i j₀ * net.Pmax i j₀ / net.σSq) :=
      Real.log_pos (by linarith)
    have hlog_le : net.rateCoeff i j₀ / tMTCD i ≤
        Real.log (1 + net.gainMTCD i j₀ * net.Pmax i j₀ / net.σSq) := by
      simpa using Real.log_le_log (Real.exp_pos _) hle2
    exact (div_le_iff₀ hlog_pos).mpr ((div_le_iff₀ ht).mp hlog_le |>.trans_eq (mul_comm _ _))
  · have hle := Finset.single_le_sum (fun i' _ ↦ (h.tMTCD_pos i').le) (Finset.mem_univ i)
    linarith [h.2.2.2.1]
  · let r₀ : Fin (net.c k) := ⟨0, net.c_pos k⟩
    have hτ : 0 < tMTCG k := h.tMTCG_pos k
    have hr := h.1 k r₀
    have hI : net.σSq ≤ net.nomaMtcgInterf q k r₀ := by
      rw [nomaMtcgInterf_def]
      have hs0 : 0 ≤ ∑ s ∈ Finset.Ioi r₀, net.gainBS k s * q ⟨k, s⟩ :=
        Finset.sum_nonneg fun s _ ↦ mul_nonneg (net.gainBS_pos k s).le (h.q_nonneg ⟨k, s⟩)
      linarith
    have hexp_eq : (2 : ℝ) ^ (net.mtcgPayload ⟨k, r₀⟩ / (net.B * tMTCG k)) =
        Real.exp ((Real.log 2 * net.mtcgPayload ⟨k, r₀⟩) / (net.B * tMTCG k)) := by
      rw [Real.rpow_def_of_pos two_pos]; congr 1; ring
    rw [hexp_eq] at hr
    have hexp_gt : 0 < Real.exp ((Real.log 2 * net.mtcgPayload ⟨k, r₀⟩) / (net.B * tMTCG k)) - 1 :=
      sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos
        (mul_pos (Real.log_pos one_lt_two) (net.mtcgPayload_pos ⟨k, r₀⟩))
        (mul_pos net.B_pos hτ)))
    have hle1 : (Real.exp ((Real.log 2 * net.mtcgPayload ⟨k, r₀⟩) / (net.B * tMTCG k)) - 1) *
        net.σSq ≤ net.gainBS k r₀ * net.Qmax ⟨k, r₀⟩ :=
      (mul_le_mul_of_nonneg_left hI hexp_gt.le).trans
        (hr.trans (mul_le_mul_of_nonneg_left (h.2.2.2.2.2.1 ⟨k, r₀⟩).2 (net.gainBS_pos k r₀).le))
    have hle2 : Real.exp ((Real.log 2 * net.mtcgPayload ⟨k, r₀⟩) / (net.B * tMTCG k)) ≤
        1 + net.gainBS k r₀ * net.Qmax ⟨k, r₀⟩ / net.σSq := by
      have := (le_div_iff₀ net.σSq_pos).mpr hle1; linarith
    have hpos_m : 0 < net.gainBS k r₀ * net.Qmax ⟨k, r₀⟩ / net.σSq :=
      div_pos (mul_pos (net.gainBS_pos k r₀) (net.Qmax_pos ⟨k, r₀⟩)) net.σSq_pos
    have hlog_pos : 0 < Real.log (1 + net.gainBS k r₀ * net.Qmax ⟨k, r₀⟩ / net.σSq) :=
      Real.log_pos (by linarith)
    have hlog_le : (Real.log 2 * net.mtcgPayload ⟨k, r₀⟩) / (net.B * tMTCG k) ≤
        Real.log (1 + net.gainBS k r₀ * net.Qmax ⟨k, r₀⟩ / net.σSq) := by
      simpa using Real.log_le_log (Real.exp_pos _) hle2
    have hmul := (div_le_iff₀ (mul_pos net.B_pos hτ)).mp hlog_le
    exact (div_le_iff₀ (mul_pos net.B_pos hlog_pos)).mpr (by linarith)
  · have hle := Finset.single_le_sum (fun k' _ ↦ (h.tMTCG_pos k').le) (Finset.mem_univ k)
    linarith [h.2.2.2.1]

private lemma continuous_eh_smooth (eh : EHParams) : Continuous eh.smooth :=
  continuous_iff_continuousAt.mpr fun x ↦ (eh.hasDerivAt_smooth x).continuousAt

private lemma exists_fixedSet_minimizer (net : NetworkModel)
    (S : net.MTCD → Finset (Fin net.K))
    (hne : ∃ v : (net.MTCG → ℝ) × (net.MTCG → ℝ) × (Fin net.K → ℝ),
      net.IsNomaFixedFeasible S v.1 v.2.1 v.2.2) :
    ∃ v : (net.MTCG → ℝ) × (net.MTCG → ℝ) × (Fin net.K → ℝ),
      net.IsNomaFixedFeasible S v.1 v.2.1 v.2.2 ∧
        ∀ v' : (net.MTCG → ℝ) × (net.MTCG → ℝ) × (Fin net.K → ℝ),
          net.IsNomaFixedFeasible S v'.1 v'.2.1 v'.2.2 →
          net.nomaFixedObj S v.1 v.2.1 v.2.2 ≤ net.nomaFixedObj S v'.1 v'.2.1 v'.2.2 := by
  let V := (net.MTCG → ℝ) × (net.MTCG → ℝ) × (Fin net.K → ℝ)
  let K_box : Set V :=
    (Set.pi univ fun i ↦ Icc 0 (net.Qmax i)) ×ˢ
      ((Set.pi univ fun i ↦ Icc (nomaMtcdTimeLower net i) net.T) ×ˢ
        (Set.pi univ fun k ↦ Icc (nomaMtcgTimeLower net k) net.T))
  have hK_compact : IsCompact K_box :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
      ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
        (isCompact_univ_pi fun _ ↦ isCompact_Icc))
  let tSafe : net.MTCG → V → ℝ := fun i v ↦ max (nomaMtcdTimeLower net i) (v.2.1 i)
  let τSafe : Fin net.K → V → ℝ := fun k v ↦ max (nomaMtcgTimeLower net k) (v.2.2 k)
  have htSafe_pos : ∀ i (v : V), 0 < tSafe i v :=
    fun i v ↦ (nomaMtcdTimeLower_pos net i).trans_le (le_max_left _ _)
  have hτSafe_pos : ∀ k (v : V), 0 < τSafe k v :=
    fun k v ↦ (nomaMtcgTimeLower_pos net k).trans_le (le_max_left _ _)
  have htSafe_cont : ∀ i, Continuous (tSafe i) :=
    fun i ↦ continuous_const.max ((continuous_apply i).comp (continuous_fst.comp continuous_snd))
  have hτSafe_cont : ∀ k, Continuous (τSafe k) :=
    fun k ↦ continuous_const.max ((continuous_apply k).comp (continuous_snd.comp continuous_snd))
  have hq_cont : ∀ i, Continuous (fun v : V ↦ v.1 i) :=
    fun i ↦ (continuous_apply i).comp continuous_fst
  have hp_cont : ∀ i j, Continuous (fun v : V ↦ net.nomaMtcdOptPower i j (tSafe i v)) := by
    intro i j
    have hdiv : ∀ c : ℝ, Continuous (fun v : V ↦ c / tSafe i v) :=
      fun c ↦ continuous_const.div (htSafe_cont i) fun v ↦ (htSafe_pos i v).ne'
    have hfn : (fun v : V ↦ net.nomaMtcdOptPower i j (tSafe i v)) = fun v ↦
        (net.σSq / net.gainMTCD i j) * (Real.exp (net.rateCoeff i j / tSafe i v) - 1) *
          Real.exp ((∑ l ∈ Finset.Ioi j, net.rateCoeff i l) / tSafe i v) :=
      funext fun v ↦ net.nomaMtcdOptPower_eq_telescoping i j (tSafe i v)
    rw [hfn]
    exact (continuous_const.mul ((Real.continuous_exp.comp (hdiv _)).sub continuous_const)).mul
      (Real.continuous_exp.comp (hdiv _))
  have hE_cont : ∀ i j, Continuous (fun v : V ↦ net.nomaMtcdOptEnergy i j (tSafe i v)) :=
    fun i j ↦ (htSafe_cont i).mul (((hp_cont i j).div_const net.η).add continuous_const)
  have hrf_cont : ∀ k i j, Continuous (fun v : V ↦ net.nomaReceivedRF v.1 k i j) :=
    fun k i j ↦ continuous_finsetSum _ fun r _ ↦ continuous_const.mul (hq_cont ⟨k, r⟩)
  have hinterf_cont : ∀ k r, Continuous (fun v : V ↦ net.nomaMtcgInterf v.1 k r) :=
    fun k r ↦ (continuous_finsetSum _ fun s _ ↦
      continuous_const.mul (hq_cont ⟨k, s⟩)).add continuous_const
  have hpow2_cont : ∀ k r, Continuous (fun v : V ↦
      ((2 : ℝ) ^ (net.mtcgPayload ⟨k, r⟩ / (net.B * τSafe k v)) - 1) *
        net.nomaMtcgInterf v.1 k r) := by
    intro k r
    have hexp : Continuous (fun v : V ↦
        (2 : ℝ) ^ (net.mtcgPayload ⟨k, r⟩ / (net.B * τSafe k v))) := by
      have hfn : (fun v : V ↦ (2 : ℝ) ^ (net.mtcgPayload ⟨k, r⟩ / (net.B * τSafe k v))) =
          fun v ↦ Real.exp (Real.log 2 * (net.mtcgPayload ⟨k, r⟩ / (net.B * τSafe k v))) :=
        funext fun _ ↦ Real.rpow_def_of_pos two_pos _
      rw [hfn]
      exact Real.continuous_exp.comp (continuous_const.mul
        (continuous_const.div (continuous_const.mul (hτSafe_cont k))
          fun v ↦ (mul_pos net.B_pos (hτSafe_pos k v)).ne'))
    exact (hexp.sub continuous_const).mul (hinterf_cont k r)
  let C_closed : Set V :=
    (⋂ k : Fin net.K, ⋂ r : Fin (net.c k),
      {v : V | ((2 : ℝ) ^ (net.mtcgPayload ⟨k, r⟩ / (net.B * τSafe k v)) - 1) *
        net.nomaMtcgInterf v.1 k r ≤ net.gainBS k r * v.1 ⟨k, r⟩}) ∩
    (⋂ i : net.MTCG, ⋂ j : Fin (net.m i),
      {v : V | net.nomaMtcdOptEnergy i j (tSafe i v) ≤
        ∑ k ∈ S ⟨i, j⟩, τSafe k v * net.eh.smooth (net.nomaReceivedRF v.1 k i j)}) ∩
    (⋂ i : net.MTCG, ⋂ j : Fin (net.m i), ⋂ k ∈ S ⟨i, j⟩,
      {v : V | net.eh.P₀ ≤ net.nomaReceivedRF v.1 k i j}) ∩
    {v : V | (∑ i : net.MTCG, v.2.1 i) + (∑ k : Fin net.K, v.2.2 k) ≤ net.T} ∩
    (⋂ i : net.MTCG, ⋂ j : Fin (net.m i),
      {v : V | net.nomaMtcdOptPower i j (tSafe i v) ≤ net.Pmax i j})
  have hC_closed : IsClosed C_closed :=
    ((((isClosed_iInter fun k ↦ isClosed_iInter fun r ↦
          isClosed_le (hpow2_cont k r) (continuous_const.mul (hq_cont ⟨k, r⟩))).inter
        (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
          isClosed_le (hE_cont i j) (continuous_finsetSum (S ⟨i, j⟩) fun k _ ↦
            (hτSafe_cont k).mul ((continuous_eh_smooth net.eh).comp (hrf_cont k i j))))).inter
        (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_biInter fun k _ ↦
          isClosed_le continuous_const (hrf_cont k i j))).inter
        (isClosed_le ((continuous_finsetSum _ fun i _ ↦
            (continuous_apply i).comp (continuous_fst.comp continuous_snd)).add
          (continuous_finsetSum _ fun k _ ↦
            (continuous_apply k).comp (continuous_snd.comp continuous_snd)))
          continuous_const)).inter
      (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
        isClosed_le (hp_cont i j) continuous_const)
  have hset_eq : {v : V | net.IsNomaFixedFeasible S v.1 v.2.1 v.2.2} = K_box ∩ C_closed := by
    ext v
    constructor
    · intro hv
      obtain ⟨hq_b, ht_b, hτ_b⟩ := hv.mem_compact_bounds
      have ht_eq : ∀ i, tSafe i v = v.2.1 i := fun i ↦ max_eq_right (ht_b i).1
      have hτ_eq : ∀ k, τSafe k v = v.2.2 k := fun k ↦ max_eq_right (hτ_b k).1
      refine ⟨⟨fun i _ ↦ hq_b i, fun i _ ↦ ht_b i, fun k _ ↦ hτ_b k⟩, ?_⟩
      simp only [C_closed, mem_inter_iff, mem_iInter, mem_ofPred_eq, ht_eq, hτ_eq]
      exact ⟨⟨⟨⟨hv.1, hv.2.1⟩, hv.2.2.1⟩, hv.2.2.2.1⟩, hv.2.2.2.2.1⟩
    · rintro ⟨⟨hq_b, ht_b, hτ_b⟩, hC⟩
      have ht_eq : ∀ i, tSafe i v = v.2.1 i := fun i ↦ max_eq_right (ht_b i (mem_univ i)).1
      have hτ_eq : ∀ k, τSafe k v = v.2.2 k := fun k ↦ max_eq_right (hτ_b k (mem_univ k)).1
      simp only [C_closed, mem_inter_iff, mem_iInter, mem_ofPred_eq, ht_eq, hτ_eq] at hC
      simp only [mem_ofPred_eq, isNomaFixedFeasible_iff]
      exact ⟨hC.1.1.1.1, hC.1.1.1.2, hC.1.1.2, hC.1.2, hC.2, fun i ↦ hq_b i (mem_univ i),
        fun i ↦ (nomaMtcdTimeLower_pos net i).trans_le (ht_b i (mem_univ i)).1,
        fun k ↦ (nomaMtcgTimeLower_pos net k).trans_le (hτ_b k (mem_univ k)).1⟩
  have hF_compact : IsCompact {v : V | net.IsNomaFixedFeasible S v.1 v.2.1 v.2.2} := by
    rw [hset_eq]; exact hK_compact.inter_right hC_closed
  let objSafe : V → ℝ := fun v ↦
    (∑ i : net.MTCG, ∑ j : Fin (net.m i), net.nomaMtcdOptEnergy i j (tSafe i v)) +
      (∑ k : Fin net.K, ∑ r : Fin (net.c k), v.2.2 k * (v.1 ⟨k, r⟩ / net.ξ + net.QC)) -
      ∑ i : net.MTCG, ∑ j : Fin (net.m i), ∑ k ∈ S ⟨i, j⟩,
        v.2.2 k * net.eh.smooth (net.nomaReceivedRF v.1 k i j)
  have hobj_cont : Continuous objSafe :=
    ((continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦ hE_cont i j).add
      (continuous_finsetSum _ fun k _ ↦ continuous_finsetSum _ fun r _ ↦
        ((continuous_apply k).comp (continuous_snd.comp continuous_snd)).mul
          (((hq_cont ⟨k, r⟩).div_const net.ξ).add continuous_const))).sub
      (continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
        continuous_finsetSum _ fun k _ ↦
          ((continuous_apply k).comp (continuous_snd.comp continuous_snd)).mul
            ((continuous_eh_smooth net.eh).comp (hrf_cont k i j)))
  have hobj_eq : ∀ v ∈ {v : V | net.IsNomaFixedFeasible S v.1 v.2.1 v.2.2},
      net.nomaFixedObj S v.1 v.2.1 v.2.2 = objSafe v := by
    intro v hv
    obtain ⟨_, ht_b, _⟩ := hv.mem_compact_bounds
    have ht_eq : ∀ i, tSafe i v = v.2.1 i := fun i ↦ max_eq_right (ht_b i).1
    simp only [objSafe, nomaFixedObj_def, nomaGroupOptEnergy_def, ht_eq]
  obtain ⟨v₀, hv₀⟩ := hne
  obtain ⟨vStar, hvStar_mem, hvStar_min⟩ :=
    hF_compact.exists_isMinOn ⟨v₀, hv₀⟩ (hobj_cont.continuousOn.congr hobj_eq)
  exact ⟨vStar, hvStar_mem, fun v' hv' ↦ hvStar_min hv'⟩

/-- Every feasible NOMA resource-allocation problem admits at least one global minimizer. -/
theorem exists_isNomaOptimal_of_feasible (net : NetworkModel)
    (hfeas : ∃ x₀ : NomaPlan net, net.IsNomaFeasible x₀) :
    ∃ x : NomaPlan net, net.IsNomaOptimal x := by
  classical
  obtain ⟨x₀, hx₀⟩ := hfeas
  let V := (net.MTCG → ℝ) × (net.MTCG → ℝ) × (Fin net.K → ℝ)
  let F : Finset (net.MTCD → Finset (Fin net.K)) :=
    Finset.univ.filter fun S ↦ ∃ v : V, net.IsNomaFixedFeasible S v.1 v.2.1 v.2.2
  have hS₀ : nomaActiveEHSet net x₀.q ∈ F :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨(x₀.q, x₀.tMTCD, x₀.tMTCG),
      (isNomaFixedFeasible_active_of_isNomaFeasible net hx₀).1⟩⟩
  let bestV : (S : {S // S ∈ F}) → V := fun ⟨S, hSF⟩ ↦
    Classical.choose (exists_fixedSet_minimizer net S (Finset.mem_filter.mp hSF).2)
  have hbestV : ∀ u : {S // S ∈ F},
      net.IsNomaFixedFeasible u.1 (bestV u).1 (bestV u).2.1 (bestV u).2.2 ∧
        ∀ v' : V, net.IsNomaFixedFeasible u.1 v'.1 v'.2.1 v'.2.2 →
          net.nomaFixedObj u.1 (bestV u).1 (bestV u).2.1 (bestV u).2.2 ≤
            net.nomaFixedObj u.1 v'.1 v'.2.1 v'.2.2 := fun ⟨S, hSF⟩ ↦
    Classical.choose_spec (exists_fixedSet_minimizer net S (Finset.mem_filter.mp hSF).2)
  have hF_att : F.attach.Nonempty := ⟨⟨nomaActiveEHSet net x₀.q, hS₀⟩, Finset.mem_attach _ _⟩
  obtain ⟨uStar, _, huStar_min⟩ := Finset.exists_min_image F.attach
    (fun u ↦ net.nomaFixedObj u.1 (bestV u).1 (bestV u).2.1 (bestV u).2.2) hF_att
  let vStar := bestV uStar
  have hvStar := (hbestV uStar).1
  refine ⟨nomaFixedFeasible_toNomaPlan net vStar.1 vStar.2.1 vStar.2.2,
    hvStar.toNomaFeasible, fun y hy ↦ ?_⟩
  have hy_act := isNomaFixedFeasible_active_of_isNomaFeasible net hy
  have hSy_mem : nomaActiveEHSet net y.q ∈ F :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨(y.q, y.tMTCD, y.tMTCG), hy_act.1⟩⟩
  let uy : {S // S ∈ F} := ⟨nomaActiveEHSet net y.q, hSy_mem⟩
  calc net.nomaTotalEnergy (nomaFixedFeasible_toNomaPlan net vStar.1 vStar.2.1 vStar.2.2)
      ≤ net.nomaFixedObj uStar.1 vStar.1 vStar.2.1 vStar.2.2 :=
        nomaTotalEnergy_le_nomaFixedObj net uStar.1 hvStar.2.2.1 fun k ↦ (hvStar.tMTCG_pos k).le
    _ ≤ net.nomaFixedObj uy.1 (bestV uy).1 (bestV uy).2.1 (bestV uy).2.2 :=
        huStar_min uy (Finset.mem_attach _ _)
    _ ≤ net.nomaFixedObj (nomaActiveEHSet net y.q) y.q y.tMTCD y.tMTCG :=
        (hbestV uy).2 (y.q, y.tMTCD, y.tMTCG) hy_act.1
    _ ≤ net.nomaTotalEnergy y := hy_act.2

/-! ### 2. Small-Deadline Full-Time Optimality -/

private lemma not_lt_T_of_energy_strict_dec {net : NetworkModel} {x : NomaPlan net}
    (hx : net.IsNomaOptimal x) (n : net.MTCG)
    (hdec : ∀ tn' : ℝ, x.tMTCD n < tn' → tn' ≤ net.T →
      ∀ j : Fin (net.m n), net.nomaMtcdOptEnergy n j tn' <
        net.nomaMtcdOptEnergy n j (x.tMTCD n)) :
    (∑ i : net.MTCG, x.tMTCD i) + (∑ k : Fin net.K, x.tMTCG k) = net.T := by
  classical
  have hfeas := hx.1
  refine le_antisymm hfeas.2.2.2.1 ?_
  by_contra hnot
  have hlt : (∑ i : net.MTCG, x.tMTCD i) + (∑ k : Fin net.K, x.tMTCG k) < net.T :=
    lt_of_not_ge hnot
  let ε : ℝ := net.T - ((∑ i : net.MTCG, x.tMTCD i) + (∑ k : Fin net.K, x.tMTCG k))
  have hε_pos : 0 < ε := sub_pos.mpr hlt
  let tn' : ℝ := x.tMTCD n + ε
  have htn_pos : 0 < x.tMTCD n := hfeas.tMTCD_pos n
  have htn'_gt : x.tMTCD n < tn' := lt_add_of_pos_right _ hε_pos
  have htn'_pos : 0 < tn' := htn_pos.trans htn'_gt
  have htn'_le_T : tn' ≤ net.T := by
    have h1 := Finset.single_le_sum (fun i _ ↦ hfeas.2.2.2.2.2.2.1 i) (Finset.mem_univ n)
    have h2 : 0 ≤ ∑ k : Fin net.K, x.tMTCG k :=
      Finset.sum_nonneg fun k _ ↦ hfeas.2.2.2.2.2.2.2 k
    dsimp [tn', ε]; linarith
  let y : NomaPlan net :=
    { p := fun i j ↦ if i = n then net.nomaMtcdOptPower i j tn' else x.p i j
      q := x.q
      tMTCD := fun i ↦ if i = n then tn' else x.tMTCD i
      tMTCG := x.tMTCG }
  have hxp_eq : ∀ j, x.p n j = net.nomaMtcdOptPower n j (x.tMTCD n) :=
    fun j ↦ isNomaOptimal_mtcdPower_eq hx n j
  have hxE_eq : ∀ j, net.nomaMtcdEnergy x n j = net.nomaMtcdOptEnergy n j (x.tMTCD n) := by
    intro j; rw [nomaMtcdEnergy_def, hxp_eq j, nomaMtcdOptEnergy_def]
  have hyE_eq : ∀ j, net.nomaMtcdEnergy y n j = net.nomaMtcdOptEnergy n j tn' := by
    intro j; simp [y, nomaMtcdEnergy_def, nomaMtcdOptEnergy_def]
  have hy_feas : net.IsNomaFeasible y := by
    rw [isNomaFeasible_iff]
    refine ⟨?_, hfeas.2.1, ?_, ?_, ?_, hfeas.2.2.2.2.2.1, ?_, hfeas.2.2.2.2.2.2.2⟩
    · intro i j
      by_cases hi : i = n
      · subst hi
        exact (nomaMtcdRate_of_optPower net i htn'_pos (by simp [y]) (fun l ↦ by simp [y]) j).ge
      · have hrate : net.nomaMtcdRate y i j = net.nomaMtcdRate x i j := by
          simp [y, hi, nomaMtcdRate_def, nomaMtcdInterf_def]
        rw [hrate]; exact hfeas.1 i j
    · intro i j
      have hH : net.nomaHarvestedEnergy y i j = net.nomaHarvestedEnergy x i j := rfl
      rw [hH]
      by_cases hi : i = n
      · subst hi
        rw [hyE_eq j]
        exact (hdec tn' htn'_gt htn'_le_T j).le.trans ((hxE_eq j).symm.le.trans (hfeas.2.2.1 i j))
      · have hE : net.nomaMtcdEnergy y i j = net.nomaMtcdEnergy x i j := by
          simp [y, hi, nomaMtcdEnergy_def]
        rw [hE]; exact hfeas.2.2.1 i j
    · have hsum_t : ∑ i : net.MTCG, y.tMTCD i = (∑ i : net.MTCG, x.tMTCD i) + ε := by
        have hdiff : ∀ i : net.MTCG, y.tMTCD i = x.tMTCD i + (if i = n then ε else 0) := by
          intro i; dsimp [y, tn']; split_ifs with h
          · subst h; ring
          · ring
        simp_rw [hdiff]
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp
      change (∑ i : net.MTCG, y.tMTCD i) + (∑ k : Fin net.K, x.tMTCG k) ≤ net.T
      rw [hsum_t]; dsimp [ε]; linarith
    · intro i j
      by_cases hi : i = n
      · subst hi
        simp only [y, ↓reduceIte]
        have hp_lt := net.strictAntiOn_nomaMtcdOptPower i j htn_pos htn'_pos htn'_gt
        exact ⟨net.nomaMtcdOptPower_nonneg i j htn'_pos,
          hp_lt.le.trans ((hxp_eq j).symm.le.trans (hfeas.2.2.2.2.1 i j).2)⟩
      · simp only [y, hi, ↓reduceIte]; exact hfeas.2.2.2.2.1 i j
    · intro i; dsimp [y]; split_ifs; exacts [htn'_pos.le, hfeas.2.2.2.2.2.2.1 i]
  have hE_le : ∀ i j, net.nomaMtcdEnergy y i j ≤ net.nomaMtcdEnergy x i j := by
    intro i j
    by_cases hi : i = n
    · subst hi; rw [hyE_eq j, hxE_eq j]; exact (hdec tn' htn'_gt htn'_le_T j).le
    · simp [y, hi, nomaMtcdEnergy_def]
  let j₀ : Fin (net.m n) := ⟨0, net.m_pos n⟩
  have hE_lt : net.nomaMtcdEnergy y n j₀ < net.nomaMtcdEnergy x n j₀ := by
    rw [hyE_eq j₀, hxE_eq j₀]; exact hdec tn' htn'_gt htn'_le_T j₀
  have hsum_lt : ∑ i : net.MTCG, ∑ j : Fin (net.m i), net.nomaMtcdEnergy y i j <
      ∑ i : net.MTCG, ∑ j : Fin (net.m i), net.nomaMtcdEnergy x i j :=
    Finset.sum_lt_sum (fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hE_le i j)
      ⟨n, Finset.mem_univ n,
        Finset.sum_lt_sum (fun j _ ↦ hE_le n j) ⟨j₀, Finset.mem_univ j₀, hE_lt⟩⟩
  have htot_lt : net.nomaTotalEnergy y < net.nomaTotalEnergy x := by
    rw [nomaTotalEnergy_def, nomaTotalEnergy_def]
    have hcl : ∑ k : Fin net.K, net.nomaClusterEnergy y k =
        ∑ k : Fin net.K, net.nomaClusterEnergy x k := rfl
    linarith
  exact not_lt_of_ge (hx.2 y hy_feas) htot_lt

/-- When `0 < PC` and the deadline `T` does not exceed the minimax stationary duration
`max_i min_j nomaMtcdOptTime i j`, every optimal NOMA plan exhausts the full deadline `T`. -/
theorem noma_opt_time_sum_eq_T {net : NetworkModel} {x : NomaPlan net} (hPC : 0 < net.PC)
    (hT : net.T ≤ Finset.sup' Finset.univ Finset.univ_nonempty
      (fun i ↦ Finset.inf' Finset.univ Finset.univ_nonempty (fun j ↦ net.nomaMtcdOptTime i j)))
    (hx : net.IsNomaOptimal x) :
    (∑ i : net.MTCG, x.tMTCD i) + (∑ k : Fin net.K, x.tMTCG k) = net.T := by
  obtain ⟨n, _, hn_eq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun i : net.MTCG ↦
      Finset.inf' Finset.univ Finset.univ_nonempty (fun j ↦ net.nomaMtcdOptTime i j))
  refine not_lt_T_of_energy_strict_dec hx n fun tn' hlt hle j ↦ ?_
  have hT_le_j : net.T ≤ net.nomaMtcdOptTime n j :=
    hT.trans (hn_eq.le.trans (Finset.inf'_le _ (Finset.mem_univ j)))
  have htn_pos : 0 < x.tMTCD n := hx.1.tMTCD_pos n
  exact net.strictAntiOn_nomaMtcdOptEnergy_Ioc n j hPC
    ⟨htn_pos, (hlt.le.trans hle).trans hT_le_j⟩ ⟨htn_pos.trans hlt, hle.trans hT_le_j⟩ hlt

/-- When `PC = 0`, every optimal NOMA plan exhausts the full deadline `T` for any `T > 0`. -/
theorem noma_opt_time_sum_eq_T_of_PC_zero {net : NetworkModel} {x : NomaPlan net}
    (hPC : net.PC = 0) (hx : net.IsNomaOptimal x) :
    (∑ i : net.MTCG, x.tMTCD i) + (∑ k : Fin net.K, x.tMTCG k) = net.T := by
  let n : net.MTCG := Classical.arbitrary net.MTCG
  refine not_lt_T_of_energy_strict_dec hx n fun tn' hlt _ j ↦ ?_
  have htn_pos : 0 < x.tMTCD n := hx.1.tMTCD_pos n
  exact net.strictAntiOn_nomaMtcdOptEnergy_of_PC_zero n j hPC htn_pos (htn_pos.trans hlt) hlt

/-! ### 3. Unconstrained-Deadline Cluster-Time LP and Upper Deadline Threshold -/

/-- Feasibility predicate for the cluster-duration linear program at maximal MTCG powers `Qmax`
and stationary group MTCD durations `nomaGroupOptTime`. -/
def IsAppenCLPFeasible (net : NetworkModel) (τ : Fin net.K → ℝ) : Prop :=
  (∀ k r, net.mtcgPayload ⟨k, r⟩ ≤
    net.B * τ k * Real.logb 2
      (1 + net.gainBS k r * net.Qmax ⟨k, r⟩ / net.nomaMtcgInterf net.Qmax k r)) ∧
  (∀ i j, net.nomaMtcdOptEnergy i j (net.nomaGroupOptTime i) ≤
    ∑ k : Fin net.K, τ k * net.eh.output (net.nomaReceivedRF net.Qmax k i j)) ∧
  (∀ k, 0 ≤ τ k)

lemma isAppenCLPFeasible_def (net : NetworkModel) (τ : Fin net.K → ℝ) :
    net.IsAppenCLPFeasible τ =
      ((∀ k r, net.mtcgPayload ⟨k, r⟩ ≤
          net.B * τ k * Real.logb 2
            (1 + net.gainBS k r * net.Qmax ⟨k, r⟩ / net.nomaMtcgInterf net.Qmax k r)) ∧
       (∀ i j, net.nomaMtcdOptEnergy i j (net.nomaGroupOptTime i) ≤
          ∑ k : Fin net.K, τ k * net.eh.output (net.nomaReceivedRF net.Qmax k i j)) ∧
       (∀ k, 0 ≤ τ k)) := by rfl

@[simp]
lemma isAppenCLPFeasible_iff (net : NetworkModel) (τ : Fin net.K → ℝ) :
    net.IsAppenCLPFeasible τ ↔
      (∀ k r, net.mtcgPayload ⟨k, r⟩ ≤
        net.B * τ k * Real.logb 2
          (1 + net.gainBS k r * net.Qmax ⟨k, r⟩ / net.nomaMtcgInterf net.Qmax k r)) ∧
      (∀ i j, net.nomaMtcdOptEnergy i j (net.nomaGroupOptTime i) ≤
        ∑ k : Fin net.K, τ k * net.eh.output (net.nomaReceivedRF net.Qmax k i j)) ∧
      (∀ k, 0 ≤ τ k) := Iff.rfl

/-- Linear objective function of the cluster-duration subproblem at maximal MTCG powers `Qmax`. -/
noncomputable def appenCLPObj (net : NetworkModel) (τ : Fin net.K → ℝ) : ℝ :=
  ∑ k : Fin net.K,
    ((∑ r : Fin (net.c k), τ k * (net.Qmax ⟨k, r⟩ / net.ξ + net.QC)) -
      ∑ i : net.MTCG, ∑ j : Fin (net.m i),
        τ k * net.eh.output (net.nomaReceivedRF net.Qmax k i j))

lemma appenCLPObj_def (net : NetworkModel) (τ : Fin net.K → ℝ) :
    net.appenCLPObj τ =
      ∑ k : Fin net.K,
        ((∑ r : Fin (net.c k), τ k * (net.Qmax ⟨k, r⟩ / net.ξ + net.QC)) -
          ∑ i : net.MTCG, ∑ j : Fin (net.m i),
            τ k * net.eh.output (net.nomaReceivedRF net.Qmax k i j)) := by rfl

/-- Optimality predicate for the unconstrained-deadline cluster-duration linear program. -/
def IsAppenCLPOptimal (net : NetworkModel) (τ : Fin net.K → ℝ) : Prop :=
  net.IsAppenCLPFeasible τ ∧
    ∀ τ', net.IsAppenCLPFeasible τ' → net.appenCLPObj τ ≤ net.appenCLPObj τ'

lemma isAppenCLPOptimal_def (net : NetworkModel) (τ : Fin net.K → ℝ) :
    net.IsAppenCLPOptimal τ =
      (net.IsAppenCLPFeasible τ ∧
        ∀ τ', net.IsAppenCLPFeasible τ' → net.appenCLPObj τ ≤ net.appenCLPObj τ') := by rfl

@[simp]
lemma isAppenCLPOptimal_iff (net : NetworkModel) (τ : Fin net.K → ℝ) :
    net.IsAppenCLPOptimal τ ↔
      net.IsAppenCLPFeasible τ ∧
        ∀ τ', net.IsAppenCLPFeasible τ' → net.appenCLPObj τ ≤ net.appenCLPObj τ' := Iff.rfl

/-- Existence of any feasible NOMA plan implies that every MTCD receives RF power at least `P₀`
from at least one MTCG cluster at full power `Qmax`. -/
theorem IsNomaFeasible.exists_qmax_ge_P0 {net : NetworkModel} {x : NomaPlan net}
    (hx : net.IsNomaFeasible x) (i : net.MTCG) (j : Fin (net.m i)) :
    ∃ k : Fin net.K, net.eh.P₀ ≤ net.nomaReceivedRF net.Qmax k i j := by
  have ht_pos : 0 < x.tMTCD i := hx.tMTCD_pos i
  have hp_pos : 0 < x.p i j :=
    (net.nomaMtcdOptPower_pos i j ht_pos).trans_le
      (nomaMtcdOptPower_le_of_isNomaFeasible net hx i j)
  have hE_pos : 0 < net.nomaMtcdEnergy x i j := by
    rw [nomaMtcdEnergy_def]
    exact mul_pos ht_pos (add_pos_of_pos_of_nonneg (div_pos hp_pos net.η_pos) net.PC_nonneg)
  have hH_pos : 0 < net.nomaHarvestedEnergy x i j := hE_pos.trans_le (hx.2.2.1 i j)
  rw [nomaHarvestedEnergy_def] at hH_pos
  have hH_qmax : 0 < ∑ k : Fin net.K,
      x.tMTCG k * net.eh.output (net.nomaReceivedRF net.Qmax k i j) := by
    refine hH_pos.trans_le (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
      (net.eh.monotone_output ?_) (hx.2.2.2.2.2.2.2 k))
    rw [nomaReceivedRF_def, nomaReceivedRF_def]
    exact Finset.sum_le_sum fun r _ ↦
      mul_le_mul_of_nonneg_left (hx.2.2.2.2.2.1 ⟨k, r⟩).2 (net.gainCross_nonneg _ _)
  by_contra hnone
  push Not at hnone
  have hzero : ∑ k : Fin net.K,
      x.tMTCG k * net.eh.output (net.nomaReceivedRF net.Qmax k i j) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by rw [net.eh.output_of_lt (hnone k), mul_zero]
  linarith

private noncomputable def appenCLPMatrix (net : NetworkModel) :
    Matrix (net.MTCG ⊕ net.MTCD) (Fin net.K) ℝ :=
  Matrix.of fun row k' ↦ match row with
    | .inl ⟨k, r⟩ =>
        if k' = k then
          net.B * Real.logb 2
            (1 + net.gainBS k r * net.Qmax ⟨k, r⟩ / net.nomaMtcgInterf net.Qmax k r)
        else 0
    | .inr ⟨i, j⟩ => net.eh.output (net.nomaReceivedRF net.Qmax k' i j)

private noncomputable def appenCLPBound (net : NetworkModel) : net.MTCG ⊕ net.MTCD → ℝ
  | .inl i => net.mtcgPayload i
  | .inr ⟨i, j⟩ => net.nomaMtcdOptEnergy i j (net.nomaGroupOptTime i)

private noncomputable def appenCLPCost (net : NetworkModel) : Fin net.K → ℝ :=
  fun k ↦ (∑ r : Fin (net.c k), (net.Qmax ⟨k, r⟩ / net.ξ + net.QC)) -
    ∑ i : net.MTCG, ∑ j : Fin (net.m i), net.eh.output (net.nomaReceivedRF net.Qmax k i j)

private lemma isAppenCLPFeasible_iff_lp (net : NetworkModel) (τ : Fin net.K → ℝ) :
    net.IsAppenCLPFeasible τ ↔
      LinearProgramming.IsIneqPrimalFeasible (appenCLPMatrix net) (appenCLPBound net) τ := by
  rw [isAppenCLPFeasible_iff, LinearProgramming.isIneqPrimalFeasible_iff]
  constructor
  · rintro ⟨hr, heh, hτ⟩
    refine ⟨fun row ↦ ?_, hτ⟩
    rcases row with ⟨k, r⟩ | ⟨i, j⟩
    · simp only [appenCLPBound, appenCLPMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply,
        ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact (hr k r).trans_eq (by ring)
    · simp only [appenCLPBound, appenCLPMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply]
      exact (heh i j).trans_eq (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)
  · rintro ⟨hrow, hτ⟩
    refine ⟨fun k r ↦ ?_, fun i j ↦ ?_, hτ⟩
    · have h := hrow (.inl ⟨k, r⟩)
      simp only [appenCLPBound, appenCLPMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply,
        ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
      exact h.trans_eq (by ring)
    · have h := hrow (.inr ⟨i, j⟩)
      simp only [appenCLPBound, appenCLPMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply] at h
      exact h.trans_eq (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)

private lemma appenCLPObj_eq_dotProduct (net : NetworkModel) (τ : Fin net.K → ℝ) :
    net.appenCLPObj τ = appenCLPCost net ⬝ᵥ τ := by
  rw [appenCLPObj_def, dotProduct]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [appenCLPCost, sub_mul, Finset.sum_mul]
  congr 1
  · exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Under wireless energy conservation and positive maximal harvested power at every MTCD, the
cluster-duration linear subproblem admits an optimal solution `τStar`. -/
theorem exists_isAppenCLPOptimal (net : NetworkModel)
    (hcons : net.HasNomaEnergyConservation)
    (heh : ∀ i j, ∃ k : Fin net.K, net.eh.P₀ ≤ net.nomaReceivedRF net.Qmax k i j) :
    ∃ τStar : Fin net.K → ℝ, net.IsAppenCLPOptimal τStar := by
  have hR_pos : ∀ k r, 0 < net.B * Real.logb 2
      (1 + net.gainBS k r * net.Qmax ⟨k, r⟩ / net.nomaMtcgInterf net.Qmax k r) := by
    intro k r
    have hI := net.nomaMtcgInterf_pos (fun i ↦ (net.Qmax_pos i).le) k r
    have hdiv := div_pos (mul_pos (net.gainBS_pos k r) (net.Qmax_pos ⟨k, r⟩)) hI
    exact mul_pos net.B_pos (Real.logb_pos one_lt_two (by linarith))
  have hU_pos : ∀ i j, 0 < ∑ k : Fin net.K,
      net.eh.output (net.nomaReceivedRF net.Qmax k i j) := by
    intro i j
    obtain ⟨k₀, hk₀⟩ := heh i j
    have hk₀_pos : 0 < net.eh.output (net.nomaReceivedRF net.Qmax k₀ i j) :=
      (net.eh.output_pos_iff _).mpr hk₀
    exact hk₀_pos.trans_le (Finset.single_le_sum
      (f := fun k ↦ net.eh.output (net.nomaReceivedRF net.Qmax k i j))
      (fun k _ ↦ net.eh.output_nonneg _) (Finset.mem_univ k₀))
  let C_rate : ℝ := Finset.sup' Finset.univ Finset.univ_nonempty fun u : net.MTCG ↦
    net.mtcgPayload u / (net.B * Real.logb 2
      (1 + net.gainBS u.1 u.2 * net.Qmax u / net.nomaMtcgInterf net.Qmax u.1 u.2))
  let C_eh : ℝ := Finset.sup' Finset.univ Finset.univ_nonempty fun d : net.MTCD ↦
    net.nomaMtcdOptEnergy d.1 d.2 (net.nomaGroupOptTime d.1) /
      ∑ k : Fin net.K, net.eh.output (net.nomaReceivedRF net.Qmax k d.1 d.2)
  let C₀ : ℝ := max 0 (max C_rate C_eh)
  have hC₀_nonneg : 0 ≤ C₀ := le_max_left _ _
  have hfeas₀ : net.IsAppenCLPFeasible (fun _ ↦ C₀) := by
    rw [isAppenCLPFeasible_iff]
    refine ⟨fun k r ↦ ?_, fun i j ↦ ?_, fun _ ↦ hC₀_nonneg⟩
    · have hle : net.mtcgPayload ⟨k, r⟩ / (net.B * Real.logb 2
          (1 + net.gainBS k r * net.Qmax ⟨k, r⟩ / net.nomaMtcgInterf net.Qmax k r)) ≤ C₀ :=
        (Finset.le_sup' (f := fun u : net.MTCG ↦ net.mtcgPayload u / (net.B * Real.logb 2
          (1 + net.gainBS u.1 u.2 * net.Qmax u / net.nomaMtcgInterf net.Qmax u.1 u.2)))
          (Finset.mem_univ (⟨k, r⟩ : net.MTCG))).trans
          ((le_max_left _ _).trans (le_max_right _ _))
      exact ((div_le_iff₀ (hR_pos k r)).mp hle).trans_eq (by ring)
    · have hle : net.nomaMtcdOptEnergy i j (net.nomaGroupOptTime i) /
          (∑ k : Fin net.K, net.eh.output (net.nomaReceivedRF net.Qmax k i j)) ≤ C₀ :=
        (Finset.le_sup' (f := fun d : net.MTCD ↦
          net.nomaMtcdOptEnergy d.1 d.2 (net.nomaGroupOptTime d.1) /
            ∑ k : Fin net.K, net.eh.output (net.nomaReceivedRF net.Qmax k d.1 d.2))
          (Finset.mem_univ (⟨i, j⟩ : net.MTCD))).trans
          ((le_max_right _ _).trans (le_max_right _ _))
      exact ((div_le_iff₀ (hU_pos i j)).mp hle).trans_eq (Finset.mul_sum _ _ _)
  have hc_nonneg : ∀ k : Fin net.K, 0 ≤ appenCLPCost net k := by
    intro k
    have hlt := hcons k net.Qmax (fun i ↦ (net.Qmax_pos i).le)
      ⟨⟨0, net.c_pos k⟩, net.Qmax_pos _⟩
    have hq_le : ∑ r : Fin (net.c k), net.Qmax ⟨k, r⟩ ≤
        ∑ r : Fin (net.c k), (net.Qmax ⟨k, r⟩ / net.ξ + net.QC) :=
      Finset.sum_le_sum fun r _ ↦ by
        have h1 : net.Qmax ⟨k, r⟩ ≤ net.Qmax ⟨k, r⟩ / net.ξ :=
          (le_div_iff₀ net.ξ_pos).mpr
            (mul_le_of_le_one_right (net.Qmax_pos ⟨k, r⟩).le net.ξ_le_one)
        linarith [net.QC_nonneg]
    dsimp [appenCLPCost]; linarith
  have hbdd : BddBelow ((appenCLPCost net ⬝ᵥ ·) ''
      {τ | LinearProgramming.IsIneqPrimalFeasible (appenCLPMatrix net)
        (appenCLPBound net) τ}) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨τ, hτ, rfl⟩
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hc_nonneg k) (hτ.nonneg k)
  obtain ⟨τStar, _, hopt, _, _⟩ :=
    LinearProgramming.exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_bddBelow
      ⟨fun _ ↦ C₀, (isAppenCLPFeasible_iff_lp net _).mp hfeas₀⟩ hbdd
  refine ⟨τStar, (isAppenCLPFeasible_iff_lp net τStar).mpr hopt.1, fun τ' hτ' ↦ ?_⟩
  rw [appenCLPObj_eq_dotProduct, appenCLPObj_eq_dotProduct]
  exact hopt.2 τ' ((isAppenCLPFeasible_iff_lp net τ').mp hτ')

/-- Minimum number of MTCGs `min_k c_k` across all clusters `k` (`α` in the upper-threshold
amplification bound). -/
noncomputable def nomaMinClusterSize (net : NetworkModel) : ℝ :=
  Finset.inf' Finset.univ Finset.univ_nonempty fun k : Fin net.K ↦ (net.c k : ℝ)

lemma nomaMinClusterSize_def (net : NetworkModel) :
    net.nomaMinClusterSize =
      Finset.inf' Finset.univ Finset.univ_nonempty fun k : Fin net.K ↦ (net.c k : ℝ) := by rfl

/-- Per-group harvested-to-circuit power ratio
`min_j max_k (eh.output (nomaReceivedRF Qmax k i j) / PC)` for MTCG `i`. -/
noncomputable def nomaEhTimeRatio (net : NetworkModel) (i : net.MTCG) : ℝ :=
  Finset.inf' Finset.univ Finset.univ_nonempty fun j : Fin (net.m i) ↦
    Finset.sup' Finset.univ Finset.univ_nonempty fun k : Fin net.K ↦
      net.eh.output (net.nomaReceivedRF net.Qmax k i j) / net.PC

lemma nomaEhTimeRatio_def (net : NetworkModel) (i : net.MTCG) :
    net.nomaEhTimeRatio i =
      Finset.inf' Finset.univ Finset.univ_nonempty fun j : Fin (net.m i) ↦
        Finset.sup' Finset.univ Finset.univ_nonempty fun k : Fin net.K ↦
          net.eh.output (net.nomaReceivedRF net.Qmax k i j) / net.PC := by rfl

/-- Upper deadline bound associated with a cluster-duration vector `τ`: the maximum of the
candidate total time `(∑ i, nomaGroupOptTime i) + ∑ k, τ k` and the circuit-amplified bound
`((1 + ∑ i, nomaEhTimeRatio i) * appenCLPObj τ) / (nomaMinClusterSize * QC)`. -/
noncomputable def nomaTimeUpperBound (net : NetworkModel) (τ : Fin net.K → ℝ) : ℝ :=
  max ((∑ i : net.MTCG, net.nomaGroupOptTime i) + ∑ k : Fin net.K, τ k)
    (((1 + ∑ i : net.MTCG, net.nomaEhTimeRatio i) * net.appenCLPObj τ) /
      (net.nomaMinClusterSize * net.QC))

lemma nomaTimeUpperBound_def (net : NetworkModel) (τ : Fin net.K → ℝ) :
    net.nomaTimeUpperBound τ =
      max ((∑ i : net.MTCG, net.nomaGroupOptTime i) + ∑ k : Fin net.K, τ k)
        (((1 + ∑ i : net.MTCG, net.nomaEhTimeRatio i) * net.appenCLPObj τ) /
          (net.nomaMinClusterSize * net.QC)) := by rfl

/-- Canonical optimal cluster-duration vector for the unconstrained-deadline LP (`0` when no
minimizer exists). -/
noncomputable def nomaAppenCOptTau (net : NetworkModel) : Fin net.K → ℝ :=
  @dite _ (∃ τ, net.IsAppenCLPOptimal τ) (Classical.dec _) (fun h ↦ Classical.choose h) fun _ ↦ 0

lemma nomaAppenCOptTau_def (net : NetworkModel) :
    net.nomaAppenCOptTau =
      @dite _ (∃ τ, net.IsAppenCLPOptimal τ) (Classical.dec _)
        (fun h ↦ Classical.choose h) fun _ ↦ 0 := by rfl

/-- Upper deadline threshold `nomaTimeUpperBound nomaAppenCOptTau` above which optimal NOMA plans
have strict deadline slack. -/
noncomputable def nomaUpperThreshold (net : NetworkModel) : ℝ :=
  net.nomaTimeUpperBound net.nomaAppenCOptTau

lemma nomaUpperThreshold_def (net : NetworkModel) :
    net.nomaUpperThreshold = net.nomaTimeUpperBound net.nomaAppenCOptTau := by rfl

/-! ### 4. Large-Deadline Strict-Slack Optimality -/

/-- Repaired large-deadline strict-slack theorem parameterized by any feasible cluster-duration
vector `τ` of the unconstrained-deadline LP: when `0 < PC`, `0 < QC`, wireless energy conservation
holds, the stationary MTCD powers satisfy `nomaMtcdOptPower i j (nomaGroupOptTime i) ≤ Pmax i j`,
and `nomaTimeUpperBound τ ≤ T`, every optimal NOMA plan satisfies strict deadline slack
`(∑ i, x.tMTCD i) + (∑ k, x.tMTCG k) < T`. -/
theorem noma_opt_time_sum_lt_T_of_lpFeasible {net : NetworkModel} {x : NomaPlan net}
    {τ : Fin net.K → ℝ} (hPC : 0 < net.PC) (hQC : 0 < net.QC)
    (hcons : net.HasNomaEnergyConservation) (hsub : net.IsAppenCLPFeasible τ)
    (hpmax : ∀ i j, net.nomaMtcdOptPower i j (net.nomaGroupOptTime i) ≤ net.Pmax i j)
    (hT : net.nomaTimeUpperBound τ ≤ net.T) (hx : net.IsNomaOptimal x) :
    (∑ i : net.MTCG, x.tMTCD i) + (∑ k : Fin net.K, x.tMTCG k) < net.T := by
  have hfeas := hx.1
  refine lt_of_le_of_ne hfeas.2.2.2.1 fun heq ↦ ?_
  let xTilde : NomaPlan net :=
    { p := fun i j ↦ net.nomaMtcdOptPower i j (net.nomaGroupOptTime i), q := net.Qmax
      tMTCD := net.nomaGroupOptTime, tMTCG := τ }
  have ht_grp_pos : ∀ i, 0 < net.nomaGroupOptTime i := fun i ↦ net.nomaGroupOptTime_pos i hPC
  have hxTilde_feas : net.IsNomaFeasible xTilde := by
    rw [isNomaFeasible_iff]
    refine ⟨fun i j ↦ (nomaMtcdRate_of_optPower net i (ht_grp_pos i) rfl
        (fun _ ↦ rfl) j).symm.le, fun k r ↦ hsub.1 k r, fun i j ↦ ?_,
      (le_max_left _ _).trans hT,
      fun i j ↦ ⟨net.nomaMtcdOptPower_nonneg i j (ht_grp_pos i), hpmax i j⟩,
      fun i ↦ ⟨(net.Qmax_pos i).le, le_rfl⟩, fun i ↦ (ht_grp_pos i).le, hsub.2.2⟩
    simp only [xTilde, nomaMtcdEnergy_def, nomaHarvestedEnergy_def, ← nomaMtcdOptEnergy_def]
    exact hsub.2.1 i j
  have hxTilde_tot : net.nomaTotalEnergy xTilde =
      (∑ i : net.MTCG, net.nomaGroupOptEnergy i (net.nomaGroupOptTime i)) +
        net.appenCLPObj τ := by
    simp [xTilde, nomaTotalEnergy_def, nomaGroupOptEnergy_def, nomaMtcdEnergy_def,
      nomaMtcdOptEnergy_def, nomaClusterEnergy_def, appenCLPObj_def]
  have hstep_a : ∑ i : net.MTCG, net.nomaGroupOptEnergy i (net.nomaGroupOptTime i) ≤
      ∑ i : net.MTCG, ∑ j : Fin (net.m i), net.nomaMtcdEnergy x i j := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hx_grp : ∑ j : Fin (net.m i), net.nomaMtcdEnergy x i j =
        net.nomaGroupOptEnergy i (x.tMTCD i) := by
      rw [nomaGroupOptEnergy_def]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [nomaMtcdEnergy_def, isNomaOptimal_mtcdPower_eq hx i j, nomaMtcdOptEnergy_def]
    rw [hx_grp]; exact net.nomaGroupOptEnergy_optTime_le i hPC (hfeas.tMTCD_pos i)
  have hα_pos : 0 < net.nomaMinClusterSize := by
    rw [nomaMinClusterSize_def, Finset.lt_inf'_iff]; exact fun k _ ↦ Nat.cast_pos.mpr (net.c_pos k)
  have hstep_bc : net.nomaMinClusterSize * net.QC * (∑ k : Fin net.K, x.tMTCG k) <
      ∑ k : Fin net.K, net.nomaClusterEnergy x k := by
    rw [Finset.mul_sum]
    refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun k _ ↦ ?_
    have hτk_pos : 0 < x.tMTCG k := hfeas.tMTCG_pos k
    have hq_nn : ∀ i, 0 ≤ x.q i := fun i ↦ (hfeas.2.2.2.2.2.1 i).1
    have hcons_k := hcons k x.q hq_nn ⟨⟨0, net.c_pos k⟩, hfeas.q_pos k ⟨0, net.c_pos k⟩⟩
    have hq_xi : ∑ r : Fin (net.c k), x.q ⟨k, r⟩ ≤ ∑ r : Fin (net.c k), x.q ⟨k, r⟩ / net.ξ :=
      Finset.sum_le_sum fun r _ ↦ (le_div_iff₀ net.ξ_pos).mpr
        (mul_le_of_le_one_right (hq_nn ⟨k, r⟩) net.ξ_le_one)
    have hdiff_pos : 0 < x.tMTCG k * ((∑ r : Fin (net.c k), x.q ⟨k, r⟩ / net.ξ) -
        ∑ i : net.MTCG, ∑ j : Fin (net.m i), net.eh.output (net.nomaReceivedRF x.q k i j)) :=
      mul_pos hτk_pos (by linarith)
    have hqc_le : net.nomaMinClusterSize * net.QC * x.tMTCG k ≤
        x.tMTCG k * ((net.c k : ℝ) * net.QC) := by
      have hα_le : net.nomaMinClusterSize ≤ (net.c k : ℝ) := Finset.inf'_le _ (Finset.mem_univ k)
      linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hα_le hQC.le) hτk_pos.le]
    have hcl_eq : net.nomaClusterEnergy x k =
        x.tMTCG k * ((∑ r : Fin (net.c k), x.q ⟨k, r⟩ / net.ξ) -
          ∑ i : net.MTCG, ∑ j : Fin (net.m i), net.eh.output (net.nomaReceivedRF x.q k i j)) +
        x.tMTCG k * ((net.c k : ℝ) * net.QC) := by
      rw [nomaClusterEnergy_def]; simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hcard : ∑ _r : Fin (net.c k), net.QC = (net.c k : ℝ) * net.QC := by simp
      rw [hcard]; ring
    linarith
  have hβ_nonneg : ∀ i : net.MTCG, 0 ≤ net.nomaEhTimeRatio i := fun i ↦ by
    rw [nomaEhTimeRatio_def, Finset.le_inf'_iff]; intro j _
    exact (div_nonneg (net.eh.output_nonneg _) hPC.le).trans (Finset.le_sup'
      (f := fun k : Fin net.K ↦ net.eh.output (net.nomaReceivedRF net.Qmax k i j) / net.PC)
      (Finset.mem_univ ⟨0, net.K_pos⟩))
  have hti_le : ∀ i : net.MTCG,
      x.tMTCD i ≤ net.nomaEhTimeRatio i * ∑ k : Fin net.K, x.tMTCG k := fun i ↦ by
    obtain ⟨j₀, _, hj₀_eq⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun j : Fin (net.m i) ↦ Finset.sup' Finset.univ Finset.univ_nonempty fun k : Fin net.K ↦
        net.eh.output (net.nomaReceivedRF net.Qmax k i j) / net.PC)
    rw [nomaEhTimeRatio_def, hj₀_eq]
    have hpc_le : x.tMTCD i * net.PC ≤ net.nomaMtcdEnergy x i j₀ := by
      rw [nomaMtcdEnergy_def]
      exact mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (div_nonneg (hfeas.2.2.2.2.1 i j₀).1 net.η_pos.le))
        (hfeas.tMTCD_pos i).le
    have hH_le : net.nomaMtcdEnergy x i j₀ ≤
        ∑ k : Fin net.K, x.tMTCG k * net.eh.output (net.nomaReceivedRF net.Qmax k i j₀) := by
      refine (hfeas.2.2.1 i j₀).trans ?_; rw [nomaHarvestedEnergy_def]
      refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (net.eh.monotone_output ?_)
        (hfeas.2.2.2.2.2.2.2 k)
      rw [nomaReceivedRF_def, nomaReceivedRF_def]
      exact Finset.sum_le_sum fun r _ ↦
        mul_le_mul_of_nonneg_left (hfeas.2.2.2.2.2.1 ⟨k, r⟩).2 (net.gainCross_nonneg _ _)
    have hdiv_le : x.tMTCD i ≤ ∑ k : Fin net.K,
        x.tMTCG k * (net.eh.output (net.nomaReceivedRF net.Qmax k i j₀) / net.PC) := by
      refine ((le_div_iff₀ hPC).mpr (hpc_le.trans hH_le)).trans_eq ?_
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ mul_div_assoc _ _ _
    refine hdiv_le.trans ?_; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_; rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (Finset.le_sup' (f := fun k' : Fin net.K ↦
      net.eh.output (net.nomaReceivedRF net.Qmax k' i j₀) / net.PC) (Finset.mem_univ k))
      (hfeas.2.2.2.2.2.2.2 k)
  have hT_le_sum : net.T ≤
      (1 + ∑ i : net.MTCG, net.nomaEhTimeRatio i) * ∑ k : Fin net.K, x.tMTCG k := by
    have hsum_ti : ∑ i : net.MTCG, x.tMTCD i ≤
        (∑ i : net.MTCG, net.nomaEhTimeRatio i) * ∑ k : Fin net.K, x.tMTCG k := by
      rw [Finset.sum_mul]; exact Finset.sum_le_sum fun i _ ↦ hti_le i
    linarith [heq]
  have hstep_d : net.appenCLPObj τ ≤
      net.nomaMinClusterSize * net.QC * (∑ k : Fin net.K, x.tMTCG k) := by
    have hamp_le : ((1 + ∑ i : net.MTCG, net.nomaEhTimeRatio i) * net.appenCLPObj τ) /
        (net.nomaMinClusterSize * net.QC) ≤ net.T := (le_max_right _ _).trans hT
    have h1_pos : 0 < 1 + ∑ i : net.MTCG, net.nomaEhTimeRatio i :=
      add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun i _ ↦ hβ_nonneg i)
    have hmul := (div_le_iff₀ (mul_pos hα_pos hQC)).mp (hamp_le.trans hT_le_sum)
    exact le_of_mul_le_mul_left (hmul.trans_eq (by ring)) h1_pos
  have htot_lt : net.nomaTotalEnergy xTilde < net.nomaTotalEnergy x := by
    rw [hxTilde_tot, nomaTotalEnergy_def]; linarith
  exact not_lt_of_ge (hx.2 xTilde hxTilde_feas) htot_lt

/-- Parameter-free repaired large-deadline strict-slack theorem: when `0 < PC`, `0 < QC`,
wireless energy conservation holds, `nomaMtcdOptPower i j (nomaGroupOptTime i) ≤ Pmax i j`, and
`nomaUpperThreshold ≤ T`, every optimal NOMA plan satisfies
`(∑ i, x.tMTCD i) + (∑ k, x.tMTCG k) < T`. -/
theorem noma_opt_time_sum_lt_T {net : NetworkModel} {x : NomaPlan net}
    (hPC : 0 < net.PC) (hQC : 0 < net.QC) (hcons : net.HasNomaEnergyConservation)
    (hpmax : ∀ i j, net.nomaMtcdOptPower i j (net.nomaGroupOptTime i) ≤ net.Pmax i j)
    (hT : net.nomaUpperThreshold ≤ net.T) (hx : net.IsNomaOptimal x) :
    (∑ i : net.MTCG, x.tMTCD i) + (∑ k : Fin net.K, x.tMTCG k) < net.T := by
  have hex := net.exists_isAppenCLPOptimal hcons hx.1.exists_qmax_ge_P0
  have hopt : net.IsAppenCLPOptimal net.nomaAppenCOptTau := by
    rw [nomaAppenCOptTau_def]; split_ifs; exact Classical.choose_spec hex
  exact noma_opt_time_sum_lt_T_of_lpFeasible hPC hQC hcons hopt.1 hpmax hT hx

/-! ### 5. Budget-Invariance API for `Pmax` and `T` -/

/-- Copy of `net` with updated MTCD peak-power budget `Pmax'` and deadline `T'`, leaving all
topology, channel, payload, circuit, and MTCG power parameters definitionally unchanged. -/
noncomputable abbrev withBudgets (net : NetworkModel)
    (Pmax' : (i : net.MTCG) → Fin (net.m i) → ℝ) (hPmax' : ∀ i j, 0 < Pmax' i j)
    (T' : ℝ) (hT' : 0 < T') : NetworkModel :=
  { net with Pmax := Pmax', Pmax_pos := hPmax', T := T', T_pos := hT' }

lemma withBudgets_def (net : NetworkModel)
    (Pmax' : (i : net.MTCG) → Fin (net.m i) → ℝ) (hPmax' : ∀ i j, 0 < Pmax' i j)
    (T' : ℝ) (hT' : 0 < T') :
    net.withBudgets Pmax' hPmax' T' hT' =
      { net with Pmax := Pmax', Pmax_pos := hPmax', T := T', T_pos := hT' } := by rfl

/-- Stationary single-MTCD durations `nomaMtcdOptTime` are invariant under changing `Pmax` and
`T`. -/
theorem withBudgets_nomaMtcdOptTime (net : NetworkModel)
    (Pmax' : (i : net.MTCG) → Fin (net.m i) → ℝ) (hPmax' : ∀ i j, 0 < Pmax' i j)
    (T' : ℝ) (hT' : 0 < T') :
    (net.withBudgets Pmax' hPmax' T' hT').nomaMtcdOptTime = net.nomaMtcdOptTime := by
  ext i j
  by_cases hPC : 0 < net.PC
  · have hpos' := (net.withBudgets Pmax' hPmax' T' hT').nomaMtcdOptTime_pos i j hPC
    have hd' : deriv (net.nomaMtcdOptEnergy i j)
        ((net.withBudgets Pmax' hPmax' T' hT').nomaMtcdOptTime i j) = 0 :=
      (net.withBudgets Pmax' hPmax' T' hT').deriv_nomaMtcdOptEnergy_optTime i j hPC
    exact (net.deriv_nomaMtcdOptEnergy_eq_zero_iff i j hPC hpos').mp hd'
  · rw [nomaMtcdOptTime_def, nomaMtcdOptTime_def]; simp [hPC]

/-- Stationary group MTCD durations `nomaGroupOptTime` are invariant under changing `Pmax` and
`T`. -/
theorem withBudgets_nomaGroupOptTime (net : NetworkModel)
    (Pmax' : (i : net.MTCG) → Fin (net.m i) → ℝ) (hPmax' : ∀ i j, 0 < Pmax' i j)
    (T' : ℝ) (hT' : 0 < T') :
    (net.withBudgets Pmax' hPmax' T' hT').nomaGroupOptTime = net.nomaGroupOptTime := by
  ext i
  by_cases hPC : 0 < net.PC
  · have hpos' := (net.withBudgets Pmax' hPmax' T' hT').nomaGroupOptTime_pos i hPC
    have hd' : deriv (net.nomaGroupOptEnergy i)
        ((net.withBudgets Pmax' hPmax' T' hT').nomaGroupOptTime i) = 0 :=
      (net.withBudgets Pmax' hPmax' T' hT').deriv_nomaGroupOptEnergy_optTime i hPC
    exact (net.deriv_nomaGroupOptEnergy_eq_zero_iff i hPC hpos').mp hd'
  · rw [nomaGroupOptTime_def, nomaGroupOptTime_def]; simp [hPC]

/-- Upper deadline threshold `nomaUpperThreshold` is invariant under changing `Pmax` and `T`. -/
theorem withBudgets_nomaUpperThreshold (net : NetworkModel)
    (Pmax' : (i : net.MTCG) → Fin (net.m i) → ℝ) (hPmax' : ∀ i j, 0 < Pmax' i j)
    (T' : ℝ) (hT' : 0 < T') :
    (net.withBudgets Pmax' hPmax' T' hT').nomaUpperThreshold = net.nomaUpperThreshold := by
  have hgrp := net.withBudgets_nomaGroupOptTime Pmax' hPmax' T' hT'
  have hfeas : (net.withBudgets Pmax' hPmax' T' hT').IsAppenCLPFeasible =
      net.IsAppenCLPFeasible := by ext τ; simp only [isAppenCLPFeasible_iff, hgrp]; rfl
  have hopt : (fun τ : Fin net.K → ℝ ↦
      (net.withBudgets Pmax' hPmax' T' hT').IsAppenCLPOptimal τ) = net.IsAppenCLPOptimal := by
    ext τ; rw [isAppenCLPOptimal_iff, isAppenCLPOptimal_iff, hfeas]; rfl
  have htau : (net.withBudgets Pmax' hPmax' T' hT').nomaAppenCOptTau = net.nomaAppenCOptTau :=
    congrArg (fun P : (Fin net.K → ℝ) → Prop ↦
      @dite (Fin net.K → ℝ) (∃ τ, P τ) (Classical.dec _)
        (fun h ↦ @Classical.choose _ P h) fun _ ↦ 0) hopt
  rw [nomaUpperThreshold_def, nomaUpperThreshold_def, nomaTimeUpperBound_def,
    nomaTimeUpperBound_def, hgrp, htau]; rfl

end NetworkModel

/-! ### 6. Peak-Power Counterexample and Intended-Domain Joint Witnesses -/

private lemma logb_two_two : Real.logb 2 2 = 1 := Real.logb_self_eq_one one_lt_two

private lemma logb_two_four : Real.logb 2 4 = 2 := by
  rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow, logb_two_two]; norm_num

private noncomputable def ehCounter : EHParams :=
  { M := 1 / 4, a := 1, b := 1 / 4, P₀ := 1
    M_pos := by norm_num, a_pos := one_pos, b_pos := by norm_num, P₀_pos := one_pos }

private noncomputable abbrev counterBaseNet : NetworkModel :=
  { K := 1, K_pos := one_pos, c := fun _ ↦ 1, c_pos := fun _ ↦ one_pos
    m := fun _ ↦ 1, m_pos := fun _ ↦ one_pos, B := 1, B_pos := one_pos
    σSq := 1, σSq_pos := one_pos, η := 1, η_pos := one_pos, η_le_one := le_rfl
    ξ := 1, ξ_pos := one_pos, ξ_le_one := le_rfl, PC := 1, PC_nonneg := zero_le_one
    QC := 1, QC_nonneg := zero_le_one, eh := ehCounter
    hMTCD := fun _ _ ↦ 1, hMTCD_ne := fun _ _ ↦ one_ne_zero
    hMTCD_antitone := fun _ _ _ _ ↦ le_rfl
    hBS := fun _ _ ↦ 1, hBS_ne := fun _ _ ↦ one_ne_zero, hBS_antitone := fun _ _ _ _ ↦ le_rfl
    hCross := fun _ _ ↦ 1, hCross_self := fun _ _ ↦ rfl
    D := fun _ _ ↦ 1, D_pos := fun _ _ ↦ one_pos
    Pmax := fun _ _ ↦ 1, Pmax_pos := fun _ _ ↦ one_pos
    Qmax := fun _ ↦ 3, Qmax_pos := fun _ ↦ by norm_num, T := 1, T_pos := one_pos }

/-- Counterexample to the unguarded large-deadline strict-slack claim when stationary MTCD power
exceeds the peak-power budget `Pmax`: there exist a network `net` and a globally optimal NOMA plan
`x` satisfying `0 < PC`, `0 < QC`, `c k ≤ 4`, `m i ≤ 4`, `hCross n d ≠ 0`, wireless energy
conservation, and `nomaUpperThreshold ≤ T`, yet exhausting the full deadline
`(∑ i, x.tMTCD i) + (∑ k, x.tMTCG k) = T`. -/
theorem exists_theorem2_part2_counterexample :
    ∃ (net : NetworkModel) (x : net.NomaPlan),
      0 < net.PC ∧ 0 < net.QC ∧ (∀ k, net.c k ≤ 4) ∧ (∀ i, net.m i ≤ 4) ∧
      (∀ n d, net.hCross n d ≠ 0) ∧ net.HasNomaEnergyConservation ∧
      net.nomaUpperThreshold ≤ net.T ∧ net.IsNomaOptimal x ∧
      (∑ i : net.MTCG, x.tMTCD i) + (∑ k : Fin net.K, x.tMTCG k) = net.T := by
  let i₀ : counterBaseNet.MTCG := ⟨0, 0⟩
  let j₀ : Fin 1 := 0
  have hi_eq : ∀ i : counterBaseNet.MTCG, i = i₀ := fun ⟨k, r⟩ ↦
    Sigma.ext (Subsingleton.elim k 0) (heq_of_eq (Subsingleton.elim r 0))
  have hj_eq : ∀ j : Fin 1, j = j₀ := fun j ↦ Subsingleton.elim j 0
  have huniv_mtcg : (Finset.univ : Finset counterBaseNet.MTCG) = {i₀} := by
    ext i; simp [hi_eq i]
  obtain ⟨t_req, ht_pos, ht_gt_grp, hupp_le⟩ : ∃ t_req : ℝ, 0 < t_req ∧
      counterBaseNet.nomaGroupOptTime i₀ < t_req ∧ counterBaseNet.nomaUpperThreshold ≤ t_req := by
    refine ⟨max 1 (max counterBaseNet.nomaUpperThreshold (counterBaseNet.nomaGroupOptTime i₀) + 1),
      zero_lt_one.trans_le (le_max_left _ _), ?_, ?_⟩
    · linarith [le_max_right counterBaseNet.nomaUpperThreshold (counterBaseNet.nomaGroupOptTime i₀),
        le_max_right (1 : ℝ)
          (max counterBaseNet.nomaUpperThreshold (counterBaseNet.nomaGroupOptTime i₀) + 1)]
    · linarith [le_max_left counterBaseNet.nomaUpperThreshold (counterBaseNet.nomaGroupOptTime i₀),
        le_max_right (1 : ℝ)
          (max counterBaseNet.nomaUpperThreshold (counterBaseNet.nomaGroupOptTime i₀) + 1)]
  let p_req : ℝ := counterBaseNet.nomaMtcdOptPower i₀ j₀ t_req
  have hp_pos : 0 < p_req := counterBaseNet.nomaMtcdOptPower_pos i₀ j₀ ht_pos
  let u3 : ℝ := ehCounter.output 3
  have hu3_pos : 0 < u3 := (ehCounter.output_pos_iff 3).mpr (by norm_num [ehCounter])
  let E_req : ℝ := counterBaseNet.nomaMtcdOptEnergy i₀ j₀ t_req
  let τ_req : ℝ := max (1 / 2) (E_req / u3)
  have hτ_pos : 0 < τ_req := (by norm_num : (0 : ℝ) < 1 / 2).trans_le (le_max_left _ _)
  let T_req : ℝ := t_req + τ_req
  have hT_pos : 0 < T_req := add_pos ht_pos hτ_pos
  have hsum_mtcg : ∀ f : counterBaseNet.MTCG → ℝ, ∑ i, f i = f i₀ := fun f ↦ by
    rw [huniv_mtcg, Finset.sum_singleton]
  have hrf_eq : ∀ q : counterBaseNet.MTCG → ℝ,
      (counterBaseNet.withBudgets (fun _ _ ↦ p_req) (fun _ _ ↦ hp_pos) T_req hT_pos).nomaReceivedRF
        q 0 i₀ j₀ = q i₀ := fun q ↦ by
    rw [NetworkModel.nomaReceivedRF_def, Fin.sum_univ_one]
    change ‖(1 : ℂ)‖ ^ 2 * q i₀ = q i₀; simp
  have hinterf_eq : ∀ q : counterBaseNet.MTCG → ℝ,
      (counterBaseNet.withBudgets (fun _ _ ↦ p_req) (fun _ _ ↦ hp_pos) T_req hT_pos).nomaMtcgInterf
        q 0 0 = 1 := fun q ↦ by
    rw [NetworkModel.nomaMtcgInterf_def]
    have hIoi : Finset.Ioi (0 : Fin 1) = ∅ := by ext s; simp [Subsingleton.elim s 0]
    change (∑ s ∈ Finset.Ioi (0 : Fin 1), _ * q ⟨0, s⟩) + 1 = 1
    rw [hIoi, Finset.sum_empty, zero_add]
  let x₀ : (counterBaseNet.withBudgets (fun _ _ ↦ p_req) (fun _ _ ↦ hp_pos)
      T_req hT_pos).NomaPlan :=
    { p := fun _ _ ↦ p_req, q := fun _ ↦ 3, tMTCD := fun _ ↦ t_req, tMTCG := fun _ ↦ τ_req }
  have hx₀ : (counterBaseNet.withBudgets (fun _ _ ↦ p_req) (fun _ _ ↦ hp_pos)
      T_req hT_pos).IsNomaFeasible x₀ := by
    rw [NetworkModel.isNomaFeasible_iff]
    refine ⟨?_, ?_, ?_, ?_, fun _ _ ↦ ⟨hp_pos.le, le_rfl⟩,
      fun _ ↦ ⟨by norm_num, le_rfl⟩, fun _ ↦ ht_pos.le, fun _ ↦ hτ_pos.le⟩
    · intro i j; rw [hi_eq i, hj_eq j]
      exact (NetworkModel.nomaMtcdRate_of_optPower
        (counterBaseNet.withBudgets (fun _ _ ↦ p_req) (fun _ _ ↦ hp_pos) T_req hT_pos)
        (x := x₀) i₀ ht_pos rfl (fun l ↦ by rw [hj_eq l]; rfl) j₀).symm.le
    · intro k r; rw [Subsingleton.elim k 0, Subsingleton.elim r 0]
      have hpay : (counterBaseNet.withBudgets (fun _ _ ↦ p_req) (fun _ _ ↦ hp_pos)
          T_req hT_pos).mtcgPayload i₀ = 1 := by rw [NetworkModel.mtcgPayload_def, Fin.sum_univ_one]
      have hg : (counterBaseNet.withBudgets (fun _ _ ↦ p_req) (fun _ _ ↦ hp_pos)
          T_req hT_pos).gainBS 0 0 = 1 := by change ‖(1 : ℂ)‖ ^ 2 = 1; simp
      rw [hpay, NetworkModel.nomaMtcgRate_def, hinterf_eq, hg]
      change (1 : ℝ) ≤ 1 * τ_req * Real.logb 2 (1 + 1 * 3 / 1)
      rw [show (1 + 1 * 3 / 1 : ℝ) = 4 by norm_num, logb_two_four]
      linarith [le_max_left (1 / 2) (E_req / u3)]
    · intro i j; rw [hi_eq i, hj_eq j]
      have hH : (counterBaseNet.withBudgets (fun _ _ ↦ p_req) (fun _ _ ↦ hp_pos)
          T_req hT_pos).nomaHarvestedEnergy x₀ i₀ j₀ = τ_req * u3 := by
        rw [NetworkModel.nomaHarvestedEnergy_def, Fin.sum_univ_one, hrf_eq]
      rw [hH]; exact (div_le_iff₀ hu3_pos).mp (le_max_right (1 / 2) (E_req / u3))
    · rw [hsum_mtcg, Fin.sum_univ_one]
  obtain ⟨x, hx⟩ := (counterBaseNet.withBudgets (fun _ _ ↦ p_req) (fun _ _ ↦ hp_pos)
    T_req hT_pos).exists_isNomaOptimal_of_feasible ⟨x₀, hx₀⟩
  refine ⟨counterBaseNet.withBudgets (fun _ _ ↦ p_req) (fun _ _ ↦ hp_pos) T_req hT_pos,
    x, one_pos, one_pos, fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ _ ↦ one_ne_zero,
    ?_, ?_, hx, ?_⟩
  · intro k q hq ⟨r, hr⟩
    rw [Subsingleton.elim k 0, Subsingleton.elim r 0] at hr
    rw [Subsingleton.elim k 0, hsum_mtcg, Fin.sum_univ_one, Fin.sum_univ_one, hrf_eq]
    by_cases hlt : q i₀ < 1
    · rw [ehCounter.output_of_lt (by simpa [ehCounter] using hlt)]; exact hr
    · exact (ehCounter.output_lt_M (q i₀)).trans (by norm_num [ehCounter]; linarith)
  · rw [counterBaseNet.withBudgets_nomaUpperThreshold]
    exact hupp_le.trans (le_add_of_nonneg_right hτ_pos.le)
  · have hfeas := hx.1
    have hle_T := hfeas.2.2.2.1
    rw [hsum_mtcg, Fin.sum_univ_one] at hle_T ⊢
    have ht_ge : t_req ≤ x.tMTCD i₀ := by
      by_contra hlt
      have hp_gt := (counterBaseNet.withBudgets (fun _ _ ↦ p_req) (fun _ _ ↦ hp_pos)
        T_req hT_pos).strictAntiOn_nomaMtcdOptPower i₀ j₀ (hfeas.tMTCD_pos i₀) ht_pos
        (lt_of_not_ge hlt)
      exact not_lt_of_ge ((nomaMtcdOptPower_le_of_isNomaFeasible _ hfeas i₀ j₀).trans
        (hfeas.2.2.2.2.1 i₀ j₀).2) hp_gt
    have hτ_half : (1 / 2 : ℝ) ≤ x.tMTCG 0 := by
      have hr := hfeas.2.1 0 0
      have hpay : (counterBaseNet.withBudgets (fun _ _ ↦ p_req) (fun _ _ ↦ hp_pos)
          T_req hT_pos).mtcgPayload i₀ = 1 := by rw [NetworkModel.mtcgPayload_def, Fin.sum_univ_one]
      have hg : (counterBaseNet.withBudgets (fun _ _ ↦ p_req) (fun _ _ ↦ hp_pos)
          T_req hT_pos).gainBS 0 0 = 1 := by change ‖(1 : ℂ)‖ ^ 2 = 1; simp
      rw [hpay, NetworkModel.nomaMtcgRate_def, hinterf_eq, hg] at hr
      change (1 : ℝ) ≤ 1 * x.tMTCG 0 * Real.logb 2 (1 + 1 * x.q i₀ / 1) at hr
      rw [one_mul, one_mul, div_one] at hr
      have hlog_le : Real.logb 2 (1 + x.q i₀) ≤ 2 :=
        (Real.logb_le_logb_of_le one_lt_two (by linarith [(hfeas.2.2.2.2.2.1 i₀).1])
          (by linarith [(hfeas.2.2.2.2.2.1 i₀).2])).trans_eq logb_two_four
      linarith [mul_le_mul_of_nonneg_left hlog_le (hfeas.2.2.2.2.2.2.2 0)]
    have hτ_en : E_req / u3 ≤ x.tMTCG 0 := by
      have h1 := (counterBaseNet.strictMonoOn_nomaGroupOptEnergy_Ici i₀ one_pos).monotoneOn
        ht_gt_grp.le (ht_gt_grp.le.trans ht_ge) ht_ge
      rw [NetworkModel.nomaGroupOptEnergy_def, Fin.sum_univ_one,
        NetworkModel.nomaGroupOptEnergy_def, Fin.sum_univ_one] at h1
      have hE_eq : counterBaseNet.nomaMtcdOptEnergy i₀ j₀ (x.tMTCD i₀) =
          (counterBaseNet.withBudgets (fun _ _ ↦ p_req) (fun _ _ ↦ hp_pos)
            T_req hT_pos).nomaMtcdEnergy x i₀ j₀ := by
        rw [NetworkModel.nomaMtcdEnergy_def, NetworkModel.isNomaOptimal_mtcdPower_eq hx i₀ j₀]; rfl
      have hH_le : (counterBaseNet.withBudgets (fun _ _ ↦ p_req) (fun _ _ ↦ hp_pos)
          T_req hT_pos).nomaHarvestedEnergy x i₀ j₀ ≤ x.tMTCG 0 * u3 := by
        rw [NetworkModel.nomaHarvestedEnergy_def, Fin.sum_univ_one, hrf_eq]
        exact mul_le_mul_of_nonneg_left (ehCounter.monotone_output (hfeas.2.2.2.2.2.1 i₀).2)
          (hfeas.2.2.2.2.2.2.2 0)
      exact (div_le_iff₀ hu3_pos).mpr (h1.trans (hE_eq.le.trans ((hfeas.2.2.1 i₀ j₀).trans hH_le)))
    have hτ_ge : τ_req ≤ x.tMTCG 0 := max_le hτ_half hτ_en
    change x.tMTCD i₀ + x.tMTCG 0 = t_req + τ_req; linarith

private lemma fin_two_eq (x : Fin 2) : x = 0 ∨ x = 1 := by fin_cases x <;> simp
private lemma fin_ioi_zero_two : Finset.Ioi (0 : Fin 2) = {1} := by ext s; fin_cases s <;> simp
private lemma fin_ioi_one_two : Finset.Ioi (1 : Fin 2) = ∅ := by ext s; fin_cases s <;> simp

private noncomputable def ehMulti : EHParams :=
  { M := 1 / 40, a := 1, b := 1 / 2, P₀ := 1
    M_pos := by norm_num, a_pos := one_pos, b_pos := by norm_num, P₀_pos := one_pos }

private lemma ehMulti_smooth_one_le_output {x : ℝ} (hx : 1 ≤ x) :
    ehMulti.smooth 1 ≤ ehMulti.output x := by
  rw [ehMulti.output_of_le (show ehMulti.P₀ ≤ x by dsimp [ehMulti]; linarith)]
  exact ehMulti.strictMono_smooth.monotone hx

private noncomputable abbrev multiNet (PC_val : ℝ) (hPC_nn : 0 ≤ PC_val)
    (Pmax_fn : ((_k : Fin 2) × Fin 2) → Fin 2 → ℝ) (hPmax_pos : ∀ i j, 0 < Pmax_fn i j)
    (T_val : ℝ) (hT_pos : 0 < T_val) : NetworkModel :=
  { K := 2, K_pos := by norm_num, c := fun _ ↦ 2, c_pos := fun _ ↦ by norm_num
    m := fun _ ↦ 2, m_pos := fun _ ↦ by norm_num, B := 1, B_pos := one_pos
    σSq := 1, σSq_pos := one_pos, η := 1, η_pos := one_pos, η_le_one := le_rfl
    ξ := 1, ξ_pos := one_pos, ξ_le_one := le_rfl, PC := PC_val, PC_nonneg := hPC_nn
    QC := 1, QC_nonneg := zero_le_one, eh := ehMulti
    hMTCD := fun _ j ↦ if j.1 = 0 then 2 else 1, hMTCD_ne := fun _ _ ↦ by split_ifs <;> norm_num
    hMTCD_antitone := fun _ j₁ j₂ hj ↦ by fin_cases j₁ <;> fin_cases j₂ <;> simp_all
    hBS := fun _ r ↦ if r.1 = 0 then 2 else 1, hBS_ne := fun _ _ ↦ by split_ifs <;> norm_num
    hBS_antitone := fun _ r₁ r₂ hr ↦ by fin_cases r₁ <;> fin_cases r₂ <;> simp_all
    hCross := fun n d ↦ if n = d.1 then (if d.2.1 = 0 then 2 else 1) else 1
    hCross_self := fun _ _ ↦ by simp, D := fun _ _ ↦ 1, D_pos := fun _ _ ↦ one_pos
    Pmax := Pmax_fn, Pmax_pos := hPmax_pos, Qmax := fun _ ↦ 3, Qmax_pos := fun _ ↦ by norm_num
    T := T_val, T_pos := hT_pos }

private lemma multiNet_gains (PC_val : ℝ) (hPC_nn : 0 ≤ PC_val)
    (Pmax_fn : ((_k : Fin 2) × Fin 2) → Fin 2 → ℝ) (hPmax_pos : ∀ i j, 0 < Pmax_fn i j)
    (T_val : ℝ) (hT_pos : 0 < T_val) :
    (∀ i, (multiNet PC_val hPC_nn Pmax_fn hPmax_pos T_val hT_pos).gainMTCD i 0 = 4 ∧
      (multiNet PC_val hPC_nn Pmax_fn hPmax_pos T_val hT_pos).gainMTCD i 1 = 1) ∧
    (∀ k, (multiNet PC_val hPC_nn Pmax_fn hPmax_pos T_val hT_pos).gainBS k 0 = 4 ∧
      (multiNet PC_val hPC_nn Pmax_fn hPmax_pos T_val hT_pos).gainBS k 1 = 1) ∧
    (∀ n d, 1 ≤ (multiNet PC_val hPC_nn Pmax_fn hPmax_pos T_val hT_pos).gainCross n d ∧
      (multiNet PC_val hPC_nn Pmax_fn hPmax_pos T_val hT_pos).gainCross n d ≤ 4) := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ ?_, fun n d ↦ ?_⟩
  · rw [NetworkModel.gainMTCD_def, NetworkModel.gainMTCD_def]
    change ‖(2 : ℂ)‖ ^ 2 = 4 ∧ ‖(1 : ℂ)‖ ^ 2 = 1; norm_num
  · rw [NetworkModel.gainBS_def, NetworkModel.gainBS_def]
    change ‖(2 : ℂ)‖ ^ 2 = 4 ∧ ‖(1 : ℂ)‖ ^ 2 = 1; norm_num
  · rw [NetworkModel.gainCross_def]
    change 1 ≤ ‖if n = d.1 then (if d.2.1 = 0 then (2 : ℂ) else 1) else 1‖ ^ 2 ∧
      ‖if n = d.1 then (if d.2.1 = 0 then (2 : ℂ) else 1) else 1‖ ^ 2 ≤ 4
    split_ifs <;> norm_num

private lemma multiNet_strictAnti (PC_val : ℝ) (hPC_nn : 0 ≤ PC_val)
    (Pmax_fn : ((_k : Fin 2) × Fin 2) → Fin 2 → ℝ) (hPmax_pos : ∀ i j, 0 < Pmax_fn i j)
    (T_val : ℝ) (hT_pos : 0 < T_val) :
    (∀ i, StrictAnti ((multiNet PC_val hPC_nn Pmax_fn hPmax_pos T_val hT_pos).gainMTCD i)) ∧
    (∀ k, StrictAnti ((multiNet PC_val hPC_nn Pmax_fn hPmax_pos T_val hT_pos).gainBS k)) ∧
    (∀ n d, (multiNet PC_val hPC_nn Pmax_fn hPmax_pos T_val hT_pos).hCross n d ≠ 0) := by
  obtain ⟨hgm, hgb, _⟩ := multiNet_gains PC_val hPC_nn Pmax_fn hPmax_pos T_val hT_pos
  refine ⟨fun i j₁ j₂ hj ↦ ?_, fun k r₁ r₂ hr ↦ ?_, fun n d ↦ ?_⟩
  · rcases fin_two_eq j₁ with rfl | rfl <;> rcases fin_two_eq j₂ with rfl | rfl <;>
      simp_all [(hgm i).1, (hgm i).2]
  · rcases fin_two_eq r₁ with rfl | rfl <;> rcases fin_two_eq r₂ with rfl | rfl <;>
      simp_all [(hgb k).1, (hgb k).2]
  · change (if n = d.1 then (if d.2.1 = 0 then (2 : ℂ) else 1) else 1) ≠ 0; split_ifs <;> norm_num

private lemma multiNet_hasNomaEnergyConservation (PC_val : ℝ) (hPC_nn : 0 ≤ PC_val)
    (Pmax_fn : ((_k : Fin 2) × Fin 2) → Fin 2 → ℝ) (hPmax_pos : ∀ i j, 0 < Pmax_fn i j)
    (T_val : ℝ) (hT_pos : 0 < T_val) :
    (multiNet PC_val hPC_nn Pmax_fn hPmax_pos T_val hT_pos).HasNomaEnergyConservation := by
  obtain ⟨_, _, hgc⟩ := multiNet_gains PC_val hPC_nn Pmax_fn hPmax_pos T_val hT_pos
  intro k q hq ⟨r₀, hr₀⟩
  have hRHS : (∑ r : Fin 2, q ⟨k, r⟩) = q ⟨k, 0⟩ + q ⟨k, 1⟩ := Fin.sum_univ_two _
  have hq_pos : 0 < q ⟨k, 0⟩ + q ⟨k, 1⟩ := by
    rcases fin_two_eq r₀ with rfl | rfl <;> linarith [hq ⟨k, 0⟩, hq ⟨k, 1⟩]
  rw [hRHS]
  by_cases hlt : q ⟨k, 0⟩ + q ⟨k, 1⟩ < 1 / 4
  · have hzero : ∀ (i : (_k : Fin 2) × Fin 2) (j : Fin 2),
        ehMulti.output ((multiNet PC_val hPC_nn Pmax_fn hPmax_pos T_val hT_pos).nomaReceivedRF
          q k i j) = 0 := fun i j ↦ by
      refine ehMulti.output_of_lt ?_
      rw [NetworkModel.nomaReceivedRF_def, Fin.sum_univ_two]
      have h0 := mul_le_mul_of_nonneg_right (hgc ⟨k, 0⟩ ⟨i, j⟩).2 (hq ⟨k, 0⟩)
      have h1 := mul_le_mul_of_nonneg_right (hgc ⟨k, 1⟩ ⟨i, j⟩).2 (hq ⟨k, 1⟩)
      change _ < (1 : ℝ); linarith
    simp only [hzero, Finset.sum_const_zero]
    exact hq_pos
  · have hsum_lt : (∑ i : (_k : Fin 2) × Fin 2, ∑ j : Fin 2,
        ehMulti.output ((multiNet PC_val hPC_nn Pmax_fn hPmax_pos T_val hT_pos).nomaReceivedRF
          q k i j)) <
        ∑ _i : (_k : Fin 2) × Fin 2, ∑ _j : Fin 2, (1 / 40 : ℝ) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦ by
          simpa [ehMulti] using ehMulti.output_lt_M _
    have hconst : (∑ _i : (_k : Fin 2) × Fin 2, ∑ _j : Fin 2, (1 / 40 : ℝ)) = 1 / 5 := by
      simp only [Fintype.sum_sigma, Fin.sum_univ_two]; norm_num
    linarith

private noncomputable def τMulti : ℝ := max 1 (2 / ehMulti.smooth 1)

private lemma multiNet_isNomaFeasible {PC_val : ℝ} (hPC_nn : 0 ≤ PC_val) (hPC_le : PC_val ≤ 1)
    {Pmax_fn : ((_k : Fin 2) × Fin 2) → Fin 2 → ℝ} (hPmax_pos : ∀ i j, 0 < Pmax_fn i j)
    (hPmax_ge : ∀ i j, 1 ≤ Pmax_fn i j) {T_val : ℝ} (hT_pos : 0 < T_val)
    (hT_ge : 4 + 2 * τMulti ≤ T_val) :
    let net := multiNet PC_val hPC_nn Pmax_fn hPmax_pos T_val hT_pos
    let x : net.NomaPlan :=
      { p := fun _ _ ↦ 1, q := fun _ ↦ 3, tMTCD := fun _ ↦ 1, tMTCG := fun _ ↦ τMulti }
    net.IsNomaFeasible x ∧ ∀ d, (nomaActiveEHSet net x.q d).Nonempty := by
  obtain ⟨hgm, hgb, hgc⟩ := multiNet_gains PC_val hPC_nn Pmax_fn hPmax_pos T_val hT_pos
  have hs1_pos : 0 < ehMulti.smooth 1 := ehMulti.smooth_pos_of_pos one_pos
  have hτ1 : 1 ≤ τMulti := le_max_left _ _
  have hτ_en : 2 ≤ τMulti * ehMulti.smooth 1 := (div_le_iff₀ hs1_pos).mp (le_max_right _ _)
  let x : (multiNet PC_val hPC_nn Pmax_fn hPmax_pos T_val hT_pos).NomaPlan :=
    { p := fun _ _ ↦ 1, q := fun _ ↦ 3, tMTCD := fun _ ↦ 1, tMTCG := fun _ ↦ τMulti }
  have hrf_ge : ∀ (k : Fin 2) (i : (_k : Fin 2) × Fin 2) (j : Fin 2),
      1 ≤ (multiNet PC_val hPC_nn Pmax_fn hPmax_pos T_val hT_pos).nomaReceivedRF x.q k i j := by
    intro k i j; rw [NetworkModel.nomaReceivedRF_def, Fin.sum_univ_two]
    change 1 ≤ _ * 3 + _ * 3; linarith [(hgc ⟨k, 0⟩ ⟨i, j⟩).1, (hgc ⟨k, 1⟩ ⟨i, j⟩).1]
  refine ⟨?_, fun d ↦ ⟨0, mem_nomaActiveEHSet_iff.mpr (hrf_ge 0 d.1 d.2)⟩⟩
  rw [NetworkModel.isNomaFeasible_iff]
  refine ⟨?_, ?_, ?_, ?_, fun i j ↦ ⟨zero_le_one, hPmax_ge i j⟩,
    fun _ ↦ ⟨by norm_num, le_rfl⟩, fun _ ↦ zero_le_one, fun _ ↦ zero_le_one.trans hτ1⟩
  · intro i j; rw [NetworkModel.nomaMtcdRate_def, NetworkModel.nomaMtcdInterf_def]
    rcases fin_two_eq j with rfl | rfl
    · rw [fin_ioi_zero_two, Finset.sum_singleton, (hgm i).1, (hgm i).2]
      change (1 : ℝ) ≤ 1 * 1 * Real.logb 2 (1 + 4 * 1 / (1 * 1 + 1))
      rw [show (1 + 4 * 1 / (1 * 1 + 1) : ℝ) = 3 by norm_num, one_mul, one_mul]
      exact logb_two_two.symm.le.trans (Real.logb_le_logb_of_le one_lt_two two_pos (by norm_num))
    · rw [fin_ioi_one_two, Finset.sum_empty, (hgm i).2]
      change (1 : ℝ) ≤ 1 * 1 * Real.logb 2 (1 + 1 * 1 / (0 + 1))
      rw [show (1 + 1 * 1 / (0 + 1) : ℝ) = 2 by norm_num, logb_two_two]; norm_num
  · intro k r
    have hpay : (multiNet PC_val hPC_nn Pmax_fn hPmax_pos T_val hT_pos).mtcgPayload ⟨k, r⟩ = 2 := by
      rw [NetworkModel.mtcgPayload_def, Fin.sum_univ_two]; norm_num
    rw [hpay, NetworkModel.nomaMtcgRate_def, NetworkModel.nomaMtcgInterf_def]
    rcases fin_two_eq r with rfl | rfl
    · rw [fin_ioi_zero_two, Finset.sum_singleton, (hgb k).1, (hgb k).2]
      change (2 : ℝ) ≤ 1 * τMulti * Real.logb 2 (1 + 4 * 3 / (1 * 3 + 1))
      rw [show (1 + 4 * 3 / (1 * 3 + 1) : ℝ) = 4 by norm_num, logb_two_four]; linarith
    · rw [fin_ioi_one_two, Finset.sum_empty, (hgb k).2]
      change (2 : ℝ) ≤ 1 * τMulti * Real.logb 2 (1 + 1 * 3 / (0 + 1))
      rw [show (1 + 1 * 3 / (0 + 1) : ℝ) = 4 by norm_num, logb_two_four]; linarith
  · intro i j
    rw [NetworkModel.nomaMtcdEnergy_def, NetworkModel.nomaHarvestedEnergy_def, Fin.sum_univ_two]
    have h0 := mul_le_mul_of_nonneg_left (ehMulti_smooth_one_le_output (hrf_ge 0 i j))
      (zero_le_one.trans hτ1)
    have h1 := mul_le_mul_of_nonneg_left (ehMulti_smooth_one_le_output (hrf_ge 1 i j))
      (zero_le_one.trans hτ1)
    change 1 * (1 / 1 + PC_val) ≤ τMulti * _ + τMulti * _; linarith
  · change (∑ _i : (_k : Fin 2) × Fin 2, (1 : ℝ)) + (∑ _k : Fin 2, τMulti) ≤ T_val
    simp only [Fintype.sum_sigma, Fin.sum_univ_two]; linarith

private lemma multiNet_isTdmaFeasible
    {Pmax_fn : ((_k : Fin 2) × Fin 2) → Fin 2 → ℝ} (hPmax_pos : ∀ i j, 0 < Pmax_fn i j)
    (hPmax3 : ∀ i j, 3 ≤ Pmax_fn i j) {T_val : ℝ} (hT_pos : 0 < T_val)
    (hT_ge : 8 + 4 * τMulti ≤ T_val) :
    let net := multiNet 1 zero_le_one Pmax_fn hPmax_pos T_val hT_pos
    let xTdma : net.TdmaPlan :=
      { p := fun _ _ ↦ 1, q := fun _ ↦ 3, tMTCD := fun _ _ ↦ 1, tMTCG := fun _ ↦ τMulti }
    net.IsTdmaFeasible xTdma ∧
      ∀ d, (net.tdmaActiveEHSet (NetworkModel.tdmaToPersp xTdma).qHat
        (NetworkModel.tdmaToPersp xTdma).tMTCG d).Nonempty := by
  have hτ1 : 1 ≤ τMulti := le_max_left _ _
  have hs1_pos : 0 < ehMulti.smooth 1 := ehMulti.smooth_pos_of_pos one_pos
  have hτ_en : 2 ≤ τMulti * ehMulti.smooth 1 := (div_le_iff₀ hs1_pos).mp (le_max_right _ _)
  obtain ⟨hgm, hgb, hgc⟩ := multiNet_gains 1 zero_le_one Pmax_fn hPmax_pos T_val hT_pos
  let xTdma : (multiNet 1 zero_le_one Pmax_fn hPmax_pos T_val hT_pos).TdmaPlan :=
    { p := fun _ _ ↦ 1, q := fun _ ↦ 3, tMTCD := fun _ _ ↦ 1, tMTCG := fun _ ↦ τMulti }
  refine ⟨?_, fun d ↦ ⟨⟨0, 0⟩, (NetworkModel.mem_tdmaActiveEHSet_iff _ _ _ d ⟨0, 0⟩).mpr ?_⟩⟩
  · rw [NetworkModel.isTdmaFeasible_iff]
    refine ⟨?_, ?_, ?_, ?_,
      fun i j ↦ ⟨zero_le_one, (by norm_num : (1 : ℝ) ≤ 3).trans (hPmax3 i j)⟩,
      fun _ ↦ ⟨by norm_num, le_rfl⟩, fun _ _ ↦ zero_le_one, fun _ ↦ zero_le_one.trans hτ1⟩
    · intro i j; rw [NetworkModel.tdmaMtcdRate_def]
      have hg1 : 1 ≤ (multiNet 1 zero_le_one Pmax_fn hPmax_pos T_val hT_pos).gainMTCD i j := by
        rcases fin_two_eq j with rfl | rfl <;> linarith [(hgm i).1, (hgm i).2]
      change (1 : ℝ) ≤ 1 * 1 * Real.logb 2 (1 + _ * 1 / 1)
      rw [one_mul, one_mul, mul_one, div_one]
      exact logb_two_two.symm.le.trans (Real.logb_le_logb_of_le one_lt_two two_pos (by linarith))
    · intro ⟨k, r⟩
      have hpay :
          (multiNet 1 zero_le_one Pmax_fn hPmax_pos T_val hT_pos).mtcgPayload ⟨k, r⟩ = 2 := by
        rw [NetworkModel.mtcgPayload_def, Fin.sum_univ_two]; norm_num
      rw [hpay, NetworkModel.tdmaMtcgRate_def]
      have hg1 : 1 ≤ (multiNet 1 zero_le_one Pmax_fn hPmax_pos T_val hT_pos).gainBS k r := by
        rcases fin_two_eq r with rfl | rfl <;> linarith [(hgb k).1, (hgb k).2]
      change (2 : ℝ) ≤ 1 * τMulti * Real.logb 2 (1 + _ * 3 / 1)
      rw [one_mul, div_one]
      have hlog : 2 ≤ Real.logb 2
          (1 + (multiNet 1 zero_le_one Pmax_fn hPmax_pos T_val hT_pos).gainBS k r * 3) :=
        logb_two_four.symm.le.trans
          (Real.logb_le_logb_of_le one_lt_two (by norm_num) (by linarith))
      nlinarith
    · intro i j; rw [NetworkModel.tdmaMtcdEnergy_def, NetworkModel.tdmaHarvestedEnergy_def]
      have hsum_ge : ∑ _n : (_k : Fin 2) × Fin 2, (τMulti * ehMulti.smooth 1) ≤
          ∑ n : (_k : Fin 2) × Fin 2, τMulti * ehMulti.output
            ((multiNet 1 zero_le_one Pmax_fn hPmax_pos T_val hT_pos).gainCross n ⟨i, j⟩ * 3) :=
        Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_left
          (ehMulti_smooth_one_le_output (by linarith [(hgc n ⟨i, j⟩).1])) (zero_le_one.trans hτ1)
      have hcard : ∑ _n : (_k : Fin 2) × Fin 2, (τMulti * ehMulti.smooth 1) =
          4 * (τMulti * ehMulti.smooth 1) := by
        simp only [Fintype.sum_sigma, Fin.sum_univ_two]; ring
      change 1 * (1 / 1 + 1) ≤ ∑ n : (_k : Fin 2) × Fin 2, τMulti * ehMulti.output (_ * 3)
      linarith
    · change (∑ _i : (_k : Fin 2) × Fin 2, ∑ _j : Fin 2, (1 : ℝ)) +
        (∑ _i : (_k : Fin 2) × Fin 2, τMulti) ≤ T_val
      simp only [Fintype.sum_sigma, Fin.sum_univ_two]; linarith
  · simp only [NetworkModel.tdmaToPersp_tMTCG, NetworkModel.tdmaToPersp_qHat]
    change (1 : ℝ) * τMulti ≤ _ * (τMulti * 3)
    nlinarith [(hgc ⟨0, 0⟩ d).1]

private noncomputable abbrev baseMultiNet : NetworkModel :=
  multiNet 1 zero_le_one (fun _ _ ↦ 3) (fun _ _ ↦ by norm_num) 1 one_pos

/-- Non-degenerate 2-cluster, 4-MTCG, 8-MTCD network witnessing joint satisfiability of all
standing NOMA, fixed-set NOMA, large-deadline strict-slack, TDMA, and perspective-TDMA hypotheses
with strictly distinct SIC channel gains, non-vanishing cross channels, `eh.b ≤ eh.P₀`, wireless
energy conservation, and nonempty active harvesting sets at every MTCD. -/
theorem exists_intended_domain_joint_witness :
    ∃ net : NetworkModel,
      net.K = 2 ∧ (∀ k, net.c k = 2) ∧ (∀ i, net.m i = 2) ∧
      (∀ i, StrictAnti (net.gainMTCD i)) ∧ (∀ k, StrictAnti (net.gainBS k)) ∧
      (∀ n d, net.hCross n d ≠ 0) ∧ 0 < net.PC ∧ 0 < net.QC ∧ net.eh.b ≤ net.eh.P₀ ∧
      net.HasNomaEnergyConservation ∧
      (∀ i j, net.nomaMtcdOptPower i j (net.nomaGroupOptTime i) ≤ net.Pmax i j) ∧
      net.nomaUpperThreshold ≤ net.T ∧ (∃ xOpt, net.IsNomaOptimal xOpt) ∧
      (∃ q tMTCD tMTCG, net.IsNomaFixedFeasible (nomaActiveEHSet net q) q tMTCD tMTCG ∧
        ∀ d, (nomaActiveEHSet net q d).Nonempty) ∧
      (∃ xTdma, net.IsTdmaFeasible xTdma) ∧
      (∃ yPersp, net.IsTdmaPerspFeasible (net.tdmaActiveEHSet yPersp.qHat yPersp.tMTCG) yPersp ∧
        ∀ d, (net.tdmaActiveEHSet yPersp.qHat yPersp.tMTCG d).Nonempty) := by
  have hτ1 : 1 ≤ τMulti := le_max_left _ _
  obtain ⟨Pmax', hPmax', hPmax3, hPmax_opt⟩ : ∃ Pmax' : ((_k : Fin 2) × Fin 2) → Fin 2 → ℝ,
      (∀ i j, 0 < Pmax' i j) ∧ (∀ i j, 3 ≤ Pmax' i j) ∧
      (∀ i j, baseMultiNet.nomaMtcdOptPower i j (baseMultiNet.nomaGroupOptTime i) ≤ Pmax' i j) :=
    ⟨fun i j ↦ max 3 (baseMultiNet.nomaMtcdOptPower i j (baseMultiNet.nomaGroupOptTime i) + 1),
      fun _ _ ↦ (by norm_num : (0 : ℝ) < 3).trans_le (le_max_left _ _),
      fun _ _ ↦ le_max_left _ _, fun _ _ ↦ (lt_add_one _).le.trans (le_max_right _ _)⟩
  obtain ⟨T', hT', hT_upp, hT_ge⟩ : ∃ T' : ℝ,
      0 < T' ∧ baseMultiNet.nomaUpperThreshold ≤ T' ∧ 8 + 4 * τMulti ≤ T' :=
    ⟨max baseMultiNet.nomaUpperThreshold (8 + 4 * τMulti),
      (by linarith : 0 < 8 + 4 * τMulti).trans_le (le_max_right _ _),
      le_max_left _ _, le_max_right _ _⟩
  let netL := multiNet 1 zero_le_one Pmax' hPmax' T' hT'
  obtain ⟨hanti_m, hanti_b, hcross_ne⟩ := multiNet_strictAnti 1 zero_le_one Pmax' hPmax' T' hT'
  have hcons := multiNet_hasNomaEnergyConservation 1 zero_le_one Pmax' hPmax' T' hT'
  have hNoma := multiNet_isNomaFeasible zero_le_one le_rfl hPmax'
    (fun i j ↦ (by norm_num : (1 : ℝ) ≤ 3).trans (hPmax3 i j)) hT' (by linarith)
  have hTdma := multiNet_isTdmaFeasible hPmax' hPmax3 hT' hT_ge
  have hnet_eq : baseMultiNet.withBudgets Pmax' hPmax' T' hT' = netL := rfl
  have hpmax_wb : ∀ i j, (baseMultiNet.withBudgets Pmax' hPmax' T' hT').nomaMtcdOptPower i j
      ((baseMultiNet.withBudgets Pmax' hPmax' T' hT').nomaGroupOptTime i) ≤ Pmax' i j := by
    intro i j; rw [baseMultiNet.withBudgets_nomaGroupOptTime]; exact hPmax_opt i j
  refine ⟨netL, rfl, fun _ ↦ rfl, fun _ ↦ rfl, hanti_m, hanti_b, hcross_ne, one_pos, one_pos,
    show ehMulti.b ≤ ehMulti.P₀ by norm_num [ehMulti], hcons,
    (congrArg (fun net : NetworkModel ↦
      ∀ i j, net.nomaMtcdOptPower i j (net.nomaGroupOptTime i) ≤ net.Pmax i j) hnet_eq).mp hpmax_wb,
    ?_, netL.exists_isNomaOptimal_of_feasible ⟨_, hNoma.1⟩,
    ⟨_, _, _, (isNomaFixedFeasible_active_of_isNomaFeasible _ hNoma.1).1, hNoma.2⟩,
    ⟨_, hTdma.1⟩, ⟨_, hTdma.1.toTdmaPerspFeasible, hTdma.2⟩⟩
  rw [← congrArg NetworkModel.nomaUpperThreshold hnet_eq,
    baseMultiNet.withBudgets_nomaUpperThreshold]
  exact hT_upp

/-- Companion 2-cluster, 4-MTCG, 8-MTCD small-deadline witness: there exists a non-degenerate
multi-cluster multi-user network satisfying `0 < PC`, `0 < QC`, `eh.b ≤ eh.P₀`, strictly distinct
SIC channel gains, wireless energy conservation, `T ≤ max_i min_j nomaMtcdOptTime i j`, and
admitting a global NOMA optimum `IsNomaOptimal`. -/
theorem exists_intended_domain_small_T_witness :
    ∃ net : NetworkModel,
      net.K = 2 ∧ (∀ k, net.c k = 2) ∧ (∀ i, net.m i = 2) ∧
      (∀ i, StrictAnti (net.gainMTCD i)) ∧ (∀ k, StrictAnti (net.gainBS k)) ∧
      (∀ n d, net.hCross n d ≠ 0) ∧ 0 < net.PC ∧ 0 < net.QC ∧ net.eh.b ≤ net.eh.P₀ ∧
      net.HasNomaEnergyConservation ∧
      net.T ≤ Finset.sup' Finset.univ Finset.univ_nonempty
        (fun i ↦ Finset.inf' Finset.univ Finset.univ_nonempty (fun j ↦ net.nomaMtcdOptTime i j)) ∧
      (∃ xOpt, net.IsNomaOptimal xOpt) := by
  obtain ⟨T_plan, hT_eq, hT_pos⟩ : ∃ T_plan : ℝ, 4 + 2 * τMulti ≤ T_plan ∧ 0 < T_plan :=
    ⟨4 + 2 * τMulti, le_rfl, by linarith [show (1 : ℝ) ≤ τMulti from le_max_left _ _]⟩
  let net₀ := multiNet 0 le_rfl (fun _ _ ↦ 1) (fun _ _ ↦ one_pos) T_plan hT_pos
  have hd_neg : ∀ (i : (_k : Fin 2) × Fin 2) (j : Fin 2),
      deriv (net₀.nomaMtcdOptEnergy i j) T_plan < 0 := fun i j ↦ by
    have h2pos : (0 : ℝ) < 2 * T_plan := by linarith
    have hlt2 : T_plan < 2 * T_plan := by linarith
    have hlt_E := (net₀.strictAntiOn_nomaMtcdOptEnergy_of_PC_zero i j rfl)
      (mem_Ioi.mpr hT_pos) (mem_Ioi.mpr h2pos) hlt2
    have hsl : slope (net₀.nomaMtcdOptEnergy i j) T_plan (2 * T_plan) < 0 := by
      rw [slope_def_field]; exact div_neg_of_neg_of_pos (sub_neg.mpr hlt_E) (by linarith)
    exact ((net₀.convexOn_nomaMtcdOptEnergy i j).deriv_le_slope (mem_Ioi.mpr hT_pos)
      (mem_Ioi.mpr h2pos) hlt2
      (net₀.differentiableAt_nomaMtcdOptEnergy i j hT_pos)).trans_lt hsl
  obtain ⟨PC_s, hPC_pos, hPC_le, hPC_bound⟩ : ∃ PC_s : ℝ, 0 < PC_s ∧ PC_s ≤ 1 ∧
      ∀ (i : (_k : Fin 2) × Fin 2) (j : Fin 2),
        PC_s ≤ -deriv (net₀.nomaMtcdOptEnergy i j) T_plan / 2 := by
    let δMin : ℝ := Finset.inf' Finset.univ Finset.univ_nonempty
      fun d : ((_k : Fin 2) × Fin 2) × Fin 2 ↦ -deriv (net₀.nomaMtcdOptEnergy d.1 d.2) T_plan
    have hδ_pos : 0 < δMin :=
      (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun d _ ↦ neg_pos.mpr (hd_neg d.1 d.2)
    refine ⟨min 1 (δMin / 2), lt_min one_pos (half_pos hδ_pos), min_le_left _ _, fun i j ↦ ?_⟩
    have h1 : δMin ≤ -deriv (net₀.nomaMtcdOptEnergy i j) T_plan :=
      Finset.inf'_le (s := Finset.univ) (fun d : ((_k : Fin 2) × Fin 2) × Fin 2 ↦
        -deriv (net₀.nomaMtcdOptEnergy d.1 d.2) T_plan) (Finset.mem_univ (i, j))
    exact (min_le_right 1 (δMin / 2)).trans (div_le_div_of_nonneg_right h1 zero_le_two)
  let netS := multiNet PC_s hPC_pos.le (fun _ _ ↦ 1) (fun _ _ ↦ one_pos) T_plan hT_pos
  obtain ⟨hanti_m, hanti_b, hcross_ne⟩ :=
    multiNet_strictAnti PC_s hPC_pos.le (fun _ _ ↦ 1) (fun _ _ ↦ one_pos) T_plan hT_pos
  have hcons :=
    multiNet_hasNomaEnergyConservation PC_s hPC_pos.le (fun _ _ ↦ 1) (fun _ _ ↦ one_pos)
      T_plan hT_pos
  have hNoma := multiNet_isNomaFeasible hPC_pos.le hPC_le (fun _ _ ↦ one_pos)
    (fun _ _ ↦ le_rfl) hT_pos hT_eq
  refine ⟨netS, rfl, fun _ ↦ rfl, fun _ ↦ rfl, hanti_m, hanti_b, hcross_ne,
    hPC_pos, one_pos, show ehMulti.b ≤ ehMulti.P₀ by norm_num [ehMulti], hcons, ?_,
    netS.exists_isNomaOptimal_of_feasible ⟨_, hNoma.1⟩⟩
  have hT_le_all : ∀ (i : (_k : Fin 2) × Fin 2) (j : Fin 2),
      T_plan ≤ netS.nomaMtcdOptTime i j := fun i j ↦ by
    have hp_eq : ∀ t, netS.nomaMtcdOptPower i j t = net₀.nomaMtcdOptPower i j t := fun t ↦ by
      simp only [NetworkModel.nomaMtcdOptPower_def, NetworkModel.gainMTCD_def,
        NetworkModel.tailRateCoeff_def, NetworkModel.rateCoeff_def]
      rfl
    have hE_eq : netS.nomaMtcdOptEnergy i j =
        fun t ↦ net₀.nomaMtcdOptEnergy i j t + t * PC_s := by
      ext t; rw [NetworkModel.nomaMtcdOptEnergy_def, NetworkModel.nomaMtcdOptEnergy_def, hp_eq t]
      change t * (net₀.nomaMtcdOptPower i j t / 1 + PC_s) =
        t * (net₀.nomaMtcdOptPower i j t / 1 + 0) + t * PC_s
      ring
    have hder_eq : deriv (netS.nomaMtcdOptEnergy i j) T_plan =
        deriv (net₀.nomaMtcdOptEnergy i j) T_plan + PC_s := by
      rw [hE_eq]
      simpa using ((net₀.differentiableAt_nomaMtcdOptEnergy i j hT_pos).hasDerivAt.fun_add
        ((hasDerivAt_id T_plan).mul_const PC_s)).deriv
    have hd_net_neg : deriv (netS.nomaMtcdOptEnergy i j) T_plan < 0 := by
      linarith [hd_neg i j, hPC_bound i j]
    by_contra hnot
    have hmono := (netS.strictConvexOn_nomaMtcdOptEnergy i j).strictMonoOn_deriv
      (fun _ ht ↦ netS.differentiableAt_nomaMtcdOptEnergy i j ht)
    have hd0 := netS.deriv_nomaMtcdOptEnergy_optTime i j hPC_pos
    have hge0 := hmono.monotoneOn
      (mem_Ioi.mpr (netS.nomaMtcdOptTime_pos i j hPC_pos)) (mem_Ioi.mpr hT_pos)
      (lt_of_not_ge hnot).le
    linarith
  let i₀ : (_k : Fin 2) × Fin 2 := ⟨0, 0⟩
  have hinf : T_plan ≤ Finset.inf' Finset.univ Finset.univ_nonempty
      (fun j : Fin 2 ↦ netS.nomaMtcdOptTime i₀ j) :=
    (Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun j _ ↦ hT_le_all i₀ j
  exact hinf.trans (Finset.le_sup' (s := Finset.univ) (fun i : (_k : Fin 2) × Fin 2 ↦
    Finset.inf' Finset.univ Finset.univ_nonempty (fun j ↦ netS.nomaMtcdOptTime i j))
    (Finset.mem_univ i₀))

end Papers.arxiv_1711_10776
