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
public import Papers.arxiv_1711_10776.NomaAlgorithm
public import Papers.arxiv_1711_10776.TdmaAnalysis

import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

/-!
# Global TDMA Existence and Counterexample Witnesses

Existence of global TDMA resource-allocation optima and constructive counterexamples on genuine
`NetworkModel` instances (satisfying all standing positivity, channel-reciprocity, cardinality,
and wireless propagation energy-conservation assumptions of `arXiv:1711.10776v1`, verified under
standard Lean axioms):

1. **Global TDMA optimum existence**: `NetworkModel.exists_isTdmaOptimal_of_feasible` proves via
   compactness of every fixed-active-set perspective feasible set `tdmaPerspFeasibleSet S` that
   any feasible TDMA network admits a globally optimal `TdmaPlan`.
2. **Fixed-set objective non-convexity when `P₀ < b`**:
   `exists_theorem3_and_theorem6_nonconvex_counterexample` exhibits a single genuine
   `NetworkModel` with `eh.P₀ < eh.b` on which both `nomaFixedObj` (Theorem 3, Part 1) and
   `tdmaPerspObj` (Theorem 6) strictly violate midpoint convexity inside their feasible sets.
3. **Iterate oscillation under constant optimal objective**:
   `exists_ipctaNoma_iterate_divergent_counterexample` and
   `exists_ipctaTdma_iterate_divergent_counterexample` exhibit a symmetric two-cluster network
   in the convex regime `eh.b ≤ eh.P₀` admitting valid `IPCTA-NOMA` and `IPCTA-TDMA` runs
   (Theorem 4 and Theorem 7) whose scalar objectives are constant at the global optimum while
   the time and scaled-energy iterates alternate without converging.
4. **Strict active-set threshold and unscaled TDMA output infeasibility**:
   `exists_alg1_strict_threshold_infeasible_counterexample`,
   `exists_alg2_strict_threshold_infeasible_counterexample`, and
   `exists_alg2_unscaled_power_infeasible_counterexample` demonstrate on genuine networks with
   `eh.b ≤ eh.P₀` that replacing the closed sensitivity threshold `≥ P₀` by strict `> P₀` in
   Algorithms 1 and 2 makes the next fixed-set subproblem infeasible, and omitting division by
   `tMTCD` in the output of Algorithm 2 violates peak-power feasibility even at a global optimum.

## Main declarations

- `Papers.arxiv_1711_10776.NetworkModel.exists_isTdmaOptimal_of_feasible`
- `Papers.arxiv_1711_10776.exists_theorem3_and_theorem6_nonconvex_counterexample`
- `Papers.arxiv_1711_10776.exists_ipctaNoma_iterate_divergent_counterexample`
- `Papers.arxiv_1711_10776.exists_ipctaTdma_iterate_divergent_counterexample`
- `Papers.arxiv_1711_10776.exists_alg1_strict_threshold_infeasible_counterexample`
- `Papers.arxiv_1711_10776.exists_alg2_strict_threshold_infeasible_counterexample`
- `Papers.arxiv_1711_10776.exists_alg2_unscaled_power_infeasible_counterexample`

## Source correspondence

- `EE_M2M_NOMA_EH_yzh.tex` (`arXiv:1711.10776v1`): Section III-B Theorem 3 (problem (27)),
  Section III-C Algorithm 1 (`IPCTA-NOMA`) and Theorem 4, Section IV Theorem 6 (problem (34)),
  Algorithm 2 (`IPCTA-TDMA`), and Theorem 7, Appendix D (Eq. (D.3)), Appendix E (Eq. (E.1)),
  and Appendix F.

## Formalization Notes

- Appendix D, Eq. (D.3), omits `(e^{-a(x-b)} - 1)` in `\bar u''(x)`; when `P₀ < b`, both
  fixed-set objectives fail convexity (`exists_theorem3_and_theorem6_nonconvex_counterexample`).
- Appendix E, Eq. (E.1), proves scalar objective convergence rather than iterate convergence;
  symmetric optimal facets admit non-convergent alternating iterates
  (`exists_ipctaNoma_iterate_divergent_counterexample`,
  `exists_ipctaTdma_iterate_divergent_counterexample`).
- Algorithms 1 and 2 write strict `> P₀` in active-set updates, and Algorithm 2 outputs unscaled
  `pHat` rather than `pHat / tMTCD` (`exists_alg1_strict_threshold_infeasible_counterexample`,
  `exists_alg2_strict_threshold_infeasible_counterexample`,
  `exists_alg2_unscaled_power_infeasible_counterexample`).
-/

public section

open Filter Set Real
open scoped BigOperators Topology

namespace Papers.arxiv_1711_10776

/-! ### Shared Helper Lemmas -/

private lemma norm_one_sq_complex : ‖(1 : ℂ)‖ ^ 2 = 1 := by simp

private lemma logb_two_ge_of_rpow_le {c x : ℝ} (hx : 0 < x) (h : (2 : ℝ) ^ c ≤ x) :
    c ≤ Real.logb 2 x :=
  (Real.le_logb_iff_rpow_le one_lt_two hx).mpr h

private lemma continuous_smooth (eh : EHParams) : Continuous eh.smooth :=
  continuous_iff_continuousAt.mpr fun x ↦ (eh.hasDerivAt_smooth x).continuousAt

private lemma continuous_sum_finset {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using continuous_const
  | insert a s ha ih =>
    have hfn : (fun x ↦ ∑ i ∈ insert a s, f i x) = f a + fun x ↦ ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hfn]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma alternating_step {α : Type*} {R : α → α → Prop} {a b : α}
    (hab : R a b) (hba : R b a) (v : ℕ) :
    R (if Even v then a else b) (if Even (v + 1) then a else b) := by
  by_cases hv : Even v
  · have hv1 : ¬ Even (v + 1) := by simpa [Nat.even_add_one] using hv
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hv h, ite_eq_right_iff.mpr fun h ↦ absurd h hv1]
    exact hab
  · have hv1 : Even (v + 1) := by simpa [Nat.even_add_one] using hv
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hv, ite_eq_left_iff.mpr fun h ↦ absurd hv1 h]
    exact hba

private lemma not_tendsto_alternating {α : Type*} [TopologicalSpace α] [T2Space α]
    {a b : α} (hab : a ≠ b) :
    ¬ ∃ L : α, Tendsto (fun v : ℕ ↦ if Even v then a else b) atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  have hm2 : Tendsto (fun n : ℕ ↦ 2 * n) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ by dsimp; omega) tendsto_id
  have h1 := hL.comp hm2
  have h2 := hL.comp ((tendsto_add_atTop_nat 1).comp hm2)
  have hev : ((fun v : ℕ ↦ if Even v then a else b) ∘ fun n ↦ 2 * n) = fun _ ↦ a := by
    ext n; simp
  have hodd : ((fun v : ℕ ↦ if Even v then a else b) ∘
      ((fun n ↦ n + 1) ∘ fun n ↦ 2 * n)) = fun _ ↦ b := by
    ext n; simp
  rw [hev] at h1; rw [hodd] at h2
  exact hab ((tendsto_nhds_unique h1 tendsto_const_nhds).symm ▸
    tendsto_nhds_unique h2 tendsto_const_nhds)

/-! ### 1. Existence of Global TDMA Optimum -/

namespace NetworkModel

private noncomputable def tdmaMtcdMinTime (net : NetworkModel) (i : net.MTCG)
    (j : Fin (net.m i)) : ℝ :=
  net.D i j / (net.B * Real.logb 2 (1 + net.gainMTCD i j * net.Pmax i j / net.σSq))

private lemma tdmaMtcdMinTime_pos (net : NetworkModel) (i : net.MTCG) (j : Fin (net.m i)) :
    0 < net.tdmaMtcdMinTime i j :=
  div_pos (net.D_pos i j) (mul_pos net.B_pos (Real.logb_pos one_lt_two
    (lt_add_of_pos_right 1 (div_pos (mul_pos (net.gainMTCD_pos i j) (net.Pmax_pos i j))
      net.σSq_pos))))

private lemma tdmaMtcdMinTime_le_of_perspFeasible {net : NetworkModel}
    {S : net.MTCD → Finset net.MTCG} {y : TdmaPerspPlan net}
    (hy : net.IsTdmaPerspFeasible S y) (i : net.MTCG) (j : Fin (net.m i)) :
    net.tdmaMtcdMinTime i j ≤ y.tMTCD i j := by
  have ht : 0 < y.tMTCD i j := hy.2.2.2.2.2.2.2.1 i j
  have hp := hy.2.2.2.2.2.1 i j
  have hg := net.gainMTCD_pos i j
  have hs := net.σSq_pos
  have hdiv : net.gainMTCD i j * y.pHat i j / (net.σSq * y.tMTCD i j) ≤
      net.gainMTCD i j * net.Pmax i j / net.σSq :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp.2 hg.le) (mul_pos hs ht).le).trans_eq
      (by field_simp [hs.ne', ht.ne'])
  have harg_pos : 0 < 1 + net.gainMTCD i j * y.pHat i j / (net.σSq * y.tMTCD i j) :=
    lt_of_lt_of_le one_pos
      (le_add_of_nonneg_right (div_nonneg (mul_nonneg hg.le hp.1) (mul_pos hs ht).le))
  have hmax_gt1 : 1 < 1 + net.gainMTCD i j * net.Pmax i j / net.σSq :=
    lt_add_of_pos_right 1 (div_pos (mul_pos hg (net.Pmax_pos i j)) hs)
  have hlog_le := (Real.strictMonoOn_logb one_lt_two).monotoneOn
    (mem_Ioi.mpr harg_pos) (mem_Ioi.mpr (one_pos.trans hmax_gt1)) (by linarith)
  have hlog_pos := Real.logb_pos one_lt_two hmax_gt1
  have hrate := (hy.1 i j).trans (mul_le_mul_of_nonneg_left hlog_le (mul_pos net.B_pos ht).le)
  rw [tdmaMtcdMinTime, div_le_iff₀ (mul_pos net.B_pos hlog_pos)]
  linarith [show y.tMTCD i j *
      (net.B * Real.logb 2 (1 + net.gainMTCD i j * net.Pmax i j / net.σSq)) =
    net.B * y.tMTCD i j *
      Real.logb 2 (1 + net.gainMTCD i j * net.Pmax i j / net.σSq) by ring]

private noncomputable def tdmaMtcgMinTime (net : NetworkModel) (i : net.MTCG) : ℝ :=
  net.mtcgPayload i / (net.B * Real.logb 2 (1 + net.gainBS i.1 i.2 * net.Qmax i / net.σSq))

private lemma tdmaMtcgMinTime_pos (net : NetworkModel) (i : net.MTCG) :
    0 < net.tdmaMtcgMinTime i :=
  div_pos (net.mtcgPayload_pos i) (mul_pos net.B_pos (Real.logb_pos one_lt_two
    (lt_add_of_pos_right 1 (div_pos (mul_pos (net.gainBS_pos i.1 i.2) (net.Qmax_pos i))
      net.σSq_pos))))

private lemma tdmaMtcgMinTime_le_of_perspFeasible {net : NetworkModel}
    {S : net.MTCD → Finset net.MTCG} {y : TdmaPerspPlan net}
    (hy : net.IsTdmaPerspFeasible S y) (i : net.MTCG) :
    net.tdmaMtcgMinTime i ≤ y.tMTCG i := by
  have ht : 0 < y.tMTCG i := hy.2.2.2.2.2.2.2.2 i
  have hq := hy.2.2.2.2.2.2.1 i
  have hg := net.gainBS_pos i.1 i.2
  have hs := net.σSq_pos
  have hdiv : net.gainBS i.1 i.2 * y.qHat i / (net.σSq * y.tMTCG i) ≤
      net.gainBS i.1 i.2 * net.Qmax i / net.σSq :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hq.2 hg.le) (mul_pos hs ht).le).trans_eq
      (by field_simp [hs.ne', ht.ne'])
  have harg_pos : 0 < 1 + net.gainBS i.1 i.2 * y.qHat i / (net.σSq * y.tMTCG i) :=
    lt_of_lt_of_le one_pos
      (le_add_of_nonneg_right (div_nonneg (mul_nonneg hg.le hq.1) (mul_pos hs ht).le))
  have hmax_gt1 : 1 < 1 + net.gainBS i.1 i.2 * net.Qmax i / net.σSq :=
    lt_add_of_pos_right 1 (div_pos (mul_pos hg (net.Qmax_pos i)) hs)
  have hlog_le := (Real.strictMonoOn_logb one_lt_two).monotoneOn
    (mem_Ioi.mpr harg_pos) (mem_Ioi.mpr (one_pos.trans hmax_gt1)) (by linarith)
  have hlog_pos := Real.logb_pos one_lt_two hmax_gt1
  have hrate := (hy.2.1 i).trans (mul_le_mul_of_nonneg_left hlog_le (mul_pos net.B_pos ht).le)
  rw [tdmaMtcgMinTime, div_le_iff₀ (mul_pos net.B_pos hlog_pos)]
  linarith [show y.tMTCG i *
      (net.B * Real.logb 2 (1 + net.gainBS i.1 i.2 * net.Qmax i / net.σSq)) =
    net.B * y.tMTCG i *
      Real.logb 2 (1 + net.gainBS i.1 i.2 * net.Qmax i / net.σSq) by ring]

private noncomputable def tdmaCompactBox (net : NetworkModel) : Set (TdmaPerspVec net) :=
  (Set.pi Set.univ fun i ↦ Set.pi Set.univ fun j ↦ Icc 0 (net.Pmax i j * net.T)) ×ˢ
  ((Set.pi Set.univ fun i ↦ Icc 0 (net.Qmax i * net.T)) ×ˢ
  ((Set.pi Set.univ fun i ↦ Set.pi Set.univ fun j ↦ Icc (net.tdmaMtcdMinTime i j) net.T) ×ˢ
  (Set.pi Set.univ fun i ↦ Icc (net.tdmaMtcgMinTime i) net.T)))

private lemma isCompact_tdmaCompactBox (net : NetworkModel) : IsCompact net.tdmaCompactBox :=
  (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
    ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
      ((isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
        (isCompact_univ_pi fun _ ↦ isCompact_Icc)))

private lemma continuous_perspVec_p (net : NetworkModel) (i : net.MTCG) (j : Fin (net.m i)) :
    Continuous (fun v : TdmaPerspVec net ↦ v.1 i j) :=
  (continuous_apply j).comp ((continuous_apply i).comp continuous_fst)

private lemma continuous_perspVec_q (net : NetworkModel) (i : net.MTCG) :
    Continuous (fun v : TdmaPerspVec net ↦ v.2.1 i) :=
  (continuous_apply i).comp (continuous_fst.comp continuous_snd)

private lemma continuous_perspVec_t (net : NetworkModel) (i : net.MTCG) (j : Fin (net.m i)) :
    Continuous (fun v : TdmaPerspVec net ↦ v.2.2.1 i j) :=
  (continuous_apply j).comp ((continuous_apply i).comp
    (continuous_fst.comp (continuous_snd.comp continuous_snd)))

private lemma continuous_perspVec_τ (net : NetworkModel) (i : net.MTCG) :
    Continuous (fun v : TdmaPerspVec net ↦ v.2.2.2 i) :=
  (continuous_apply i).comp (continuous_snd.comp (continuous_snd.comp continuous_snd))

private lemma continuous_clampedEH (net : NetworkModel) (i : net.MTCG) (j : Fin (net.m i))
    (n : net.MTCG) :
    Continuous (fun v : TdmaPerspVec net ↦
      max (v.2.2.2 n) (net.tdmaMtcgMinTime n) *
        net.eh.smooth (net.gainCross n ⟨i, j⟩ * v.2.1 n /
          max (v.2.2.2 n) (net.tdmaMtcgMinTime n))) :=
  ((net.continuous_perspVec_τ n).max continuous_const).mul ((continuous_smooth net.eh).comp
    ((continuous_const.mul (net.continuous_perspVec_q n)).div
      ((net.continuous_perspVec_τ n).max continuous_const)
      fun _ ↦ (lt_of_lt_of_le (net.tdmaMtcgMinTime_pos n) (le_max_right _ _)).ne'))

private noncomputable def tdmaClampedConstraintSet (net : NetworkModel)
    (S : net.MTCD → Finset net.MTCG) : Set (TdmaPerspVec net) :=
  (⋂ i : net.MTCG, ⋂ j : Fin (net.m i),
    {v | net.D i j ≤ net.B * max (v.2.2.1 i j) (net.tdmaMtcdMinTime i j) *
      Real.logb 2 (1 + net.gainMTCD i j * max (v.1 i j) 0 /
        (net.σSq * max (v.2.2.1 i j) (net.tdmaMtcdMinTime i j)))}) ∩
  (⋂ i : net.MTCG,
    {v | net.mtcgPayload i ≤ net.B * max (v.2.2.2 i) (net.tdmaMtcgMinTime i) *
      Real.logb 2 (1 + net.gainBS i.1 i.2 * max (v.2.1 i) 0 /
        (net.σSq * max (v.2.2.2 i) (net.tdmaMtcgMinTime i)))}) ∩
  (⋂ i : net.MTCG, ⋂ j : Fin (net.m i),
    {v | v.1 i j / net.η + v.2.2.1 i j * net.PC ≤
      ∑ n ∈ S ⟨i, j⟩, max (v.2.2.2 n) (net.tdmaMtcgMinTime n) *
        net.eh.smooth (net.gainCross n ⟨i, j⟩ * v.2.1 n /
          max (v.2.2.2 n) (net.tdmaMtcgMinTime n))}) ∩
  (⋂ i : net.MTCG, ⋂ j : Fin (net.m i), ⋂ n ∈ S ⟨i, j⟩,
    {v | net.eh.P₀ * v.2.2.2 n ≤ net.gainCross n ⟨i, j⟩ * v.2.1 n}) ∩
  {v | (∑ i : net.MTCG, ∑ j : Fin (net.m i), v.2.2.1 i j) +
    (∑ i : net.MTCG, v.2.2.2 i) ≤ net.T} ∩
  (⋂ i : net.MTCG, ⋂ j : Fin (net.m i), {v | v.1 i j ≤ net.Pmax i j * v.2.2.1 i j}) ∩
  (⋂ i : net.MTCG, {v | v.2.1 i ≤ net.Qmax i * v.2.2.2 i})

private lemma continuous_perspRate (net : NetworkModel) {X : Type*} [TopologicalSpace X]
    {g : ℝ} (hg : 0 < g) {a b : X → ℝ} (ha : Continuous a) (hb : Continuous b)
    (ha0 : ∀ x, 0 ≤ a x) (hb0 : ∀ x, 0 < b x) :
    Continuous (fun x ↦ net.B * b x * Real.logb 2 (1 + g * a x / (net.σSq * b x))) := by
  have harg : Continuous (fun x ↦ 1 + g * a x / (net.σSq * b x)) :=
    continuous_const.add ((continuous_const.mul ha).div (continuous_const.mul hb)
      fun x ↦ (mul_pos net.σSq_pos (hb0 x)).ne')
  have hne : ∀ x, 1 + g * a x / (net.σSq * b x) ≠ 0 := fun x ↦ by
    have := div_nonneg (mul_nonneg hg.le (ha0 x)) (mul_pos net.σSq_pos (hb0 x)).le; linarith
  have hfn : (fun x ↦ net.B * b x * Real.logb 2 (1 + g * a x / (net.σSq * b x))) =
      fun x ↦ (net.B * b x) * (Real.log (1 + g * a x / (net.σSq * b x)) / Real.log 2) := by
    ext x; rw [Real.logb]
  rw [hfn]
  exact (continuous_const.mul hb).mul ((harg.log hne).div_const _)

private lemma isClosed_clampedRates (net : NetworkModel) :
    IsClosed ((⋂ i : net.MTCG, ⋂ j : Fin (net.m i),
        {v : TdmaPerspVec net | net.D i j ≤ net.B * max (v.2.2.1 i j) (net.tdmaMtcdMinTime i j) *
          Real.logb 2 (1 + net.gainMTCD i j * max (v.1 i j) 0 /
            (net.σSq * max (v.2.2.1 i j) (net.tdmaMtcdMinTime i j)))}) ∩
      (⋂ i : net.MTCG,
        {v : TdmaPerspVec net | net.mtcgPayload i ≤
          net.B * max (v.2.2.2 i) (net.tdmaMtcgMinTime i) *
            Real.logb 2 (1 + net.gainBS i.1 i.2 * max (v.2.1 i) 0 /
              (net.σSq * max (v.2.2.2 i) (net.tdmaMtcgMinTime i)))})) :=
  (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_le continuous_const
    (net.continuous_perspRate (net.gainMTCD_pos i j)
      ((net.continuous_perspVec_p i j).max continuous_const)
      ((net.continuous_perspVec_t i j).max continuous_const)
      (fun _ ↦ le_max_right _ _)
      (fun _ ↦ lt_of_lt_of_le (net.tdmaMtcdMinTime_pos i j) (le_max_right _ _)))).inter
  (isClosed_iInter fun i ↦ isClosed_le continuous_const
    (net.continuous_perspRate (net.gainBS_pos i.1 i.2)
      ((net.continuous_perspVec_q i).max continuous_const)
      ((net.continuous_perspVec_τ i).max continuous_const)
      (fun _ ↦ le_max_right _ _)
      (fun _ ↦ lt_of_lt_of_le (net.tdmaMtcgMinTime_pos i) (le_max_right _ _))))

private lemma isClosed_clampedEH (net : NetworkModel) (S : net.MTCD → Finset net.MTCG) :
    IsClosed (⋂ i : net.MTCG, ⋂ j : Fin (net.m i),
      {v : TdmaPerspVec net | v.1 i j / net.η + v.2.2.1 i j * net.PC ≤
        ∑ n ∈ S ⟨i, j⟩, max (v.2.2.2 n) (net.tdmaMtcgMinTime n) *
          net.eh.smooth (net.gainCross n ⟨i, j⟩ * v.2.1 n /
            max (v.2.2.2 n) (net.tdmaMtcgMinTime n))}) :=
  isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_le
    (((net.continuous_perspVec_p i j).div_const _).add
      ((net.continuous_perspVec_t i j).mul continuous_const))
    (continuous_sum_finset _ fun n _ ↦ net.continuous_clampedEH i j n)

private lemma isClosed_tdmaClampedConstraintSet (net : NetworkModel)
    (S : net.MTCD → Finset net.MTCG) : IsClosed (net.tdmaClampedConstraintSet S) :=
  (((((net.isClosed_clampedRates.inter (net.isClosed_clampedEH S)).inter
      (isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun n ↦
        isClosed_iInter fun _ ↦ isClosed_le
          (continuous_const.mul (net.continuous_perspVec_τ n))
          (continuous_const.mul (net.continuous_perspVec_q n)))).inter
      (isClosed_le ((continuous_sum_finset _ fun i _ ↦
        continuous_sum_finset _ fun j _ ↦ net.continuous_perspVec_t i j).add
          (continuous_sum_finset _ fun i _ ↦ net.continuous_perspVec_τ i))
            continuous_const)).inter
      (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_le
        (net.continuous_perspVec_p i j)
        (continuous_const.mul (net.continuous_perspVec_t i j)))).inter
      (isClosed_iInter fun i ↦ isClosed_le (net.continuous_perspVec_q i)
        (continuous_const.mul (net.continuous_perspVec_τ i))))

private lemma isCompact_tdmaPerspFeasibleSet_and_continuousOn_obj (net : NetworkModel)
    (S : net.MTCD → Finset net.MTCG) :
    IsCompact (net.tdmaPerspFeasibleSet S) ∧
      ContinuousOn (fun v ↦ net.tdmaPerspObj S ((net.tdmaPerspEquiv).symm v))
        (net.tdmaPerspFeasibleSet S) := by
  have hsub : net.tdmaPerspFeasibleSet S ⊆ net.tdmaCompactBox := fun v hv ↦ by
    have hvF := (net.mem_tdmaPerspFeasibleSet_iff S v).mp hv
    have hb := hvF.bdd_vars
    have hmin1 := fun i j ↦ net.tdmaMtcdMinTime_le_of_perspFeasible hvF i j
    have hmin2 := fun i ↦ net.tdmaMtcgMinTime_le_of_perspFeasible hvF i
    rw [net.tdmaPerspEquiv_symm_apply] at hb hmin1 hmin2
    exact ⟨fun i _ j _ ↦ hb.2.2.1 i j, fun i _ ↦ hb.2.2.2 i,
      fun i _ j _ ↦ ⟨hmin1 i j, (hb.1 i j).2⟩, fun i _ ↦ ⟨hmin2 i, (hb.2.1 i).2⟩⟩
  have hset_eq : net.tdmaPerspFeasibleSet S =
      net.tdmaCompactBox ∩ net.tdmaClampedConstraintSet S := by
    ext v; constructor
    · intro hv
      have hbox := hsub hv
      rcases hbox with ⟨hpB, hqB, htB, hτB⟩
      have hvF := (net.mem_tdmaPerspFeasibleSet_iff S v).mp hv
      rw [net.tdmaPerspEquiv_symm_apply] at hvF
      have hpE : ∀ i j, max (v.1 i j) 0 = v.1 i j := fun i j ↦
        max_eq_left (hpB i trivial j trivial).1
      have hqE : ∀ i, max (v.2.1 i) 0 = v.2.1 i := fun i ↦ max_eq_left (hqB i trivial).1
      have htE : ∀ i j, max (v.2.2.1 i j) (net.tdmaMtcdMinTime i j) = v.2.2.1 i j := fun i j ↦
        max_eq_left (htB i trivial j trivial).1
      have hτE : ∀ i, max (v.2.2.2 i) (net.tdmaMtcgMinTime i) = v.2.2.2 i := fun i ↦
        max_eq_left (hτB i trivial).1
      refine ⟨⟨hpB, hqB, htB, hτB⟩, ?_⟩
      rw [tdmaClampedConstraintSet]
      simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq]
      refine ⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, hvF.2.2.2.1⟩, hvF.2.2.2.2.1⟩,
        fun i j ↦ (hvF.2.2.2.2.2.1 i j).2⟩, fun i ↦ (hvF.2.2.2.2.2.2.1 i).2⟩
      · intro i j; rw [hpE, htE]; exact hvF.1 i j
      · intro i; rw [hqE, hτE]; exact hvF.2.1 i
      · intro i j; simp_rw [hτE]; exact hvF.2.2.1 i j
    · rintro ⟨⟨hpB, hqB, htB, hτB⟩, hcl⟩
      rw [tdmaClampedConstraintSet] at hcl
      simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq] at hcl
      rcases hcl with ⟨⟨⟨⟨⟨⟨hc1, hc2⟩, hc3⟩, hc4⟩, hc5⟩, hc6⟩, hc7⟩
      have hpE : ∀ i j, max (v.1 i j) 0 = v.1 i j := fun i j ↦
        max_eq_left (hpB i trivial j trivial).1
      have hqE : ∀ i, max (v.2.1 i) 0 = v.2.1 i := fun i ↦ max_eq_left (hqB i trivial).1
      have htE : ∀ i j, max (v.2.2.1 i j) (net.tdmaMtcdMinTime i j) = v.2.2.1 i j := fun i j ↦
        max_eq_left (htB i trivial j trivial).1
      have hτE : ∀ i, max (v.2.2.2 i) (net.tdmaMtcgMinTime i) = v.2.2.2 i := fun i ↦
        max_eq_left (hτB i trivial).1
      rw [mem_tdmaPerspFeasibleSet_iff, isTdmaPerspFeasible_iff, tdmaPerspEquiv_symm_apply]
      refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun i j ↦ ?_, hc4, hc5,
        fun i j ↦ ⟨(hpB i trivial j trivial).1, hc6 i j⟩,
        fun i ↦ ⟨(hqB i trivial).1, hc7 i⟩,
        fun i j ↦ lt_of_lt_of_le (net.tdmaMtcdMinTime_pos i j) (htB i trivial j trivial).1,
        fun i ↦ lt_of_lt_of_le (net.tdmaMtcgMinTime_pos i) (hτB i trivial).1⟩
      · have h := hc1 i j; rwa [hpE, htE] at h
      · have h := hc2 i; rwa [hqE, hτE] at h
      · have h := hc3 i j; simpa only [hτE] using h
  have hK_feas : IsCompact (net.tdmaPerspFeasibleSet S) := by
    rw [hset_eq]
    exact net.isCompact_tdmaCompactBox.inter_right (net.isClosed_tdmaClampedConstraintSet S)
  refine ⟨hK_feas, ?_⟩
  have hcont_obj : Continuous (fun v : TdmaPerspVec net ↦
      (∑ i : net.MTCG, ∑ j : Fin (net.m i), (v.1 i j / net.η + v.2.2.1 i j * net.PC)) +
      (∑ i : net.MTCG, (v.2.1 i / net.ξ + v.2.2.2 i * net.QC)) -
      ∑ i : net.MTCG, ∑ j : Fin (net.m i), ∑ n ∈ S ⟨i, j⟩,
        max (v.2.2.2 n) (net.tdmaMtcgMinTime n) *
          net.eh.smooth (net.gainCross n ⟨i, j⟩ * v.2.1 n /
            max (v.2.2.2 n) (net.tdmaMtcgMinTime n))) :=
    ((continuous_sum_finset _ fun i _ ↦ continuous_sum_finset _ fun j _ ↦
        ((net.continuous_perspVec_p i j).div_const _).add
          ((net.continuous_perspVec_t i j).mul continuous_const)).add
      (continuous_sum_finset _ fun i _ ↦
        ((net.continuous_perspVec_q i).div_const _).add
          ((net.continuous_perspVec_τ i).mul continuous_const))).sub
      (continuous_sum_finset _ fun i _ ↦ continuous_sum_finset _ fun j _ ↦
        continuous_sum_finset _ fun n _ ↦ net.continuous_clampedEH i j n)
  refine hcont_obj.continuousOn.congr fun v hv ↦ ?_
  have hτE : ∀ n, max (v.2.2.2 n) (net.tdmaMtcgMinTime n) = v.2.2.2 n := fun n ↦
    max_eq_left ((hsub hv).2.2.2 n trivial).1
  simp only [tdmaPerspObj_def, tdmaPerspEquiv_symm_apply, hτE]

/-- Every feasible TDMA network admits a globally optimal TDMA resource-allocation plan. -/
theorem exists_isTdmaOptimal_of_feasible (net : NetworkModel)
    (hfeas : ∃ x₀ : net.TdmaPlan, net.IsTdmaFeasible x₀) :
    ∃ x : net.TdmaPlan, net.IsTdmaOptimal x := by
  classical
  obtain ⟨x₀, hx₀⟩ := hfeas
  let objVec (S : net.MTCD → Finset net.MTCG) (v : TdmaPerspVec net) : ℝ :=
    net.tdmaPerspObj S ((net.tdmaPerspEquiv).symm v)
  have hex_S : ∀ S : net.MTCD → Finset net.MTCG, (net.tdmaPerspFeasibleSet S).Nonempty →
      ∃ v ∈ net.tdmaPerspFeasibleSet S, IsMinOn (objVec S) (net.tdmaPerspFeasibleSet S) v :=
    fun S hne ↦
      let hc := net.isCompact_tdmaPerspFeasibleSet_and_continuousOn_obj S
      hc.1.exists_isMinOn hne hc.2
  let F : Finset (net.MTCD → Finset net.MTCG) :=
    Finset.univ.filter fun S ↦ (net.tdmaPerspFeasibleSet S).Nonempty
  let S₀ : net.MTCD → Finset net.MTCG :=
    net.tdmaActiveEHSet (tdmaToPersp x₀).qHat (tdmaToPersp x₀).tMTCG
  have hS₀_mem : S₀ ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    ⟨net.tdmaPerspEquiv (tdmaToPersp x₀), by
      rw [mem_tdmaPerspFeasibleSet_iff, Equiv.symm_apply_apply]
      exact hx₀.toTdmaPerspFeasible⟩⟩
  let bestVal (s : {S // S ∈ F}) : ℝ :=
    objVec s.1 (Classical.choose (hex_S s.1 (Finset.mem_filter.mp s.2).2))
  obtain ⟨sStar, _, hsStar_min⟩ :=
    Finset.exists_min_image F.attach bestVal ⟨⟨S₀, hS₀_mem⟩, Finset.mem_attach _ _⟩
  have hSStar_ne : (net.tdmaPerspFeasibleSet sStar.1).Nonempty :=
    (Finset.mem_filter.mp sStar.2).2
  let vStar := Classical.choose (hex_S sStar.1 hSStar_ne)
  have hvStar := Classical.choose_spec (hex_S sStar.1 hSStar_ne)
  let yStar : TdmaPerspPlan net := (net.tdmaPerspEquiv).symm vStar
  have hyStar_act := ((net.mem_tdmaPerspFeasibleSet_iff sStar.1 vStar).mp hvStar.1)
    |>.to_tdmaActiveEHSet
  refine ⟨perspToTdma yStar, isTdmaOptimal_of_tdmaPersp_active_isMin hyStar_act.1 fun z hz ↦ ?_⟩
  let Sz := net.tdmaActiveEHSet z.qHat z.tMTCG
  have hz_mem : net.tdmaPerspEquiv z ∈ net.tdmaPerspFeasibleSet Sz := by
    rwa [mem_tdmaPerspFeasibleSet_iff, Equiv.symm_apply_apply]
  have hSz_ne : (net.tdmaPerspFeasibleSet Sz).Nonempty := ⟨net.tdmaPerspEquiv z, hz_mem⟩
  have hSz_mem : Sz ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSz_ne⟩
  have hvz := Classical.choose_spec (hex_S Sz hSz_ne)
  exact hyStar_act.2.trans ((hsStar_min ⟨Sz, hSz_mem⟩ (Finset.mem_attach _ _)).trans
    ((hvz.2 hz_mem).trans_eq (by dsimp only [objVec]; rw [Equiv.symm_apply_apply])))

end NetworkModel

/-! ### Shared Unit-Channel Network Family for Counterexample Constructions -/

private noncomputable abbrev unitNet (K : ℕ) (hK : 0 < K) (eh : EHParams)
    (Dval Pval Qval Tval : ℝ) (hD : 0 < Dval) (hP : 0 < Pval) (hQ : 0 < Qval)
    (hT : 0 < Tval) : NetworkModel where
  K := K; K_pos := hK
  c _ := 1; c_pos _ := Nat.zero_lt_one
  m _ := 1; m_pos _ := Nat.zero_lt_one
  B := 1; B_pos := one_pos
  σSq := 1; σSq_pos := one_pos
  η := 1; η_pos := one_pos; η_le_one := le_rfl
  ξ := 1; ξ_pos := one_pos; ξ_le_one := le_rfl
  PC := 1; PC_nonneg := zero_le_one
  QC := 1; QC_nonneg := zero_le_one
  eh := eh
  hMTCD _ _ := 1; hMTCD_ne _ _ := one_ne_zero; hMTCD_antitone _ _ _ _ := le_rfl
  hBS _ _ := 1; hBS_ne _ _ := one_ne_zero; hBS_antitone _ _ _ _ := le_rfl
  hCross _ _ := 1; hCross_self _ _ := rfl
  D _ _ := Dval; D_pos _ _ := hD
  Pmax _ _ := Pval; Pmax_pos _ _ := hP
  Qmax _ := Qval; Qmax_pos _ := hQ
  T := Tval; T_pos := hT

section UnitNetAPI

variable {K : ℕ} {hK : 0 < K} {eh : EHParams} {Dval Pval Qval Tval : ℝ}
  {hD : 0 < Dval} {hP : 0 < Pval} {hQ : 0 < Qval} {hT : 0 < Tval}

private lemma unitNet_gainMTCD
    (i : (unitNet K hK eh Dval Pval Qval Tval hD hP hQ hT).MTCG)
    (j : Fin ((unitNet K hK eh Dval Pval Qval Tval hD hP hQ hT).m i)) :
    (unitNet K hK eh Dval Pval Qval Tval hD hP hQ hT).gainMTCD i j = 1 := by
  rw [NetworkModel.gainMTCD_def]; exact norm_one_sq_complex

private lemma unitNet_gainBS
    (k : Fin (unitNet K hK eh Dval Pval Qval Tval hD hP hQ hT).K)
    (r : Fin ((unitNet K hK eh Dval Pval Qval Tval hD hP hQ hT).c k)) :
    (unitNet K hK eh Dval Pval Qval Tval hD hP hQ hT).gainBS k r = 1 := by
  rw [NetworkModel.gainBS_def]; exact norm_one_sq_complex

private lemma unitNet_gainCross
    (n : (unitNet K hK eh Dval Pval Qval Tval hD hP hQ hT).MTCG)
    (d : (unitNet K hK eh Dval Pval Qval Tval hD hP hQ hT).MTCD) :
    (unitNet K hK eh Dval Pval Qval Tval hD hP hQ hT).gainCross n d = 1 := by
  rw [NetworkModel.gainCross_def]; exact norm_one_sq_complex

private lemma unitNet_mtcgPayload
    (i : (unitNet K hK eh Dval Pval Qval Tval hD hP hQ hT).MTCG) :
    (unitNet K hK eh Dval Pval Qval Tval hD hP hQ hT).mtcgPayload i = Dval := by
  rw [NetworkModel.mtcgPayload_def]; change ∑ _j : Fin 1, Dval = Dval; simp

private lemma unitNet_rateCoeff
    (i : (unitNet K hK eh Dval Pval Qval Tval hD hP hQ hT).MTCG)
    (j : Fin ((unitNet K hK eh Dval Pval Qval Tval hD hP hQ hT).m i)) :
    (unitNet K hK eh Dval Pval Qval Tval hD hP hQ hT).rateCoeff i j = Real.log 2 * Dval := by
  rw [NetworkModel.rateCoeff_def]; change Real.log 2 * Dval / 1 = _; ring

private lemma fin_one_Ioi_empty (r : Fin 1) : Finset.Ioi r = ∅ :=
  Finset.eq_empty_of_forall_notMem fun s hs ↦ (Finset.mem_Ioi.mp hs).ne (Fin.ext (by omega))

private lemma unitNet_nomaMtcgInterf
    (q : (unitNet K hK eh Dval Pval Qval Tval hD hP hQ hT).MTCG → ℝ)
    (k : Fin (unitNet K hK eh Dval Pval Qval Tval hD hP hQ hT).K)
    (r : Fin ((unitNet K hK eh Dval Pval Qval Tval hD hP hQ hT).c k)) :
    (unitNet K hK eh Dval Pval Qval Tval hD hP hQ hT).nomaMtcgInterf q k r = 1 := by
  rw [NetworkModel.nomaMtcgInterf_def, fin_one_Ioi_empty r, Finset.sum_empty]
  change (0 : ℝ) + 1 = 1; ring

private lemma unitNet_nomaReceivedRF
    (q : (unitNet K hK eh Dval Pval Qval Tval hD hP hQ hT).MTCG → ℝ)
    (k : Fin (unitNet K hK eh Dval Pval Qval Tval hD hP hQ hT).K)
    (i : (unitNet K hK eh Dval Pval Qval Tval hD hP hQ hT).MTCG)
    (j : Fin ((unitNet K hK eh Dval Pval Qval Tval hD hP hQ hT).m i)) :
    (unitNet K hK eh Dval Pval Qval Tval hD hP hQ hT).nomaReceivedRF q k i j =
      q ⟨k, (0 : Fin 1)⟩ := by
  rw [NetworkModel.nomaReceivedRF_def, Fin.sum_univ_one, unitNet_gainCross, one_mul]

private lemma unitNet_nomaMtcdOptPower
    (i : (unitNet K hK eh Dval Pval Qval Tval hD hP hQ hT).MTCG)
    (j : Fin ((unitNet K hK eh Dval Pval Qval Tval hD hP hQ hT).m i)) (t : ℝ) :
    (unitNet K hK eh Dval Pval Qval Tval hD hP hQ hT).nomaMtcdOptPower i j t =
      Real.exp (Real.log 2 * Dval / t) - 1 := by
  rw [NetworkModel.nomaMtcdOptPower_def, fin_one_Ioi_empty j, Finset.sum_empty, zero_add,
    unitNet_gainMTCD, unitNet_rateCoeff]
  change (1 / 1 : ℝ) * (Real.exp (Real.log 2 * Dval / t) - 1) = _; ring

private lemma unitNet_nomaMtcdOptEnergy
    (i : (unitNet K hK eh Dval Pval Qval Tval hD hP hQ hT).MTCG)
    (j : Fin ((unitNet K hK eh Dval Pval Qval Tval hD hP hQ hT).m i)) (t : ℝ) :
    (unitNet K hK eh Dval Pval Qval Tval hD hP hQ hT).nomaMtcdOptEnergy i j t =
      t * Real.exp (Real.log 2 * Dval / t) := by
  rw [NetworkModel.nomaMtcdOptEnergy_def, unitNet_nomaMtcdOptPower]
  change t * ((Real.exp (Real.log 2 * Dval / t) - 1) / 1 + 1) = _; ring

private lemma unitNet_sum_mtcg
    (f : (unitNet K hK eh Dval Pval Qval Tval hD hP hQ hT).MTCG → ℝ) :
    (∑ i : (unitNet K hK eh Dval Pval Qval Tval hD hP hQ hT).MTCG, f i) =
      ∑ k : Fin K, f ⟨k, (0 : Fin 1)⟩ := by
  change (∑ i : (k : Fin K) × Fin 1, f i) = _
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun k _ ↦ Fin.sum_univ_one (fun r ↦ f ⟨k, r⟩)

private lemma unitNet_standing (hsmall : (K : ℝ) * eh.M ≤ eh.P₀) :
    let net := unitNet K hK eh Dval Pval Qval Tval hD hP hQ hT
    0 < net.PC ∧ 0 < net.QC ∧
      (∀ k, net.c k ≤ 4) ∧ (∀ i, net.m i ≤ 4) ∧ (∀ n d, net.hCross n d ≠ 0) ∧
      net.HasNomaEnergyConservation ∧
      (∀ n q, 0 < q →
        ∑ i : net.MTCG, ∑ j : Fin (net.m i), net.eh.output (net.gainCross n ⟨i, j⟩ * q) < q) := by
  dsimp only
  refine ⟨one_pos, one_pos, fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ _ ↦ one_ne_zero,
    ?_, ?_⟩
  · intro k q _ ⟨r₀, hr₀⟩
    have hq_pos : 0 < q ⟨k, (0 : Fin 1)⟩ := by
      have hr : r₀ = (0 : Fin 1) := Fin.ext (Nat.lt_one_iff.mp r₀.isLt)
      rwa [hr] at hr₀
    rw [Fin.sum_univ_one]
    simp_rw [unitNet_nomaReceivedRF, Fin.sum_univ_one, unitNet_sum_mtcg]
    by_cases hlt : q ⟨k, (0 : Fin 1)⟩ < eh.P₀
    · rw [eh.output_of_lt hlt]; simp [hq_pos]
    · push Not at hlt
      have hM : ∑ _k : Fin K, eh.output (q ⟨k, (0 : Fin 1)⟩) < (K : ℝ) * eh.M := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact mul_lt_mul_of_pos_left (eh.output_lt_M _) (Nat.cast_pos.mpr hK)
      exact hM.trans_le (hsmall.trans hlt)
  · intro n q hq
    simp_rw [unitNet_gainCross, one_mul, Fin.sum_univ_one, unitNet_sum_mtcg]
    by_cases hlt : q < eh.P₀
    · rw [eh.output_of_lt hlt]; simp [hq]
    · push Not at hlt
      have hM : ∑ _k : Fin K, eh.output q < (K : ℝ) * eh.M := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact mul_lt_mul_of_pos_left (eh.output_lt_M _) (Nat.cast_pos.mpr hK)
      exact hM.trans_le (hsmall.trans hlt)

private lemma unitNet_nomaFixedObj_univ
    (q tMTCD : (unitNet K hK eh Dval Pval Qval Tval hD hP hQ hT).MTCG → ℝ)
    (τ : Fin K → ℝ) :
    (unitNet K hK eh Dval Pval Qval Tval hD hP hQ hT).nomaFixedObj
        (fun _ ↦ Finset.univ) q tMTCD τ =
      (∑ k : Fin K, tMTCD ⟨k, (0 : Fin 1)⟩ *
        Real.exp (Real.log 2 * Dval / tMTCD ⟨k, (0 : Fin 1)⟩)) +
      (∑ k : Fin K, τ k * (q ⟨k, (0 : Fin 1)⟩ + 1)) -
      (K : ℝ) * ∑ k : Fin K, τ k * eh.smooth (q ⟨k, (0 : Fin 1)⟩) := by
  rw [NetworkModel.nomaFixedObj_def]
  simp_rw [NetworkModel.nomaGroupOptEnergy_def, unitNet_nomaMtcdOptEnergy,
    unitNet_nomaReceivedRF, Fin.sum_univ_one, unitNet_sum_mtcg]
  change (∑ k : Fin K, tMTCD ⟨k, (0 : Fin 1)⟩ *
      Real.exp (Real.log 2 * Dval / tMTCD ⟨k, (0 : Fin 1)⟩)) +
    (∑ k : Fin K, τ k * (q ⟨k, (0 : Fin 1)⟩ / 1 + 1)) -
    (∑ _k : Fin K, ∑ k : Fin K, τ k * eh.smooth (q ⟨k, (0 : Fin 1)⟩)) = _
  simp [div_one, nsmul_eq_mul]

private lemma unitNet_tdmaPerspObj_univ
    (y : (unitNet K hK eh Dval Pval Qval Tval hD hP hQ hT).TdmaPerspPlan) :
    (unitNet K hK eh Dval Pval Qval Tval hD hP hQ hT).tdmaPerspObj (fun _ ↦ Finset.univ) y =
      (∑ k : Fin K, (y.pHat ⟨k, (0 : Fin 1)⟩ (0 : Fin 1) +
        y.tMTCD ⟨k, (0 : Fin 1)⟩ (0 : Fin 1))) +
      (∑ k : Fin K, (y.qHat ⟨k, (0 : Fin 1)⟩ + y.tMTCG ⟨k, (0 : Fin 1)⟩)) -
      (K : ℝ) * ∑ k : Fin K, y.tMTCG ⟨k, (0 : Fin 1)⟩ *
        eh.smooth (y.qHat ⟨k, (0 : Fin 1)⟩ / y.tMTCG ⟨k, (0 : Fin 1)⟩) := by
  rw [NetworkModel.tdmaPerspObj_def]
  simp_rw [unitNet_gainCross, one_mul, Fin.sum_univ_one, unitNet_sum_mtcg]
  change (∑ k : Fin K, (y.pHat ⟨k, (0 : Fin 1)⟩ (0 : Fin 1) / 1 +
      y.tMTCD ⟨k, (0 : Fin 1)⟩ (0 : Fin 1) * 1)) +
    (∑ k : Fin K, (y.qHat ⟨k, (0 : Fin 1)⟩ / 1 + y.tMTCG ⟨k, (0 : Fin 1)⟩ * 1)) -
    (∑ _i : Fin K, ∑ k : Fin K, y.tMTCG ⟨k, (0 : Fin 1)⟩ *
      eh.smooth (y.qHat ⟨k, (0 : Fin 1)⟩ / y.tMTCG ⟨k, (0 : Fin 1)⟩)) = _
  simp [div_one, nsmul_eq_mul]

private lemma unitNet_isNomaFixedFeasible_ones (hD1 : Dval = 1) (hP1 : 1 ≤ Pval)
    {q : (unitNet K hK eh Dval Pval Qval Tval hD hP hQ hT).MTCG → ℝ}
    {τ : Fin K → ℝ}
    (hq1 : ∀ i, 1 ≤ q i) (hqP0 : ∀ i, eh.P₀ ≤ q i) (hqQ : ∀ i, q i ≤ Qval)
    (hτ1 : ∀ k, 1 ≤ τ k)
    (heh : 2 ≤ ∑ k : Fin K, τ k * eh.smooth (q ⟨k, (0 : Fin 1)⟩))
    (htime : (K : ℝ) + ∑ k : Fin K, τ k ≤ Tval) :
    (unitNet K hK eh Dval Pval Qval Tval hD hP hQ hT).IsNomaFixedFeasible
      (fun _ ↦ Finset.univ) q (fun _ ↦ 1) τ := by
  subst hD1
  rw [NetworkModel.isNomaFixedFeasible_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun _ ↦ one_pos, fun k ↦ lt_of_lt_of_le one_pos (hτ1 k)⟩
  · intro k r
    rw [unitNet_mtcgPayload, unitNet_nomaMtcgInterf, unitNet_gainBS]
    change ((2 : ℝ) ^ ((1 : ℝ) / (1 * τ k)) - 1) * 1 ≤ 1 * q ⟨k, r⟩
    have hpos : 0 < τ k := lt_of_lt_of_le one_pos (hτ1 k)
    have hexp : (1 : ℝ) / (1 * τ k) ≤ 1 := by rw [one_mul, div_le_one hpos]; exact hτ1 k
    have hrpow := (Real.rpow_le_rpow_of_exponent_le one_le_two hexp).trans_eq (Real.rpow_one 2)
    linarith [hq1 ⟨k, r⟩]
  · intro i j
    rw [unitNet_nomaMtcdOptEnergy, mul_one, div_one, one_mul, Real.exp_log two_pos]
    simp_rw [unitNet_nomaReceivedRF]
    exact heh
  · intro i j k _; rw [unitNet_nomaReceivedRF]; exact hqP0 _
  · rw [unitNet_sum_mtcg]
    change (∑ _k : Fin K, (1 : ℝ)) + (∑ k : Fin K, τ k) ≤ Tval
    simpa using htime
  · intro i j
    rw [unitNet_nomaMtcdOptPower, mul_one, div_one, Real.exp_log two_pos]
    change (2 : ℝ) - 1 ≤ Pval; linarith
  · intro i; exact ⟨zero_le_one.trans (hq1 i), hqQ i⟩

private lemma unitNet_isTdmaPerspFeasible_scaled (hP1 : 1 ≤ Pval)
    {q τ : (unitNet K hK eh Dval Pval Qval Tval hD hP hQ hT).MTCG → ℝ}
    (hq1 : ∀ i, 1 ≤ q i) (hqP0 : ∀ i, eh.P₀ ≤ q i) (hqQ : ∀ i, q i ≤ Qval)
    (hτD : ∀ i, Dval ≤ τ i)
    (heh : 2 * Dval ≤ ∑ k : Fin K, τ ⟨k, (0 : Fin 1)⟩ * eh.smooth (q ⟨k, (0 : Fin 1)⟩))
    (htime : (K : ℝ) * Dval + ∑ k : Fin K, τ ⟨k, (0 : Fin 1)⟩ ≤ Tval) :
    (unitNet K hK eh Dval Pval Qval Tval hD hP hQ hT).IsTdmaPerspFeasible (fun _ ↦ Finset.univ)
      { pHat := fun _ _ ↦ Dval, qHat := fun i ↦ q i * τ i,
        tMTCD := fun _ _ ↦ Dval, tMTCG := τ } := by
  have hτ_pos : ∀ i, 0 < τ i := fun i ↦ lt_of_lt_of_le hD (hτD i)
  rw [NetworkModel.isTdmaPerspFeasible_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ ↦ hD, hτ_pos⟩
  · intro i j
    rw [unitNet_gainMTCD]
    change Dval ≤ 1 * Dval * Real.logb 2 (1 + 1 * Dval / (1 * Dval))
    rw [one_mul, div_self hD.ne']
    norm_num [Real.logb_self_eq_one one_lt_two]
  · intro i
    rw [unitNet_mtcgPayload, unitNet_gainBS]
    change Dval ≤ 1 * τ i * Real.logb 2 (1 + 1 * (q i * τ i) / (1 * τ i))
    rw [one_mul, one_mul, mul_div_cancel_right₀ _ (hτ_pos i).ne']
    have hlog : 1 ≤ Real.logb 2 (1 + q i) :=
      logb_two_ge_of_rpow_le (by linarith [hq1 i]) (by rw [Real.rpow_one]; linarith [hq1 i])
    nlinarith [hτD i, hτ_pos i]
  · intro i j
    simp_rw [unitNet_gainCross, one_mul, unitNet_sum_mtcg]
    change Dval / 1 + Dval * 1 ≤ ∑ k : Fin K,
      τ ⟨k, (0 : Fin 1)⟩ * eh.smooth (q ⟨k, (0 : Fin 1)⟩ * τ ⟨k, (0 : Fin 1)⟩ / τ ⟨k, (0 : Fin 1)⟩)
    have hdiv : ∀ k : Fin K,
        q ⟨k, (0 : Fin 1)⟩ * τ ⟨k, (0 : Fin 1)⟩ / τ ⟨k, (0 : Fin 1)⟩ = q ⟨k, (0 : Fin 1)⟩ :=
      fun k ↦ mul_div_cancel_right₀ _ (hτ_pos ⟨k, (0 : Fin 1)⟩).ne'
    simp_rw [hdiv]; linarith
  · intro i j n _
    rw [unitNet_gainCross]; change eh.P₀ * τ n ≤ 1 * (q n * τ n)
    nlinarith [hqP0 n, hτ_pos n]
  · simp_rw [Fin.sum_univ_one, unitNet_sum_mtcg]
    change (∑ _k : Fin K, Dval) + (∑ k : Fin K, τ ⟨k, (0 : Fin 1)⟩) ≤ Tval
    simpa [nsmul_eq_mul] using htime
  · intro _ _; change 0 ≤ Dval ∧ Dval ≤ Pval * Dval
    exact ⟨hD.le, by nlinarith⟩
  · intro i; change 0 ≤ q i * τ i ∧ q i * τ i ≤ Qval * τ i
    exact ⟨mul_nonneg (zero_le_one.trans (hq1 i)) (hτ_pos i).le,
      mul_le_mul_of_nonneg_right (hqQ i) (hτ_pos i).le⟩

end UnitNetAPI

/-! ### 2. Fixed-Set Non-Convexity Counterexample (`P₀ < b`) -/

private noncomputable def nonconvEH : EHParams where
  M := 1 / 4; a := 1; b := 2; P₀ := 1
  M_pos := (by norm_num); a_pos := one_pos; b_pos := two_pos; P₀_pos := one_pos

private noncomputable def nonconvTau : ℝ := max 1 (4 / nonconvEH.smooth 1 + 1)
private lemma nonconvTau_ge_one : 1 ≤ nonconvTau := le_max_left _ _
private lemma nonconvTau_pos : 0 < nonconvTau := lt_of_lt_of_le one_pos nonconvTau_ge_one

private lemma nonconvTau_eh_gt_four : 4 < nonconvTau * nonconvEH.smooth 1 := by
  have hs : 0 < nonconvEH.smooth 1 := nonconvEH.smooth_pos_of_pos one_pos
  have hgt : 4 / nonconvEH.smooth 1 < nonconvTau :=
    lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
  calc (4 : ℝ) = (4 / nonconvEH.smooth 1) * nonconvEH.smooth 1 := (div_mul_cancel₀ 4 hs.ne').symm
    _ < nonconvTau * nonconvEH.smooth 1 := mul_lt_mul_of_pos_right hgt hs

private noncomputable abbrev nonconvNet : NetworkModel :=
  unitNet 1 Nat.zero_lt_one nonconvEH 1 10 10 (nonconvTau + 10)
    one_pos (by norm_num) (by norm_num) (by linarith [nonconvTau_pos])

private lemma nonconvNet_nomaFixedFeasible_const {q₀ : ℝ} (hq1 : 1 ≤ q₀) (hq2 : q₀ ≤ 2) :
    nonconvNet.IsNomaFixedFeasible (fun _ ↦ Finset.univ)
      (fun _ ↦ q₀) (fun _ ↦ 1) (fun _ ↦ nonconvTau) :=
  unitNet_isNomaFixedFeasible_ones rfl (by norm_num) (fun _ ↦ hq1) (fun _ ↦ hq1)
    (fun _ ↦ by linarith) (fun _ ↦ nonconvTau_ge_one)
    (by rw [Fin.sum_univ_one]
        nlinarith [nonconvEH.strictMono_smooth.monotone hq1, nonconvTau_eh_gt_four,
          nonconvTau_pos])
    (by rw [Fin.sum_univ_one]; push_cast; linarith)

private lemma nonconvNet_nomaFixedObj_const (q₀ : ℝ) :
    nonconvNet.nomaFixedObj (fun _ ↦ Finset.univ)
      (fun _ ↦ q₀) (fun _ ↦ 1) (fun _ ↦ nonconvTau) =
      2 + nonconvTau * (q₀ + 1) - nonconvTau * nonconvEH.smooth q₀ := by
  rw [unitNet_nomaFixedObj_univ, Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one,
    mul_one, div_one, one_mul, Real.exp_log two_pos]
  norm_num

private lemma nonconvNet_tdmaPerspFeasible_const {q₀ : ℝ} (hq1 : 1 ≤ q₀) (hq2 : q₀ ≤ 2) :
    (fun _ _ ↦ (1 : ℝ), (fun _ ↦ q₀ * nonconvTau,
      (fun _ _ ↦ (1 : ℝ), fun _ ↦ nonconvTau))) ∈
      nonconvNet.tdmaPerspFeasibleSet (fun _ ↦ Finset.univ) := by
  rw [NetworkModel.mem_tdmaPerspFeasibleSet_iff, NetworkModel.tdmaPerspEquiv_symm_apply]
  exact unitNet_isTdmaPerspFeasible_scaled (by norm_num) (fun _ ↦ hq1) (fun _ ↦ hq1)
    (fun _ ↦ by linarith) (fun _ ↦ nonconvTau_ge_one)
    (by rw [Fin.sum_univ_one]
        nlinarith [nonconvEH.strictMono_smooth.monotone hq1, nonconvTau_eh_gt_four,
          nonconvTau_pos])
    (by rw [Fin.sum_univ_one]; push_cast; linarith)

private lemma nonconvNet_tdmaPerspObj_const (q₀ : ℝ) :
    nonconvNet.tdmaPerspObj (fun _ ↦ Finset.univ)
      ((nonconvNet.tdmaPerspEquiv).symm
        (fun _ _ ↦ (1 : ℝ), (fun _ ↦ q₀ * nonconvTau,
          (fun _ _ ↦ (1 : ℝ), fun _ ↦ nonconvTau)))) =
      2 + nonconvTau * (q₀ + 1) - nonconvTau * nonconvEH.smooth q₀ := by
  rw [NetworkModel.tdmaPerspEquiv_symm_apply, unitNet_tdmaPerspObj_univ,
    Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one]
  dsimp only
  rw [mul_div_cancel_right₀ _ nonconvTau_pos.ne']
  norm_num; ring

/-- Counterexample showing that when `eh.P₀ < eh.b`, a genuine `NetworkModel` satisfying all
standing circuit-power, channel, cardinality, and energy-conservation assumptions admits feasible
pairs whose midpoints also lie in the fixed-set feasible domains yet strictly violate Jensen's
inequality for both `nomaFixedObj` and `tdmaPerspObj`. -/
theorem exists_theorem3_and_theorem6_nonconvex_counterexample :
    ∃ (net : NetworkModel),
      0 < net.PC ∧ 0 < net.QC ∧
      (∀ k, net.c k ≤ 4) ∧ (∀ i, net.m i ≤ 4) ∧ (∀ n d, net.hCross n d ≠ 0) ∧
      net.HasNomaEnergyConservation ∧
      (∀ n q, 0 < q →
        ∑ i : net.MTCG, ∑ j : Fin (net.m i), net.eh.output (net.gainCross n ⟨i, j⟩ * q) < q) ∧
      net.eh.P₀ < net.eh.b ∧
      (∃ (S_noma : net.MTCD → Finset (Fin net.K)) (τ : Fin net.K → ℝ)
          (x₁ x₂ : (net.MTCG → ℝ) × (net.MTCG → ℝ)),
        net.IsNomaFixedFeasible S_noma x₁.1 x₁.2 τ ∧
        net.IsNomaFixedFeasible S_noma x₂.1 x₂.2 τ ∧
        net.IsNomaFixedFeasible S_noma
          (((1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂).1)
          (((1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂).2) τ ∧
        (1 / 2 : ℝ) * net.nomaFixedObj S_noma x₁.1 x₁.2 τ +
            (1 / 2 : ℝ) * net.nomaFixedObj S_noma x₂.1 x₂.2 τ <
          net.nomaFixedObj S_noma
            (((1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂).1)
            (((1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂).2) τ ∧
        ¬ ConvexOn ℝ {x : (net.MTCG → ℝ) × (net.MTCG → ℝ) |
            net.IsNomaFixedFeasible S_noma x.1 x.2 τ}
          (fun x ↦ net.nomaFixedObj S_noma x.1 x.2 τ)) ∧
      (∃ (S_tdma : net.MTCD → Finset net.MTCG) (v₁ v₂ : net.TdmaPerspVec),
        v₁ ∈ net.tdmaPerspFeasibleSet S_tdma ∧
        v₂ ∈ net.tdmaPerspFeasibleSet S_tdma ∧
        ((1 / 2 : ℝ) • v₁ + (1 / 2 : ℝ) • v₂) ∈ net.tdmaPerspFeasibleSet S_tdma ∧
        (1 / 2 : ℝ) * net.tdmaPerspObj S_tdma ((net.tdmaPerspEquiv).symm v₁) +
            (1 / 2 : ℝ) * net.tdmaPerspObj S_tdma ((net.tdmaPerspEquiv).symm v₂) <
          net.tdmaPerspObj S_tdma
            ((net.tdmaPerspEquiv).symm ((1 / 2 : ℝ) • v₁ + (1 / 2 : ℝ) • v₂)) ∧
        ¬ ConvexOn ℝ (net.tdmaPerspFeasibleSet S_tdma)
          (fun v ↦ net.tdmaPerspObj S_tdma ((net.tdmaPerspEquiv).symm v))) := by
  have hst := unitNet_standing (K := 1) (hK := Nat.zero_lt_one) (eh := nonconvEH)
    (Dval := 1) (Pval := 10) (Qval := 10) (Tval := nonconvTau + 10)
    (hD := one_pos) (hP := by norm_num) (hQ := by norm_num) (hT := by linarith [nonconvTau_pos])
    (by norm_num [nonconvEH])
  have hstrict : nonconvEH.smooth (3 / 2 : ℝ) <
      (1 / 2 : ℝ) * nonconvEH.smooth 1 + (1 / 2 : ℝ) * nonconvEH.smooth 2 := by
    have hsc := nonconvEH.strictConvexOn_smooth_Iic_b
    have h1 : (1 : ℝ) ∈ Iic nonconvEH.b := by norm_num [nonconvEH]
    have h2 : (2 : ℝ) ∈ Iic nonconvEH.b := by norm_num [nonconvEH]
    have hineq := @hsc.2 1 h1 2 h2 (by norm_num) (1 / 2) (1 / 2)
      (by norm_num) (by norm_num) (by norm_num)
    convert hineq using 2; norm_num
  refine ⟨nonconvNet, hst.1, hst.2.1, hst.2.2.1, hst.2.2.2.1, hst.2.2.2.2.1,
    hst.2.2.2.2.2.1, hst.2.2.2.2.2.2, by norm_num [nonconvEH], ?_, ?_⟩
  · let x₁ : (nonconvNet.MTCG → ℝ) × (nonconvNet.MTCG → ℝ) := (fun _ ↦ 1, fun _ ↦ 1)
    let x₂ : (nonconvNet.MTCG → ℝ) × (nonconvNet.MTCG → ℝ) := (fun _ ↦ 2, fun _ ↦ 1)
    have hmid_eq : (1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂ = (fun _ ↦ (3 / 2 : ℝ), fun _ ↦ 1) := by
      ext i <;> simp [x₁, x₂] <;> norm_num
    have hx₁ := nonconvNet_nomaFixedFeasible_const (q₀ := 1) le_rfl (by norm_num)
    have hx₂ := nonconvNet_nomaFixedFeasible_const (q₀ := 2) (by norm_num) le_rfl
    have hx_mid : nonconvNet.IsNomaFixedFeasible (fun _ ↦ Finset.univ)
        (((1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂).1)
        (((1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂).2) (fun _ ↦ nonconvTau) := by
      rw [hmid_eq]
      exact nonconvNet_nomaFixedFeasible_const (q₀ := 3 / 2) (by norm_num) (by norm_num)
    have hlt_obj :
        (1 / 2 : ℝ) * nonconvNet.nomaFixedObj (fun _ ↦ Finset.univ) x₁.1 x₁.2
            (fun _ ↦ nonconvTau) +
          (1 / 2 : ℝ) * nonconvNet.nomaFixedObj (fun _ ↦ Finset.univ) x₂.1 x₂.2
            (fun _ ↦ nonconvTau) <
        nonconvNet.nomaFixedObj (fun _ ↦ Finset.univ)
          (((1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂).1)
          (((1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂).2) (fun _ ↦ nonconvTau) := by
      rw [hmid_eq]; dsimp only [x₁, x₂]
      rw [nonconvNet_nomaFixedObj_const 1, nonconvNet_nomaFixedObj_const 2,
        nonconvNet_nomaFixedObj_const (3 / 2)]
      nlinarith [nonconvTau_pos, hstrict]
    refine ⟨fun _ ↦ Finset.univ, fun _ ↦ nonconvTau, x₁, x₂, hx₁, hx₂, hx_mid, hlt_obj, ?_⟩
    intro hconv
    have hj := @hconv.2 x₁ hx₁ x₂ hx₂ (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
    simp only [smul_eq_mul] at hj; linarith
  · let v₁ : nonconvNet.TdmaPerspVec :=
      (fun _ _ ↦ 1, (fun _ ↦ 1 * nonconvTau, (fun _ _ ↦ 1, fun _ ↦ nonconvTau)))
    let v₂ : nonconvNet.TdmaPerspVec :=
      (fun _ _ ↦ 1, (fun _ ↦ 2 * nonconvTau, (fun _ _ ↦ 1, fun _ ↦ nonconvTau)))
    have hv_mid_eq : (1 / 2 : ℝ) • v₁ + (1 / 2 : ℝ) • v₂ =
        (fun _ _ ↦ 1, (fun _ ↦ (3 / 2 : ℝ) * nonconvTau,
          (fun _ _ ↦ 1, fun _ ↦ nonconvTau))) := by
      ext <;> simp [v₁, v₂] <;> ring
    have hv₁ := nonconvNet_tdmaPerspFeasible_const (q₀ := 1) le_rfl (by norm_num)
    have hv₂ := nonconvNet_tdmaPerspFeasible_const (q₀ := 2) (by norm_num) le_rfl
    have hv_mid : ((1 / 2 : ℝ) • v₁ + (1 / 2 : ℝ) • v₂) ∈
        nonconvNet.tdmaPerspFeasibleSet (fun _ ↦ Finset.univ) := by
      rw [hv_mid_eq]
      exact nonconvNet_tdmaPerspFeasible_const (q₀ := 3 / 2) (by norm_num) (by norm_num)
    have hlt_tdma :
        (1 / 2 : ℝ) * nonconvNet.tdmaPerspObj (fun _ ↦ Finset.univ)
            ((nonconvNet.tdmaPerspEquiv).symm v₁) +
          (1 / 2 : ℝ) * nonconvNet.tdmaPerspObj (fun _ ↦ Finset.univ)
            ((nonconvNet.tdmaPerspEquiv).symm v₂) <
        nonconvNet.tdmaPerspObj (fun _ ↦ Finset.univ)
          ((nonconvNet.tdmaPerspEquiv).symm ((1 / 2 : ℝ) • v₁ + (1 / 2 : ℝ) • v₂)) := by
      rw [hv_mid_eq]; dsimp only [v₁, v₂]
      rw [nonconvNet_tdmaPerspObj_const 1, nonconvNet_tdmaPerspObj_const 2,
        nonconvNet_tdmaPerspObj_const (3 / 2)]
      nlinarith [nonconvTau_pos, hstrict]
    refine ⟨fun _ ↦ Finset.univ, v₁, v₂, hv₁, hv₂, hv_mid, hlt_tdma, ?_⟩
    intro hconv
    have hj := @hconv.2 v₁ hv₁ v₂ hv₂ (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
    simp only [smul_eq_mul] at hj; linarith

/-! ### 3. Iterate Divergence Counterexamples for IPCTA-NOMA and IPCTA-TDMA -/

private lemma log_two_lt_one : Real.log 2 < 1 := by
  have hsum := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) zero_le_one 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero,
    Nat.cast_one, div_one, one_pow, Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat] at hsum
  exact (Real.log_lt_log two_pos (by linarith : (2 : ℝ) < Real.exp 1)).trans_eq (Real.log_exp 1)

private lemma two_le_mul_exp_log_two_div {t : ℝ} (ht : 1 ≤ t) :
    2 ≤ t * Real.exp (Real.log 2 / t) := by
  have ht_pos : 0 < t := lt_of_lt_of_le one_pos ht
  have h1 : 0 ≤ 1 - 1 / t := sub_nonneg.mpr ((div_le_one ht_pos).mpr ht)
  have hlog : Real.log 2 - Real.log 2 / t ≤ 1 - 1 / t := by
    calc Real.log 2 - Real.log 2 / t = Real.log 2 * (1 - 1 / t) := by ring
      _ ≤ 1 * (1 - 1 / t) := mul_le_mul_of_nonneg_right log_two_lt_one.le h1
      _ = 1 - 1 / t := one_mul _
  have hexp_inv : 1 / t ≤ Real.exp (1 / t - 1) := by linarith [Real.add_one_le_exp (1 / t - 1)]
  have hexp_le_t : Real.exp (1 - 1 / t) ≤ t := by
    have hmul := mul_le_mul_of_nonneg_left hexp_inv (mul_pos ht_pos (Real.exp_pos (1 - 1 / t))).le
    have hprod : Real.exp (1 - 1 / t) * Real.exp (1 / t - 1) = 1 := by rw [← Real.exp_add]; simp
    calc Real.exp (1 - 1 / t) = t * Real.exp (1 - 1 / t) * (1 / t) := by field_simp [ht_pos.ne']
      _ ≤ t * Real.exp (1 - 1 / t) * Real.exp (1 / t - 1) := hmul
      _ = t * (Real.exp (1 - 1 / t) * Real.exp (1 / t - 1)) := by ring
      _ = t := by rw [hprod, mul_one]
  calc (2 : ℝ) = Real.exp (Real.log 2 - Real.log 2 / t) * Real.exp (Real.log 2 / t) := by
        rw [← Real.exp_add, sub_add_cancel, Real.exp_log two_pos]
    _ ≤ t * Real.exp (Real.log 2 / t) :=
        mul_le_mul_of_nonneg_right ((Real.exp_le_exp.mpr hlog).trans hexp_le_t) (Real.exp_pos _).le

private noncomputable def divEH : EHParams where
  M := 1 / 4; a := 1; b := 1 / 4; P₀ := 1
  M_pos := (by norm_num); a_pos := one_pos; b_pos := (by norm_num); P₀_pos := one_pos

private noncomputable def divCSum : ℝ := 2 / divEH.smooth 1
private lemma divEH_smooth_one_pos : 0 < divEH.smooth 1 := divEH.smooth_pos_of_pos one_pos
private lemma divEH_smooth_one_lt_quarter : divEH.smooth 1 < 1 / 4 := divEH.smooth_lt_M 1

private lemma divCSum_gt_eight : 8 < divCSum := by
  rw [divCSum, lt_div_iff₀ divEH_smooth_one_pos]; linarith [divEH_smooth_one_lt_quarter]

private noncomputable abbrev divNet : NetworkModel :=
  unitNet 2 (by omega) divEH 1 1 1 (divCSum + 10)
    one_pos one_pos one_pos (by linarith [divCSum_gt_eight])

private lemma divNet_nomaFixedObj_ge {q tMTCD : divNet.MTCG → ℝ} {τ : Fin 2 → ℝ}
    (hf : divNet.IsNomaFixedFeasible (fun _ ↦ Finset.univ) q tMTCD τ) :
    2 * divCSum ≤ divNet.nomaFixedObj (fun _ ↦ Finset.univ) q tMTCD τ := by
  let r₀ : Fin 1 := (0 : Fin 1)
  let m₀ : divNet.MTCG := ⟨(0 : Fin 2), r₀⟩
  let m₁ : divNet.MTCG := ⟨(1 : Fin 2), r₀⟩
  have hq_eq : ∀ k : Fin 2, q ⟨k, r₀⟩ = 1 := fun k ↦ by
    have hge := hf.2.2.1 m₀ r₀ k (Finset.mem_univ k)
    rw [unitNet_nomaReceivedRF] at hge
    have hle : q ⟨k, r₀⟩ ≤ 1 := (hf.2.2.2.2.2.1 ⟨k, r₀⟩).2
    change (1 : ℝ) ≤ q ⟨k, r₀⟩ at hge; linarith
  have hE_ge_two : ∀ i : divNet.MTCG, 2 ≤ tMTCD i * Real.exp (Real.log 2 / tMTCD i) := fun i ↦ by
    have hp := hf.2.2.2.2.1 i r₀
    have ht_pos := hf.tMTCD_pos i
    rw [unitNet_nomaMtcdOptPower, mul_one] at hp
    change Real.exp (Real.log 2 / tMTCD i) - 1 ≤ 1 at hp
    have hexp : Real.exp (Real.log 2 / tMTCD i) ≤ Real.exp (Real.log 2) := by
      rw [Real.exp_log two_pos]; linarith
    have hdiv := (div_le_iff₀ ht_pos).mp (Real.exp_le_exp.mp hexp)
    exact two_le_mul_exp_log_two_div (by nlinarith [Real.log_pos one_lt_two])
  have htau_sum : divCSum ≤ τ 0 + τ 1 := by
    have heh := hf.2.1 m₀ r₀
    rw [unitNet_nomaMtcdOptEnergy, mul_one] at heh
    change _ ≤ ∑ k : Fin 2, τ k * divEH.smooth (divNet.nomaReceivedRF q k m₀ r₀) at heh
    rw [Fin.sum_univ_two, unitNet_nomaReceivedRF, unitNet_nomaReceivedRF, hq_eq 0, hq_eq 1] at heh
    rw [divCSum, div_le_iff₀ divEH_smooth_one_pos]
    linarith [hE_ge_two m₀]
  rw [unitNet_nomaFixedObj_univ, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  dsimp only [r₀] at hq_eq
  rw [hq_eq 0, hq_eq 1]
  simp only [mul_one]
  push_cast
  have hcs : divCSum * divEH.smooth 1 = 2 := div_mul_cancel₀ 2 divEH_smooth_one_pos.ne'
  have hcoef : 0 ≤ 2 - 2 * divEH.smooth 1 := by linarith [divEH_smooth_one_lt_quarter]
  have hmul := mul_le_mul_of_nonneg_left htau_sum hcoef
  have he0 := hE_ge_two m₀; have he1 := hE_ge_two m₁
  dsimp only [m₀, m₁, r₀] at he0 he1
  nlinarith

private lemma divNet_nomaFixedFeasible_pair {τ : Fin 2 → ℝ}
    (hτ1 : ∀ k, 1 ≤ τ k) (hτ_sum : τ 0 + τ 1 = divCSum) :
    divNet.IsNomaFixedFeasible (fun _ ↦ Finset.univ) (fun _ ↦ 1) (fun _ ↦ 1) τ ∧
      divNet.nomaFixedObj (fun _ ↦ Finset.univ) (fun _ ↦ 1) (fun _ ↦ 1) τ = 2 * divCSum := by
  have hcs : divCSum * divEH.smooth 1 = 2 := div_mul_cancel₀ 2 divEH_smooth_one_pos.ne'
  have hsum_eh : τ 0 * divEH.smooth 1 + τ 1 * divEH.smooth 1 = 2 := by
    rw [← add_mul, hτ_sum, hcs]
  refine ⟨unitNet_isNomaFixedFeasible_ones rfl le_rfl (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
    (fun _ ↦ le_rfl) hτ1
    (by rw [Fin.sum_univ_two, hsum_eh])
    (by rw [Fin.sum_univ_two]; push_cast; linarith), ?_⟩
  rw [unitNet_nomaFixedObj_univ, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
    mul_one, div_one, one_mul, Real.exp_log two_pos]
  push_cast; linarith [hτ_sum, hsum_eh]

/-- Counterexample in the convex regime `eh.b ≤ eh.P₀` showing that a valid `IPCTA-NOMA`
trajectory with globally optimal inner block-coordinate substeps and constant globally minimal
objective values need not have convergent cluster-duration iterates `tMTCG`. -/
theorem exists_ipctaNoma_iterate_divergent_counterexample :
    ∃ (net : NetworkModel) (seq : ℕ → IpctaNomaState net),
      0 < net.PC ∧ 0 < net.QC ∧
      (∀ k, net.c k ≤ 4) ∧ (∀ i, net.m i ≤ 4) ∧ (∀ n d, net.hCross n d ≠ 0) ∧
      net.HasNomaEnergyConservation ∧
      (∀ n q, 0 < q →
        ∑ i : net.MTCG, ∑ j : Fin (net.m i), net.eh.output (net.gainCross n ⟨i, j⟩ * q) < q) ∧
      net.eh.b ≤ net.eh.P₀ ∧
      (seq 0).IsFeasible ∧
      (∀ v, IsIpctaNomaStep net (seq v) (seq (v + 1))) ∧
      (∀ v, Relation.ReflTransGen (IsIpctaInnerSubstep net (seq v).S)
        ((seq v).q, (seq v).tMTCD, (seq v).tMTCG)
        ((seq (v + 1)).q, (seq (v + 1)).tMTCD, (seq (v + 1)).tMTCG)) ∧
      (∀ v, (seq v).obj = (seq 0).obj) ∧
      ¬ ∃ L : Fin net.K → ℝ, Tendsto (fun v ↦ (seq v).tMTCG) atTop (𝓝 L) := by
  have hst := unitNet_standing (K := 2) (hK := by omega) (eh := divEH)
    (Dval := 1) (Pval := 1) (Qval := 1) (Tval := divCSum + 10)
    (hD := one_pos) (hP := one_pos) (hQ := one_pos) (hT := by linarith [divCSum_gt_eight])
    (by norm_num [divEH])
  let τA : Fin 2 → ℝ := fun k ↦ if k.val = 0 then 2 else divCSum - 2
  let τB : Fin 2 → ℝ := fun k ↦ if k.val = 0 then divCSum - 2 else 2
  have h8 := divCSum_gt_eight
  have hτA := divNet_nomaFixedFeasible_pair (τ := τA)
    (fun k ↦ by fin_cases k <;> simp [τA]; linarith)
    (by change (2 : ℝ) + (divCSum - 2) = divCSum; ring)
  have hτB := divNet_nomaFixedFeasible_pair (τ := τB)
    (fun k ↦ by fin_cases k <;> simp [τB]; linarith)
    (by change (divCSum - 2) + 2 = divCSum; ring)
  have hact_ones : nomaActiveEHSet divNet (fun _ ↦ 1) = fun _ ↦ Finset.univ := by
    ext d k; rw [mem_nomaActiveEHSet_iff, unitNet_nomaReceivedRF]
    simp only [Finset.mem_univ, iff_true]; norm_num [divEH]
  let sA : IpctaNomaState divNet :=
    { q := fun _ ↦ 1, tMTCD := fun _ ↦ 1, tMTCG := τA,
      S := fun _ ↦ Finset.univ, obj := 2 * divCSum }
  let sB : IpctaNomaState divNet :=
    { q := fun _ ↦ 1, tMTCD := fun _ ↦ 1, tMTCG := τB,
      S := fun _ ↦ Finset.univ, obj := 2 * divCSum }
  let seq : ℕ → IpctaNomaState divNet := fun v ↦ if Even v then sA else sB
  have hsA_feas : sA.IsFeasible := sA.isFeasible_iff.mpr ⟨hτA.1, hτA.2.symm⟩
  have hsubAB : IsIpctaInnerSubstep divNet (fun _ ↦ Finset.univ)
      (sA.q, sA.tMTCD, sA.tMTCG) (sB.q, sB.tMTCD, sB.tMTCG) := by
    rw [isIpctaInnerSubstep_def]
    exact Or.inr ⟨rfl, rfl, hτB.1, fun τ' hτ' ↦ hτB.2.le.trans (divNet_nomaFixedObj_ge hτ')⟩
  have hsubBA : IsIpctaInnerSubstep divNet (fun _ ↦ Finset.univ)
      (sB.q, sB.tMTCD, sB.tMTCG) (sA.q, sA.tMTCD, sA.tMTCG) := by
    rw [isIpctaInnerSubstep_def]
    exact Or.inr ⟨rfl, rfl, hτA.1, fun τ' hτ' ↦ hτA.2.le.trans (divNet_nomaFixedObj_ge hτ')⟩
  have hstepAB : IsIpctaNomaStep divNet sA sB := by
    rw [isIpctaNomaStep_iff]; dsimp only [sA, sB]
    exact ⟨hτB.1, by rw [hτB.2, hτA.2], hact_ones.symm, hτB.2.symm⟩
  have hstepBA : IsIpctaNomaStep divNet sB sA := by
    rw [isIpctaNomaStep_iff]; dsimp only [sA, sB]
    exact ⟨hτA.1, by rw [hτA.2, hτB.2], hact_ones.symm, hτA.2.symm⟩
  have hseq0 : seq 0 = sA := ite_eq_left_iff.mpr fun h0 ↦ absurd (by decide : Even 0) h0
  refine ⟨divNet, seq, hst.1, hst.2.1, hst.2.2.1, hst.2.2.2.1, hst.2.2.2.2.1,
    hst.2.2.2.2.2.1, hst.2.2.2.2.2.2, by norm_num [divEH],
    hseq0 ▸ hsA_feas, alternating_step hstepAB hstepBA, ?_, ?_, ?_⟩
  · intro v
    have hS : (seq v).S = fun _ ↦ Finset.univ := by dsimp only [seq]; split_ifs <;> rfl
    rw [hS]
    exact alternating_step (R := fun u w : IpctaNomaState divNet ↦
        Relation.ReflTransGen (IsIpctaInnerSubstep divNet (fun _ ↦ Finset.univ))
          (u.q, u.tMTCD, u.tMTCG) (w.q, w.tMTCD, w.tMTCG))
      (Relation.ReflTransGen.single hsubAB) (Relation.ReflTransGen.single hsubBA) v
  · intro v; dsimp only [seq]; split_ifs <;> rfl
  · have hne : τA ≠ τB := fun h ↦ by
      have h0 : τA 0 = τB 0 := congr_fun h 0
      change (2 : ℝ) = divCSum - 2 at h0; linarith
    have heq : (fun v ↦ (seq v).tMTCG) = fun v ↦ if Even v then τA else τB := by
      ext v k; dsimp only [seq]; split_ifs <;> rfl
    rw [heq]; exact not_tendsto_alternating hne

private lemma divNet_tdmaPerspObj_ge {z : divNet.TdmaPerspPlan}
    (hz : divNet.IsTdmaPerspFeasible (fun _ ↦ Finset.univ) z) :
    2 * divCSum ≤ divNet.tdmaPerspObj (fun _ ↦ Finset.univ) z := by
  let r₀ : Fin 1 := (0 : Fin 1)
  let m₀ : divNet.MTCG := ⟨(0 : Fin 2), r₀⟩
  let m₁ : divNet.MTCG := ⟨(1 : Fin 2), r₀⟩
  have hmtcd_ge_two : ∀ i : divNet.MTCG, 2 ≤ z.pHat i r₀ + z.tMTCD i r₀ := fun i ↦ by
    have ht_pos : 0 < z.tMTCD i r₀ := hz.2.2.2.2.2.2.2.1 i r₀
    have hp_box := hz.2.2.2.2.2.1 i r₀
    have hrate := hz.1 i r₀
    rw [unitNet_gainMTCD] at hrate
    change (1 : ℝ) ≤ 1 * z.tMTCD i r₀ *
      Real.logb 2 (1 + 1 * z.pHat i r₀ / (1 * z.tMTCD i r₀)) at hrate
    rw [one_mul, one_mul] at hrate
    have hp_le_t : z.pHat i r₀ ≤ z.tMTCD i r₀ := by
      have := hp_box.2; change z.pHat i r₀ ≤ 1 * z.tMTCD i r₀ at this; linarith
    have harg_pos : 0 < 1 + z.pHat i r₀ / z.tMTCD i r₀ :=
      lt_of_lt_of_le one_pos (le_add_of_nonneg_right (div_nonneg hp_box.1 ht_pos.le))
    have harg_le_two : 1 + z.pHat i r₀ / z.tMTCD i r₀ ≤ 2 := by
      have := (div_le_one ht_pos).mpr hp_le_t; linarith
    have hlog_le_one : Real.logb 2 (1 + z.pHat i r₀ / z.tMTCD i r₀) ≤ 1 :=
      ((Real.strictMonoOn_logb one_lt_two).monotoneOn
        (mem_Ioi.mpr harg_pos) (mem_Ioi.mpr two_pos) harg_le_two).trans_eq
          (Real.logb_self_eq_one one_lt_two)
    have ht_ge_one : 1 ≤ z.tMTCD i r₀ := by
      nlinarith [mul_le_mul_of_nonneg_left hlog_le_one ht_pos.le]
    have hlog_ge : Real.log 2 / z.tMTCD i r₀ ≤ Real.log (1 + z.pHat i r₀ / z.tMTCD i r₀) := by
      rw [Real.logb] at hrate
      have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      have h2 := mul_le_mul_of_nonneg_left ((div_le_iff₀' ht_pos).mpr hrate) hl2.le
      rwa [show Real.log 2 * (1 / z.tMTCD i r₀) = Real.log 2 / z.tMTCD i r₀ by ring,
        mul_div_cancel₀ _ hl2.ne'] at h2
    have hexp_le : Real.exp (Real.log 2 / z.tMTCD i r₀) ≤ 1 + z.pHat i r₀ / z.tMTCD i r₀ :=
      (Real.exp_le_exp.mpr hlog_ge).trans_eq (Real.exp_log harg_pos)
    have hmul := mul_le_mul_of_nonneg_left hexp_le ht_pos.le
    rw [mul_add, mul_one, mul_div_cancel₀ _ ht_pos.ne'] at hmul
    exact (two_le_mul_exp_log_two_div ht_ge_one).trans (by linarith)
  have hq_eq_t : ∀ n : divNet.MTCG, z.qHat n = z.tMTCG n := fun n ↦ by
    have hge := hz.2.2.2.1 m₀ r₀ n (Finset.mem_univ n)
    rw [unitNet_gainCross] at hge
    change (1 : ℝ) * z.tMTCG n ≤ 1 * z.qHat n at hge
    have hle := (hz.2.2.2.2.2.2.1 n).2
    change z.qHat n ≤ 1 * z.tMTCG n at hle; linarith
  have hratio_one : ∀ n : divNet.MTCG, z.qHat n / z.tMTCG n = 1 := fun n ↦ by
    rw [hq_eq_t n, div_self (hz.2.2.2.2.2.2.2.2 n).ne']
  have htau_sum : divCSum ≤ z.tMTCG m₀ + z.tMTCG m₁ := by
    have heh := hz.2.2.1 m₀ r₀
    simp_rw [unitNet_gainCross, one_mul, hratio_one, unitNet_sum_mtcg, Fin.sum_univ_two] at heh
    change z.pHat m₀ r₀ / 1 + z.tMTCD m₀ r₀ * 1 ≤
      z.tMTCG m₀ * divEH.smooth 1 + z.tMTCG m₁ * divEH.smooth 1 at heh
    rw [divCSum, div_le_iff₀ divEH_smooth_one_pos]
    linarith [hmtcd_ge_two m₀]
  rw [unitNet_tdmaPerspObj_univ, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [hratio_one]
  simp only [hq_eq_t]
  push_cast
  have hcs : divCSum * divEH.smooth 1 = 2 := div_mul_cancel₀ 2 divEH_smooth_one_pos.ne'
  have hcoef : 0 ≤ 2 - 2 * divEH.smooth 1 := by linarith [divEH_smooth_one_lt_quarter]
  have hmul := mul_le_mul_of_nonneg_left htau_sum hcoef
  have hm0 := hmtcd_ge_two m₀; have hm1 := hmtcd_ge_two m₁
  dsimp only [m₀, m₁, r₀] at htau_sum hmul hm0 hm1
  nlinarith

private lemma divNet_tdmaPerspFeasible_pair {τ : divNet.MTCG → ℝ}
    (hτ1 : ∀ n, 1 ≤ τ n)
    (hτ_sum : τ ⟨(0 : Fin 2), (0 : Fin 1)⟩ + τ ⟨(1 : Fin 2), (0 : Fin 1)⟩ = divCSum) :
    let p : divNet.TdmaPerspPlan :=
      { pHat := fun _ _ ↦ 1, qHat := τ, tMTCD := fun _ _ ↦ 1, tMTCG := τ }
    divNet.IsTdmaPerspFeasible (fun _ ↦ Finset.univ) p ∧
      divNet.tdmaPerspObj (fun _ ↦ Finset.univ) p = 2 * divCSum := by
  intro p
  have hτ_pos : ∀ n, 0 < τ n := fun n ↦ lt_of_lt_of_le one_pos (hτ1 n)
  have hcs : divCSum * divEH.smooth 1 = 2 := div_mul_cancel₀ 2 divEH_smooth_one_pos.ne'
  have hsum_eh : τ ⟨(0 : Fin 2), (0 : Fin 1)⟩ * divEH.smooth 1 +
      τ ⟨(1 : Fin 2), (0 : Fin 1)⟩ * divEH.smooth 1 = 2 := by
    rw [← add_mul, hτ_sum, hcs]
  have hp_eq : p =
      { pHat := fun _ _ ↦ 1, qHat := fun i ↦ 1 * τ i,
        tMTCD := fun _ _ ↦ 1, tMTCG := τ } := by
    ext <;> simp [p]
  refine ⟨?_, ?_⟩
  · rw [hp_eq]
    exact unitNet_isTdmaPerspFeasible_scaled le_rfl (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
      (fun _ ↦ le_rfl) hτ1
      (by rw [Fin.sum_univ_two]; linarith [hsum_eh])
      (by rw [Fin.sum_univ_two]; push_cast; linarith)
  · rw [unitNet_tdmaPerspObj_univ, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    dsimp only [p]
    rw [div_self (hτ_pos ⟨(0 : Fin 2), (0 : Fin 1)⟩).ne',
      div_self (hτ_pos ⟨(1 : Fin 2), (0 : Fin 1)⟩).ne']
    push_cast; linarith [hτ_sum, hsum_eh]

/-- Counterexample in the convex regime `eh.b ≤ eh.P₀` showing that a valid `IPCTA-TDMA`
execution with constant globally minimal perspective and true total energy values need not have
convergent `tMTCG` or `qHat` iterates. -/
theorem exists_ipctaTdma_iterate_divergent_counterexample :
    ∃ (net : NetworkModel) (st : ℕ → net.IpctaTdmaState),
      0 < net.PC ∧ 0 < net.QC ∧
      (∀ k, net.c k ≤ 4) ∧ (∀ i, net.m i ≤ 4) ∧ (∀ n d, net.hCross n d ≠ 0) ∧
      net.HasNomaEnergyConservation ∧
      (∀ n q, 0 < q →
        ∑ i : net.MTCG, ∑ j : Fin (net.m i), net.eh.output (net.gainCross n ⟨i, j⟩ * q) < q) ∧
      net.eh.b ≤ net.eh.P₀ ∧
      net.IsTdmaPerspFeasible (st 0).activeSet (st 0).plan ∧
      (∀ v, net.IsIpctaTdmaStep (st v) (st (v + 1))) ∧
      (∀ v, (st v).perspObj = (st 0).perspObj ∧ (st v).totalEnergy = (st 0).perspObj) ∧
      (¬ ∃ L : net.MTCG → ℝ, Tendsto (fun v ↦ (st v).plan.tMTCG) atTop (𝓝 L)) ∧
      (¬ ∃ L : net.MTCG → ℝ, Tendsto (fun v ↦ (st v).plan.qHat) atTop (𝓝 L)) := by
  have hst := unitNet_standing (K := 2) (hK := by omega) (eh := divEH)
    (Dval := 1) (Pval := 1) (Qval := 1) (Tval := divCSum + 10)
    (hD := one_pos) (hP := one_pos) (hQ := one_pos) (hT := by linarith [divCSum_gt_eight])
    (by norm_num [divEH])
  let τA : divNet.MTCG → ℝ := fun i ↦ if i.1.val = 0 then 2 else divCSum - 2
  let τB : divNet.MTCG → ℝ := fun i ↦ if i.1.val = 0 then divCSum - 2 else 2
  have h8 := divCSum_gt_eight
  have hτA1 : ∀ n, 1 ≤ τA n := fun ⟨k, _⟩ ↦ by fin_cases k <;> simp [τA]; linarith
  have hτB1 : ∀ n, 1 ≤ τB n := fun ⟨k, _⟩ ↦ by fin_cases k <;> simp [τB]; linarith
  have hA := divNet_tdmaPerspFeasible_pair hτA1 (by change (2 : ℝ) + (divCSum - 2) = divCSum; ring)
  have hB := divNet_tdmaPerspFeasible_pair hτB1 (by change (divCSum - 2) + 2 = divCSum; ring)
  let pA : divNet.TdmaPerspPlan :=
    { pHat := fun _ _ ↦ 1, qHat := τA, tMTCD := fun _ _ ↦ 1, tMTCG := τA }
  let pB : divNet.TdmaPerspPlan :=
    { pHat := fun _ _ ↦ 1, qHat := τB, tMTCD := fun _ _ ↦ 1, tMTCG := τB }
  let stA : divNet.IpctaTdmaState := ⟨fun _ ↦ Finset.univ, pA⟩
  let stB : divNet.IpctaTdmaState := ⟨fun _ ↦ Finset.univ, pB⟩
  let st : ℕ → divNet.IpctaTdmaState := fun v ↦ if Even v then stA else stB
  have hact_diag : ∀ τ : divNet.MTCG → ℝ,
      divNet.tdmaActiveEHSet τ τ = fun _ ↦ Finset.univ := fun τ ↦ by
    ext d n; rw [NetworkModel.mem_tdmaActiveEHSet_iff, unitNet_gainCross]
    simp only [Finset.mem_univ, iff_true]; change (1 : ℝ) * τ n ≤ 1 * τ n; linarith
  have hactA := hact_diag τA
  have hactB := hact_diag τB
  have hstepAB : divNet.IsIpctaTdmaStep stA stB :=
    (divNet.isIpctaTdmaStep_iff stA stB).mpr
      ⟨hactA.symm, hB.1, fun z hz ↦ hB.2.le.trans (divNet_tdmaPerspObj_ge hz)⟩
  have hstepBA : divNet.IsIpctaTdmaStep stB stA :=
    (divNet.isIpctaTdmaStep_iff stB stA).mpr
      ⟨hactB.symm, hA.1, fun z hz ↦ hA.2.le.trans (divNet_tdmaPerspObj_ge hz)⟩
  have htotA : stA.totalEnergy = 2 * divCSum := by
    rw [NetworkModel.IpctaTdmaState.totalEnergy_def, NetworkModel.IpctaTdmaState.outputPlan_def,
      divNet.tdmaTotalEnergy_perspToTdma_eq pA (fun _ _ ↦ one_ne_zero)
        (fun n ↦ lt_of_lt_of_le one_pos (hτA1 n)), hactA, hA.2]
  have htotB : stB.totalEnergy = 2 * divCSum := by
    rw [NetworkModel.IpctaTdmaState.totalEnergy_def, NetworkModel.IpctaTdmaState.outputPlan_def,
      divNet.tdmaTotalEnergy_perspToTdma_eq pB (fun _ _ ↦ one_ne_zero)
        (fun n ↦ lt_of_lt_of_le one_pos (hτB1 n)), hactB, hB.2]
  have hne : τA ≠ τB := fun h ↦ by
    have h0 := congr_fun h ⟨(0 : Fin 2), (0 : Fin 1)⟩
    change (2 : ℝ) = divCSum - 2 at h0; linarith
  have hst0 : st 0 = stA := ite_eq_left_iff.mpr fun h0 ↦ absurd (by decide : Even 0) h0
  refine ⟨divNet, st, hst.1, hst.2.1, hst.2.2.1, hst.2.2.2.1, hst.2.2.2.2.1,
    hst.2.2.2.2.2.1, hst.2.2.2.2.2.2, by norm_num [divEH],
    hst0 ▸ hA.1, alternating_step hstepAB hstepBA, ?_, ?_, ?_⟩
  · intro v
    have hp0 : (st 0).perspObj = 2 * divCSum := by
      rw [hst0, NetworkModel.IpctaTdmaState.perspObj_def]; exact hA.2
    rw [hp0]
    by_cases hv : Even v
    · have hv_eq : st v = stA := ite_eq_left_iff.mpr fun h ↦ absurd hv h
      rw [hv_eq, NetworkModel.IpctaTdmaState.perspObj_def]; exact ⟨hA.2, htotA⟩
    · have hv_eq : st v = stB := ite_eq_right_iff.mpr fun h ↦ absurd h hv
      rw [hv_eq, NetworkModel.IpctaTdmaState.perspObj_def]; exact ⟨hB.2, htotB⟩
  · have heq : (fun v ↦ (st v).plan.tMTCG) = fun v ↦ if Even v then τA else τB := by
      ext v i; dsimp only [st]; split_ifs <;> rfl
    rw [heq]; exact not_tendsto_alternating hne
  · have heq : (fun v ↦ (st v).plan.qHat) = fun v ↦ if Even v then τA else τB := by
      ext v i; dsimp only [st]; split_ifs <;> rfl
    rw [heq]; exact not_tendsto_alternating hne

/-! ### 4. Strict-Threshold and Unscaled-Output Counterexamples -/

private noncomputable def strictTau : ℝ := max 1 (2 / divEH.smooth 1)
private lemma strictTau_ge_one : 1 ≤ strictTau := le_max_left _ _
private lemma strictTau_pos : 0 < strictTau := lt_of_lt_of_le one_pos strictTau_ge_one

private lemma strictTau_eh_ge_two : 2 ≤ strictTau * divEH.smooth 1 := by
  have hs := divEH_smooth_one_pos
  calc (2 : ℝ) = (2 / divEH.smooth 1) * divEH.smooth 1 := (div_mul_cancel₀ 2 hs.ne').symm
    _ ≤ strictTau * divEH.smooth 1 := mul_le_mul_of_nonneg_right (le_max_right _ _) hs.le

private noncomputable abbrev strictNet : NetworkModel :=
  unitNet 1 Nat.zero_lt_one divEH 1 10 1 (strictTau + 10)
    one_pos (by norm_num) one_pos (by linarith [strictTau_pos])

/-- Counterexample showing that replacing the closed sensitivity threshold `nomaActiveEHSet`
by the strict threshold `nomaStrictEHSet` makes the next fixed-set NOMA subproblem completely
infeasible even starting from a feasible state in the convex regime `eh.b ≤ eh.P₀`. -/
theorem exists_alg1_strict_threshold_infeasible_counterexample :
    ∃ (net : NetworkModel) (q tMTCD : net.MTCG → ℝ) (tMTCG : Fin net.K → ℝ),
      0 < net.PC ∧ 0 < net.QC ∧
      (∀ k, net.c k ≤ 4) ∧ (∀ i, net.m i ≤ 4) ∧ (∀ n d, net.hCross n d ≠ 0) ∧
      net.HasNomaEnergyConservation ∧
      (∀ n q₀, 0 < q₀ →
        ∑ i : net.MTCG, ∑ j : Fin (net.m i), net.eh.output (net.gainCross n ⟨i, j⟩ * q₀) < q₀) ∧
      net.eh.b ≤ net.eh.P₀ ∧
      net.IsNomaFixedFeasible (nomaActiveEHSet net q) q tMTCD tMTCG ∧
      nomaStrictEHSet net q = (fun _ ↦ ∅) ∧
      ¬ ∃ (q' tMTCD' : net.MTCG → ℝ) (tMTCG' : Fin net.K → ℝ),
        net.IsNomaFixedFeasible (nomaStrictEHSet net q) q' tMTCD' tMTCG' := by
  have hst := unitNet_standing (K := 1) (hK := Nat.zero_lt_one) (eh := divEH)
    (Dval := 1) (Pval := 10) (Qval := 1) (Tval := strictTau + 10)
    (hD := one_pos) (hP := by norm_num) (hQ := one_pos) (hT := by linarith [strictTau_pos])
    (by norm_num [divEH])
  let q : strictNet.MTCG → ℝ := fun _ ↦ 1
  let tMTCD : strictNet.MTCG → ℝ := fun _ ↦ 1
  let tMTCG : Fin strictNet.K → ℝ := fun _ ↦ strictTau
  have hact : nomaActiveEHSet strictNet q = fun _ ↦ Finset.univ := by
    ext d k; rw [mem_nomaActiveEHSet_iff, unitNet_nomaReceivedRF]
    simp only [Finset.mem_univ, iff_true]; norm_num [q, divEH]
  have hstr : nomaStrictEHSet strictNet q = fun _ ↦ ∅ := by
    ext d k; rw [mem_nomaStrictEHSet_iff, unitNet_nomaReceivedRF]
    simp only [Finset.notMem_empty, iff_false]; norm_num [q, divEH]
  refine ⟨strictNet, q, tMTCD, tMTCG, hst.1, hst.2.1, hst.2.2.1, hst.2.2.2.1, hst.2.2.2.2.1,
    hst.2.2.2.2.2.1, hst.2.2.2.2.2.2, by norm_num [divEH], ?_, hstr, ?_⟩
  · rw [hact]
    exact unitNet_isNomaFixedFeasible_ones rfl (by norm_num) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
      (fun _ ↦ le_rfl) (fun _ ↦ strictTau_ge_one)
      (by rw [Fin.sum_univ_one]; exact strictTau_eh_ge_two)
      (by rw [Fin.sum_univ_one]; push_cast; linarith)
  · rintro ⟨q', tMTCD', tMTCG', hf⟩
    rw [hstr] at hf
    let m₀ : strictNet.MTCG := ⟨(0 : Fin 1), (0 : Fin 1)⟩
    let j₀ : Fin (strictNet.m m₀) := (0 : Fin 1)
    have heh := hf.2.1 m₀ j₀
    simp only [Finset.sum_empty] at heh
    have ht_pos : 0 < tMTCD' m₀ := hf.tMTCD_pos m₀
    have hp_nn := nomaMtcdOptPower_nonneg strictNet m₀ j₀ ht_pos
    rw [NetworkModel.nomaMtcdOptEnergy_def] at heh
    change tMTCD' m₀ * (strictNet.nomaMtcdOptPower m₀ j₀ (tMTCD' m₀) / 1 + 1) ≤ 0 at heh
    nlinarith

/-- Counterexample showing that replacing the closed sensitivity threshold `tdmaActiveEHSet`
by the strict threshold `tdmaStrictEHSet` makes the next perspective TDMA subproblem completely
infeasible even starting from a feasible state in the convex regime `eh.b ≤ eh.P₀`. -/
theorem exists_alg2_strict_threshold_infeasible_counterexample :
    ∃ (net : NetworkModel) (y : net.TdmaPerspPlan),
      0 < net.PC ∧ 0 < net.QC ∧
      (∀ k, net.c k ≤ 4) ∧ (∀ i, net.m i ≤ 4) ∧ (∀ n d, net.hCross n d ≠ 0) ∧
      net.HasNomaEnergyConservation ∧
      (∀ n q₀, 0 < q₀ →
        ∑ i : net.MTCG, ∑ j : Fin (net.m i), net.eh.output (net.gainCross n ⟨i, j⟩ * q₀) < q₀) ∧
      net.eh.b ≤ net.eh.P₀ ∧
      net.IsTdmaPerspFeasible (net.tdmaActiveEHSet y.qHat y.tMTCG) y ∧
      net.tdmaStrictEHSet y.qHat y.tMTCG = (fun _ ↦ ∅) ∧
      ¬ ∃ z : net.TdmaPerspPlan,
        net.IsTdmaPerspFeasible (net.tdmaStrictEHSet y.qHat y.tMTCG) z := by
  have hst := unitNet_standing (K := 1) (hK := Nat.zero_lt_one) (eh := divEH)
    (Dval := 1) (Pval := 10) (Qval := 1) (Tval := strictTau + 10)
    (hD := one_pos) (hP := by norm_num) (hQ := one_pos) (hT := by linarith [strictTau_pos])
    (by norm_num [divEH])
  let y : strictNet.TdmaPerspPlan :=
    { pHat := fun _ _ ↦ 1, qHat := fun _ ↦ 1 * strictTau,
      tMTCD := fun _ _ ↦ 1, tMTCG := fun _ ↦ strictTau }
  have hact : strictNet.tdmaActiveEHSet y.qHat y.tMTCG = fun _ ↦ Finset.univ := by
    ext d n; rw [NetworkModel.mem_tdmaActiveEHSet_iff, unitNet_gainCross]
    simp only [Finset.mem_univ, iff_true]
    change (1 : ℝ) * strictTau ≤ 1 * (1 * strictTau); linarith
  have hstr : strictNet.tdmaStrictEHSet y.qHat y.tMTCG = fun _ ↦ ∅ := by
    ext d n; rw [NetworkModel.mem_tdmaStrictEHSet_iff, unitNet_gainCross]
    simp only [Finset.notMem_empty, iff_false]; change ¬ (1 : ℝ) * strictTau < 1 * (1 * strictTau)
    linarith
  refine ⟨strictNet, y, hst.1, hst.2.1, hst.2.2.1, hst.2.2.2.1, hst.2.2.2.2.1,
    hst.2.2.2.2.2.1, hst.2.2.2.2.2.2, by norm_num [divEH], ?_, hstr, ?_⟩
  · rw [hact]
    exact unitNet_isTdmaPerspFeasible_scaled (by norm_num) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
      (fun _ ↦ le_rfl) (fun _ ↦ strictTau_ge_one)
      (by rw [Fin.sum_univ_one]; linarith [strictTau_eh_ge_two])
      (by rw [Fin.sum_univ_one]; push_cast; linarith)
  · rintro ⟨z, hz⟩
    rw [hstr] at hz
    let m₀ : strictNet.MTCG := ⟨(0 : Fin 1), (0 : Fin 1)⟩
    let j₀ : Fin (strictNet.m m₀) := (0 : Fin 1)
    have heh := hz.2.2.1 m₀ j₀
    simp only [Finset.sum_empty] at heh
    have ht_pos : 0 < z.tMTCD m₀ j₀ := hz.2.2.2.2.2.2.2.1 m₀ j₀
    have hp_nn : 0 ≤ z.pHat m₀ j₀ := (hz.2.2.2.2.2.1 m₀ j₀).1
    change z.pHat m₀ j₀ / 1 + z.tMTCD m₀ j₀ * 1 ≤ 0 at heh
    linarith

private noncomputable def unscaledTau : ℝ := max 4 (8 / divEH.smooth 2 + 1)
private lemma unscaledTau_ge_four : 4 ≤ unscaledTau := le_max_left _ _
private lemma unscaledTau_pos : 0 < unscaledTau := lt_of_lt_of_le (by norm_num) unscaledTau_ge_four

private lemma unscaledTau_eh_gt_eight : 8 < unscaledTau * divEH.smooth 2 := by
  have hs : 0 < divEH.smooth 2 := divEH.smooth_pos_of_pos two_pos
  have hgt : 8 / divEH.smooth 2 < unscaledTau :=
    lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
  calc (8 : ℝ) = (8 / divEH.smooth 2) * divEH.smooth 2 := (div_mul_cancel₀ 8 hs.ne').symm
    _ < unscaledTau * divEH.smooth 2 := mul_lt_mul_of_pos_right hgt hs

private noncomputable abbrev unscaledNet : NetworkModel :=
  unitNet 1 Nat.zero_lt_one divEH 4 1 10 (unscaledTau + 10)
    (by norm_num) one_pos (by norm_num) (by linarith [unscaledTau_pos])

/-- Counterexample in the convex regime `eh.b ≤ eh.P₀` showing that even at a global minimizer
`y` of `tdmaPerspObj` on `tdmaActiveEHSet` (where normalized `perspToTdma y` is globally TDMA
optimal), outputting unscaled `p = y.pHat` instead of `y.pHat / y.tMTCD` violates peak-power
feasibility `p ≤ Pmax`. -/
theorem exists_alg2_unscaled_power_infeasible_counterexample :
    ∃ (net : NetworkModel) (y : net.TdmaPerspPlan),
      0 < net.PC ∧ 0 < net.QC ∧
      (∀ k, net.c k ≤ 4) ∧ (∀ i, net.m i ≤ 4) ∧ (∀ n d, net.hCross n d ≠ 0) ∧
      net.HasNomaEnergyConservation ∧
      (∀ n q₀, 0 < q₀ →
        ∑ i : net.MTCG, ∑ j : Fin (net.m i), net.eh.output (net.gainCross n ⟨i, j⟩ * q₀) < q₀) ∧
      net.eh.b ≤ net.eh.P₀ ∧
      net.IsTdmaPerspFeasible (net.tdmaActiveEHSet y.qHat y.tMTCG) y ∧
      (∀ z, net.IsTdmaPerspFeasible (net.tdmaActiveEHSet y.qHat y.tMTCG) z →
        net.tdmaPerspObj (net.tdmaActiveEHSet y.qHat y.tMTCG) y ≤
          net.tdmaPerspObj (net.tdmaActiveEHSet y.qHat y.tMTCG) z) ∧
      net.IsTdmaOptimal (NetworkModel.perspToTdma y) ∧
      net.IsTdmaFeasible (NetworkModel.perspToTdma y) ∧
      ¬ net.IsTdmaFeasible
        { p := y.pHat
          q := fun i ↦ y.qHat i / y.tMTCG i
          tMTCD := y.tMTCD
          tMTCG := y.tMTCG } := by
  have hst := unitNet_standing (K := 1) (hK := Nat.zero_lt_one) (eh := divEH)
    (Dval := 4) (Pval := 1) (Qval := 10) (Tval := unscaledTau + 10)
    (hD := by norm_num) (hP := one_pos) (hQ := by norm_num) (hT := by linarith [unscaledTau_pos])
    (by norm_num [divEH])
  let y₀ : unscaledNet.TdmaPerspPlan :=
    { pHat := fun _ _ ↦ 4, qHat := fun _ ↦ 2 * unscaledTau,
      tMTCD := fun _ _ ↦ 4, tMTCG := fun _ ↦ unscaledTau }
  have hy₀_feas : unscaledNet.IsTdmaPerspFeasible (fun _ ↦ Finset.univ) y₀ :=
    unitNet_isTdmaPerspFeasible_scaled le_rfl (fun _ ↦ by norm_num)
      (fun _ ↦ by norm_num [divEH]) (fun _ ↦ by norm_num) (fun _ ↦ unscaledTau_ge_four)
      (by rw [Fin.sum_univ_one]; linarith [unscaledTau_eh_gt_eight])
      (by rw [Fin.sum_univ_one]; push_cast; linarith)
  obtain ⟨xStar, hxStar⟩ := unscaledNet.exists_isTdmaOptimal_of_feasible
    ⟨NetworkModel.perspToTdma y₀, hy₀_feas.toTdmaFeasible⟩
  let yStar : unscaledNet.TdmaPerspPlan := NetworkModel.tdmaToPersp xStar
  have hyStar_feas : unscaledNet.IsTdmaPerspFeasible
      (unscaledNet.tdmaActiveEHSet yStar.qHat yStar.tMTCG) yStar := hxStar.1.toTdmaPerspFeasible
  have hyStar_min : ∀ z, unscaledNet.IsTdmaPerspFeasible
      (unscaledNet.tdmaActiveEHSet yStar.qHat yStar.tMTCG) z →
      unscaledNet.tdmaPerspObj (unscaledNet.tdmaActiveEHSet yStar.qHat yStar.tMTCG) yStar ≤
        unscaledNet.tdmaPerspObj (unscaledNet.tdmaActiveEHSet yStar.qHat yStar.tMTCG) z :=
    hxStar.toTdmaPersp_isMinOn
  have hback : NetworkModel.perspToTdma yStar = xStar :=
    NetworkModel.perspToTdma_tdmaToPersp
      (fun i j ↦ (hxStar.1.tMTCD_pos i j).ne') (fun i ↦ (hxStar.1.tMTCG_pos i).ne')
  refine ⟨unscaledNet, yStar, hst.1, hst.2.1, hst.2.2.1, hst.2.2.2.1, hst.2.2.2.2.1,
    hst.2.2.2.2.2.1, hst.2.2.2.2.2.2, by norm_num [divEH],
    hyStar_feas, hyStar_min, hback.symm ▸ hxStar, hyStar_feas.toTdmaFeasible, ?_⟩
  intro hunscaled
  let m₀ : unscaledNet.MTCG := ⟨(0 : Fin 1), (0 : Fin 1)⟩
  let j₀ : Fin (unscaledNet.m m₀) := (0 : Fin 1)
  have hp_le_one : yStar.pHat m₀ j₀ ≤ 1 := (hunscaled.2.2.2.2.1 m₀ j₀).2
  have hrate := hyStar_feas.1 m₀ j₀
  have ht_pos : 0 < yStar.tMTCD m₀ j₀ := hyStar_feas.2.2.2.2.2.2.2.1 m₀ j₀
  have hp_nn : 0 ≤ yStar.pHat m₀ j₀ := (hyStar_feas.2.2.2.2.2.1 m₀ j₀).1
  rw [unitNet_gainMTCD] at hrate
  change (4 : ℝ) ≤ 1 * yStar.tMTCD m₀ j₀ *
    Real.logb 2 (1 + 1 * yStar.pHat m₀ j₀ / (1 * yStar.tMTCD m₀ j₀)) at hrate
  rw [one_mul, one_mul, Real.logb] at hrate
  let u := yStar.pHat m₀ j₀ / yStar.tMTCD m₀ j₀
  have hlog_le_u : Real.log (1 + u) ≤ u := by
    rw [Real.log_le_iff_le_exp (by linarith [div_nonneg hp_nn ht_pos.le])]
    linarith [Real.add_one_le_exp u]
  have hl2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hrate_ub : yStar.tMTCD m₀ j₀ * (Real.log (1 + u) / Real.log 2) ≤
      yStar.pHat m₀ j₀ / Real.log 2 := by
    calc yStar.tMTCD m₀ j₀ * (Real.log (1 + u) / Real.log 2)
        ≤ yStar.tMTCD m₀ j₀ * (u / Real.log 2) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlog_le_u hl2_pos.le) ht_pos.le
      _ = (yStar.tMTCD m₀ j₀ * u) / Real.log 2 := (mul_div_assoc ..).symm
      _ = yStar.pHat m₀ j₀ / Real.log 2 := by dsimp [u]; rw [mul_div_cancel₀ _ ht_pos.ne']
  have h4log2_le : 4 * Real.log 2 ≤ yStar.pHat m₀ j₀ :=
    (le_div_iff₀ hl2_pos).mp (hrate.trans hrate_ub)
  have hexp1_le_3 : Real.exp 1 ≤ 3 := by
    have hb := Real.exp_bound (x := (1 : ℝ)) (n := 1) (by norm_num) (by norm_num)
    simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
      pow_one, Nat.factorial_one, abs_one] at hb
    linarith [(abs_le.mp hb).2]
  have h1_lt_4log2 : 1 < 4 * Real.log 2 := by
    have hlt : Real.exp 1 < (2 : ℝ) ^ (4 : ℕ) := by norm_num; linarith
    have hlog_lt := Real.log_lt_log (Real.exp_pos 1) hlt
    rwa [Real.log_exp, Real.log_pow, Nat.cast_ofNat] at hlog_lt
  linarith

end Papers.arxiv_1711_10776
