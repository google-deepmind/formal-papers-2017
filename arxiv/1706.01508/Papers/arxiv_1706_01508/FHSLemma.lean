module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Glencora Borradaile, Morgan Shirley,
   "Time-dependent shortest paths in bounded treewidth graphs", arXiv:1706.01508,
   https://arxiv.org/abs/1706.01508. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1706_01508.FHSBounds

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Foschini–Hershberger–Suri Lemma 4.2 (`lem:k_times_more`) and Counterexamples

This module establishes Lemma 4.2 of Foschini, Hershberger, and Suri (2014) as cited in
Borradaile and Shirley (`arXiv:1706.01508`, Section 3, `main.tex:178-180`):

1. **Explicit and 2-parallel piece bounds** (`lem_k_times_more_explicit`,
   `lem_k_times_more_twoParallel`): combining the monotone breakpoint-crossing threshold partition
   with repeated-squaring walk minimization, used in the separator induction of `thm:bounds`.
2. **Sharp topology-sensitive piece bound** (`lem_k_times_more_repaired`): if every
   monotone-affine edge assignment on `G.graph` has at most `M` linear pieces, then
   `(G.endToEndArrival s d).pieceCount ≤ (G.totalEdgeBreakpoints + 1) * M`.
3. **Counterexamples to the literal breakpoint phrasing** (`lem_k_times_more_counterexample_edge`
   and `lem_k_times_more_counterexample_triangle`): showing `b^G ≤ K * b^{G'}` fails both on
   `K_2` (`b^G = 1`, `b^{G'} = 0`) and on `K_3` (`b^G ≥ 18 > 16 * 1 ≥ G.totalPieces * b^{G'}`).

## Main definitions

* `Papers.arxiv_1706_01508.AffineAssignment`, `Papers.arxiv_1706_01508.walkAffine`,
  `Papers.arxiv_1706_01508.endToEndAffine`, `Papers.arxiv_1706_01508.pieceCountAffine`.

## Main results

* `Papers.arxiv_1706_01508.lem_k_times_more_explicit`,
  `Papers.arxiv_1706_01508.lem_k_times_more_twoParallel`,
  `Papers.arxiv_1706_01508.lem_k_times_more_repaired`.
* `Papers.arxiv_1706_01508.lem_k_times_more_counterexample_edge`,
  `Papers.arxiv_1706_01508.lem_k_times_more_counterexample_triangle`.
-/

public section

namespace Papers.arxiv_1706_01508

open scoped ENNReal NNReal

/-- Unified partition-and-linearize piece bound: if `U` is a finite set of positive thresholds such
that on every open interval `(u, v)` or ray `(u, ∞)` disjoint from `U` there is a `MonotonePL`
matrix `E` with entry piece count `≤ P₀` matching `G.arrival` at `τ_u(t)`, then
`(G.endToEndArrival s d).pieceCount ≤ (U.card + 1) * ((2 * n ^ 2) ^ Nat.clog 2 n * P₀)`. -/
private theorem pieceCount_endToEndArrival_le_of_threshold_monotonePL
    {V : Type*} [Fintype V] (G : TDGraph V) (hPL : G.IsPLEdges) (s d : V)
    (U : Finset ℝ) (hU_pos : ∀ x ∈ U, 0 < x) {P₀ : ℕ} (hP₀ : 1 ≤ P₀)
    (hlocal : ∀ (P : ℝ → Prop), (∃ t, P t) → (∀ t, P t → 0 < t) →
      (∀ x ∈ U, (∀ t, P t → t < x) ∨ (∀ t, P t → x < t)) →
      ∃ E : V → V → MonotonePL, (∀ u v : V, (E u v).pieceCount ≤ P₀) ∧
        (∀ u v : V, (G.endToEndArrival s u).IsFinite → ∀ t : ℝ, P t →
          (E u v).evalENN ((G.endToEndArrival s u).toRealFun t) =
            G.arrival u v (G.endToEndArrival s u (ENNReal.ofReal t))) ∧
        (∀ u v : V, ¬ (G.endToEndArrival s u).IsFinite → E u v = MonotonePL.infty)) :
    (G.endToEndArrival s d).pieceCount ≤
      (U.card + 1) * ((2 * Fintype.card V ^ 2) ^ Nat.clog 2 (Fintype.card V) * P₀) := by
  classical
  set k := Nat.clog 2 (Fintype.card V)
  set M_pc := (2 * Fintype.card V ^ 2) ^ k * P₀
  have hM_pos : 1 ≤ M_pc := by
    have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨s⟩
    exact Nat.mul_pos (Nat.one_le_pow k _ (by nlinarith)) hP₀
  rcases ArrivalFn.isPiecewiseLinear_iff.mp (G.isPiecewiseLinear_endToEndArrival hPL s d) with
    hinf | ⟨hd_fin, hd_pl⟩
  · rw [hinf, ArrivalFn.pieceCount_eq, ArrivalFn.breakpointCount_infty]
    nlinarith
  · have hIoo : ∀ u v : ℝ, 0 ≤ u → u < v → (∀ x ∈ U, ¬ (u < x ∧ x < v)) →
        ({t : ℝ | u < t ∧ t < v ∧ IsBreakpoint (G.endToEndArrival s d).toRealFun t}).Finite ∧
        ({t : ℝ | u < t ∧ t < v ∧ IsBreakpoint (G.endToEndArrival s d).toRealFun t}).ncard ≤
          M_pc - 1 := by
      intro u v hu huv hdisj
      have hfin_set :
          ({t : ℝ | u < t ∧ t < v ∧ IsBreakpoint (G.endToEndArrival s d).toRealFun t}).Finite :=
        hd_pl.finite_breakpoints.subset fun _ ht ↦ ht.2.2
      refine ⟨hfin_set, ?_⟩
      obtain ⟨E, hE_pc, hE_match, hE_unr⟩ := hlocal (fun t ↦ u < t ∧ t < v)
        ⟨(u + v) / 2, by linarith, by linarith⟩
        (fun t ht ↦ by linarith [ht.1])
        (fun x hx ↦ by
          rcases le_or_gt x u with hxu | hxu
          · exact Or.inr fun t ht ↦ lt_of_le_of_lt hxu ht.1
          · have hvx : v ≤ x := by by_contra hlt; push Not at hlt; exact hdisj x hx ⟨hxu, hlt⟩
            exact Or.inl fun t ht ↦ lt_of_lt_of_le ht.2 hvx)
      have heq_on := endToEndArrival_eq_walkMinPowPL_on G s E (fun t ↦ u < t ∧ t < v)
        (fun t ht ↦ by linarith [ht.1]) hE_match hE_unr hPL d
      cases hfn : (walkMinPowPL E k s d).fn with
      | none =>
        exfalso
        have hm := heq_on ((u + v) / 2) ⟨by linarith, by linarith⟩
        rw [MonotonePL.evalENN_of_none hfn] at hm
        exact hd_fin.apply_ofReal_ne_top (by linarith) hm.symm
      | some ff =>
        have hff_eq : ∀ t : ℝ, u < t → t < v → (G.endToEndArrival s d).toRealFun t = ff t := by
          intro t hut htv
          have hm := heq_on t ⟨hut, htv⟩
          rw [MonotonePL.evalENN_of_some hfn] at hm
          have hnn := ((walkMinPowPL E k s d).valid ff hfn).2.1 t (by linarith)
          rw [ArrivalFn.toRealFun_apply, ← hm, ENNReal.toReal_ofReal hnn]
        have hsub : {t : ℝ | u < t ∧ t < v ∧ IsBreakpoint (G.endToEndArrival s d).toRealFun t} ⊆
            {t : ℝ | IsBreakpoint ff t} := by
          intro t ⟨hut, htv, hbp⟩
          exact (isBreakpoint_congr_of_eventuallyEq (δ := min (t - u) (v - t))
            (lt_min (by linarith) (by linarith))
            fun x hx1 hx2 ↦ hff_eq x (by linarith [min_le_left (t - u) (v - t)])
              (by linarith [min_le_right (t - u) (v - t)])).mp hbp
        have hff_fin : ({t : ℝ | IsBreakpoint ff t}).Finite :=
          ((walkMinPowPL E k s d).valid ff hfn).2.2.finite_breakpoints
        have hpc := pieceCount_walkMinPowPL_le E hP₀ hE_pc k s d
        rw [MonotonePL.pieceCount_eq, MonotonePL.breakpointCount_of_some hfn] at hpc
        exact (Set.ncard_le_ncard hsub hff_fin).trans (by omega)
    have hIoi : ∀ u : ℝ, 0 ≤ u → (∀ x ∈ U, ¬ u < x) →
        ({t : ℝ | u < t ∧ IsBreakpoint (G.endToEndArrival s d).toRealFun t}).Finite ∧
        ({t : ℝ | u < t ∧ IsBreakpoint (G.endToEndArrival s d).toRealFun t}).ncard ≤
          M_pc - 1 := by
      intro u hu hdisj
      have hfin_set :
          ({t : ℝ | u < t ∧ IsBreakpoint (G.endToEndArrival s d).toRealFun t}).Finite :=
        hd_pl.finite_breakpoints.subset fun _ ht ↦ ht.2
      refine ⟨hfin_set, ?_⟩
      obtain ⟨E, hE_pc, hE_match, hE_unr⟩ := hlocal (fun t ↦ u < t)
        ⟨u + 1, by linarith⟩
        (fun t ht ↦ by linarith)
        (fun x hx ↦ Or.inr fun t ht ↦ lt_of_le_of_lt (le_of_not_gt (hdisj x hx)) ht)
      have heq_on := endToEndArrival_eq_walkMinPowPL_on G s E (fun t ↦ u < t)
        (fun t ht ↦ by linarith) hE_match hE_unr hPL d
      cases hfn : (walkMinPowPL E k s d).fn with
      | none =>
        exfalso
        have hm := heq_on (u + 1) (by linarith)
        rw [MonotonePL.evalENN_of_none hfn] at hm
        exact hd_fin.apply_ofReal_ne_top (by linarith) hm.symm
      | some ff =>
        have hff_eq : ∀ t : ℝ, u < t → (G.endToEndArrival s d).toRealFun t = ff t := by
          intro t hut
          have hm := heq_on t hut
          rw [MonotonePL.evalENN_of_some hfn] at hm
          have hnn := ((walkMinPowPL E k s d).valid ff hfn).2.1 t (by linarith)
          rw [ArrivalFn.toRealFun_apply, ← hm, ENNReal.toReal_ofReal hnn]
        have hsub : {t : ℝ | u < t ∧ IsBreakpoint (G.endToEndArrival s d).toRealFun t} ⊆
            {t : ℝ | IsBreakpoint ff t} := by
          intro t ⟨hut, hbp⟩
          exact (isBreakpoint_congr_of_eventuallyEq (δ := t - u) (by linarith)
            fun x hx1 _ ↦ hff_eq x (by linarith)).mp hbp
        have hff_fin : ({t : ℝ | IsBreakpoint ff t}).Finite :=
          ((walkMinPowPL E k s d).valid ff hfn).2.2.finite_breakpoints
        have hpc := pieceCount_walkMinPowPL_le E hP₀ hE_pc k s d
        rw [MonotonePL.pieceCount_eq, MonotonePL.breakpointCount_of_some hfn] at hpc
        exact (Set.ncard_le_ncard hsub hff_fin).trans (by omega)
    have hpart := ncard_le_of_partition_Ioi U hU_pos
      (IsBreakpoint (G.endToEndArrival s d).toRealFun) (fun _ hbp ↦ hbp.pos) hIoo hIoi
    rw [ArrivalFn.pieceCount_eq, ArrivalFn.breakpointCount_eq_ncard,
      ArrivalFn.breakpointSet_of_isFinite hd_fin]
    have h1 := hpart.2
    zify [hM_pos] at h1 ⊢
    nlinarith

/-- **Explicit Lemma 4.2 + Theorem 4.4 bound** (`lem:k_times_more`, `main.tex:178-180`):
for any `n`-vertex graph with piecewise-linear edges, every end-to-end arrival function has at
most `(totalEdgeBreakpoints + 1) * (2 * (2 * n ^ 2) ^ Nat.clog 2 n)` pieces. -/
theorem lem_k_times_more_explicit {V : Type*} [Fintype V] (G : TDGraph V)
    (hPL : G.IsPLEdges) (s d : V) :
    (G.endToEndArrival s d).pieceCount ≤
      (G.totalEdgeBreakpoints + 1) *
        (2 * (2 * Fintype.card V ^ 2) ^ Nat.clog 2 (Fintype.card V)) := by
  classical
  have hthresh : ∀ p : V × V, ∃ U : Finset ℝ,
      (∀ x ∈ U, 0 < x) ∧ U.card ≤ (G.arrival p.1 p.2).breakpointCount ∧
      (∀ (P : ℝ → Prop), (∃ t, P t) → (∀ t, P t → 0 < t) →
        (∀ x ∈ U, (∀ t, P t → t < x) ∨ (∀ t, P t → x < t)) →
        (G.endToEndArrival s p.1).IsFinite →
        ∃ M : MonotonePL, M.pieceCount ≤ 2 ∧
          ∀ t : ℝ, P t → M.evalENN ((G.endToEndArrival s p.1).toRealFun t) =
            G.arrival p.1 p.2 (G.endToEndArrival s p.1 (ENNReal.ofReal t))) := by
    intro ⟨u, v⟩
    by_cases hu_fin : (G.endToEndArrival s u).IsFinite
    · obtain ⟨U, hU_pos, hU_card, hU_aff⟩ := exists_threshold_finset_for_fn
        (ArrivalFn.monotoneOn_toRealFun hu_fin)
        (fun t ht ↦ ht.trans (ArrivalFn.le_toRealFun hu_fin ht))
        (G.arrival u v) (hPL.apply u v)
      refine ⟨U, hU_pos, hU_card, fun P hPne hPpos hPdisj _ ↦ ?_⟩
      rcases hU_aff P hPne hPpos hPdisj with
        hinf | ⟨hfin, c, d', hc, hcd⟩
      · refine ⟨MonotonePL.infty, ?_, fun t _ ↦ ?_⟩
        · rw [MonotonePL.pieceCount_infty]; omega
        · rw [MonotonePL.evalENN_infty, hinf, ArrivalFn.infty_apply]
      · refine ⟨MonotonePL.ofAffineClamped c d' hc,
          MonotonePL.pieceCount_ofAffineClamped_le c d' hc, fun t hPt ↦ ?_⟩
        have hτ_nn : 0 ≤ (G.endToEndArrival s u).toRealFun t :=
          (le_of_lt (hPpos t hPt)).trans (ArrivalFn.le_toRealFun hu_fin (le_of_lt (hPpos t hPt)))
        have hval_nn : 0 ≤ c * (G.endToEndArrival s u).toRealFun t + d' := by
          rw [← hcd t hPt]
          exact hτ_nn.trans (ArrivalFn.le_toRealFun hfin hτ_nn)
        rw [MonotonePL.evalENN_ofAffineClamped_of_nonneg c d' hc hval_nn,
          ← hcd t hPt, ArrivalFn.ofReal_toRealFun hfin hτ_nn,
          ArrivalFn.ofReal_toRealFun hu_fin (le_of_lt (hPpos t hPt))]
    · exact ⟨∅, fun _ h ↦ (Finset.notMem_empty _ h).elim, Nat.zero_le _,
        fun _ _ _ _ hfin ↦ (hu_fin hfin).elim⟩
  choose U hU_pos hU_card hU_aff using hthresh
  let U_all : Finset ℝ := Finset.univ.biUnion U
  have hU_all_pos : ∀ x ∈ U_all, 0 < x := by
    intro x hx; obtain ⟨p, _, hxp⟩ := Finset.mem_biUnion.mp hx; exact hU_pos p x hxp
  have hU_all_card : U_all.card ≤ G.totalEdgeBreakpoints := by
    rw [TDGraph.totalEdgeBreakpoints_eq]
    calc
      U_all.card ≤ ∑ p : V × V, (U p).card := Finset.card_biUnion_le
      _ ≤ ∑ p : V × V, (G.arrival p.1 p.2).breakpointCount :=
        Finset.sum_le_sum fun p _ ↦ hU_card p
      _ = ∑ u : V, ∑ v : V, (G.arrival u v).breakpointCount :=
        Fintype.sum_prod_type' (fun u v ↦ (G.arrival u v).breakpointCount)
  have hbound := pieceCount_endToEndArrival_le_of_threshold_monotonePL G hPL s d U_all hU_all_pos
    (P₀ := 2) (by omega) (fun P hPne hPpos hPdisj ↦ by
      have hex : ∀ u v : V, ∃ M : MonotonePL, M.pieceCount ≤ 2 ∧
          ((G.endToEndArrival s u).IsFinite → ∀ t : ℝ, P t →
            M.evalENN ((G.endToEndArrival s u).toRealFun t) =
              G.arrival u v (G.endToEndArrival s u (ENNReal.ofReal t))) ∧
          (¬ (G.endToEndArrival s u).IsFinite → M = MonotonePL.infty) := by
        intro u v
        by_cases hu_fin : (G.endToEndArrival s u).IsFinite
        · obtain ⟨M, hMpc, hMeq⟩ := hU_aff (u, v) P hPne hPpos
            (fun x hx ↦ hPdisj x (Finset.mem_biUnion.mpr ⟨(u, v), Finset.mem_univ _, hx⟩)) hu_fin
          exact ⟨M, hMpc, fun _ ↦ hMeq, fun h ↦ (h hu_fin).elim⟩
        · exact ⟨MonotonePL.infty,
            by rw [MonotonePL.pieceCount_infty]; omega,
            fun h ↦ (hu_fin h).elim, fun _ ↦ rfl⟩
      choose E hE_pc hE_match hE_unr using hex
      exact ⟨E, hE_pc, hE_match, hE_unr⟩)
  calc
    (G.endToEndArrival s d).pieceCount
        ≤ (U_all.card + 1) * ((2 * Fintype.card V ^ 2) ^ Nat.clog 2 (Fintype.card V) * 2) := hbound
    _ = (U_all.card + 1) * (2 * (2 * Fintype.card V ^ 2) ^ Nat.clog 2 (Fintype.card V)) := by ring
    _ ≤ (G.totalEdgeBreakpoints + 1) *
          (2 * (2 * Fintype.card V ^ 2) ^ Nat.clog 2 (Fintype.card V)) :=
        Nat.mul_le_mul_right _ (Nat.add_le_add_right hU_all_card 1)

/-- **2-parallel Lemma 4.2 + Theorem 4.4 bound** (used in the separator induction of
`thm:bounds`): if each edge arrival function of `G` is the minimum `A₁ u v ⊓ A₂ u v` of two
piecewise-linear arrival functions, then `(G.endToEndArrival s d).pieceCount` is bounded by
`(B₁ + B₂ + 1) * (6 * (2 * n ^ 2) ^ Nat.clog 2 n)`. -/
theorem lem_k_times_more_twoParallel {V : Type*} [Fintype V] (G : TDGraph V)
    (A₁ A₂ : V → V → ArrivalFn)
    (hPL₁ : ∀ u v, (A₁ u v).IsPiecewiseLinear)
    (hPL₂ : ∀ u v, (A₂ u v).IsPiecewiseLinear)
    (hG : ∀ u v, G.arrival u v = (A₁ u v).pointMin (A₂ u v))
    (s d : V) :
    (G.endToEndArrival s d).pieceCount ≤
      ((∑ u : V, ∑ v : V, (A₁ u v).breakpointCount) +
       (∑ u : V, ∑ v : V, (A₂ u v).breakpointCount) + 1) *
        (6 * (2 * Fintype.card V ^ 2) ^ Nat.clog 2 (Fintype.card V)) := by
  classical
  have hPL : G.IsPLEdges := TDGraph.isPLEdges_iff.mpr fun u v ↦ by
    rw [hG u v]; exact (hPL₁ u v).pointMin (hPL₂ u v)
  have hthresh : ∀ (A : V → V → ArrivalFn) (_hA : ∀ u v, (A u v).IsPiecewiseLinear) (p : V × V),
      ∃ U : Finset ℝ, (∀ x ∈ U, 0 < x) ∧ U.card ≤ (A p.1 p.2).breakpointCount ∧
      (∀ (P : ℝ → Prop), (∃ t, P t) → (∀ t, P t → 0 < t) →
        (∀ x ∈ U, (∀ t, P t → t < x) ∨ (∀ t, P t → x < t)) →
        (G.endToEndArrival s p.1).IsFinite →
        ∃ M : MonotonePL, M.pieceCount ≤ 2 ∧
          ∀ t : ℝ, P t → M.evalENN ((G.endToEndArrival s p.1).toRealFun t) =
            A p.1 p.2 (G.endToEndArrival s p.1 (ENNReal.ofReal t))) := by
    intro A hA ⟨u, v⟩
    by_cases hu_fin : (G.endToEndArrival s u).IsFinite
    · obtain ⟨U, hU_pos, hU_card, hU_aff⟩ := exists_threshold_finset_for_fn
        (ArrivalFn.monotoneOn_toRealFun hu_fin)
        (fun t ht ↦ ht.trans (ArrivalFn.le_toRealFun hu_fin ht))
        (A u v) (hA u v)
      refine ⟨U, hU_pos, hU_card, fun P hPne hPpos hPdisj _ ↦ ?_⟩
      rcases hU_aff P hPne hPpos hPdisj with
        hinf | ⟨hfin, c, d', hc, hcd⟩
      · refine ⟨MonotonePL.infty, ?_, fun t _ ↦ ?_⟩
        · rw [MonotonePL.pieceCount_infty]; omega
        · rw [MonotonePL.evalENN_infty, hinf, ArrivalFn.infty_apply]
      · refine ⟨MonotonePL.ofAffineClamped c d' hc,
          MonotonePL.pieceCount_ofAffineClamped_le c d' hc, fun t hPt ↦ ?_⟩
        have hτ_nn : 0 ≤ (G.endToEndArrival s u).toRealFun t :=
          (le_of_lt (hPpos t hPt)).trans (ArrivalFn.le_toRealFun hu_fin (le_of_lt (hPpos t hPt)))
        have hval_nn : 0 ≤ c * (G.endToEndArrival s u).toRealFun t + d' := by
          rw [← hcd t hPt]
          exact hτ_nn.trans (ArrivalFn.le_toRealFun hfin hτ_nn)
        rw [MonotonePL.evalENN_ofAffineClamped_of_nonneg c d' hc hval_nn,
          ← hcd t hPt, ArrivalFn.ofReal_toRealFun hfin hτ_nn,
          ArrivalFn.ofReal_toRealFun hu_fin (le_of_lt (hPpos t hPt))]
    · exact ⟨∅, fun _ h ↦ (Finset.notMem_empty _ h).elim, Nat.zero_le _,
        fun _ _ _ _ hfin ↦ (hu_fin hfin).elim⟩
  choose U₁ hU₁_pos hU₁_card hU₁_aff using hthresh A₁ hPL₁
  choose U₂ hU₂_pos hU₂_card hU₂_aff using hthresh A₂ hPL₂
  let U_all : Finset ℝ := Finset.univ.biUnion U₁ ∪ Finset.univ.biUnion U₂
  have hU_all_pos : ∀ x ∈ U_all, 0 < x := by
    intro x hx
    rcases Finset.mem_union.mp hx with h1 | h2
    · obtain ⟨p, _, hxp⟩ := Finset.mem_biUnion.mp h1; exact hU₁_pos p x hxp
    · obtain ⟨p, _, hxp⟩ := Finset.mem_biUnion.mp h2; exact hU₂_pos p x hxp
  have hU_all_card : U_all.card ≤
      (∑ u : V, ∑ v : V, (A₁ u v).breakpointCount) +
      (∑ u : V, ∑ v : V, (A₂ u v).breakpointCount) := by
    calc
      U_all.card ≤ (Finset.univ.biUnion U₁).card + (Finset.univ.biUnion U₂).card :=
        Finset.card_union_le _ _
      _ ≤ (∑ p : V × V, (U₁ p).card) + (∑ p : V × V, (U₂ p).card) :=
        Nat.add_le_add Finset.card_biUnion_le Finset.card_biUnion_le
      _ ≤ (∑ p : V × V, (A₁ p.1 p.2).breakpointCount) +
            (∑ p : V × V, (A₂ p.1 p.2).breakpointCount) :=
        Nat.add_le_add (Finset.sum_le_sum fun p _ ↦ hU₁_card p)
          (Finset.sum_le_sum fun p _ ↦ hU₂_card p)
      _ = (∑ u : V, ∑ v : V, (A₁ u v).breakpointCount) +
            (∑ u : V, ∑ v : V, (A₂ u v).breakpointCount) := by
        rw [Fintype.sum_prod_type' (fun u v ↦ (A₁ u v).breakpointCount),
          Fintype.sum_prod_type' (fun u v ↦ (A₂ u v).breakpointCount)]
  have hbound := pieceCount_endToEndArrival_le_of_threshold_monotonePL G hPL s d U_all hU_all_pos
    (P₀ := 6) (by omega) (fun P hPne hPpos hPdisj ↦ by
      have hex : ∀ u v : V, ∃ M : MonotonePL, M.pieceCount ≤ 6 ∧
          ((G.endToEndArrival s u).IsFinite → ∀ t : ℝ, P t →
            M.evalENN ((G.endToEndArrival s u).toRealFun t) =
              G.arrival u v (G.endToEndArrival s u (ENNReal.ofReal t))) ∧
          (¬ (G.endToEndArrival s u).IsFinite → M = MonotonePL.infty) := by
        intro u v
        by_cases hu_fin : (G.endToEndArrival s u).IsFinite
        · obtain ⟨M₁, hM₁_pc, hM₁_eq⟩ := hU₁_aff (u, v) P hPne hPpos
            (fun x hx ↦ hPdisj x (Finset.mem_union_left _
              (Finset.mem_biUnion.mpr ⟨(u, v), Finset.mem_univ _, hx⟩))) hu_fin
          obtain ⟨M₂, hM₂_pc, hM₂_eq⟩ := hU₂_aff (u, v) P hPne hPpos
            (fun x hx ↦ hPdisj x (Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨(u, v), Finset.mem_univ _, hx⟩))) hu_fin
          refine ⟨M₁.pointMin M₂, MonotonePL.pieceCount_pointMin_le_six hM₁_pc hM₂_pc,
            fun _ t hPt ↦ ?_, fun h ↦ (h hu_fin).elim⟩
          rw [MonotonePL.evalENN_pointMin, hM₁_eq t hPt, hM₂_eq t hPt, hG u v,
            ArrivalFn.pointMin_apply]
        · exact ⟨MonotonePL.infty,
            by rw [MonotonePL.pieceCount_infty]; omega,
            fun h ↦ (hu_fin h).elim, fun _ ↦ rfl⟩
      choose E hE_pc hE_match hE_unr using hex
      exact ⟨E, hE_pc, hE_match, hE_unr⟩)
  calc
    (G.endToEndArrival s d).pieceCount
        ≤ (U_all.card + 1) * ((2 * Fintype.card V ^ 2) ^ Nat.clog 2 (Fintype.card V) * 6) := hbound
    _ = (U_all.card + 1) * (6 * (2 * Fintype.card V ^ 2) ^ Nat.clog 2 (Fintype.card V)) := by ring
    _ ≤ ((∑ u : V, ∑ v : V, (A₁ u v).breakpointCount) +
         (∑ u : V, ∑ v : V, (A₂ u v).breakpointCount) + 1) *
          (6 * (2 * Fintype.card V ^ 2) ^ Nat.clog 2 (Fintype.card V)) :=
        Nat.mul_le_mul_right _ (Nat.add_le_add_right hU_all_card 1)

/-! ### Sharp Topology-Sensitive Repaired Lemma 4.2 (`lem_k_times_more_repaired`) -/

/-- A monotone-affine edge assignment on a simple graph `G`: each directed edge `(u, v)` is
assigned either `none` (`∞`) or `some (c, d)` representing `t ↦ c * t + d` with `0 ≤ c`. -/
@[ext]
structure AffineAssignment {V : Type*} (G : SimpleGraph V) where
  /-- Affine parameters `(slope, intercept)` on each directed edge, or `none` for `∞`. -/
  edge : V → V → Option (ℝ × ℝ)
  /-- FIFO monotonicity: every finite edge has nonnegative slope. -/
  slope_nonneg : ∀ u v c d, edge u v = some (c, d) → 0 ≤ c

/-- Composition of monotone-affine edge functions along a walk (`none` if any edge is `none`). -/
def walkAffine {V : Type*} {G : SimpleGraph V} (E : AffineAssignment G) :
    ∀ {u v : V}, G.Walk u v → Option (ℝ → ℝ)
  | _, _, .nil => some _root_.id
  | u, _, .cons (v := b) _ q =>
      match E.edge u b, walkAffine E q with
      | some (c, d), some g => some fun t ↦ g (c * t + d)
      | _, _ => none

/-- Every finite `walkAffine` is globally affine `a * t + b` with `0 ≤ a`. -/
theorem exists_affine_walkAffine {V : Type*} {G : SimpleGraph V} (E : AffineAssignment G) :
    ∀ {u v : V} (p : G.Walk u v) (g : ℝ → ℝ), walkAffine E p = some g →
      ∃ a b : ℝ, 0 ≤ a ∧ ∀ t : ℝ, g t = a * t + b
  | _, _, .nil, g, hg => by
    simp only [walkAffine, Option.some.injEq] at hg
    subst hg
    exact ⟨1, 0, by norm_num, fun t ↦ by simp only [id_eq]; ring⟩
  | u, _, .cons (v := b) _ q, g, hg => by
    simp only [walkAffine] at hg
    cases he : E.edge u b with
    | none => rw [he] at hg; cases hg
    | some cd =>
      cases hq : walkAffine E q with
      | none => rw [he, hq] at hg; cases hg
      | some g' =>
        rw [he, hq] at hg
        simp only [Option.some.injEq] at hg
        subst hg
        obtain ⟨a', b', ha', hg'⟩ := exists_affine_walkAffine E q g' hq
        refine ⟨a' * cd.1, a' * cd.2 + b', mul_nonneg ha' (E.slope_nonneg u b cd.1 cd.2 he),
          fun t ↦ ?_⟩
        dsimp only
        rw [hg']
        ring

/-- Finite set of all simple `s`-to-`d` paths in `G` whose `walkAffine` under `E` is finite. -/
private noncomputable def finsetFinitePaths {V : Type*} [Fintype V] {G : SimpleGraph V}
    (E : AffineAssignment G) (s d : V) : Finset (G.Path s d) := by
  classical
  let _ : Finite (G.Path s d) :=
    (⟨G, fun _ _ ↦ ArrivalFn.infty, fun _ _ _ ↦ rfl⟩ : TDGraph V).finite_path s d
  let _ : Fintype (G.Path s d) := Fintype.ofFinite _
  exact (Finset.univ : Finset (G.Path s d)).filter fun p ↦ (walkAffine E p.1).isSome

private theorem mem_finsetFinitePaths {V : Type*} [Fintype V] {G : SimpleGraph V}
    (E : AffineAssignment G) (s d : V) (p : G.Path s d) :
    p ∈ finsetFinitePaths E s d ↔ (walkAffine E p.1).isSome = true := by
  classical
  simp only [finsetFinitePaths, Finset.mem_filter, Finset.mem_univ, true_and]

/-- End-to-end arrival function of a monotone-affine assignment over all simple `s`-to-`d` paths
(`none` if no simple `s`-to-`d` path is finite). -/
noncomputable def endToEndAffine {V : Type*} [Fintype V] {G : SimpleGraph V}
    (E : AffineAssignment G) (s d : V) : Option (ℝ → ℝ) :=
  if hne : (finsetFinitePaths E s d).Nonempty then
    some fun t ↦ (finsetFinitePaths E s d).inf' hne fun p ↦ (walkAffine E p.1).getD _root_.id t
  else none

/-- Number of linear pieces of `endToEndAffine` (`1` when `none`). -/
noncomputable def pieceCountAffine {V : Type*} [Fintype V] {G : SimpleGraph V}
    (E : AffineAssignment G) (s d : V) : ℕ :=
  match endToEndAffine E s d with
  | none => 1
  | some f => ({t : ℝ | IsBreakpoint f t}).ncard + 1

/-- When finite, `endToEndAffine` is piecewise-linear on `[0, ∞)` (hence has finitely many
breakpoints). -/
theorem isPLOnIci_endToEndAffine {V : Type*} [Fintype V] {G : SimpleGraph V}
    (E : AffineAssignment G) (s d : V) {f : ℝ → ℝ} (hf : endToEndAffine E s d = some f) :
    IsPLOnIci f := by
  classical
  unfold endToEndAffine at hf
  split_ifs at hf with hne
  simp only [Option.some.injEq] at hf
  set s_fin := finsetFinitePaths E s d
  have haff : ∀ p : s_fin, ∃ a b : ℝ,
      ∀ t : ℝ, (walkAffine E p.1.1).getD _root_.id t = a * t + b := by
    intro p
    have hsome : (walkAffine E p.1.1).isSome = true := (mem_finsetFinitePaths E s d p.1).mp p.2
    cases hp : walkAffine E p.1.1 with
    | none => rw [hp] at hsome; exact Bool.noConfusion hsome
    | some g =>
      obtain ⟨a, b, _, hg⟩ := exists_affine_walkAffine E p.1.1 g hp
      exact ⟨a, b, fun t ↦ by simpa only [Option.getD_some] using hg t⟩
  choose a b hab using haff
  have h1 := isPLOnIci_finset_inf_affine s_fin.attach
    (Finset.attach_nonempty_iff.mpr hne) a b
  obtain ⟨S, hS⟩ := h1.exists_knots
  refine IsPLOnIci.of_knots (hS.congr fun t _ ↦ ?_)
  rw [← hf]
  apply le_antisymm
  · refine Finset.le_inf' hne _ fun p hp ↦ ?_
    have hle := Finset.inf'_le (s := s_fin.attach) (f := fun q : s_fin ↦ a q * t + b q)
      (Finset.mem_attach _ ⟨p, hp⟩)
    rwa [← hab ⟨p, hp⟩ t] at hle
  · refine Finset.le_inf' (Finset.attach_nonempty_iff.mpr hne) _ fun p _ ↦ ?_
    rw [← hab p t]
    exact Finset.inf'_le (f := fun q ↦ (walkAffine E q.1).getD _root_.id t) p.2

/-- **Sharp topology-sensitive repaired Lemma 4.2** (`lem:k_times_more`, `main.tex:178-180`):
if every monotone-affine edge assignment on `G.graph` produces at most `M` linear pieces in the
`s`-to-`d` arrival function (`1 ≤ M`), then `(G.endToEndArrival s d).pieceCount ≤
(G.totalEdgeBreakpoints + 1) * M`. In particular, whenever `G` has at least one edge,
`(G.endToEndArrival s d).pieceCount ≤ G.totalPieces * M`. -/
theorem lem_k_times_more_repaired {V : Type*} [Fintype V] (G : TDGraph V)
    (hPL : G.IsPLEdges) (s d : V) {M : ℕ} (hM : 1 ≤ M)
    (hlin_bound : ∀ E : AffineAssignment G.graph, pieceCountAffine E s d ≤ M) :
    (G.endToEndArrival s d).pieceCount ≤ (G.totalEdgeBreakpoints + 1) * M := by
  classical
  rcases ArrivalFn.isPiecewiseLinear_iff.mp (G.isPiecewiseLinear_endToEndArrival hPL s d) with
    hinf | ⟨hd_fin, hd_pl⟩
  · rw [hinf, ArrivalFn.pieceCount_eq, ArrivalFn.breakpointCount_infty]
    nlinarith
  · have hthresh : ∀ p : V × V, ∃ U : Finset ℝ,
        (∀ x ∈ U, 0 < x) ∧ U.card ≤ (G.arrival p.1 p.2).breakpointCount ∧
        (∀ (P : ℝ → Prop), (∃ t, P t) → (∀ t, P t → 0 < t) →
          (∀ x ∈ U, (∀ t, P t → t < x) ∨ (∀ t, P t → x < t)) →
          (G.endToEndArrival s p.1).IsFinite →
          (G.arrival p.1 p.2 = ArrivalFn.infty ∨
            ((G.arrival p.1 p.2).IsFinite ∧ ∃ c d' : ℝ, 0 ≤ c ∧
              ∀ t : ℝ, P t → (G.arrival p.1 p.2).toRealFun
                ((G.endToEndArrival s p.1).toRealFun t) =
                c * (G.endToEndArrival s p.1).toRealFun t + d'))) := by
      intro ⟨u, v⟩
      by_cases hu_fin : (G.endToEndArrival s u).IsFinite
      · obtain ⟨U, hU_pos, hU_card, hU_aff⟩ := exists_threshold_finset_for_fn
          (ArrivalFn.monotoneOn_toRealFun hu_fin)
          (fun t ht ↦ ht.trans (ArrivalFn.le_toRealFun hu_fin ht))
          (G.arrival u v) (hPL.apply u v)
        exact ⟨U, hU_pos, hU_card, fun P hPne hPpos hPdisj _ ↦ hU_aff P hPne hPpos hPdisj⟩
      · exact ⟨∅, fun _ h ↦ (Finset.notMem_empty _ h).elim, Nat.zero_le _,
          fun _ _ _ _ hfin ↦ (hu_fin hfin).elim⟩
    choose U hU_pos hU_card hU_aff using hthresh
    let U_all : Finset ℝ := Finset.univ.biUnion U
    have hU_all_pos : ∀ x ∈ U_all, 0 < x := by
      intro x hx; obtain ⟨p, _, hxp⟩ := Finset.mem_biUnion.mp hx; exact hU_pos p x hxp
    have hU_all_card : U_all.card ≤ G.totalEdgeBreakpoints := by
      rw [TDGraph.totalEdgeBreakpoints_eq]
      calc
        U_all.card ≤ ∑ p : V × V, (U p).card := Finset.card_biUnion_le
        _ ≤ ∑ p : V × V, (G.arrival p.1 p.2).breakpointCount :=
          Finset.sum_le_sum fun p _ ↦ hU_card p
        _ = ∑ u : V, ∑ v : V, (G.arrival u v).breakpointCount :=
        Fintype.sum_prod_type' (fun u v ↦ (G.arrival u v).breakpointCount)
    -- Local match lemma on any interval `P` disjoint from `U_all`
    have hlocal_match : ∀ (P : ℝ → Prop), (∃ t, P t) → (∀ t, P t → 0 < t) →
        (∀ x ∈ U_all, (∀ t, P t → t < x) ∨ (∀ t, P t → x < t)) →
        ∃ (E : AffineAssignment G.graph) (f : ℝ → ℝ),
          endToEndAffine E s d = some f ∧
          ∀ t : ℝ, P t → (G.endToEndArrival s d).toRealFun t = f t := by
      intro P ⟨t₀, hPt₀⟩ hPpos hPdisj
      have hedge : ∀ u v : V, ∃ e : Option (ℝ × ℝ),
          (∀ c d', e = some (c, d') → 0 ≤ c ∧
            (G.endToEndArrival s u).IsFinite ∧ (G.arrival u v).IsFinite ∧
            ∀ t : ℝ, P t → (G.arrival u v).toRealFun ((G.endToEndArrival s u).toRealFun t) =
              c * (G.endToEndArrival s u).toRealFun t + d') ∧
          ((G.endToEndArrival s u).IsFinite → (G.arrival u v).IsFinite → e.isSome = true) := by
        intro u v
        by_cases hu_fin : (G.endToEndArrival s u).IsFinite
        · rcases hU_aff (u, v) P ⟨t₀, hPt₀⟩ hPpos
            (fun x hx ↦ hPdisj x (Finset.mem_biUnion.mpr ⟨(u, v), Finset.mem_univ _, hx⟩))
            hu_fin with hinf | ⟨hfin, c, d', hc, hcd⟩
          · exact ⟨none, (fun _ _ h ↦ by cases h),
              fun _ hfin' ↦ (ArrivalFn.not_isFinite_infty (hinf ▸ hfin')).elim⟩
          · refine ⟨some (c, d'), fun c₁ d₁ h ↦ ?_, fun _ _ ↦ rfl⟩
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            exact ⟨hc, hu_fin, hfin, hcd⟩
        · exact ⟨none, (fun _ _ h ↦ by cases h), fun h ↦ (hu_fin h).elim⟩
      choose edgeVal hedge_some hedge_fin using hedge
      let E : AffineAssignment G.graph :=
        ⟨edgeVal, fun u v c d' h ↦ (hedge_some u v c d' h).1⟩
      -- Lower bound along any finite walk `q` in `E`
      have hwalk_le : ∀ {u v : V} (q : G.graph.Walk u v) (g : ℝ → ℝ),
          walkAffine E q = some g → ∀ t x : ℝ, P t →
            (G.endToEndArrival s u).IsFinite →
            (G.endToEndArrival s u).toRealFun t ≤ x →
            (G.endToEndArrival s v).IsFinite ∧ (G.endToEndArrival s v).toRealFun t ≤ g x := by
        intro u v q
        induction q with
        | nil =>
          intro g hg t x _ hu_fin hle
          simp only [walkAffine, Option.some.injEq] at hg
          subst hg
          exact ⟨hu_fin, hle⟩
        | @cons a b c hab r ih =>
          intro g hg t x hPt ha_fin hle
          simp only [walkAffine] at hg
          cases he : E.edge a b with
          | none => rw [he] at hg; cases hg
          | some cd =>
            cases hr : walkAffine E r with
            | none => rw [he, hr] at hg; cases hg
            | some g' =>
              rw [he, hr] at hg
              simp only [Option.some.injEq] at hg
              subst hg
              obtain ⟨hcd_nn, _, hab_fin, hab_eq⟩ := hedge_some a b cd.1 cd.2 he
              have ht0 : 0 ≤ t := le_of_lt (hPpos t hPt)
              have hτa_nn : 0 ≤ (G.endToEndArrival s a).toRealFun t :=
                ht0.trans (ArrivalFn.le_toRealFun ha_fin ht0)
              have hstep_enn : G.endToEndArrival s b (ENNReal.ofReal t) ≤
                  G.arrival a b (G.endToEndArrival s a (ENNReal.ofReal t)) :=
                (G.endToEndArrival_triangle s a b (ENNReal.ofReal t)).trans
                  (by rw [ArrivalFn.comp_apply]; exact G.endToEndArrival_le_arrival a b _)
              have hb_fin : (G.endToEndArrival s b).IsFinite := by
                rcases ArrivalFn.isPiecewiseLinear_iff.mp
                    (G.isPiecewiseLinear_endToEndArrival hPL s b) with hinf | ⟨hfin, _⟩
                · exfalso
                  rw [hinf, ArrivalFn.infty_apply, top_le_iff] at hstep_enn
                  rw [← ArrivalFn.ofReal_toRealFun ha_fin ht0] at hstep_enn
                  exact hab_fin.apply_ofReal_ne_top hτa_nn hstep_enn
                · exact hfin
              have hb_le : (G.endToEndArrival s b).toRealFun t ≤ cd.1 * x + cd.2 := by
                have h1 : (G.endToEndArrival s b).toRealFun t ≤
                    (G.arrival a b).toRealFun ((G.endToEndArrival s a).toRealFun t) := by
                  rw [ArrivalFn.toRealFun_apply, ArrivalFn.toRealFun_apply,
                    ArrivalFn.ofReal_toRealFun ha_fin ht0]
                  refine ENNReal.toReal_mono ?_ hstep_enn
                  rw [← ArrivalFn.ofReal_toRealFun ha_fin ht0]
                  exact hab_fin.apply_ofReal_ne_top hτa_nn
                rw [hab_eq t hPt] at h1
                nlinarith
              exact ih g' hr t (cd.1 * x + cd.2) hPt hb_fin hb_le
      -- Upper bound along a tight simple path `q`
      have htight_eq : ∀ {u v : V} (q : G.graph.Walk u v) (t : ℝ), P t →
          IsTightWalk G s t q →
          ∃ g : ℝ → ℝ, walkAffine E q = some g ∧
            g ((G.endToEndArrival s u).toRealFun t) = (G.endToEndArrival s v).toRealFun t := by
        intro u v q
        induction q with
        | nil =>
          intro t _ _
          exact ⟨_root_.id, rfl, rfl⟩
        | @cons a b c hab r ih =>
          intro t hPt htight
          have ha_fin : (G.endToEndArrival s a).IsFinite := htight.head_isFinite
          have hstep := htight.cons_step
          have hr_tight := htight.cons_tail
          obtain ⟨g', hg', hg'_eq⟩ := ih t hPt hr_tight
          have ht0 : 0 ≤ t := le_of_lt (hPpos t hPt)
          have hτa_nn : 0 ≤ (G.endToEndArrival s a).toRealFun t :=
            ht0.trans (ArrivalFn.le_toRealFun ha_fin ht0)
          have hb_fin : (G.endToEndArrival s b).IsFinite := hr_tight.head_isFinite
          have hab_fin : (G.arrival a b).IsFinite := by
            rcases ArrivalFn.isPiecewiseLinear_iff.mp (hPL.apply a b) with hinf | ⟨hfin, _⟩
            · exfalso
              rw [hinf, ArrivalFn.infty_apply] at hstep
              exact hb_fin.apply_ofReal_ne_top ht0 hstep.symm
            · exact hfin
          have hsome : (E.edge a b).isSome = true := hedge_fin a b ha_fin hab_fin
          cases he : E.edge a b with
          | none => rw [he] at hsome; exact Bool.noConfusion hsome
          | some cd =>
            obtain ⟨_, _, _, hab_eq⟩ := hedge_some a b cd.1 cd.2 he
            refine ⟨fun x ↦ g' (cd.1 * x + cd.2), ?_, ?_⟩
            · simp only [walkAffine, he, hg']
            · dsimp only
              rw [← hab_eq t hPt]
              have hval : (G.arrival a b).toRealFun ((G.endToEndArrival s a).toRealFun t) =
                  (G.endToEndArrival s b).toRealFun t := by
                rw [ArrivalFn.toRealFun_apply (G.arrival a b),
                  ArrivalFn.ofReal_toRealFun ha_fin ht0, hstep, ← ArrivalFn.toRealFun_apply]
              rw [hval, hg'_eq]
      -- Show `endToEndAffine E s d` is `some f` and matches `(G.endToEndArrival s d).toRealFun`
      obtain ⟨p₀, hp₀_path, hp₀_tight⟩ :=
        exists_tight_isPath G hPL s (le_of_lt (hPpos t₀ hPt₀)) d hd_fin
      obtain ⟨g₀, hg₀, _⟩ := htight_eq p₀ t₀ hPt₀ hp₀_tight
      have hne : (finsetFinitePaths E s d).Nonempty :=
        ⟨⟨p₀, hp₀_path⟩, (mem_finsetFinitePaths E s d ⟨p₀, hp₀_path⟩).mpr
          (by simp only [hg₀, Option.isSome_some])⟩
      refine ⟨E, fun t ↦ (finsetFinitePaths E s d).inf' hne
        fun p ↦ (walkAffine E p.1).getD _root_.id t, ?_, ?_⟩
      · simp only [endToEndAffine, hne, ↓reduceDIte]
      · intro t hPt
        have ht0 : 0 ≤ t := le_of_lt (hPpos t hPt)
        have hs_fin : (G.endToEndArrival s s).IsFinite := by
          rw [TDGraph.endToEndArrival_self]; exact ArrivalFn.isFinite_id
        have hs_val : (G.endToEndArrival s s).toRealFun t = t := by
          rw [TDGraph.endToEndArrival_self, ArrivalFn.toRealFun_apply, ArrivalFn.id_apply,
            ENNReal.toReal_ofReal ht0]
        apply le_antisymm
        · refine Finset.le_inf' hne _ fun p hp ↦ ?_
          have hsome : (walkAffine E p.1).isSome = true :=
            (mem_finsetFinitePaths E s d p).mp hp
          cases hgp : walkAffine E p.1 with
          | none => rw [hgp] at hsome; exact Bool.noConfusion hsome
          | some g =>
            simp only [Option.getD_some]
            exact (hwalk_le p.1 g hgp t t hPt hs_fin (le_of_eq hs_val)).2
        · obtain ⟨p, hp_path, hp_tight⟩ := exists_tight_isPath G hPL s ht0 d hd_fin
          obtain ⟨g, hg, hg_eq⟩ := htight_eq p t hPt hp_tight
          have hp_mem : ⟨p, hp_path⟩ ∈ finsetFinitePaths E s d :=
            (mem_finsetFinitePaths E s d ⟨p, hp_path⟩).mpr
              (by simp only [hg, Option.isSome_some])
          have hle := Finset.inf'_le (f := fun q : G.graph.Path s d ↦
            (walkAffine E q.1).getD _root_.id t) hp_mem
          rw [hs_val] at hg_eq
          rw [← hg_eq]
          simpa only [hg, Option.getD_some] using hle
    -- Partition `(0, ∞)` by `U_all`
    have hIoo : ∀ u v : ℝ, 0 ≤ u → u < v → (∀ x ∈ U_all, ¬ (u < x ∧ x < v)) →
        ({t : ℝ | u < t ∧ t < v ∧ IsBreakpoint (G.endToEndArrival s d).toRealFun t}).Finite ∧
        ({t : ℝ | u < t ∧ t < v ∧ IsBreakpoint (G.endToEndArrival s d).toRealFun t}).ncard ≤
          M - 1 := by
      intro u v hu huv hdisj
      have hfin_set :
          ({t : ℝ | u < t ∧ t < v ∧ IsBreakpoint (G.endToEndArrival s d).toRealFun t}).Finite :=
        hd_pl.finite_breakpoints.subset fun _ ht ↦ ht.2.2
      refine ⟨hfin_set, ?_⟩
      obtain ⟨E, f, hf_eq, hmatch⟩ := hlocal_match (fun t ↦ u < t ∧ t < v)
        ⟨(u + v) / 2, by linarith, by linarith⟩
        (fun t ht ↦ by linarith [ht.1])
        (fun x hx ↦ by
          rcases le_or_gt x u with hxu | hxu
          · exact Or.inr fun t ht ↦ lt_of_le_of_lt hxu ht.1
          · have hvx : v ≤ x := by by_contra hlt; push Not at hlt; exact hdisj x hx ⟨hxu, hlt⟩
            exact Or.inl fun t ht ↦ lt_of_lt_of_le ht.2 hvx)
      have hsub : {t : ℝ | u < t ∧ t < v ∧ IsBreakpoint (G.endToEndArrival s d).toRealFun t} ⊆
          {t : ℝ | IsBreakpoint f t} := by
        intro t ⟨hut, htv, hbp⟩
        exact (isBreakpoint_congr_of_eventuallyEq (δ := min (t - u) (v - t))
          (lt_min (by linarith) (by linarith))
          fun x hx1 hx2 ↦ hmatch x ⟨by linarith [min_le_left (t - u) (v - t)],
            by linarith [min_le_right (t - u) (v - t)]⟩).mp hbp
      have hf_fin : ({t : ℝ | IsBreakpoint f t}).Finite :=
        (isPLOnIci_endToEndAffine E s d hf_eq).finite_breakpoints
      have hpc := hlin_bound E
      simp only [pieceCountAffine, hf_eq] at hpc
      exact (Set.ncard_le_ncard hsub hf_fin).trans (by omega)
    have hIoi : ∀ u : ℝ, 0 ≤ u → (∀ x ∈ U_all, ¬ u < x) →
        ({t : ℝ | u < t ∧ IsBreakpoint (G.endToEndArrival s d).toRealFun t}).Finite ∧
        ({t : ℝ | u < t ∧ IsBreakpoint (G.endToEndArrival s d).toRealFun t}).ncard ≤ M - 1 := by
      intro u hu hdisj
      have hfin_set :
          ({t : ℝ | u < t ∧ IsBreakpoint (G.endToEndArrival s d).toRealFun t}).Finite :=
        hd_pl.finite_breakpoints.subset fun _ ht ↦ ht.2
      refine ⟨hfin_set, ?_⟩
      obtain ⟨E, f, hf_eq, hmatch⟩ := hlocal_match (fun t ↦ u < t)
        ⟨u + 1, by linarith⟩
        (fun t ht ↦ by linarith)
        (fun x hx ↦ Or.inr fun t ht ↦ lt_of_le_of_lt (le_of_not_gt (hdisj x hx)) ht)
      have hsub : {t : ℝ | u < t ∧ IsBreakpoint (G.endToEndArrival s d).toRealFun t} ⊆
          {t : ℝ | IsBreakpoint f t} := by
        intro t ⟨hut, hbp⟩
        exact (isBreakpoint_congr_of_eventuallyEq (δ := t - u) (by linarith)
          fun x hx1 _ ↦ hmatch x (by linarith)).mp hbp
      have hf_fin : ({t : ℝ | IsBreakpoint f t}).Finite :=
        (isPLOnIci_endToEndAffine E s d hf_eq).finite_breakpoints
      have hpc := hlin_bound E
      simp only [pieceCountAffine, hf_eq] at hpc
      exact (Set.ncard_le_ncard hsub hf_fin).trans (by omega)
    have hpart := ncard_le_of_partition_Ioi U_all hU_all_pos
      (IsBreakpoint (G.endToEndArrival s d).toRealFun) (fun _ hbp ↦ hbp.pos) hIoo hIoi
    rw [ArrivalFn.pieceCount_eq, ArrivalFn.breakpointCount_eq_ncard,
      ArrivalFn.breakpointSet_of_isFinite hd_fin]
    have h1 := hpart.2
    have hstep : {t : ℝ | IsBreakpoint (G.endToEndArrival s d).toRealFun t}.ncard + 1 ≤
        (U_all.card + 1) * M := by
      zify [hM] at h1 ⊢
      nlinarith
    exact hstep.trans (Nat.mul_le_mul_right M (Nat.add_le_add_right hU_all_card 1))

/-! ### Counterexamples to the Literal Breakpoint Phrasing of `lem:k_times_more` -/

/-- **Counterexample 1 to the literal breakpoint phrasing of `lem:k_times_more`**
(`main.tex:178-180`): on the 2-vertex single-edge graph `K_2` (`Fin 2`), every linear-edge
assignment has `0` breakpoints in the `0`-to-`1` arrival function, whereas a single 2-piece edge
`t ↦ max (t + 1) (2 * t)` yields `1` breakpoint (`1 > K * 0` for every `K : ℕ`). -/
theorem lem_k_times_more_counterexample_edge :
    ∃ G : TDGraph (Fin 2), G.IsPLEdges ∧
      (G.endToEndArrival 0 1).breakpointCount = 1 ∧
      ∀ G' : TDGraph (Fin 2), G'.graph = G.graph → G'.IsLinearEdges →
        (G'.endToEndArrival 0 1).breakpointCount = 0 := by
  have hf_mono : MonotoneOn (fun t : ℝ ↦ max (t + 1) (2 * t)) (Set.Ici 0) :=
    fun x _ y _ hxy ↦ max_le_max (by linarith) (by linarith)
  have hf_ge : ∀ t : ℝ, 0 ≤ t → t ≤ max (t + 1) (2 * t) :=
    fun t _ ↦ le_trans (by linarith) (le_max_left _ _)
  let f : ArrivalFn := ArrivalFn.ofReal (fun t ↦ max (t + 1) (2 * t)) hf_mono hf_ge
  have hf_fin : f.IsFinite := ArrivalFn.isFinite_ofReal _ hf_mono hf_ge
  have hf_real : ∀ t : ℝ, 0 ≤ t → f.toRealFun t = max (t + 1) (2 * t) :=
    fun _ ht ↦ ArrivalFn.toRealFun_ofReal _ hf_mono hf_ge ht
  have hf_pl : f.IsPiecewiseLinear := by
    refine ArrivalFn.isPiecewiseLinear_iff.mpr (Or.inr ⟨hf_fin,
      IsPLOnIci.of_knots (S := {1}) (IsPLWithKnots.mk_of ?_ ?_ ?_)⟩)
    · refine ContinuousOn.congr (f := fun t ↦ max (t + 1) (2 * t)) (by fun_prop) fun t ht ↦ ?_
      exact hf_real t ht
    · intro x hx; rw [Finset.mem_singleton.mp hx]; norm_num
    · intro u v hu huv hdisj
      have h1 : ¬ (u < 1 ∧ 1 < v) := hdisj 1 (Finset.mem_singleton_self 1)
      rcases le_or_gt v 1 with hv1 | hv1
      · refine ⟨1, 1, fun x hux hxv ↦ ?_⟩
        rw [hf_real x (by linarith), max_eq_left (by linarith)]; ring
      · have hu1 : 1 ≤ u := by by_contra hlt; push Not at hlt; exact h1 ⟨hlt, hv1⟩
        refine ⟨2, 0, fun x hux _ ↦ ?_⟩
        rw [hf_real x (by linarith), max_eq_right (by linarith)]; ring
  let G : TDGraph (Fin 2) :=
    { graph := ⊤
      arrival := fun u v ↦ if u = v then ArrivalFn.infty else f
      arrival_eq_infty_of_not_adj := fun u v h ↦ by
        have huv : u = v := by
          by_contra hne; exact h hne
        simp only [huv, ↓reduceIte] }
  have huniq : ∀ (H : TDGraph (Fin 2)), H.graph = ⊤ → H.endToEndArrival 0 1 = H.arrival 0 1 := by
    intro H hH
    apply ArrivalFn.ext_apply
    intro t
    apply le_antisymm
    · exact H.endToEndArrival_le_arrival 0 1 t
    · rw [TDGraph.endToEndArrival_eq_iInf_walk, ArrivalFn.iInf_apply]
      refine le_iInf fun p ↦ ?_
      cases p with
      | @cons a b c hab q =>
        have hb : b = 1 := by
          have hne : (0 : Fin 2) ≠ b := hab.ne
          omega
        subst hb
        rw [TDGraph.walkArrival_cons, ArrivalFn.comp_apply]
        exact (H.walkArrival q).le_apply _
  refine ⟨G, TDGraph.isPLEdges_iff.mpr fun u v ↦ ?_, ?_, fun G' hG' hlin ↦ ?_⟩
  · dsimp only [G]
    split_ifs
    · exact ArrivalFn.isPiecewiseLinear_infty
    · exact hf_pl
  · rw [huniq G rfl]
    change f.breakpointCount = 1
    have hset : f.breakpointSet = {1} := by
      rw [ArrivalFn.breakpointSet_of_isFinite hf_fin]
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · intro hbp
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact not_isBreakpoint_of_affineOn (u := 0) (v := 1) (a := 1) (b := 1) hbp.pos hlt
            (fun x hx1 hx2 ↦ by rw [hf_real x (le_of_lt hx1), max_eq_left (by linarith)]; ring)
            hbp
        · exact not_isBreakpoint_of_affineOn (u := 1) (v := t + 1) (a := 2) (b := 0) hgt
            (by linarith) (fun x hx1 _ ↦ by
              rw [hf_real x (by linarith), max_eq_right (by linarith)]; ring)
            hbp
      · rintro rfl
        exact (isBreakpoint_of_left_right_affine_iff (u := 0) (v := 2) (a₁ := 1) (b₁ := 1)
          (a₂ := 2) (b₂ := 0) (by norm_num) (by norm_num) (by norm_num)
          (fun x hx1 hx2 ↦ by rw [hf_real x (le_of_lt hx1), max_eq_left (by linarith)]; ring)
          (fun x hx1 _ ↦ by
            rw [hf_real x (by linarith), max_eq_right (by linarith)]; ring)).mpr
          (by norm_num)
    rw [ArrivalFn.breakpointCount_eq_ncard, hset, Set.ncard_singleton]
  · rw [huniq G' hG']
    exact ArrivalFn.breakpointCount_eq_zero_of_isLinear (hlin.apply 0 1)

/-- Helper affine line `P r t = 3 ^ r * (t - r + 1 / 4) + 10` for the triangle staircase
counterexample. -/
private noncomputable def stairLine (r : ℕ) (t : ℝ) : ℝ :=
  (3 : ℝ) ^ r * (t - (r : ℝ) + 1 / 4) + 10

private theorem stairLine_step_two (j : ℕ) (t : ℝ) :
    stairLine (j + 2) t - stairLine j t = 8 * (3 : ℝ) ^ j * (t - ((j : ℝ) + 2)) := by
  unfold stairLine
  push_cast
  ring

private theorem stairLine_step_one (r : ℕ) (t : ℝ) :
    stairLine (r + 1) t - stairLine r t = 2 * (3 : ℝ) ^ r * (t - ((r : ℝ) + 5 / 4)) := by
  unfold stairLine
  push_cast
  ring

/-- **Counterexample 2 to the literal breakpoint phrasing of `lem:k_times_more`**
(`main.tex:178-180`): even on the triangle `K_3` (`Fin 3`), where linear-edge assignments can
achieve a positive breakpoint count `b^{G'} = 1`, there exists a piecewise-linear graph `G`
with `totalPieces ≤ 16` whose `0`-to-`2` arrival function has at least `18` breakpoints
(`18 > 16 * 1 ≥ G.totalPieces * b^{G'}` for EVERY linear-edge `G'` on `K_3`). -/
theorem lem_k_times_more_counterexample_triangle :
    ∃ G : TDGraph (Fin 3), G.IsPLEdges ∧
      G.totalPieces ≤ 16 ∧
      18 ≤ (G.endToEndArrival 0 2).breakpointCount ∧
      ∀ G' : TDGraph (Fin 3), G'.graph = G.graph → G'.IsLinearEdges →
        (G'.endToEndArrival 0 2).breakpointCount ≤ 1 := by
  classical
  -- Convex staircases: `fEven = max_{k ≤ 5} stairLine (2k)`, `fOdd = max_{k ≤ 5} stairLine (2k+1)`
  let s6 : Finset (Fin 6) := Finset.univ
  have hs6 : s6.Nonempty := ⟨0, Finset.mem_univ 0⟩
  let fEvenReal : ℝ → ℝ := fun t ↦ s6.sup' hs6 fun k ↦ stairLine (2 * k.1) t
  let fOddReal : ℝ → ℝ := fun t ↦ s6.sup' hs6 fun k ↦ stairLine (2 * k.1 + 1) t
  have hEven_ge : ∀ t : ℝ, 0 ≤ t → t ≤ fEvenReal t := by
    intro t _
    have h0 : stairLine 0 t ≤ fEvenReal t :=
      Finset.le_sup' (f := fun k : Fin 6 ↦ stairLine (2 * k.1) t) (Finset.mem_univ 0)
    unfold stairLine at h0
    norm_num at h0
    linarith
  have hOdd_ge : ∀ t : ℝ, 0 ≤ t → t ≤ fOddReal t := by
    intro t ht
    have h0 : stairLine 1 t ≤ fOddReal t :=
      Finset.le_sup' (f := fun k : Fin 6 ↦ stairLine (2 * k.1 + 1) t) (Finset.mem_univ 0)
    unfold stairLine at h0
    norm_num at h0
    linarith
  have hEven_mono : MonotoneOn fEvenReal (Set.Ici 0) := by
    intro x _ y _ hxy
    refine Finset.sup'_le hs6 _ fun k hk ↦ ?_
    refine le_trans ?_ (Finset.le_sup' (f := fun j : Fin 6 ↦ stairLine (2 * j.1) y) hk)
    unfold stairLine
    have h3 : (0 : ℝ) ≤ (3 : ℝ) ^ (2 * k.1) := by positivity
    nlinarith
  have hOdd_mono : MonotoneOn fOddReal (Set.Ici 0) := by
    intro x _ y _ hxy
    refine Finset.sup'_le hs6 _ fun k hk ↦ ?_
    refine le_trans ?_ (Finset.le_sup' (f := fun j : Fin 6 ↦ stairLine (2 * j.1 + 1) y) hk)
    unfold stairLine
    have h3 : (0 : ℝ) ≤ (3 : ℝ) ^ (2 * k.1 + 1) := by positivity
    nlinarith
  -- Active piece characterization for `fEvenReal` on `[2k, 2k+2]` and `fOddReal` on `[2k+1, 2k+3]`
  have hEven_eq : ∀ (k : Fin 6) (t : ℝ),
      (2 * k.1 : ℝ) ≤ t → (k.1 < 5 → t ≤ (2 * k.1 + 2 : ℝ)) →
      fEvenReal t = stairLine (2 * k.1) t := by
    intro k t hlo hhi
    apply le_antisymm
    · refine Finset.sup'_le hs6 _ fun j _ ↦ ?_
      -- Step monotonically from `j` to `k` using `stairLine_step_two`
      suffices ∀ (m : ℕ),
          (∀ i, i < m → stairLine (2 * (j.1 + i)) t ≤ stairLine (2 * (j.1 + i + 1)) t) →
          stairLine (2 * j.1) t ≤ stairLine (2 * (j.1 + m)) t by
        rcases le_total j.1 k.1 with hjk | hkj
        · have hstep : ∀ i, i < k.1 - j.1 →
              stairLine (2 * (j.1 + i)) t ≤ stairLine (2 * (j.1 + i + 1)) t := by
            intro i hi
            have hdiff := stairLine_step_two (2 * (j.1 + i)) t
            have h3 : (0 : ℝ) < (3 : ℝ) ^ (2 * (j.1 + i)) := by positivity
            have hle : ((2 * (j.1 + i) : ℕ) : ℝ) + 2 ≤ (2 * k.1 : ℝ) := by
              exact_mod_cast (by omega : 2 * (j.1 + i) + 2 ≤ 2 * k.1)
            have heq : 2 * (j.1 + i + 1) = 2 * (j.1 + i) + 2 := by omega
            rw [heq]
            nlinarith
          have := this (k.1 - j.1) hstep
          rwa [Nat.add_sub_cancel' hjk] at this
        · suffices ∀ (m : ℕ),
              (∀ i, i < m → stairLine (2 * (k.1 + i + 1)) t ≤ stairLine (2 * (k.1 + i)) t) →
              stairLine (2 * (k.1 + m)) t ≤ stairLine (2 * k.1) t by
            have hstep : ∀ i, i < j.1 - k.1 →
                stairLine (2 * (k.1 + i + 1)) t ≤ stairLine (2 * (k.1 + i)) t := by
              intro i hi
              have hk5 : k.1 < 5 := by omega
              have ht_hi := hhi hk5
              have hdiff := stairLine_step_two (2 * (k.1 + i)) t
              have h3 : (0 : ℝ) < (3 : ℝ) ^ (2 * (k.1 + i)) := by positivity
              have hle : (2 * k.1 + 2 : ℝ) ≤ ((2 * (k.1 + i) : ℕ) : ℝ) + 2 := by
                exact_mod_cast (by omega : 2 * k.1 + 2 ≤ 2 * (k.1 + i) + 2)
              have heq : 2 * (k.1 + i + 1) = 2 * (k.1 + i) + 2 := by omega
              rw [heq]
              nlinarith
            have := this (j.1 - k.1) hstep
            rwa [Nat.add_sub_cancel' hkj] at this
          intro m hm
          induction m with
          | zero => exact le_rfl
          | succ m ihm => exact (hm m (Nat.lt_succ_self m)).trans (ihm fun i hi ↦ hm i (by omega))
      intro m hm
      induction m with
      | zero => exact le_rfl
      | succ m ihm => exact (ihm fun i hi ↦ hm i (by omega)).trans (hm m (Nat.lt_succ_self m))
    · exact Finset.le_sup' (f := fun j : Fin 6 ↦ stairLine (2 * j.1) t) (Finset.mem_univ k)
  have hOdd_eq : ∀ (k : Fin 6) (t : ℝ),
      (0 < k.1 → (2 * k.1 + 1 : ℝ) ≤ t) → (k.1 < 5 → t ≤ (2 * k.1 + 3 : ℝ)) →
      fOddReal t = stairLine (2 * k.1 + 1) t := by
    intro k t hlo hhi
    apply le_antisymm
    · refine Finset.sup'_le hs6 _ fun j _ ↦ ?_
      rcases le_total j.1 k.1 with hjk | hkj
      · suffices ∀ (m : ℕ),
            (∀ i, i < m → stairLine (2 * (j.1 + i) + 1) t ≤ stairLine (2 * (j.1 + i + 1) + 1) t) →
            stairLine (2 * j.1 + 1) t ≤ stairLine (2 * (j.1 + m) + 1) t by
          have hstep : ∀ i, i < k.1 - j.1 →
              stairLine (2 * (j.1 + i) + 1) t ≤ stairLine (2 * (j.1 + i + 1) + 1) t := by
            intro i hi
            have hk_pos : 0 < k.1 := by omega
            have ht_lo := hlo hk_pos
            have hdiff := stairLine_step_two (2 * (j.1 + i) + 1) t
            have h3 : (0 : ℝ) < (3 : ℝ) ^ (2 * (j.1 + i) + 1) := by positivity
            have hle : ((2 * (j.1 + i) + 1 : ℕ) : ℝ) + 2 ≤ (2 * k.1 + 1 : ℝ) := by
              exact_mod_cast (by omega : 2 * (j.1 + i) + 1 + 2 ≤ 2 * k.1 + 1)
            have heq : 2 * (j.1 + i + 1) + 1 = (2 * (j.1 + i) + 1) + 2 := by omega
            rw [heq]
            nlinarith
          have := this (k.1 - j.1) hstep
          rwa [Nat.add_sub_cancel' hjk] at this
        intro m hm
        induction m with
        | zero => exact le_rfl
        | succ m ihm => exact (ihm fun i hi ↦ hm i (by omega)).trans (hm m (Nat.lt_succ_self m))
      · suffices ∀ (m : ℕ),
            (∀ i, i < m → stairLine (2 * (k.1 + i + 1) + 1) t ≤ stairLine (2 * (k.1 + i) + 1) t) →
            stairLine (2 * (k.1 + m) + 1) t ≤ stairLine (2 * k.1 + 1) t by
          have hstep : ∀ i, i < j.1 - k.1 →
              stairLine (2 * (k.1 + i + 1) + 1) t ≤ stairLine (2 * (k.1 + i) + 1) t := by
            intro i hi
            have hk5 : k.1 < 5 := by omega
            have ht_hi := hhi hk5
            have hdiff := stairLine_step_two (2 * (k.1 + i) + 1) t
            have h3 : (0 : ℝ) < (3 : ℝ) ^ (2 * (k.1 + i) + 1) := by positivity
            have hle : (2 * k.1 + 3 : ℝ) ≤ ((2 * (k.1 + i) + 1 : ℕ) : ℝ) + 2 := by
              exact_mod_cast (by omega : 2 * k.1 + 3 ≤ 2 * (k.1 + i) + 1 + 2)
            have heq : 2 * (k.1 + i + 1) + 1 = (2 * (k.1 + i) + 1) + 2 := by omega
            rw [heq]
            nlinarith
          have := this (j.1 - k.1) hstep
          rwa [Nat.add_sub_cancel' hkj] at this
        intro m hm
        induction m with
        | zero => exact le_rfl
        | succ m ihm => exact (hm m (Nat.lt_succ_self m)).trans (ihm fun i hi ↦ hm i (by omega))
    · exact Finset.le_sup' (f := fun j : Fin 6 ↦ stairLine (2 * j.1 + 1) t) (Finset.mem_univ k)
  -- Wrap into `ArrivalFn`s with knot sets `{2, 4, 6, 8, 10}` and `{3, 5, 7, 9, 11}` (card 5 each!)
  let fEven : ArrivalFn := ArrivalFn.ofReal fEvenReal hEven_mono hEven_ge
  let fOdd : ArrivalFn := ArrivalFn.ofReal fOddReal hOdd_mono hOdd_ge
  have hsup_cont : ∀ (g : Fin 6 → ℝ → ℝ), (∀ k, Continuous (g k)) →
      ∀ (s : Finset (Fin 6)) (hs : s.Nonempty), Continuous fun t ↦ s.sup' hs fun k ↦ g k t := by
    intro g hg s hs
    induction hs using Finset.Nonempty.cons_induction with
    | singleton k =>
      have : (fun t ↦ ({k} : Finset (Fin 6)).sup' (Finset.singleton_nonempty k) fun j ↦ g j t) =
          g k := by ext t; exact Finset.sup'_singleton (f := fun j : Fin 6 ↦ g j t)
      rw [this]; exact hg k
    | cons k t hk ht ih =>
      have : (fun x ↦ (Finset.cons k t hk).sup' ⟨k, Finset.mem_cons_self k t⟩ fun j ↦ g j x) =
          fun x ↦ max (g k x) (t.sup' ht fun j ↦ g j x) := by
        ext x; exact Finset.sup'_cons ht (fun j : Fin 6 ↦ g j x)
      rw [this]; exact Continuous.max (hg k) ih
  have hEven_knots : IsPLWithKnots fEven.toRealFun ({2, 4, 6, 8, 10} : Finset ℝ) := by
    refine IsPLWithKnots.mk_of ?_ ?_ ?_
    · refine ContinuousOn.congr (f := fEvenReal)
        (hsup_cont (fun k t ↦ stairLine (2 * k.1) t)
          (fun k ↦ by unfold stairLine; fun_prop) s6 hs6).continuousOn
        fun t ht ↦ ArrivalFn.toRealFun_ofReal _ _ _ ht
    · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num
    · intro u v hu huv hdisj
      have hmid_mem : ∃ k : Fin 6, (2 * k.1 : ℝ) ≤ (u + v) / 2 ∧
          (k.1 < 5 → (u + v) / 2 ≤ (2 * k.1 + 2 : ℝ)) := by
        by_cases h2 : (u + v) / 2 ≤ 2
        · exact ⟨0, by norm_num; linarith, fun _ ↦ by norm_num; linarith⟩
        by_cases h4 : (u + v) / 2 ≤ 4
        · exact ⟨1, by norm_num; linarith, fun _ ↦ by norm_num; linarith⟩
        by_cases h6 : (u + v) / 2 ≤ 6
        · exact ⟨2, by norm_num; linarith, fun _ ↦ by norm_num; linarith⟩
        by_cases h8 : (u + v) / 2 ≤ 8
        · exact ⟨3, by norm_num; linarith, fun _ ↦ by norm_num; linarith⟩
        by_cases h10 : (u + v) / 2 ≤ 10
        · exact ⟨4, by norm_num; linarith, fun _ ↦ by norm_num; linarith⟩
        exact ⟨5, by norm_num; linarith, fun h ↦ by omega⟩
      obtain ⟨k, hk_lo, hk_hi⟩ := hmid_mem
      have hu_ge : (2 * k.1 : ℝ) ≤ u := by
        rcases Nat.eq_zero_or_pos k.1 with hk0 | hkpos
        · rw [hk0]; norm_num; exact hu
        · by_contra hlt
          push Not at hlt
          have hmem : (2 * k.1 : ℝ) ∈ ({2, 4, 6, 8, 10} : Finset ℝ) := by
            rcases k with ⟨kv, hkv⟩
            interval_cases kv <;> norm_num at hkpos ⊢
          exact hdisj (2 * k.1 : ℝ) hmem ⟨hlt, by linarith⟩
      have hv_le : k.1 < 5 → v ≤ (2 * k.1 + 2 : ℝ) := by
        intro hk5
        by_contra hlt
        push Not at hlt
        have hmem : (2 * k.1 + 2 : ℝ) ∈ ({2, 4, 6, 8, 10} : Finset ℝ) := by
          rcases k with ⟨kv, hkv⟩
          interval_cases kv <;> norm_num at hk5 ⊢
        exact hdisj (2 * k.1 + 2 : ℝ) hmem ⟨by linarith [hk_hi hk5], hlt⟩
      refine ⟨(3 : ℝ) ^ (2 * k.1), (3 : ℝ) ^ (2 * k.1) * (1 / 4 - (2 * k.1 : ℝ)) + 10,
        fun x hux hxv ↦ ?_⟩
      dsimp only [fEven]
      rw [ArrivalFn.toRealFun_ofReal _ _ _ (by linarith),
        hEven_eq k x (by linarith) (fun hk5 ↦ by linarith [hv_le hk5])]
      unfold stairLine; push_cast; ring
  have hOdd_knots : IsPLWithKnots fOdd.toRealFun ({3, 5, 7, 9, 11} : Finset ℝ) := by
    refine IsPLWithKnots.mk_of ?_ ?_ ?_
    · refine ContinuousOn.congr (f := fOddReal)
        (hsup_cont (fun k t ↦ stairLine (2 * k.1 + 1) t)
          (fun k ↦ by unfold stairLine; fun_prop) s6 hs6).continuousOn
        fun t ht ↦ ArrivalFn.toRealFun_ofReal _ _ _ ht
    · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num
    · intro u v hu huv hdisj
      have hmid_mem : ∃ k : Fin 6, (0 < k.1 → (2 * k.1 + 1 : ℝ) ≤ (u + v) / 2) ∧
          (k.1 < 5 → (u + v) / 2 ≤ (2 * k.1 + 3 : ℝ)) := by
        by_cases h3 : (u + v) / 2 ≤ 3
        · exact ⟨0, fun h ↦ by omega, fun _ ↦ by norm_num; linarith⟩
        by_cases h5 : (u + v) / 2 ≤ 5
        · exact ⟨1, fun _ ↦ by norm_num; linarith, fun _ ↦ by norm_num; linarith⟩
        by_cases h7 : (u + v) / 2 ≤ 7
        · exact ⟨2, fun _ ↦ by norm_num; linarith, fun _ ↦ by norm_num; linarith⟩
        by_cases h9 : (u + v) / 2 ≤ 9
        · exact ⟨3, fun _ ↦ by norm_num; linarith, fun _ ↦ by norm_num; linarith⟩
        by_cases h11 : (u + v) / 2 ≤ 11
        · exact ⟨4, fun _ ↦ by norm_num; linarith, fun _ ↦ by norm_num; linarith⟩
        exact ⟨5, fun _ ↦ by norm_num; linarith, fun h ↦ by omega⟩
      obtain ⟨k, hk_lo, hk_hi⟩ := hmid_mem
      have hu_ge : 0 < k.1 → (2 * k.1 + 1 : ℝ) ≤ u := by
        intro hkpos
        by_contra hlt
        push Not at hlt
        have hmem : (2 * k.1 + 1 : ℝ) ∈ ({3, 5, 7, 9, 11} : Finset ℝ) := by
          rcases k with ⟨kv, hkv⟩
          interval_cases kv <;> norm_num at hkpos ⊢
        exact hdisj (2 * k.1 + 1 : ℝ) hmem ⟨hlt, by linarith [hk_lo hkpos]⟩
      have hv_le : k.1 < 5 → v ≤ (2 * k.1 + 3 : ℝ) := by
        intro hk5
        by_contra hlt
        push Not at hlt
        have hmem : (2 * k.1 + 3 : ℝ) ∈ ({3, 5, 7, 9, 11} : Finset ℝ) := by
          rcases k with ⟨kv, hkv⟩
          interval_cases kv <;> norm_num at hk5 ⊢
        exact hdisj (2 * k.1 + 3 : ℝ) hmem ⟨by linarith [hk_hi hk5], hlt⟩
      refine ⟨(3 : ℝ) ^ (2 * k.1 + 1),
        (3 : ℝ) ^ (2 * k.1 + 1) * (1 / 4 - (2 * k.1 + 1 : ℝ)) + 10, fun x hux hxv ↦ ?_⟩
      dsimp only [fOdd]
      rw [ArrivalFn.toRealFun_ofReal _ _ _ (by linarith),
        hOdd_eq k x (fun hk0 ↦ by linarith [hu_ge hk0]) (fun hk5 ↦ by linarith [hv_le hk5])]
      unfold stairLine; push_cast; ring
  have hcard5 : ∀ a b c d e : ℝ, ({a, b, c, d, e} : Finset ℝ).card ≤ 5 := by
    intro a b c d e
    have h1 := Finset.card_insert_le a ({b, c, d, e} : Finset ℝ)
    have h2 := Finset.card_insert_le b ({c, d, e} : Finset ℝ)
    have h3 := Finset.card_insert_le c ({d, e} : Finset ℝ)
    have h4 := Finset.card_insert_le d ({e} : Finset ℝ)
    rw [Finset.card_singleton] at h4
    omega
  have hfEven_bp : fEven.breakpointCount ≤ 5 := by
    rw [ArrivalFn.breakpointCount_eq_ncard,
      ArrivalFn.breakpointSet_of_isFinite (ArrivalFn.isFinite_ofReal _ _ _)]
    exact (Set.ncard_le_ncard hEven_knots.breakpointSet_subset (Finset.finite_toSet _)).trans
      (by rw [Set.ncard_coe_finset]; exact hcard5 _ _ _ _ _)
  have hfOdd_bp : fOdd.breakpointCount ≤ 5 := by
    rw [ArrivalFn.breakpointCount_eq_ncard,
      ArrivalFn.breakpointSet_of_isFinite (ArrivalFn.isFinite_ofReal _ _ _)]
    exact (Set.ncard_le_ncard hOdd_knots.breakpointSet_subset (Finset.finite_toSet _)).trans
      (by rw [Set.ncard_coe_finset]; exact hcard5 _ _ _ _ _)
  -- Build `G` on `K_3` (`Fin 3`): `0 → 2` has `fEven`, `1 → 2` has `fOdd`, all other edges `id`
  let G : TDGraph (Fin 3) :=
    { graph := ⊤
      arrival := fun u v ↦
        if u = v then ArrivalFn.infty
        else if u = 0 ∧ v = 2 then fEven
        else if u = 1 ∧ v = 2 then fOdd
        else ArrivalFn.id
      arrival_eq_infty_of_not_adj := fun u v h ↦ by
        have huv : u = v := by by_contra hne; exact h hne
        simp only [huv, ↓reduceIte] }
  -- Helper: in ANY `H : TDGraph (Fin 3)` with `H.graph = ⊤`, `endToEndArrival 0 2` is the
  -- pointwise minimum of the 2 simple paths `0 → 2` and `0 → 1 → 2`!
  have htri_eval : ∀ (H : TDGraph (Fin 3)), H.graph = ⊤ →
      H.endToEndArrival 0 2 = (H.arrival 0 2).pointMin ((H.arrival 1 2).comp (H.arrival 0 1)) := by
    intro H hH
    have hadj02 : H.graph.Adj 0 2 := by rw [hH]; decide
    have hadj01 : H.graph.Adj 0 1 := by rw [hH]; decide
    have hadj12 : H.graph.Adj 1 2 := by rw [hH]; decide
    apply ArrivalFn.ext_apply
    intro t
    apply le_antisymm
    · rw [ArrivalFn.pointMin_apply]
      refine le_min (H.endToEndArrival_le_arrival 0 2 t) ?_
      have hwalk := H.endToEndArrival_le_walkArrival (.cons hadj01 (.cons hadj12 .nil)) t
      simpa only [TDGraph.walkArrival_cons, TDGraph.walkArrival_nil, ArrivalFn.id_comp] using hwalk
    · rw [TDGraph.endToEndArrival_eq_iInf_walk, ArrivalFn.iInf_apply]
      refine le_iInf fun p ↦ ?_
      have hsub := H.walkArrival_bypass_le p t
      refine le_trans ?_ hsub
      have hw : p.bypass.IsPath := p.bypass_isPath
      generalize hq : p.bypass = w at hw ⊢
      cases w with
      | @cons a b c hab r =>
        have hb : b = 1 ∨ b = 2 := by
          have hne : (0 : Fin 3) ≠ b := hab.ne
          omega
        rcases hb with rfl | rfl
        · cases r with
          | @cons x y z hxy r' =>
            have hy : y = 2 := by
              have hnodup := hw.support_nodup
              simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons] at hnodup
              have hne1 : (1 : Fin 3) ≠ y := hxy.ne
              have hne0 : (0 : Fin 3) ≠ y := fun h ↦
                hnodup.1 (Or.inr (h ▸ SimpleGraph.Walk.start_mem_support r'))
              omega
            subst hy
            rw [TDGraph.walkArrival_cons, TDGraph.walkArrival_cons, ArrivalFn.pointMin_apply]
            refine le_trans (min_le_right _ _) ?_
            rw [ArrivalFn.comp_apply, ArrivalFn.comp_apply, ArrivalFn.comp_apply]
            exact (H.walkArrival r').le_apply _
        · rw [TDGraph.walkArrival_cons, ArrivalFn.pointMin_apply]
          refine le_trans (min_le_left _ _) ?_
          rw [ArrivalFn.comp_apply]
          exact (H.walkArrival r).le_apply _
  refine ⟨G, ?_, ?_, ?_, ?_⟩
  · -- `G.IsPLEdges`
    rw [TDGraph.isPLEdges_iff]
    intro u v
    dsimp only [G]
    split_ifs
    · exact ArrivalFn.isPiecewiseLinear_infty
    · exact ArrivalFn.isPiecewiseLinear_iff.mpr
        (Or.inr ⟨ArrivalFn.isFinite_ofReal _ _ _, IsPLOnIci.of_knots hEven_knots⟩)
    · exact ArrivalFn.isPiecewiseLinear_iff.mpr
        (Or.inr ⟨ArrivalFn.isFinite_ofReal _ _ _, IsPLOnIci.of_knots hOdd_knots⟩)
    · exact ArrivalFn.isPiecewiseLinear_id
  · -- `G.totalPieces ≤ 16`
    rw [TDGraph.totalPieces_eq, TDGraph.totalEdgeBreakpoints_eq]
    have hedge_card : (Finset.univ.filter fun p : Fin 3 × Fin 3 ↦
        (⊤ : SimpleGraph (Fin 3)).Adj p.1 p.2).card = 6 := by
      decide
    change (∑ u : Fin 3, ∑ v : Fin 3, (G.arrival u v).breakpointCount) +
      (Finset.univ.filter fun p : Fin 3 × Fin 3 ↦ (⊤ : SimpleGraph (Fin 3)).Adj p.1 p.2).card ≤ 16
    rw [hedge_card]
    have hsum : (∑ u : Fin 3, ∑ v : Fin 3, (G.arrival u v).breakpointCount) =
        fEven.breakpointCount + fOdd.breakpointCount := by
      simp only [Fin.sum_univ_three, G, ↓reduceIte, ArrivalFn.breakpointCount_infty]
      norm_num
    omega
  · -- `18 ≤ (G.endToEndArrival 0 2).breakpointCount`: `{2..10}` + `{2.25..10.25}`
    have hG_eq : G.endToEndArrival 0 2 = fEven.pointMin fOdd := by
      rw [htri_eval G rfl]
      have h02 : G.arrival 0 2 = fEven := rfl
      have h12 : G.arrival 1 2 = fOdd := rfl
      have h01 : G.arrival 0 1 = ArrivalFn.id := rfl
      rw [h02, h12, h01, ArrivalFn.comp_id]
    rw [hG_eq]
    have hfin_min : (fEven.pointMin fOdd).IsFinite :=
      (ArrivalFn.isFinite_ofReal _ _ _).pointMin_left
    have hmin_real : ∀ t : ℝ, 0 ≤ t →
        (fEven.pointMin fOdd).toRealFun t = min (fEvenReal t) (fOddReal t) := by
      intro t ht
      rw [ArrivalFn.toRealFun_pointMin (ArrivalFn.isFinite_ofReal _ _ _)
        (ArrivalFn.isFinite_ofReal _ _ _) ht,
        ArrivalFn.toRealFun_ofReal _ _ _ ht, ArrivalFn.toRealFun_ofReal _ _ _ ht]
    -- On `(r, r + 1/4)` (`r ∈ {2..10}`), `min = stairLine r`;
    -- on `(r + 1/4, r + 1)`, `min = stairLine (r - 1)`!
    have hon_Ioo : ∀ (r : ℕ), 2 ≤ r → r ≤ 10 →
        (∀ x : ℝ, (r : ℝ) < x → x < (r : ℝ) + 1 / 4 →
          (fEven.pointMin fOdd).toRealFun x = stairLine r x) ∧
        (∀ x : ℝ, (r : ℝ) + 1 / 4 < x → x < (r : ℝ) + 1 →
          (fEven.pointMin fOdd).toRealFun x = stairLine (r - 1) x) := by
      intro r hr2 hr10
      have hpair : ∀ x : ℝ, (r : ℝ) < x → x < (r : ℝ) + 1 →
          min (fEvenReal x) (fOddReal x) = min (stairLine r x) (stairLine (r - 1) x) := by
        intro x hx1 hx2
        rcases Nat.even_or_odd' r with ⟨k, rfl | rfl⟩
        · have hk5 : k ≤ 5 := by omega
          have hk1 : 1 ≤ k := by omega
          have he := hEven_eq ⟨k, by omega⟩ x (by exact_mod_cast le_of_lt hx1)
            (fun _ ↦ by push_cast at hx2 ⊢; linarith)
          have ho := hOdd_eq ⟨k - 1, by omega⟩ x
            (fun _ ↦ by
              have hcast : (2 * ((k - 1 : ℕ) : ℝ) + 1) ≤ (2 * k : ℝ) := by
                exact_mod_cast (by omega : 2 * (k - 1) + 1 ≤ 2 * k)
              push_cast at hx1 ⊢
              linarith)
            (fun _ ↦ by
              have hcast : (2 * (k : ℝ) + 1) ≤ (2 * ((k - 1 : ℕ) : ℝ) + 3) := by
                exact_mod_cast (by omega : 2 * k + 1 ≤ 2 * (k - 1) + 3)
              push_cast at hx2 ⊢
              linarith)
          have heq1 : 2 * (k - 1) + 1 = 2 * k - 1 := by omega
          rw [he, ho, heq1]
        · have hk4 : k ≤ 4 := by omega
          have he := hEven_eq ⟨k, by omega⟩ x
            (by push_cast at hx1 ⊢; linarith)
            (fun _ ↦ by push_cast at hx2 ⊢; linarith)
          have ho := hOdd_eq ⟨k, by omega⟩ x
            (fun _ ↦ by push_cast at hx1 ⊢; linarith)
            (fun _ ↦ by push_cast at hx2 ⊢; linarith)
          have heq1 : 2 * k + 1 - 1 = 2 * k := by omega
          rw [he, ho, heq1, min_comm]
      constructor
      · intro x hx1 hx2
        have hx0 : 0 ≤ x := by have : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r; linarith
        rw [hmin_real x hx0, hpair x hx1 (by linarith)]
        refine min_eq_left ?_
        have hdiff := stairLine_step_one (r - 1) x
        have heq : r - 1 + 1 = r := by omega
        rw [heq] at hdiff
        have hcast : ((r - 1 : ℕ) : ℝ) + 5 / 4 = (r : ℝ) + 1 / 4 := by
          rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]; ring
        rw [hcast] at hdiff
        have h3 : (0 : ℝ) < (3 : ℝ) ^ (r - 1) := by positivity
        nlinarith
      · intro x hx1 hx2
        have hx0 : 0 ≤ x := by have : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r; linarith
        rw [hmin_real x hx0, hpair x (by linarith) hx2]
        refine min_eq_right ?_
        have hdiff := stairLine_step_one (r - 1) x
        have heq : r - 1 + 1 = r := by omega
        rw [heq] at hdiff
        have hcast : ((r - 1 : ℕ) : ℝ) + 5 / 4 = (r : ℝ) + 1 / 4 := by
          rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]; ring
        rw [hcast] at hdiff
        have h3 : (0 : ℝ) < (3 : ℝ) ^ (r - 1) := by positivity
        nlinarith
    -- Also need `(1.25, 2)` for left side of `r = 2`: on `(1.25, 2)`, `min = stairLine 0`!
    have hon_12 : ∀ x : ℝ, (5 / 4 : ℝ) < x → x < 2 →
        (fEven.pointMin fOdd).toRealFun x = stairLine 0 x := by
      intro x hx1 hx2
      rw [hmin_real x (by linarith)]
      have he := hEven_eq 0 x (by norm_num; linarith) (fun _ ↦ by norm_num; linarith)
      have ho := hOdd_eq 0 x (fun h ↦ by omega) (fun _ ↦ by norm_num; linarith)
      rw [he, ho]
      simp only [Fin.val_zero, Nat.mul_zero, zero_add]
      refine min_eq_left ?_
      have hdiff := stairLine_step_one 0 x
      norm_num at hdiff
      linarith
    -- Collect 18 explicit breakpoints: `r` and `r + 1/4` for `r ∈ {2, ..., 10}`
    let S_bp : Finset ℝ :=
      (Finset.Icc 2 10).image (fun r : ℕ ↦ (r : ℝ)) ∪
      (Finset.Icc 2 10).image (fun r : ℕ ↦ (r : ℝ) + 1 / 4)
    have hS_sub : (S_bp : Set ℝ) ⊆ (fEven.pointMin fOdd).breakpointSet := by
      rw [ArrivalFn.breakpointSet_of_isFinite hfin_min]
      intro t ht
      rw [Finset.mem_coe, Finset.mem_union] at ht
      rcases ht with h1 | h2
      · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨hr2, hr10⟩ := Finset.mem_Icc.mp hr
        have hright := (hon_Ioo r hr2 hr10).1
        have hleft : ∀ x : ℝ, (r : ℝ) - 3 / 4 < x → x < (r : ℝ) →
            (fEven.pointMin fOdd).toRealFun x = stairLine (r - 2) x := by
          rcases eq_or_lt_of_le hr2 with rfl | hr3
          · intro x hx1 hx2
            exact hon_12 x (by norm_num at hx1 ⊢; linarith) (by norm_num at hx2 ⊢; linarith)
          · intro x hx1 hx2
            have hprev := (hon_Ioo (r - 1) (by omega) (by omega)).2 x
              (by rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]; linarith)
              (by rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]; linarith)
            have heq : r - 1 - 1 = r - 2 := by omega
            rwa [heq] at hprev
        refine (isBreakpoint_of_left_right_affine_iff (u := (r : ℝ) - 3 / 4) (v := (r : ℝ) + 1 / 4)
          (a₁ := (3 : ℝ) ^ (r - 2)) (b₁ := (3 : ℝ) ^ (r - 2) * (1 / 4 - ((r - 2 : ℕ) : ℝ)) + 10)
          (a₂ := (3 : ℝ) ^ r) (b₂ := (3 : ℝ) ^ r * (1 / 4 - (r : ℝ)) + 10)
          (by positivity) (by linarith) (by linarith)
          (fun x hx1 hx2 ↦ by rw [hleft x hx1 hx2]; unfold stairLine; ring)
          (fun x hx1 hx2 ↦ by rw [hright x hx1 hx2]; unfold stairLine; ring)).mpr ?_
        have hlt : (3 : ℝ) ^ (r - 2) < (3 : ℝ) ^ r :=
          pow_lt_pow_right₀ (by norm_num) (by omega)
        exact ne_of_lt hlt
      · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp h2
        obtain ⟨hr2, hr10⟩ := Finset.mem_Icc.mp hr
        have hleft := (hon_Ioo r hr2 hr10).1
        have hright := (hon_Ioo r hr2 hr10).2
        refine (isBreakpoint_of_left_right_affine_iff (u := (r : ℝ)) (v := (r : ℝ) + 1)
          (a₁ := (3 : ℝ) ^ r) (b₁ := (3 : ℝ) ^ r * (1 / 4 - (r : ℝ)) + 10)
          (a₂ := (3 : ℝ) ^ (r - 1)) (b₂ := (3 : ℝ) ^ (r - 1) * (1 / 4 - ((r - 1 : ℕ) : ℝ)) + 10)
          (by positivity) (by linarith) (by linarith)
          (fun x hx1 hx2 ↦ by rw [hleft x hx1 hx2]; unfold stairLine; ring)
          (fun x hx1 hx2 ↦ by rw [hright x hx1 hx2]; unfold stairLine; ring)).mpr ?_
        have hgt : (3 : ℝ) ^ (r - 1) < (3 : ℝ) ^ r :=
          pow_lt_pow_right₀ (by norm_num) (by omega)
        exact ne_of_gt hgt
    have hdisj_S : Disjoint ((Finset.Icc 2 10).image (fun r : ℕ ↦ (r : ℝ)))
        ((Finset.Icc 2 10).image (fun r : ℕ ↦ (r : ℝ) + 1 / 4)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨r₁, _, rfl⟩ := Finset.mem_image.mp hx1
      obtain ⟨r₂, _, heq⟩ := Finset.mem_image.mp hx2
      have h4 : (4 * r₁ : ℝ) = (4 * r₂ + 1 : ℝ) := by linarith
      have h4n : 4 * r₁ = 4 * r₂ + 1 := by exact_mod_cast h4
      omega
    have hS_card : S_bp.card = 18 := by
      rw [Finset.card_union_of_disjoint hdisj_S,
        Finset.card_image_of_injective _ Nat.cast_injective,
        Finset.card_image_of_injective _ (fun a b h ↦ Nat.cast_injective (add_right_cancel h))]
      decide
    have hfin_bp : (fEven.pointMin fOdd).breakpointSet.Finite := by
      rw [ArrivalFn.breakpointSet_of_isFinite hfin_min]
      have hEven_pl : fEven.IsPiecewiseLinear := ArrivalFn.isPiecewiseLinear_iff.mpr
        (Or.inr ⟨ArrivalFn.isFinite_ofReal _ _ _, IsPLOnIci.of_knots hEven_knots⟩)
      have hOdd_pl : fOdd.IsPiecewiseLinear := ArrivalFn.isPiecewiseLinear_iff.mpr
        (Or.inr ⟨ArrivalFn.isFinite_ofReal _ _ _, IsPLOnIci.of_knots hOdd_knots⟩)
      rcases ArrivalFn.isPiecewiseLinear_iff.mp (hEven_pl.pointMin hOdd_pl) with
        hinf | ⟨_, hpl⟩
      · exact (ArrivalFn.not_isFinite_infty (hinf ▸ hfin_min)).elim
      · exact hpl.finite_breakpoints
    rw [ArrivalFn.breakpointCount_eq_ncard]
    calc
      18 = S_bp.card := hS_card.symm
      _ = (S_bp : Set ℝ).ncard := (Set.ncard_coe_finset S_bp).symm
      _ ≤ (fEven.pointMin fOdd).breakpointSet.ncard := Set.ncard_le_ncard hS_sub hfin_bp
  · -- Every linear-edge `G'` on `K_3` has `(G'.endToEndArrival 0 2).breakpointCount ≤ 1`
    intro G' hG' hlin
    rw [htri_eval G' hG']
    have hlin02 : (G'.arrival 0 2).IsLinear := hlin.apply 0 2
    have hlin_comp : ((G'.arrival 1 2).comp (G'.arrival 0 1)).IsLinear := by
      rcases ArrivalFn.isLinear_iff.mp (hlin.apply 0 1) with h1 | ⟨a₁, b₁, ha₁, hb₁, h1⟩
      · rw [h1, ArrivalFn.comp_infty]; exact ArrivalFn.isLinear_infty
      · rcases ArrivalFn.isLinear_iff.mp (hlin.apply 1 2) with h2 | ⟨a₂, b₂, ha₂, hb₂, h2⟩
        · rw [h2, ArrivalFn.infty_comp]; exact ArrivalFn.isLinear_infty
        · rw [h1, h2]
          refine ArrivalFn.isLinear_iff.mpr (Or.inr ⟨a₂ * a₁, a₂ * b₁ + b₂, by nlinarith,
            by nlinarith, ArrivalFn.ext_apply fun t ↦ ?_⟩)
          cases t with
          | top => simp only [ArrivalFn.map_top]
          | coe x =>
            have hx : ((x : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (x : ℝ) := ENNReal.ofReal_coe_nnreal.symm
            rw [hx, ArrivalFn.comp_apply, ArrivalFn.affine_apply_ofReal (ht := x.coe_nonneg),
              ArrivalFn.affine_apply_ofReal (ht := by nlinarith [x.coe_nonneg]),
              ArrivalFn.affine_apply_ofReal (ht := x.coe_nonneg)]
            congr 1; ring
    -- Min of two linear arrival functions has at most 1 breakpoint (i.e. `pieceCount ≤ 2`)
    have heq : (G'.arrival 0 2).pointMin ((G'.arrival 1 2).comp (G'.arrival 0 1)) =
        ArrivalFn.finsetInf ({true, false} : Finset Bool)
          (fun b ↦ if b then G'.arrival 0 2 else (G'.arrival 1 2).comp (G'.arrival 0 1)) := by
      apply ArrivalFn.ext_apply; intro t
      simp only [ArrivalFn.pointMin_apply, ArrivalFn.finsetInf_apply, Finset.inf_insert,
        Finset.inf_singleton, ↓reduceIte, Bool.false_eq_true]
    rw [heq]
    have hpc := (ArrivalFn.isPiecewiseLinear_and_pieceCount_finsetInf_le
      ({true, false} : Finset Bool)
      (fun b ↦ if b then G'.arrival 0 2 else (G'.arrival 1 2).comp (G'.arrival 0 1)) 0
      (fun b _ ↦ by
        cases b
        · exact hlin_comp.isPiecewiseLinear
        · exact hlin02.isPiecewiseLinear)
      (fun b _ ↦ by
        cases b
        · exact le_of_eq (ArrivalFn.breakpointCount_eq_zero_of_isLinear hlin_comp)
        · exact le_of_eq (ArrivalFn.breakpointCount_eq_zero_of_isLinear hlin02))).2
      ⟨true, Finset.mem_insert_self _ _⟩
    have hcard : ({true, false} : Finset Bool).card = 2 := by decide
    rw [ArrivalFn.pieceCount_eq, hcard] at hpc
    omega

end Papers.arxiv_1706_01508
