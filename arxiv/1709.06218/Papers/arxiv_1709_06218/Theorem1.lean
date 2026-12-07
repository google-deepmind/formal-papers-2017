module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Delfosse, Naomi H. Nickerson,
   "Almost-linear time decoding algorithm for topological codes", arXiv:1709.06218,
   https://arxiv.org/abs/1709.06218, DOI: https://doi.org/10.22331/q-2021-12-02-595. Original
   paper copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1709_06218.ClusterGrowth

import Mathlib.Data.Finset.SymmDiff
import Mathlib.Tactic.FinCases

/-!
# Theorem 1 (Worst-Case Correctness of the Union-Find Decoder) and Section 5 Weighted Growth

This module proves **Theorem 1** (`main.tex:429-459`) of Nicolas Delfosse and Naomi H.
Nickerson, *"Almost-linear time decoding algorithm for topological codes"* (`arXiv:1709.06218`),
together with the **Section 5 Weighted Growth** variant (`main.tex:730-750`) and a general
tightness theorem showing that the bound `t + 2 * s < d` is sharp on `toricCode2DGraph q hq` for
every `q ≥ 2` and every `t + 2 * s = q`.

## Main definitions

* `Papers.arxiv_1709_06218.GraphCSSCode.clusterBoundarySize` / `weightedGrowthStep` /
  `weightedGrowthValidate` / `weightedGrowthDecoder`: Section 5 Weighted Growth Union-Find
  decoder growing an odd cluster of smallest boundary size at each step.

## Main results

* `GraphCSSCode.correct_of_hasBoundedForest`: any validated half-edge erasure `H` satisfying
  `HasBoundedForest` and `AllHalfClustersEven` yields a stabilizer-equivalent correction whenever
  `(ε₀.card + 2 * (err \ ε₀).card : ℕ∞) < G.code.zDistENat`.
* `GraphCSSCode.naiveUFDecoder_correct`, `GraphCSSCode.naiveUFDecoder_correct_of_distENat`,
  `naiveUFDecoder_correct_toricCode2D`: **Theorem 1** (`main.tex:429-459`) for Algorithm 1 on
  arbitrary `GraphCSSCode` instances and on Kitaev's 2D toric code (`t + 2 * s < q`).
* `GraphCSSCode.naiveUFDecoder_correct_purePauli`,
  `GraphCSSCode.naiveUFDecoder_correct_pureErasure`: pure-Pauli (`2 * s < d`) and pure-erasure
  (`t < d`) corollaries.
* `GraphCSSCode.weightedGrowthDecoder_syndrome`, `GraphCSSCode.weightedGrowthDecoder_correct`,
  `weightedGrowthDecoder_correct_toricCode2D`: syndrome consistency and Theorem 1 correctness for
  the Section 5 Weighted Growth decoder.
* `theorem1_tight_toricCode2D`: sharpness of `t + 2 * s < d` at `t + 2 * s = q` for every decoder
  on `toricCode2DGraph q hq` (`q ≥ 2`).
-/

public section

namespace Papers.arxiv_1709_06218

open QuantumCoding
open scoped symmDiff

/-! ### Graph-Theoretic Helpers: Simple-Path Degrees and Bipartite Parity -/

section PathAndCycleHelpers

variable {α : Type*}

private lemma mapLe_support' {T T' : SimpleGraph α} (hle : T ≤ T') :
    ∀ {u v : α} (q : T.Walk u v), (q.mapLe hle).support = q.support
  | _, _, .nil => rfl
  | _, _, .cons _ q' => congrArg (List.cons _) (mapLe_support' hle q')

private lemma mapLe_edges' {T T' : SimpleGraph α} (hle : T ≤ T') :
    ∀ {u v : α} (q : T.Walk u v), (q.mapLe hle).edges = q.edges
  | _, _, .nil => rfl
  | _, _, .cons _ q' => congrArg (List.cons _) (mapLe_edges' hle q')

private lemma path_incident_edges_length [DecidableEq α] {G : SimpleGraph α}
    {a b : α} (p : G.Walk a b) (hp : p.IsPath) (x : α) :
    (p.edges.filter fun s : Sym2 α ↦ decide (x ∈ s)).length =
      if x ∉ p.support then 0
      else if a = b then 0
      else if x = a ∨ x = b then 1
      else 2 := by
  induction p with
  | nil =>
    simp only [SimpleGraph.Walk.edges_nil, List.filter_nil, List.length_nil, ↓reduceIte]
    split_ifs <;> rfl
  | @cons a b' b hab q ih =>
    have hq : q.IsPath := hp.of_cons
    have ha_not_q : a ∉ q.support := (List.nodup_cons.mp hp.support_nodup).1
    have hab'_ne : a ≠ b' := G.ne_of_adj hab
    have hab_ne : a ≠ b := fun h => ha_not_q (h ▸ SimpleGraph.Walk.end_mem_support q)
    rw [SimpleGraph.Walk.edges_cons, List.filter_cons]
    have hih := ih hq
    by_cases hxa : x = a
    · subst hxa
      have hmem : x ∈ s(x, b') := Sym2.mem_mk_left x b'
      have hsupp : x ∈ (SimpleGraph.Walk.cons hab q).support := by
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons, true_or]
      simp only [hmem, decide_true, List.length_cons, hih, ha_not_q, not_false_eq_true, ↓reduceIte,
        hsupp, not_true_eq_false, hab_ne, true_or]
    · by_cases hxb' : x = b'
      · subst hxb'
        have hmem : x ∈ s(a, x) := Sym2.mem_mk_right a x
        have hq_supp : x ∈ q.support := SimpleGraph.Walk.start_mem_support q
        have hp_supp : x ∈ (SimpleGraph.Walk.cons hab q).support := by
          simp only [SimpleGraph.Walk.support_cons, List.mem_cons]
          exact Or.inr hq_supp
        simp only [hmem, decide_true, List.length_cons, hih, hq_supp, not_true_eq_false, ↓reduceIte,
          hp_supp, hab_ne, hxa, false_or]
        by_cases hxb : x = b
        · simp only [hxb, ↓reduceIte]
        · simp only [hxb, ↓reduceIte, true_or]
      · have hnot_mem : x ∉ s(a, b') := by
          rw [Sym2.mem_iff]
          tauto
        simp only [hnot_mem, decide_false, Bool.false_eq_true, ↓reduceIte, hih]
        have hsupp_iff : x ∈ (SimpleGraph.Walk.cons hab q).support ↔ x ∈ q.support := by
          simp only [SimpleGraph.Walk.support_cons, List.mem_cons, hxa, false_or]
        by_cases hq_supp : x ∈ q.support
        · have hb'b_ne : b' ≠ b := by
            intro heq
            subst heq
            cases q with
            | nil =>
              rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hq_supp
              exact hxb' hq_supp
            | cons _ q' =>
              exact (List.nodup_cons.mp hq.support_nodup).1 (SimpleGraph.Walk.end_mem_support q')
          have hp_supp : x ∈ (SimpleGraph.Walk.cons hab q).support := hsupp_iff.mpr hq_supp
          simp only [hq_supp, not_true_eq_false, ↓reduceIte, hb'b_ne, hxb', false_or, hp_supp,
            hab_ne, hxa]
        · have hp_not_supp : x ∉ (SimpleGraph.Walk.cons hab q).support := mt hsupp_iff.mp hq_supp
          simp only [hq_supp, not_false_eq_true, ↓reduceIte, hp_not_supp]

private lemma path_incident_edges_card [DecidableEq α] {G : SimpleGraph α}
    {a b : α} (p : G.Walk a b) (hp : p.IsPath) (x : α) :
    (p.edges.toFinset.filter fun s : Sym2 α ↦ x ∈ s).card =
      if x ∉ p.support then 0
      else if a = b then 0
      else if x = a ∨ x = b then 1
      else 2 := by
  have hfilt : p.edges.toFinset.filter (fun s : Sym2 α ↦ x ∈ s) =
      (p.edges.filter fun s : Sym2 α ↦ decide (x ∈ s)).toFinset := by
    ext s
    simp only [Finset.mem_filter, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
  rw [hfilt, List.toFinset_card_of_nodup (hp.edges_nodup.filter _)]
  exact path_incident_edges_length p hp x

end PathAndCycleHelpers

namespace GraphCSSCode

variable {V E F : Type*}

private def bipartiteColor : V ⊕ E → Bool
  | .inl _ => false
  | .inr _ => true

private lemma subdiv_walk_length_parity {G : GraphCSSCode V E F} {T : SimpleGraph (V ⊕ E)}
    (hT : T ≤ G.subdivGraph) :
    ∀ {x y : V ⊕ E} (p : T.Walk x y),
      (bipartiteColor x = bipartiteColor y → Even p.length) ∧
      (bipartiteColor x ≠ bipartiteColor y → Odd p.length)
  | x, _, .nil => ⟨fun _ => ⟨0, rfl⟩, fun h => False.elim (h rfl)⟩
  | x, y, @SimpleGraph.Walk.cons _ _ _ z _ hxz q => by
    have hflip : bipartiteColor x ≠ bipartiteColor z := by
      have hadj := hT hxz
      cases x <;> cases z
      · exact False.elim ((G.subdivGraph_adj_inl_inl _ _).mp hadj)
      · simp [bipartiteColor]
      · simp [bipartiteColor]
      · exact False.elim ((G.subdivGraph_adj_inr_inr _ _).mp hadj)
    obtain ⟨ih_eq, ih_ne⟩ := subdiv_walk_length_parity hT q
    have hbool : ∀ a b c : Bool, a ≠ b → ((a = c ↔ b ≠ c) ∧ (a ≠ c ↔ b = c)) := by
      decide
    obtain ⟨h1, h2⟩ := hbool (bipartiteColor x) (bipartiteColor z) (bipartiteColor y) hflip
    refine ⟨fun hxy => ?_, fun hxy => ?_⟩
    · obtain ⟨k, hk⟩ := ih_ne (h1.mp hxy)
      exact ⟨k + 1, by simp only [SimpleGraph.Walk.length_cons]; omega⟩
    · obtain ⟨k, hk⟩ := ih_eq (h2.mp hxy)
      exact ⟨k, by simp only [SimpleGraph.Walk.length_cons]; omega⟩

private lemma fullHalfEdges_symmDiff [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : GraphCSSCode V E F) (A B : Finset E) :
    G.fullHalfEdges (A ∆ B) = G.fullHalfEdges A ∆ G.fullHalfEdges B := by
  ext h
  simp only [mem_fullHalfEdges_iff, Finset.mem_symmDiff]

private lemma fullHalfEdges_mono [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : GraphCSSCode V E F) {A B : Finset E} (h : A ⊆ B) :
    G.fullHalfEdges A ⊆ G.fullHalfEdges B := fun _ hh =>
  (mem_fullHalfEdges_iff G B _).mpr (h ((mem_fullHalfEdges_iff G A _).mp hh))

private lemma fullHalfEdges_fullEdges_subset [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : GraphCSSCode V E F) (H : Finset (HalfEdge G)) :
    G.fullHalfEdges (G.fullEdges H) ⊆ H := by
  intro h hh
  have he : h.edge ∈ G.fullEdges H := (mem_fullHalfEdges_iff G _ h).mp hh
  exact (mem_fullEdges_iff G H h.edge).mp he h.vertex h.mem_ends

/-! ### Union Spanning-Forest Diameter Bound -/

/-- Extending the bounded forest `T` of a validated erasure `H` to a spanning forest `T_U` of
`U := H ∪ G.fullHalfEdges err` yields a spanning forest whose every simple path has length at
most `2 * (ε₀.card + 2 * (err \ ε₀).card)` half-edges. -/
theorem exists_union_forest_bounded [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : GraphCSSCode V E F} {ε₀ err : Finset E} {H : Finset (HalfEdge G)}
    (hinit : G.fullHalfEdges ε₀ ⊆ H)
    (hBF : G.HasBoundedForest ε₀ err H) :
    let U := H ∪ G.fullHalfEdges err
    ∃ T_U : SimpleGraph (V ⊕ E),
      T_U ≤ G.halfEdgeGraph U ∧
      T_U.IsAcyclic ∧
      (∀ x y : V ⊕ E, (G.halfEdgeGraph U).Reachable x y ↔ T_U.Reachable x y) ∧
      (∀ x y : V ⊕ E, ∀ p : T_U.Walk x y, p.IsPath →
        p.length ≤ 2 * (ε₀.card + 2 * (err \ ε₀).card)) := by
  classical
  dsimp only
  let U := H ∪ G.fullHalfEdges err
  obtain ⟨T, hTle, hTacyc, hTreach, hTbound⟩ := (G.hasBoundedForest_iff ε₀ err H).mp hBF
  have hHU : H ⊆ U := Finset.subset_union_left
  obtain ⟨T_U, hTTU, hTU_le, hTU_acyc, hTU_reach⟩ :=
    exists_spanningForest_extend_graph (hTle.trans (G.halfEdgeGraph_mono hHU)) hTacyc
  refine ⟨T_U, hTU_le, hTU_acyc, hTU_reach, fun x y p hp => ?_⟩
  let S := G.fullHalfEdges (err \ ε₀)
  let B : T.ConnectedComponent → ℕ := fun c =>
    2 * compErasureCount T ε₀ c.out + 2 * G.compHalfErrorCount T (H ∩ S) c.out
  have hB : ∀ u v (q : T.Walk u v), q.IsPath → q.length ≤ B (T.connectedComponentMk u) := by
    intro u v q hq
    have hru : T.Reachable u (T.connectedComponentMk u).out :=
      SimpleGraph.ConnectedComponent.exact
        (Quot.out_eq (T.connectedComponentMk u)).symm
    have ht_eq :
        compErasureCount T ε₀ u = compErasureCount T ε₀ (T.connectedComponentMk u).out :=
      compErasureCount_eq_of_reachable hru
    have hh_eq : G.compHalfErrorCount T (H ∩ S) u =
        G.compHalfErrorCount T (H ∩ S) (T.connectedComponentMk u).out :=
      compHalfErrorCount_eq_of_reachable hru
    simpa only [B, S, ht_eq, hh_eq] using hTbound u v q hq
  let Cs := p.support.toFinset.image T.connectedComponentMk
  have hT_edges : (p.edges.filter fun e ↦ decide (e ∈ T.edgeSet)).length ≤ ∑ c ∈ Cs, B c :=
    forest_path_T_edges_bound hTTU hTU_acyc B hB p hp
  -- Disjointness across `T`-components bounds the `T`-edge sum by `2 * ε₀.card + 2 * (H ∩ S).card`.
  have hsum_t : ∑ c ∈ Cs, compErasureCount T ε₀ c.out ≤ ε₀.card :=
    sum_compErasureCount_le T ε₀ Cs
  have hsum_h : ∑ c ∈ Cs, G.compHalfErrorCount T (H ∩ S) c.out ≤ (H ∩ S).card :=
    G.sum_compHalfErrorCount_le T (H ∩ S) Cs
  -- Every non-`T` edge on `p` corresponds to a distinct half-edge in `S \ H`.
  have hnT_sub : (p.edges.filter fun e ↦ decide (e ∉ T.edgeSet)).toFinset ⊆
      (S \ H).image fun h ↦ s(.inl h.vertex, .inr h.edge) := by
    intro s hs
    rw [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hs
    obtain ⟨hs_p, hs_notT⟩ := hs
    have hs_TU : s ∈ T_U.edgeSet := SimpleGraph.Walk.edges_subset_edgeSet p hs_p
    have hs_U : s ∈ (G.halfEdgeGraph U).edgeSet := SimpleGraph.edgeSet_mono hTU_le hs_TU
    have hs_notH : s ∉ (G.halfEdgeGraph H).edgeSet := by
      intro hsH
      have hcontr : ∀ a b, s = s(a, b) → False := by
        intro a b hEq
        subst hEq
        have hadjTU : T_U.Adj a b := hs_TU
        have hrT : T.Reachable a b := (hTreach a b).mp (SimpleGraph.Adj.reachable hsH)
        obtain ⟨w⟩ := hrT
        have hq_lift : (w.toPath.1.mapLe hTTU).IsPath := by
          rw [SimpleGraph.Walk.isPath_def, mapLe_support']
          exact w.toPath.2.support_nodup
        have h1_path : (SimpleGraph.Walk.cons hadjTU .nil).IsPath :=
          SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [T_U.ne_of_adj hadjTU])
        have heq : (SimpleGraph.Walk.cons hadjTU .nil) = w.toPath.1.mapLe hTTU :=
          congrArg Subtype.val ((hTU_acyc.subsingleton_path a b).elim ⟨_, h1_path⟩ ⟨_, hq_lift⟩)
        have hmem_e : s(a, b) ∈ (w.toPath.1.mapLe hTTU).edges := by
          rw [← heq, SimpleGraph.Walk.edges_cons]
          exact List.mem_cons_self
        rw [mapLe_edges'] at hmem_e
        exact hs_notT (SimpleGraph.Walk.edges_subset_edgeSet w.toPath.1 hmem_e)
      induction s using Sym2.ind with
      | _ a b => exact hcontr a b rfl
    induction s using Sym2.ind with
    | _ a b =>
      cases a with
      | inl v =>
        cases b with
        | inl _ => exact False.elim ((G.halfEdgeGraph_adj_inl_inl U _ _).mp hs_U)
        | inr e =>
          obtain ⟨hv, hmemU⟩ := (G.halfEdgeGraph_adj_inl_inr U v e).mp hs_U
          have hnotH : (⟨e, v, hv⟩ : HalfEdge G) ∉ H :=
            fun h => hs_notH ((G.halfEdgeGraph_adj_inl_inr H v e).mpr ⟨hv, h⟩)
          have herr : e ∈ err :=
            (mem_fullHalfEdges_iff G err ⟨e, v, hv⟩).mp
              ((Finset.mem_union.mp hmemU).resolve_left hnotH)
          have hnot_ε₀ : e ∉ ε₀ :=
            fun he0 => hnotH (hinit ((mem_fullHalfEdges_iff G ε₀ ⟨e, v, hv⟩).mpr he0))
          have hmemS : (⟨e, v, hv⟩ : HalfEdge G) ∈ S :=
            (mem_fullHalfEdges_iff G (err \ ε₀) ⟨e, v, hv⟩).mpr
              (Finset.mem_sdiff.mpr ⟨herr, hnot_ε₀⟩)
          exact Finset.mem_image.mpr ⟨⟨e, v, hv⟩, Finset.mem_sdiff.mpr ⟨hmemS, hnotH⟩, rfl⟩
      | inr e =>
        cases b with
        | inr _ => exact False.elim ((G.halfEdgeGraph_adj_inr_inr U _ _).mp hs_U)
        | inl v =>
          obtain ⟨hv, hmemU⟩ := (G.halfEdgeGraph_adj_inr_inl U e v).mp hs_U
          have hnotH : (⟨e, v, hv⟩ : HalfEdge G) ∉ H :=
            fun h => hs_notH ((G.halfEdgeGraph_adj_inr_inl H e v).mpr ⟨hv, h⟩)
          have herr : e ∈ err :=
            (mem_fullHalfEdges_iff G err ⟨e, v, hv⟩).mp
              ((Finset.mem_union.mp hmemU).resolve_left hnotH)
          have hnot_ε₀ : e ∉ ε₀ :=
            fun he0 => hnotH (hinit ((mem_fullHalfEdges_iff G ε₀ ⟨e, v, hv⟩).mpr he0))
          have hmemS : (⟨e, v, hv⟩ : HalfEdge G) ∈ S :=
            (mem_fullHalfEdges_iff G (err \ ε₀) ⟨e, v, hv⟩).mpr
              (Finset.mem_sdiff.mpr ⟨herr, hnot_ε₀⟩)
          exact Finset.mem_image.mpr ⟨⟨e, v, hv⟩, Finset.mem_sdiff.mpr ⟨hmemS, hnotH⟩, Sym2.eq_swap⟩
  have hnT_len : (p.edges.filter fun e ↦ decide (e ∉ T.edgeSet)).length ≤ (S \ H).card := by
    calc (p.edges.filter fun e ↦ decide (e ∉ T.edgeSet)).length
        = (p.edges.filter fun e ↦ decide (e ∉ T.edgeSet)).toFinset.card :=
          (List.toFinset_card_of_nodup (hp.edges_nodup.filter _)).symm
      _ ≤ ((S \ H).image fun h ↦ s(.inl h.vertex, .inr h.edge)).card :=
          Finset.card_le_card hnT_sub
      _ ≤ (S \ H).card := Finset.card_image_le
  have hp_split : p.length =
      (p.edges.filter fun e ↦ decide (e ∈ T.edgeSet)).length +
      (p.edges.filter fun e ↦ decide (e ∉ T.edgeSet)).length := by
    rw [← SimpleGraph.Walk.length_edges p]
    have hpart : ∀ l : List (Sym2 (V ⊕ E)),
        l.length = (l.filter fun e ↦ decide (e ∈ T.edgeSet)).length +
          (l.filter fun e ↦ decide (e ∉ T.edgeSet)).length := by
      intro l
      induction l with
      | nil => rfl
      | cons a l ih =>
        by_cases ha : a ∈ T.edgeSet <;> simp [ha, ih] <;> omega
    exact hpart p.edges
  have hB_sum : ∑ c ∈ Cs, B c =
      2 * (∑ c ∈ Cs, compErasureCount T ε₀ c.out) +
      2 * (∑ c ∈ Cs, G.compHalfErrorCount T (H ∩ S) c.out) := by
    simp only [B, Finset.sum_add_distrib, Finset.mul_sum]
  have hS_split : (S \ H).card + (H ∩ S).card = S.card := by
    rw [Finset.inter_comm]
    exact Finset.card_sdiff_add_card_inter S H
  have hS_card : S.card = 2 * (err \ ε₀).card := G.card_fullHalfEdges (err \ ε₀)
  omega

/-! ### Fundamental Cycles and Acyclic-Subdivision Forest Lemma -/

/-- Fundamental cycle in `G` generated by a non-tree half-edge `h` and its tree path `p` in a
spanning forest `T_U ≤ G.halfEdgeGraph U`: every half-edge of `fundCycle` is either `h` or an
edge of `p`, its syndrome is empty, and its cardinality equals `(p.length + 1) / 2`. -/
private lemma exists_fundCycle_of_nonTree [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : GraphCSSCode V E F} {U : Finset (HalfEdge G)} {T_U : SimpleGraph (V ⊕ E)}
    (hTU_le : T_U ≤ G.halfEdgeGraph U)
    {h : HalfEdge G} (hhU : h ∈ U)
    (hh_notTU : s(.inl h.vertex, .inr h.edge) ∉ T_U.edgeSet)
    (p : T_U.Walk (.inl h.vertex) (.inr h.edge)) (hp : p.IsPath) :
    ∃ C : Finset E,
      (∀ h' : HalfEdge G,
        h' ∈ G.fullHalfEdges C ↔ h' = h ∨ s(.inl h'.vertex, .inr h'.edge) ∈ p.edges) ∧
      G.fullHalfEdges C ⊆ U ∧
      G.syndromeSet C = ∅ ∧
      2 * C.card = p.length + 1 := by
  classical
  have hTU_sub : T_U ≤ G.subdivGraph := hTU_le.trans (G.halfEdgeGraph_le_subdivGraph U)
  let S_p : Finset (Sym2 (V ⊕ E)) := insert s(.inl h.vertex, .inr h.edge) p.edges.toFinset
  have hnot_in_p : s(.inl h.vertex, .inr h.edge) ∉ p.edges.toFinset := by
    intro hm
    exact hh_notTU (SimpleGraph.Walk.edges_subset_edgeSet p (List.mem_toFinset.mp hm))
  -- Exact degree formula for every node `x : V ⊕ E` in `S_p`: 2 if `x ∈ p.support`, 0 otherwise.
  have hdeg_Sp : ∀ x : V ⊕ E,
      (S_p.filter fun s ↦ x ∈ s).card = if x ∈ p.support then 2 else 0 := by
    intro x
    have hbase := path_incident_edges_card p hp x
    have hne_ends : (Sum.inl h.vertex : V ⊕ E) ≠ Sum.inr h.edge := by simp
    by_cases hx_end : x ∈ s(.inl h.vertex, .inr h.edge)
    · have hx_or : x = .inl h.vertex ∨ x = .inr h.edge := Sym2.mem_iff.mp hx_end
      have hx_supp : x ∈ p.support := by
        rcases hx_or with rfl | rfl
        · exact SimpleGraph.Walk.start_mem_support p
        · exact SimpleGraph.Walk.end_mem_support p
      have hfilt_ins : S_p.filter (fun s ↦ x ∈ s) =
          insert s(.inl h.vertex, .inr h.edge) (p.edges.toFinset.filter fun s ↦ x ∈ s) := by
        simp only [S_p, Finset.filter_insert, hx_end, ↓reduceIte]
      have hnot_filt : s(.inl h.vertex, .inr h.edge) ∉ p.edges.toFinset.filter (fun s ↦ x ∈ s) :=
        fun hm => hnot_in_p (Finset.mem_filter.mp hm).1
      rw [hfilt_ins, Finset.card_insert_of_notMem hnot_filt, hbase]
      simp only [hx_supp, not_true_eq_false, ↓reduceIte, hne_ends, hx_or]
    · have hnot_or : ¬ (x = .inl h.vertex ∨ x = .inr h.edge) := fun hm =>
        hx_end (Sym2.mem_iff.mpr hm)
      have hfilt_ins : S_p.filter (fun s ↦ x ∈ s) = p.edges.toFinset.filter (fun s ↦ x ∈ s) := by
        simp only [S_p, Finset.filter_insert, hx_end, ↓reduceIte]
      rw [hfilt_ins, hbase]
      by_cases hx_supp : x ∈ p.support
      · simp only [hx_supp, not_true_eq_false, ↓reduceIte, hne_ends, hnot_or]
      · simp only [hx_supp, not_false_eq_true, ↓reduceIte]
  -- Every edge in `S_p` is an edge of `G.subdivGraph` (in fact of `G.halfEdgeGraph U`).
  have hSp_U : ∀ s ∈ S_p, s ∈ (G.halfEdgeGraph U).edgeSet := by
    intro s hs
    rcases Finset.mem_insert.mp hs with rfl | hsp
    · exact (G.halfEdgeGraph_adj_inl_inr U h.vertex h.edge).mpr ⟨h.mem_ends, hhU⟩
    · exact SimpleGraph.edgeSet_mono hTU_le
        (SimpleGraph.Walk.edges_subset_edgeSet p (List.mem_toFinset.mp hsp))
  -- Define `C` as the set of edges whose midpoint lies on `p`.
  let C : Finset E := Finset.univ.filter fun e ↦ .inr e ∈ p.support
  -- Characterize half-edges of `C` via `S_p`.
  have hhalf_iff_Sp : ∀ h' : HalfEdge G,
      h' ∈ G.fullHalfEdges C ↔ s(.inl h'.vertex, .inr h'.edge) ∈ S_p := by
    intro h'
    rw [mem_fullHalfEdges_iff]
    simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hsupp
      -- All half-edges incident to `.inr h'.edge` form a 2-element set; `S_p` contains 2 of them!
      let incE : Finset (Sym2 (V ⊕ E)) := S_p.filter fun s ↦ .inr h'.edge ∈ s
      have hcard_incE : incE.card = 2 := by
        rw [hdeg_Sp (.inr h'.edge)]
        simp only [hsupp, ↓reduceIte]
      obtain ⟨u, v, huv_ne, hend⟩ := G.exists_distinct_ends h'.edge
      have hincE_sub : incE ⊆ {s(.inl u, .inr h'.edge), s(.inl v, .inr h'.edge)} := by
        intro s hs
        obtain ⟨hsSp, hs_mem⟩ := Finset.mem_filter.mp hs
        have hs_sub : s ∈ G.subdivGraph.edgeSet :=
          SimpleGraph.edgeSet_mono (G.halfEdgeGraph_le_subdivGraph U) (hSp_U s hsSp)
        induction s using Sym2.ind with
        | _ a b =>
          rcases Sym2.mem_iff.mp hs_mem with h1 | h1
          · subst h1
            cases b with
            | inr _ => exact False.elim ((G.subdivGraph_adj_inr_inr _ _).mp hs_sub)
            | inl w =>
              have hw : w ∈ G.ends h'.edge := (G.subdivGraph_adj_inr_inl _ _).mp hs_sub
              rw [hend, Sym2.mem_iff] at hw
              rcases hw with rfl | rfl
              · rw [Sym2.eq_swap]; exact Finset.mem_insert_self _ _
              · exact Finset.mem_insert_of_mem
                  (by rw [Sym2.eq_swap]; exact Finset.mem_singleton_self _)
          · subst h1
            cases a with
            | inr _ => exact False.elim ((G.subdivGraph_adj_inr_inr _ _).mp hs_sub)
            | inl w =>
              have hw : w ∈ G.ends h'.edge := (G.subdivGraph_adj_inl_inr _ _).mp hs_sub
              rw [hend, Sym2.mem_iff] at hw
              rcases hw with rfl | rfl
              · exact Finset.mem_insert_self _ _
              · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      have hpair_ne : (s(.inl u, .inr h'.edge) : Sym2 (V ⊕ E)) ≠ s(.inl v, .inr h'.edge) := by
        intro heq
        rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact huv_ne (Sum.inl.inj h1)
        · cases h1
      have hpair_card :
          ({s(.inl u, .inr h'.edge), s(.inl v, .inr h'.edge)} : Finset (Sym2 (V ⊕ E))).card = 2 :=
        Finset.card_pair hpair_ne
      have hincE_eq : incE = {s(.inl u, .inr h'.edge), s(.inl v, .inr h'.edge)} :=
        Finset.eq_of_subset_of_card_le hincE_sub (by omega)
      have hmem_pair : s(.inl h'.vertex, .inr h'.edge) ∈ incE := by
        rw [hincE_eq]
        have hw : h'.vertex ∈ G.ends h'.edge := h'.mem_ends
        rw [hend, Sym2.mem_iff] at hw
        rcases hw with heq | heq <;> rw [heq]
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      exact (Finset.mem_filter.mp hmem_pair).1
    · intro hmem
      have hcard_pos : 0 < (S_p.filter fun s ↦ .inr h'.edge ∈ s).card :=
        Finset.card_pos.mpr ⟨_, Finset.mem_filter.mpr ⟨hmem, Sym2.mem_mk_right _ _⟩⟩
      rw [hdeg_Sp (.inr h'.edge)] at hcard_pos
      by_contra hnsupp
      simp only [hnsupp, ↓reduceIte] at hcard_pos
      omega
  -- Map `h' ↦ s(.inl h'.vertex, .inr h'.edge)` is injective on `HalfEdge G`.
  have hsym_inj :
      Function.Injective
        (fun h' : HalfEdge G ↦ (s(Sum.inl h'.vertex, Sum.inr h'.edge) : Sym2 (V ⊕ E))) := by
    intro h₁ h₂ heq
    rcases Sym2.eq_iff.mp heq with ⟨hv, he⟩ | ⟨h1, _⟩
    · exact HalfEdge.ext (Sum.inr.inj he) (Sum.inl.inj hv)
    · cases h1
  have hhalf_iff : ∀ h' : HalfEdge G,
      h' ∈ G.fullHalfEdges C ↔ h' = h ∨ s(.inl h'.vertex, .inr h'.edge) ∈ p.edges := by
    intro h'
    rw [hhalf_iff_Sp h']
    simp only [S_p, Finset.mem_insert, List.mem_toFinset]
    exact or_congr_left ⟨fun heq => hsym_inj heq, fun heq => heq ▸ rfl⟩
  refine ⟨C, hhalf_iff, ?_, ?_, ?_⟩
  · -- `G.fullHalfEdges C ⊆ U`
    intro h' hh'
    have hsp := (hhalf_iff_Sp h').mp hh'
    have hadj := (G.halfEdgeGraph_adj_inl_inr U h'.vertex h'.edge).mp (hSp_U _ hsp)
    exact hadj.2
  · -- `G.syndromeSet C = ∅`
    rw [Finset.eq_empty_iff_forall_notMem]
    intro v hv
    rw [mem_syndromeSet_iff_odd] at hv
    -- Biject `{e ∈ C | v ∈ G.ends e}` with `S_p.filter (fun s ↦ .inl v ∈ s)`.
    have hcard_eq : (C.filter fun e ↦ v ∈ G.ends e).card =
        (S_p.filter fun s ↦ .inl v ∈ s).card := by
      refine Finset.card_bij (fun e _ => s(.inl v, .inr e)) ?_ ?_ ?_
      · intro e he
        obtain ⟨heC, hv_e⟩ := Finset.mem_filter.mp he
        have hh' : (⟨e, v, hv_e⟩ : HalfEdge G) ∈ G.fullHalfEdges C :=
          (mem_fullHalfEdges_iff G C ⟨e, v, hv_e⟩).mpr heC
        exact Finset.mem_filter.mpr ⟨(hhalf_iff_Sp _).mp hh', Sym2.mem_mk_left _ _⟩
      · intro e₁ _ e₂ _ heq
        rcases Sym2.eq_iff.mp heq with ⟨_, he⟩ | ⟨h1, _⟩
        · exact Sum.inr.inj he
        · cases h1
      · intro s hs
        obtain ⟨hsSp, hsv⟩ := Finset.mem_filter.mp hs
        have hs_sub : s ∈ G.subdivGraph.edgeSet :=
          SimpleGraph.edgeSet_mono (G.halfEdgeGraph_le_subdivGraph U) (hSp_U s hsSp)
        induction s using Sym2.ind with
        | _ a b =>
          rcases Sym2.mem_iff.mp hsv with rfl | rfl
          · cases b with
            | inl _ => exact False.elim ((G.subdivGraph_adj_inl_inl _ _).mp hs_sub)
            | inr e =>
              have hve : v ∈ G.ends e := (G.subdivGraph_adj_inl_inr _ _).mp hs_sub
              have heC : e ∈ C :=
                (mem_fullHalfEdges_iff G C ⟨e, v, hve⟩).mp ((hhalf_iff_Sp ⟨e, v, hve⟩).mpr hsSp)
              exact ⟨e, Finset.mem_filter.mpr ⟨heC, hve⟩, rfl⟩
          · cases a with
            | inl _ => exact False.elim ((G.subdivGraph_adj_inl_inl _ _).mp hs_sub)
            | inr e =>
              have hve : v ∈ G.ends e := (G.subdivGraph_adj_inr_inl _ _).mp hs_sub
              have heC : e ∈ C :=
                (mem_fullHalfEdges_iff G C ⟨e, v, hve⟩).mp
                  ((hhalf_iff_Sp ⟨e, v, hve⟩).mpr (Sym2.eq_swap ▸ hsSp))
              exact ⟨e, Finset.mem_filter.mpr ⟨heC, hve⟩, Sym2.eq_swap⟩
    rw [hcard_eq, hdeg_Sp (.inl v)] at hv
    split_ifs at hv
    · exact Nat.not_even_iff_odd.mpr hv ⟨1, rfl⟩
    · exact Nat.not_even_iff_odd.mpr hv ⟨0, rfl⟩
  · -- `2 * C.card = p.length + 1`
    rw [← G.card_fullHalfEdges C]
    have himg : (G.fullHalfEdges C).image (fun h' ↦ s(.inl h'.vertex, .inr h'.edge)) = S_p := by
      ext s
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨h', hh', rfl⟩
        exact (hhalf_iff_Sp h').mp hh'
      · intro hs
        have hs_sub : s ∈ G.subdivGraph.edgeSet :=
          SimpleGraph.edgeSet_mono (G.halfEdgeGraph_le_subdivGraph U) (hSp_U s hs)
        induction s using Sym2.ind with
        | _ a b =>
          cases a with
          | inl v =>
            cases b with
            | inl _ => exact False.elim ((G.subdivGraph_adj_inl_inl _ _).mp hs_sub)
            | inr e =>
              have hve : v ∈ G.ends e := (G.subdivGraph_adj_inl_inr _ _).mp hs_sub
              exact ⟨⟨e, v, hve⟩, (hhalf_iff_Sp ⟨e, v, hve⟩).mpr hs, rfl⟩
          | inr e =>
            cases b with
            | inr _ => exact False.elim ((G.subdivGraph_adj_inr_inr _ _).mp hs_sub)
            | inl v =>
              have hve : v ∈ G.ends e := (G.subdivGraph_adj_inr_inl _ _).mp hs_sub
              exact ⟨⟨e, v, hve⟩, (hhalf_iff_Sp ⟨e, v, hve⟩).mpr (Sym2.eq_swap ▸ hs), Sym2.eq_swap⟩
    calc (G.fullHalfEdges C).card
        = ((G.fullHalfEdges C).image
            (fun h' ↦ (s(Sum.inl h'.vertex, Sum.inr h'.edge) : Sym2 (V ⊕ E)))).card :=
          (Finset.card_image_of_injective _ hsym_inj).symm
      _ = S_p.card := by rw [himg]
      _ = p.edges.toFinset.card + 1 := Finset.card_insert_of_notMem hnot_in_p
      _ = p.edges.length + 1 := by rw [List.toFinset_card_of_nodup hp.edges_nodup]
      _ = p.length + 1 := by rw [SimpleGraph.Walk.length_edges]

/-- If every half-edge of `R` belongs to an acyclic graph `T_U` on `V ⊕ E`, then `R` is a forest
of `G`. -/
private lemma isForestEdges_of_fullHalfEdges_subset_acyclic [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] {G : GraphCSSCode V E F} {R : Finset E}
    {T_U : SimpleGraph (V ⊕ E)} (hTU_acyc : T_U.IsAcyclic)
    (hsub : ∀ h ∈ G.fullHalfEdges R, s(.inl h.vertex, .inr h.edge) ∈ T_U.edgeSet) :
    G.IsForestEdges R := by
  have hnoPar : ∀ e₁ ∈ R, ∀ e₂ ∈ R, G.ends e₁ = G.ends e₂ → e₁ = e₂ := by
    intro e₁ he₁ e₂ he₂ hend_eq
    by_contra hne
    obtain ⟨u, v, huv, hend₁⟩ := G.exists_distinct_ends e₁
    have hend₂ : G.ends e₂ = s(u, v) := hend_eq.symm.trans hend₁
    have hu₁ : u ∈ G.ends e₁ := hend₁ ▸ Sym2.mem_mk_left u v
    have hv₁ : v ∈ G.ends e₁ := hend₁ ▸ Sym2.mem_mk_right u v
    have hu₂ : u ∈ G.ends e₂ := hend₂ ▸ Sym2.mem_mk_left u v
    have hv₂ : v ∈ G.ends e₂ := hend₂ ▸ Sym2.mem_mk_right u v
    have h1 : T_U.Adj (.inl u) (.inr e₁) :=
      hsub ⟨e₁, u, hu₁⟩ ((mem_fullHalfEdges_iff G R _).mpr he₁)
    have h2 : T_U.Adj (.inr e₁) (.inl v) :=
      (hsub ⟨e₁, v, hv₁⟩ ((mem_fullHalfEdges_iff G R _).mpr he₁)).symm
    have h3 : T_U.Adj (.inl v) (.inr e₂) :=
      hsub ⟨e₂, v, hv₂⟩ ((mem_fullHalfEdges_iff G R _).mpr he₂)
    have h4 : T_U.Adj (.inr e₂) (.inl u) :=
      (hsub ⟨e₂, u, hu₂⟩ ((mem_fullHalfEdges_iff G R _).mpr he₂)).symm
    let cyc : T_U.Walk (.inl u) (.inl u) :=
      .cons h1 (.cons h2 (.cons h3 (.cons h4 .nil)))
    have hcyc : cyc.IsCycle := by
      refine ⟨⟨⟨?_⟩, by simp [cyc]⟩, ?_⟩
      · simp [cyc, huv, huv.symm, hne]
      · simp [cyc, huv.symm, hne]
    exact hTU_acyc cyc hcyc
  refine ⟨hnoPar, fun v₀ c hc => ?_⟩
  -- Lift any simple cycle `c` in `G.erasureGraph R` to a simple cycle in `T_U`.
  have hlift : ∀ {a b : V} (q : (G.erasureGraph R).Walk a b),
      ∃ w : T_U.Walk (.inl a) (.inl b),
        w.length = 2 * q.length ∧
        (∀ v : V, .inl v ∈ w.support.tail ↔ v ∈ q.support.tail) ∧
        (∀ e : E, .inr e ∈ w.support.tail ↔ e ∈ R ∧ G.ends e ∈ q.edges) ∧
        (∀ u : V, ∀ e : E, s(.inl u, .inr e) ∈ w.edges → e ∈ R ∧ G.ends e ∈ q.edges) ∧
        (q.support.tail.Nodup → q.edges.Nodup → w.support.tail.Nodup) ∧
        (q.edges.Nodup → w.edges.Nodup) := by
    intro a b q
    induction q with
    | nil =>
      refine ⟨.nil, rfl, fun _ => by simp, fun _ => by simp, fun _ _ h => by simp at h,
        fun _ _ => by simp, fun _ => by simp⟩
    | @cons a b' b hab q' ih =>
      obtain ⟨e, heR, hend⟩ := (G.erasureGraph_adj R).mp hab
      obtain ⟨w', hlen', hsuppV', hsuppE', hedgesIn', hsn', hen'⟩ := ih
      have ha : a ∈ G.ends e := hend ▸ Sym2.mem_mk_left a b'
      have hb' : b' ∈ G.ends e := hend ▸ Sym2.mem_mk_right a b'
      have h1 : T_U.Adj (.inl a) (.inr e) :=
        hsub ⟨e, a, ha⟩ ((mem_fullHalfEdges_iff G R _).mpr heR)
      have h2 : T_U.Adj (.inr e) (.inl b') :=
        (hsub ⟨e, b', hb'⟩ ((mem_fullHalfEdges_iff G R _).mpr heR)).symm
      have hhead : w'.support = .inl b' :: w'.support.tail := by
        cases w' <;> rfl
      have hhead' : q'.support = b' :: q'.support.tail := by
        cases q' <;> rfl
      refine ⟨.cons h1 (.cons h2 w'), ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [SimpleGraph.Walk.length_cons, hlen']
        omega
      · intro v
        rw [SimpleGraph.Walk.support_cons, List.tail_cons, SimpleGraph.Walk.support_cons, hhead,
          SimpleGraph.Walk.support_cons, List.tail_cons, hhead']
        simp only [List.mem_cons, reduceCtorEq, false_or, Sum.inl.injEq, hsuppV' v]
      · intro e'
        rw [SimpleGraph.Walk.support_cons, List.tail_cons, SimpleGraph.Walk.support_cons, hhead,
          SimpleGraph.Walk.edges_cons]
        simp only [List.mem_cons, reduceCtorEq, false_or, Sum.inr.injEq, hsuppE' e']
        constructor
        · rintro (rfl | ⟨he'R, hmem⟩)
          · exact ⟨heR, Or.inl hend⟩
          · exact ⟨he'R, Or.inr hmem⟩
        · rintro ⟨he'R, hhead_e | htail_e⟩
          · exact Or.inl (hnoPar e' he'R e heR (hhead_e.trans hend.symm))
          · exact Or.inr ⟨he'R, htail_e⟩
      · intro u e' hm
        rw [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_cons] at hm
        simp only [List.mem_cons, Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
          false_and, or_false, false_or] at hm
        rw [SimpleGraph.Walk.edges_cons, List.mem_cons]
        rcases hm with ⟨_, heq⟩ | ⟨_, heq⟩ | htail
        · subst heq; exact ⟨heR, Or.inl hend⟩
        · subst heq; exact ⟨heR, Or.inl hend⟩
        · obtain ⟨he'R, hmem⟩ := hedgesIn' u e' htail
          exact ⟨he'R, Or.inr hmem⟩
      · intro hsn hen
        rw [SimpleGraph.Walk.support_cons, List.tail_cons, hhead', List.nodup_cons] at hsn
        rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hen
        rw [SimpleGraph.Walk.support_cons, List.tail_cons, SimpleGraph.Walk.support_cons, hhead]
        simp only [List.nodup_cons, List.mem_cons, reduceCtorEq, false_or]
        refine ⟨?_, ?_, hsn' hsn.2 hen.2⟩
        · intro hm
          have hmem := (hsuppE' e).mp hm
          rw [hend] at hmem
          exact hen.1 hmem.2
        · intro hm
          exact hsn.1 ((hsuppV' b').mp hm)
      · intro hen
        rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hen
        have hab_ne : a ≠ b' := (G.erasureGraph R).ne_of_adj hab
        simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons, List.mem_cons, not_or]
        refine ⟨⟨?_, ?_⟩, ?_, hen' hen.2⟩
        · intro heq
          rcases Sym2.eq_iff.mp heq with ⟨h0, _⟩ | ⟨h0, _⟩
          · cases h0
          · exact hab_ne (Sum.inl.inj h0)
        · intro hm
          have hmem := hedgesIn' a e hm
          rw [hend] at hmem
          exact hen.1 hmem.2
        · intro hm
          have hmem := hedgesIn' b' e (Sym2.eq_swap ▸ hm)
          rw [hend] at hmem
          exact hen.1 hmem.2
  obtain ⟨w, hlen, _, _, _, hsn, hen⟩ := hlift c
  have hne_nil : w ≠ .nil := by
    intro hnil
    rw [hnil, SimpleGraph.Walk.length_nil] at hlen
    have hc_pos : 0 < c.length := by
      cases c with
      | nil => exact False.elim (hc.ne_nil rfl)
      | cons _ _ => simp
    omega
  exact hTU_acyc w ⟨⟨⟨hen hc.edges_nodup⟩, hne_nil⟩, hsn hc.support_nodup hc.edges_nodup⟩

/-! ### Main Correctness Theorem (Theorem 1, `main.tex:429-459`) -/

/-- **Core Theorem 1 Reduction**: any validated half-edge erasure `H` satisfying
`G.fullHalfEdges ε₀ ⊆ H`, `G.HasBoundedForest ε₀ err H`, and `G.AllHalfClustersEven H σ` yields
a stabilizer-equivalent peeling correction whenever
`(ε₀.card + 2 * (err \ ε₀).card : ℕ∞) < G.code.zDistENat`. -/
theorem correct_of_hasBoundedForest [Fintype V] [Fintype E] [Fintype F]
    [DecidableEq V] [DecidableEq E]
    {G : GraphCSSCode V E F} {ε₀ err : Finset E} {H : Finset (HalfEdge G)}
    (hinit : G.fullHalfEdges ε₀ ⊆ H)
    (hBF : G.HasBoundedForest ε₀ err H)
    (heven : G.AllHalfClustersEven H (G.syndromeSet err))
    (hdist : (ε₀.card + 2 * (err \ ε₀).card : ℕ∞) < G.code.zDistENat) :
    edgeIndicator (err ∆ G.peelingDecoder (G.fullEdges H) (G.syndromeSet err)) ∈
      G.code.zStabilizerCode := by
  classical
  let U := H ∪ G.fullHalfEdges err
  obtain ⟨T_U, hTU_le, hTU_acyc, hTU_reach, hTU_bound⟩ :=
    exists_union_forest_bounded hinit hBF
  have hTU_sub : T_U ≤ G.subdivGraph := hTU_le.trans (G.halfEdgeGraph_le_subdivGraph U)
  let corr := G.peelingDecoder (G.fullEdges H) (G.syndromeSet err)
  have hcorr_sub : corr ⊆ G.fullEdges H :=
    peelingDecoder_subset (allClustersEven_fullEdges_of_allHalfClustersEven heven)
  have hcorr_syn : G.syndromeSet corr = G.syndromeSet err :=
    peelingDecoder_syndrome (allClustersEven_fullEdges_of_allHalfClustersEven heven)
  have hR₀_syn : G.syndromeSet (err ∆ corr) = ∅ := by
    rw [syndromeSet_symmDiff, hcorr_syn, symmDiff_self]
    rfl
  have hR₀_subU : G.fullHalfEdges (err ∆ corr) ⊆ U := by
    intro h hh
    have he : h.edge ∈ err ∆ corr := (mem_fullHalfEdges_iff G _ h).mp hh
    rcases Finset.mem_symmDiff.mp he with ⟨herr, _⟩ | ⟨hcorr, _⟩
    · exact Finset.mem_union_right H ((mem_fullHalfEdges_iff G err h).mpr herr)
    · exact Finset.mem_union_left _
        (G.fullHalfEdges_fullEdges_subset H
          ((mem_fullHalfEdges_iff G (G.fullEdges H) h).mpr (hcorr_sub hcorr)))
  -- Induct on the number of non-tree half-edges of `R` in `T_U`.
  suffices hind : ∀ (k : ℕ) (R : Finset E),
      G.syndromeSet R = ∅ →
      G.fullHalfEdges R ⊆ U →
      ((G.fullHalfEdges R).filter fun h ↦ s(.inl h.vertex, .inr h.edge) ∉ T_U.edgeSet).card = k →
      edgeIndicator R ∈ G.code.zStabilizerCode from
    hind _ (err ∆ corr) hR₀_syn hR₀_subU rfl
  intro k
  induction k with
  | zero =>
    intro R hRsyn _ hk0
    have hall_in : ∀ h ∈ G.fullHalfEdges R, s(.inl h.vertex, .inr h.edge) ∈ T_U.edgeSet := by
      intro h hh
      by_contra hnot
      have hpos : 0 < ((G.fullHalfEdges R).filter fun h ↦
          s(.inl h.vertex, .inr h.edge) ∉ T_U.edgeSet).card :=
        Finset.card_pos.mpr ⟨h, Finset.mem_filter.mpr ⟨hh, hnot⟩⟩
      omega
    have hfor : G.IsForestEdges R := isForestEdges_of_fullHalfEdges_subset_acyclic hTU_acyc hall_in
    have hRempty : R = ∅ :=
      eq_empty_of_syndromeSet_eq_empty_of_isForestEdges hfor (Finset.Subset.refl R) hRsyn
    rw [hRempty, edgeIndicator_empty]
    exact Submodule.zero_mem _
  | succ k ih =>
    intro R hRsyn hRsubU hk
    have hne : ((G.fullHalfEdges R).filter fun h ↦
        s(.inl h.vertex, .inr h.edge) ∉ T_U.edgeSet).Nonempty :=
      Finset.card_pos.mp (by omega)
    obtain ⟨h, hh_filt⟩ := hne
    obtain ⟨hhR, hh_notTU⟩ := Finset.mem_filter.mp hh_filt
    have hhU : h ∈ U := hRsubU hhR
    have hreach : T_U.Reachable (.inl h.vertex) (.inr h.edge) :=
      (hTU_reach _ _).mp
        (SimpleGraph.Adj.reachable ((G.halfEdgeGraph_adj_inl_inr U _ _).mpr ⟨h.mem_ends, hhU⟩))
    obtain ⟨w⟩ := hreach
    let p := w.toPath
    obtain ⟨C, hC_iff, hC_subU, hC_syn, hC_card⟩ :=
      exists_fundCycle_of_nonTree hTU_le hhU hh_notTU p.1 p.2
    -- Bound `C.card` via `hTU_bound` and bipartite oddness of `p.1.length`.
    have hp_odd : Odd p.1.length :=
      (subdiv_walk_length_parity hTU_sub p.1).2 (by simp [bipartiteColor])
    have hp_len : p.1.length ≤ 2 * (ε₀.card + 2 * (err \ ε₀).card) := hTU_bound _ _ p.1 p.2
    have hC_le : C.card ≤ ε₀.card + 2 * (err \ ε₀).card := by
      obtain ⟨m, hm⟩ := hp_odd
      omega
    have hC_stab : edgeIndicator C ∈ G.code.zStabilizerCode := by
      refine CSSCode.mem_zStabilizerCode_of_mem_zNormalizerCode_of_lt_zDistENat
        ((G.syndromeSet_eq_empty_iff_mem_zNormalizerCode C).mp hC_syn) ?_
      rw [hammingNorm_edgeIndicator]
      exact lt_of_le_of_lt (Nat.cast_le.mpr hC_le) hdist
    let R' := R ∆ C
    have hR'_syn : G.syndromeSet R' = ∅ := by
      rw [syndromeSet_symmDiff, hRsyn, hC_syn]
      simp
    have hR'_subU : G.fullHalfEdges R' ⊆ U := by
      intro h' hh'
      rw [fullHalfEdges_symmDiff] at hh'
      rcases Finset.mem_symmDiff.mp hh' with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact hRsubU h1
      · exact hC_subU h2
    have hNT_eq : ((G.fullHalfEdges R').filter fun h' ↦
          s(.inl h'.vertex, .inr h'.edge) ∉ T_U.edgeSet) =
        ((G.fullHalfEdges R).filter fun h' ↦
          s(.inl h'.vertex, .inr h'.edge) ∉ T_U.edgeSet).erase h := by
      ext h'
      rw [Finset.mem_filter, Finset.mem_erase, Finset.mem_filter,
        show R' = R ∆ C from rfl, fullHalfEdges_symmDiff, Finset.mem_symmDiff]
      by_cases hnot : s(.inl h'.vertex, .inr h'.edge) ∉ T_U.edgeSet
      · have hC_mem : h' ∈ G.fullHalfEdges C ↔ h' = h := by
          rw [hC_iff]
          constructor
          · rintro (rfl | hp_e)
            · rfl
            · exact False.elim (hnot (SimpleGraph.Walk.edges_subset_edgeSet p.1 hp_e))
          · exact Or.inl
        rw [hC_mem]
        by_cases heq : h' = h
        · subst heq; simp [hhR, hnot]
        · simp [heq, hnot]
      · have hin : T_U.Adj (.inl h'.vertex) (.inr h'.edge) := not_not.mp hnot
        simp [hin]
    have hNT_card : ((G.fullHalfEdges R').filter fun h' ↦
        s(.inl h'.vertex, .inr h'.edge) ∉ T_U.edgeSet).card = k := by
      rw [hNT_eq, Finset.card_erase_of_mem hh_filt, hk, Nat.add_sub_cancel]
    have hR'_stab : edgeIndicator R' ∈ G.code.zStabilizerCode :=
      ih R' hR'_syn hR'_subU hNT_card
    have hR_eq : R = R' ∆ C := by
      simp [R']
    rw [hR_eq, edgeIndicator_symmDiff]
    exact Submodule.add_mem _ hR'_stab hC_stab

/-- **Theorem 1 (`main.tex:429-459`)**: Algorithm 1 (`naiveUFDecoder`)
corrects every combined erasure `ε₀` and `Z`-error `err` satisfying
`t + 2 * s < d_Z`, where `t = ε₀.card` is the number of erased qubits and `s = (err \ ε₀).card`
is the number of non-erased Pauli `Z`-errors. -/
theorem naiveUFDecoder_correct [Fintype V] [Fintype E] [Fintype F]
    [DecidableEq V] [DecidableEq E]
    (G : GraphCSSCode V E F) (ε₀ err : Finset E)
    (hdist : (ε₀.card + 2 * (err \ ε₀).card : ℕ∞) < G.code.zDistENat) :
    edgeIndicator (err ∆ G.naiveUFDecoder ε₀ (G.syndromeSet err)) ∈
      G.code.zStabilizerCode := by
  obtain ⟨hinit, hBF, heven⟩ := G.syncValidate_spec ε₀ err
  rw [naiveUFDecoder_eq]
  exact correct_of_hasBoundedForest hinit hBF heven hdist

/-- **Theorem 1 (stated in terms of full CSS distance `G.code.distENat`)**: if
`t + 2 * s < d` where `d = G.code.distENat`, Algorithm 1 returns a stabilizer-equivalent
correction. -/
theorem naiveUFDecoder_correct_of_distENat [Fintype V] [Fintype E] [Fintype F]
    [DecidableEq V] [DecidableEq E]
    (G : GraphCSSCode V E F) (ε₀ err : Finset E)
    (hdist : (ε₀.card + 2 * (err \ ε₀).card : ℕ∞) < G.code.distENat) :
    edgeIndicator (err ∆ G.naiveUFDecoder ε₀ (G.syndromeSet err)) ∈
      G.code.zStabilizerCode := by
  refine G.naiveUFDecoder_correct ε₀ err (lt_of_lt_of_le hdist ?_)
  rw [CSSCode.distENat_def]
  exact min_le_right _ _

/-- **Pure-Pauli Corollary of Theorem 1**: with empty erasure (`ε₀ = ∅`), Algorithm 1 corrects every
`Z`-error of weight `s` satisfying `2 * s < d_Z` (equivalently `s ≤ ⌊(d_Z - 1) / 2⌋`). -/
theorem naiveUFDecoder_correct_purePauli [Fintype V] [Fintype E] [Fintype F]
    [DecidableEq V] [DecidableEq E]
    (G : GraphCSSCode V E F) (err : Finset E)
    (hdist : (2 * err.card : ℕ∞) < G.code.zDistENat) :
    edgeIndicator (err ∆ G.naiveUFDecoder ∅ (G.syndromeSet err)) ∈
      G.code.zStabilizerCode := by
  refine G.naiveUFDecoder_correct ∅ err ?_
  simpa using hdist

/-- **Pure-Erasure Corollary of Theorem 1**: when `err ⊆ ε₀` (all errors lie inside the erasure)
and `ε₀.card < d_Z`, Algorithm 1 corrects `err` up to a stabilizer. -/
theorem naiveUFDecoder_correct_pureErasure [Fintype V] [Fintype E] [Fintype F]
    [DecidableEq V] [DecidableEq E]
    (G : GraphCSSCode V E F) {ε₀ err : Finset E} (hsub : err ⊆ ε₀)
    (hdist : (ε₀.card : ℕ∞) < G.code.zDistENat) :
    edgeIndicator (err ∆ G.naiveUFDecoder ε₀ (G.syndromeSet err)) ∈
      G.code.zStabilizerCode := by
  refine G.naiveUFDecoder_correct ε₀ err ?_
  have hsdiff : err \ ε₀ = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr hsub
  simpa [hsdiff] using hdist

/-! ### Section 5: Weighted Growth Version of the Union-Find Decoder -/

/-- Boundary size of `x`'s cluster in `H` (`main.tex:579-580, 745-746`): the number of
boundary vertices in `x`'s cluster, i.e., vertices in `x`'s cluster incident to at least one
edge not yet fully in `G.fullEdges H`. -/
noncomputable def clusterBoundarySize [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : GraphCSSCode V E F) (H : Finset (HalfEdge G)) (x : V ⊕ E) : ℕ := by
  classical
  exact (Finset.univ.filter fun v : V ↦
    (G.halfEdgeGraph H).Reachable x (.inl v) ∧
      ∃ e : E, v ∈ G.ends e ∧ e ∉ G.fullEdges H).card

/-- Characterization of `clusterBoundarySize` against any decidable predicate equivalent to
boundary membership in `x`'s cluster. -/
theorem clusterBoundarySize_eq_card_of_iff [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E]
    (G : GraphCSSCode V E F) (H : Finset (HalfEdge G)) (x : V ⊕ E)
    (p : V → Prop) [DecidablePred p]
    (hp : ∀ v : V, p v ↔
      (G.halfEdgeGraph H).Reachable x (.inl v) ∧
        ∃ e : E, v ∈ G.ends e ∧ e ∉ G.fullEdges H) :
    G.clusterBoundarySize H x = (Finset.univ.filter p).card := by
  classical
  change (Finset.univ.filter fun v : V ↦
    (G.halfEdgeGraph H).Reachable x (.inl v) ∧
      ∃ e : E, v ∈ G.ends e ∧ e ∉ G.fullEdges H).card = _
  congr 1
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact (hp v).symm

/-- `clusterBoundarySize` depends only on the connected component of `x` in `G.halfEdgeGraph H`. -/
theorem clusterBoundarySize_eq_of_reachable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : GraphCSSCode V E F} {H : Finset (HalfEdge G)} {x y : V ⊕ E}
    (hxy : (G.halfEdgeGraph H).Reachable x y) :
    G.clusterBoundarySize H x = G.clusterBoundarySize H y := by
  classical
  simp only [clusterBoundarySize]
  congr 1
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact and_congr_left fun _ => ⟨fun h => hxy.symm.trans h, fun h => hxy.trans h⟩

/-- Every odd cluster of `G.syndromeSet err` (when `G.fullHalfEdges ε₀ ⊆ H`) has strictly
positive boundary size (`≥ 1`), including half-grown clusters. -/
theorem clusterBoundarySize_pos_of_odd [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : GraphCSSCode V E F} {ε₀ err : Finset E} {H : Finset (HalfEdge G)}
    (hinit : G.fullHalfEdges ε₀ ⊆ H) {x : V ⊕ E}
    (hodd : Odd (G.clusterSyndrome H (G.syndromeSet err) x).card) :
    0 < G.clusterBoundarySize H x := by
  classical
  obtain ⟨h, _, hh_notH, hinc⟩ := exists_uncovered_error_halfEdge_of_odd hinit hodd
  have he_not_full : h.edge ∉ G.fullEdges H := by
    rw [mem_fullEdges_iff]
    push Not
    exact ⟨h.vertex, h.mem_ends, hh_notH⟩
  have hmem : ∃ v : V, (G.halfEdgeGraph H).Reachable x (.inl v) ∧
      ∃ e : E, v ∈ G.ends e ∧ e ∉ G.fullEdges H := by
    rcases hinc with hv | he
    · exact ⟨h.vertex, hv, h.edge, h.mem_ends, he_not_full⟩
    · obtain ⟨u, hu⟩ := Finset.card_pos.mp hodd.pos
      have hxu : (G.halfEdgeGraph H).Reachable x (.inl u) :=
        ((G.mem_clusterSyndrome_iff H _ x u).mp hu).2
      obtain ⟨p⟩ := he.symm.trans hxu
      cases p with
      | @cons _ y _ hadj _ =>
        rcases y with v | e'
        · have hv_mem : v ∈ G.ends h.edge := ((halfEdgeGraph_adj_inr_inl G H h.edge v).mp hadj).1
          exact ⟨v, he.trans (SimpleGraph.Adj.reachable hadj), h.edge, hv_mem, he_not_full⟩
        · exact False.elim ((halfEdgeGraph_adj_inr_inr G H h.edge e').mp hadj)
  obtain ⟨v, hv_reach, hv_bd⟩ := hmem
  rw [clusterBoundarySize, Finset.card_pos]
  exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv_reach, hv_bd⟩⟩

/-- One step of the Section 5 **Weighted Growth** decoder (`main.tex:745-746`): if any odd cluster
exists, select an odd cluster minimizing `clusterBoundarySize` and grow that single cluster by
one half-edge. -/
noncomputable def weightedGrowthStep [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : GraphCSSCode V E F) (H : Finset (HalfEdge G)) (σ : Finset V) : Finset (HalfEdge G) :=
  let odds := G.oddClusterNodes H σ
  if hne : odds.Nonempty then
    let x₀ := (odds.exists_min_image (G.clusterBoundarySize H) hne).choose
    G.growHalfEdges H (G.halfClusterOf H x₀)
  else
    H

/-- Recursive driver for Section 5 Weighted Growth syndrome validation. -/
noncomputable def weightedGrowthValidateAux [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E]
    (G : GraphCSSCode V E F) (σ : Finset V) (H : Finset (HalfEdge G)) :
    Finset (HalfEdge G) :=
  let H' := G.weightedGrowthStep H σ
  if hgt : H.card < H'.card then
    have _hdec : Fintype.card (HalfEdge G) - H'.card < Fintype.card (HalfEdge G) - H.card := by
      have hle : H'.card ≤ Fintype.card (HalfEdge G) := Finset.card_le_univ H'
      omega
    G.weightedGrowthValidateAux σ H'
  else
    H
termination_by Fintype.card (HalfEdge G) - H.card

/-- Syndrome validation stage of the Section 5 Weighted Growth Union-Find decoder. -/
noncomputable def weightedGrowthValidate [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : GraphCSSCode V E F) (ε₀ : Finset E) (σ : Finset V) : Finset (HalfEdge G) :=
  G.weightedGrowthValidateAux σ (G.fullHalfEdges ε₀)

/-- **Section 5 Weighted Growth Union-Find decoder** (`main.tex:730-750`): iteratively grows an
odd cluster with smallest boundary size until all clusters are even, then applies the peeling
decoder. -/
noncomputable def weightedGrowthDecoder [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : GraphCSSCode V E F) (ε₀ : Finset E) (σ : Finset V) : Finset E :=
  G.peelingDecoder (G.fullEdges (G.weightedGrowthValidate ε₀ σ)) σ

/-- One Weighted Growth step preserves `HasBoundedForest` (only one odd cluster grows per step,
so disjointness of newly covered error half-edges holds automatically). -/
theorem hasBoundedForest_weightedGrowthStep [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E]
    {G : GraphCSSCode V E F} {ε₀ err : Finset E} {H : Finset (HalfEdge G)}
    (hinit : G.fullHalfEdges ε₀ ⊆ H) (hBF : G.HasBoundedForest ε₀ err H) :
    G.HasBoundedForest ε₀ err (G.weightedGrowthStep H (G.syndromeSet err)) := by
  rw [weightedGrowthStep]
  dsimp only
  split_ifs with hne
  · set x₀ := ((G.oddClusterNodes H (G.syndromeSet err)).exists_min_image
      (G.clusterBoundarySize H) hne).choose
    have hx₀_mem : x₀ ∈ G.oddClusterNodes H (G.syndromeSet err) :=
      ((G.oddClusterNodes H (G.syndromeSet err)).exists_min_image
        (G.clusterBoundarySize H) hne).choose_spec.1
    have hodd₀ : Odd (G.clusterSyndrome H (G.syndromeSet err) x₀).card :=
      (mem_oddClusterNodes_iff G H _ x₀).mp hx₀_mem
    refine hasBoundedForest_step hBF (G.halfClusterOf H x₀) ?_ ?_
    · intro x y hxy
      simp only [mem_halfClusterOf_iff]
      exact ⟨fun h => h.trans hxy, fun h => h.trans hxy.symm⟩
    · intro x hx
      have hrx : (G.halfEdgeGraph H).Reachable x₀ x := (mem_halfClusterOf_iff G H x₀ x).mp hx
      have hodd_x : Odd (G.clusterSyndrome H (G.syndromeSet err) x).card := by
        rwa [← clusterSyndrome_eq_of_reachable hrx]
      obtain ⟨h, hh_err, hh_notH, hinc⟩ := exists_uncovered_error_halfEdge_of_odd hinit hodd_x
      have hh_H' : h ∈ G.growHalfEdges H (G.halfClusterOf H x₀) := by
        rw [mem_growHalfEdges_iff]
        right
        rcases hinc with hv | he
        · exact Or.inl ((mem_halfClusterOf_iff G H x₀ _).mpr (hrx.trans hv))
        · exact Or.inr ((mem_halfClusterOf_iff G H x₀ _).mpr (hrx.trans he))
      exact ⟨h, hh_err, hh_notH, hh_H', fun y hy _ =>
        hrx.symm.trans ((mem_halfClusterOf_iff G H x₀ y).mp hy)⟩
  · exact hBF

/-- `weightedGrowthValidate` terminates with `HasBoundedForest` and all clusters even. -/
theorem weightedGrowthValidate_spec [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : GraphCSSCode V E F) (ε₀ err : Finset E) :
    let Hfin := G.weightedGrowthValidate ε₀ (G.syndromeSet err)
    G.fullHalfEdges ε₀ ⊆ Hfin ∧
    G.HasBoundedForest ε₀ err Hfin ∧
    G.AllHalfClustersEven Hfin (G.syndromeSet err) := by
  suffices haux : ∀ k (H : Finset (HalfEdge G)),
      Fintype.card (HalfEdge G) - H.card = k →
      G.fullHalfEdges ε₀ ⊆ H →
      G.HasBoundedForest ε₀ err H →
      let Hfin := G.weightedGrowthValidateAux (G.syndromeSet err) H
      G.fullHalfEdges ε₀ ⊆ Hfin ∧
      G.HasBoundedForest ε₀ err Hfin ∧
      G.AllHalfClustersEven Hfin (G.syndromeSet err) from
    haux _ (G.fullHalfEdges ε₀) rfl (Finset.Subset.refl _) (G.hasBoundedForest_init ε₀ err)
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro H hk hinit hBF
    let H' := G.weightedGrowthStep H (G.syndromeSet err)
    by_cases hgt : H.card < H'.card
    · have hstep : G.weightedGrowthValidateAux (G.syndromeSet err) H =
          G.weightedGrowthValidateAux (G.syndromeSet err) H' := by
        rw [weightedGrowthValidateAux]
        simp only [H', hgt, ↓reduceDIte]
      rw [hstep]
      have hlt : Fintype.card (HalfEdge G) - H'.card < k := by
        have hle : H'.card ≤ Fintype.card (HalfEdge G) := Finset.card_le_univ H'
        omega
      have hsub : H ⊆ H' := by
        simp only [H', weightedGrowthStep]
        split_ifs
        · exact G.subset_growHalfEdges H _
        · exact Finset.Subset.refl H
      exact ih _ hlt H' rfl (hinit.trans hsub) (hasBoundedForest_weightedGrowthStep hinit hBF)
    · have hstep : G.weightedGrowthValidateAux (G.syndromeSet err) H = H := by
        rw [weightedGrowthValidateAux]
        simp only [H', hgt, ↓reduceDIte]
      rw [hstep]
      refine ⟨hinit, hBF, (G.allHalfClustersEven_iff H _).mpr fun x => ?_⟩
      by_contra hne
      have hodd : Odd (G.clusterSyndrome H (G.syndromeSet err) x).card :=
        Nat.not_even_iff_odd.mp hne
      have hne_odds : (G.oddClusterNodes H (G.syndromeSet err)).Nonempty :=
        ⟨x, (mem_oddClusterNodes_iff G H _ x).mpr hodd⟩
      set x₀ := ((G.oddClusterNodes H (G.syndromeSet err)).exists_min_image
        (G.clusterBoundarySize H) hne_odds).choose
      have hodd₀ : Odd (G.clusterSyndrome H (G.syndromeSet err) x₀).card :=
        (mem_oddClusterNodes_iff G H _ x₀).mp
          (((G.oddClusterNodes H (G.syndromeSet err)).exists_min_image
            (G.clusterBoundarySize H) hne_odds).choose_spec.1)
      obtain ⟨h, _, hh_notH, hinc⟩ := exists_uncovered_error_halfEdge_of_odd hinit hodd₀
      have hH'_eq : H' = G.growHalfEdges H (G.halfClusterOf H x₀) := by
        simp only [H', weightedGrowthStep, hne_odds, ↓reduceDIte]
        rfl
      have hh_H' : h ∈ H' := by
        rw [hH'_eq, mem_growHalfEdges_iff]
        right
        rcases hinc with hv | he
        · exact Or.inl ((mem_halfClusterOf_iff G H x₀ _).mpr hv)
        · exact Or.inr ((mem_halfClusterOf_iff G H x₀ _).mpr he)
      have hssub : H ⊂ H' := Finset.ssubset_iff_subset_ne.mpr
        ⟨hH'_eq ▸ G.subset_growHalfEdges H _, fun heq => hh_notH (heq ▸ hh_H')⟩
      exact hgt (Finset.card_lt_card hssub)

/-- Section 5 Weighted Growth decoder always outputs a correction matching `G.syndromeSet err`. -/
theorem weightedGrowthDecoder_syndrome [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : GraphCSSCode V E F) (ε₀ err : Finset E) :
    G.syndromeSet (G.weightedGrowthDecoder ε₀ (G.syndromeSet err)) = G.syndromeSet err :=
  peelingDecoder_syndrome
    (allClustersEven_fullEdges_of_allHalfClustersEven (G.weightedGrowthValidate_spec ε₀ err).2.2)

/-- **Theorem 1 for Section 5 Weighted Growth (`main.tex:745-750`)**: the Weighted Growth
Union-Find decoder achieves the same worst-case correction guarantee `t + 2 * s < d_Z` as
Algorithm 1. -/
theorem weightedGrowthDecoder_correct [Fintype V] [Fintype E] [Fintype F]
    [DecidableEq V] [DecidableEq E]
    (G : GraphCSSCode V E F) (ε₀ err : Finset E)
    (hdist : (ε₀.card + 2 * (err \ ε₀).card : ℕ∞) < G.code.zDistENat) :
    edgeIndicator (err ∆ G.weightedGrowthDecoder ε₀ (G.syndromeSet err)) ∈
      G.code.zStabilizerCode := by
  obtain ⟨hinit, hBF, heven⟩ := G.weightedGrowthValidate_spec ε₀ err
  exact correct_of_hasBoundedForest hinit hBF heven hdist

end GraphCSSCode

/-! ### 2D Toric Code Specialization and Sharpness (`t + 2 * s = q`) -/

section ToricCode2DTheorem1

/-- **Theorem 1 on Kitaev's 2D Toric Code (`q ≥ 2`)**: Algorithm 1 corrects every erasure `ε₀`
and `Z`-error `err` with `ε₀.card + 2 * (err \ ε₀).card < q`. -/
theorem naiveUFDecoder_correct_toricCode2D (q : ℕ) [NeZero q] (hq : 2 ≤ q)
    (ε₀ err : Finset ((ZMod q × ZMod q) ⊕ (ZMod q × ZMod q)))
    (hbound : ε₀.card + 2 * (err \ ε₀).card < q) :
    edgeIndicator (err ∆ (toricCode2DGraph q hq).naiveUFDecoder ε₀
      ((toricCode2DGraph q hq).syndromeSet err)) ∈
      (toricCode2DGraph q hq).code.zStabilizerCode := by
  refine (toricCode2DGraph q hq).naiveUFDecoder_correct ε₀ err ?_
  rw [toricCode2DGraph_zDistENat q hq]
  exact_mod_cast hbound

/-- **Section 5 Weighted Growth on Kitaev's 2D Toric Code (`q ≥ 2`)**: Weighted Growth corrects
every erasure `ε₀` and `Z`-error `err` with `ε₀.card + 2 * (err \ ε₀).card < q`. -/
theorem weightedGrowthDecoder_correct_toricCode2D (q : ℕ) [NeZero q] (hq : 2 ≤ q)
    (ε₀ err : Finset ((ZMod q × ZMod q) ⊕ (ZMod q × ZMod q)))
    (hbound : ε₀.card + 2 * (err \ ε₀).card < q) :
    edgeIndicator (err ∆ (toricCode2DGraph q hq).weightedGrowthDecoder ε₀
      ((toricCode2DGraph q hq).syndromeSet err)) ∈
      (toricCode2DGraph q hq).code.zStabilizerCode := by
  refine (toricCode2DGraph q hq).weightedGrowthDecoder_correct ε₀ err ?_
  rw [toricCode2DGraph_zDistENat q hq]
  exact_mod_cast hbound

/-- The horizontal non-contractible loop `{Sum.inl (x, 0) | x : ZMod q}` in `toricCode2DGraph q`. -/
def toricHorizLoop (q : ℕ) [NeZero q] :
    Finset ((ZMod q × ZMod q) ⊕ (ZMod q × ZMod q)) :=
  Finset.univ.image fun x : ZMod q ↦ Sum.inl (x, 0)

/-- The horizontal non-contractible loop has empty `Z`-syndrome. -/
theorem syndromeSet_toricHorizLoop (q : ℕ) [NeZero q] (hq : 2 ≤ q) :
    (toricCode2DGraph q hq).syndromeSet (toricHorizLoop q) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro ⟨vx, vy⟩ hv
  rw [GraphCSSCode.mem_syndromeSet_iff_odd] at hv
  by_cases hvy : vy = 0
  · subst hvy
    have hfilt : (toricHorizLoop q).filter
        (fun e ↦ (vx, (0 : ZMod q)) ∈ (toricCode2DGraph q hq).ends e) =
        {Sum.inl (vx, 0), Sum.inl (vx - 1, 0)} := by
      ext e
      simp only [Finset.mem_filter, toricHorizLoop, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨x, rfl⟩, hmem⟩
        rw [toricCode2DGraph_ends_inl, Sym2.mem_iff, Prod.mk.injEq, Prod.mk.injEq] at hmem
        rcases hmem with ⟨h1, _⟩ | ⟨h1, _⟩
        · left; rw [h1]
        · right; congr 2; exact eq_sub_of_add_eq h1.symm
      · rintro (rfl | rfl)
        · exact ⟨⟨vx, rfl⟩, by rw [toricCode2DGraph_ends_inl]; exact Sym2.mem_mk_left _ _⟩
        · refine ⟨⟨vx - 1, rfl⟩, ?_⟩
          rw [toricCode2DGraph_ends_inl, sub_add_cancel]
          exact Sym2.mem_mk_right _ _
    have hne : (Sum.inl (vx, (0 : ZMod q)) : (ZMod q × ZMod q) ⊕ (ZMod q × ZMod q)) ≠
        Sum.inl (vx - 1, 0) := by
      intro heq
      have hx : vx = vx - 1 := congrArg Prod.fst (Sum.inl.inj heq)
      have h1 : (1 : ZMod q) = 0 := by
        have := sub_eq_zero.mpr hx
        simpa using this
      have hdvd : q ∣ 1 := (ZMod.natCast_eq_zero_iff 1 q).mp (by simpa using h1)
      have hle : q ≤ 1 := Nat.le_of_dvd Nat.zero_lt_one hdvd
      omega
    rw [hfilt, Finset.card_pair hne] at hv
    exact Nat.not_even_iff_odd.mpr hv ⟨1, rfl⟩
  · have hfilt : (toricHorizLoop q).filter
        (fun e ↦ (vx, vy) ∈ (toricCode2DGraph q hq).ends e) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      obtain ⟨he_loop, hmem⟩ := Finset.mem_filter.mp he
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp he_loop
      rw [toricCode2DGraph_ends_inl, Sym2.mem_iff, Prod.mk.injEq, Prod.mk.injEq] at hmem
      rcases hmem with ⟨_, h0⟩ | ⟨_, h0⟩ <;> exact hvy h0
    rw [hfilt, Finset.card_empty] at hv
    exact Nat.not_even_iff_odd.mpr hv ⟨0, rfl⟩

/-- The horizontal non-contractible loop is a nontrivial logical `Z`-operator (not in the
`Z`-stabilizer code) for every `q ≥ 2`. -/
theorem edgeIndicator_toricHorizLoop_not_mem_zStabilizerCode (q : ℕ) [NeZero q] (hq : 2 ≤ q) :
    edgeIndicator (toricHorizLoop q) ∉ (toricCode2DGraph q hq).code.zStabilizerCode := by
  intro hmem
  rw [toricCode2DGraph_code, CSSCode.mem_zStabilizerCode_iff] at hmem
  obtain ⟨a, ha⟩ := hmem
  -- Pair with the dual vertical cocycle supported on `{Sum.inl (0, y) | y : ZMod q}`.
  let xDual : ((ZMod q × ZMod q) ⊕ (ZMod q × ZMod q)) → ZMod 2 :=
    Sum.elim (fun p => if p.1 = 0 then 1 else 0) (fun _ => 0)
  have hzero : ∑ e, (Matrix.vecMul a (CSSCode.toricCode2D q).hZ) e * xDual e = 0 := by
    simp only [Matrix.vecMul, dotProduct, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun ⟨fx, fy⟩ _ => ?_
    have hrow : ∑ e, a (fx, fy) * (CSSCode.toricCode2D q).hZ (fx, fy) e * xDual e =
        a (fx, fy) * ∑ e, (CSSCode.toricCode2D q).hZ (fx, fy) e * xDual e := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      ring
    rw [hrow]
    have hdot : ∑ e, (CSSCode.toricCode2D q).hZ (fx, fy) e * xDual e = 0 := by
      rw [Fintype.sum_sum_type]
      have hinr : ∑ p : ZMod q × ZMod q,
          (CSSCode.toricCode2D q).hZ (fx, fy) (.inr p) * xDual (.inr p) = 0 := by
        refine Finset.sum_eq_zero fun p _ => ?_
        simp [xDual]
      rw [hinr, add_zero, Fintype.sum_prod_type]
      have hx0 : ∑ ex : ZMod q, ∑ ey : ZMod q,
          (CSSCode.toricCode2D q).hZ (fx, fy) (.inl (ex, ey)) * xDual (.inl (ex, ey)) =
          ∑ ey : ZMod q, (CSSCode.toricCode2D q).hZ (fx, fy) (.inl (0, ey)) * 1 := by
        rw [Finset.sum_eq_single (0 : ZMod q)]
        · simp [xDual]
        · intro ex _ hex
          refine Finset.sum_eq_zero fun ey _ => ?_
          simp [xDual, hex]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      rw [hx0]
      simp only [mul_one, CSSCode.toricCode2D_hZ_apply_inl, Finset.sum_add_distrib]
      have hs1 : ∑ ey : ZMod q, (if (0 : ZMod q) = fx ∧ ey = fy then (1 : ZMod 2) else 0) =
          if (0 : ZMod q) = fx then 1 else 0 := by
        rw [Finset.sum_eq_single fy]
        · simp
        · intro ey _ hey; simp [hey]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      have hs2 : ∑ ey : ZMod q, (if (0 : ZMod q) = fx ∧ ey = fy + 1 then (1 : ZMod 2) else 0) =
          if (0 : ZMod q) = fx then 1 else 0 := by
        rw [Finset.sum_eq_single (fy + 1)]
        · simp
        · intro ey _ hey; simp [hey]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      rw [hs1, hs2]
      split_ifs <;> decide
    rw [hdot, mul_zero]
  have hone : ∑ e, edgeIndicator (toricHorizLoop q) e * xDual e = 1 := by
    rw [Finset.sum_eq_single (Sum.inl ((0 : ZMod q), (0 : ZMod q)))]
    · have hmem0 : Sum.inl ((0 : ZMod q), (0 : ZMod q)) ∈ toricHorizLoop q :=
        Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
      rw [edgeIndicator_apply_of_mem hmem0]
      simp [xDual]
    · intro e _ he
      cases e with
      | inr p => simp [xDual]
      | inl p =>
        rcases p with ⟨ex, ey⟩
        by_cases hex : ex = 0
        · subst hex
          have hey : ey ≠ 0 := fun h => he (by rw [h])
          have hnm : Sum.inl ((0 : ZMod q), ey) ∉ toricHorizLoop q := by
            simp only [toricHorizLoop, Finset.mem_image, Finset.mem_univ, true_and, Sum.inl.injEq,
              Prod.mk.injEq, not_exists, not_and]
            intro _ _ h0
            exact hey h0.symm
          rw [edgeIndicator_apply_of_notMem hnm, zero_mul]
        · simp [xDual, hex]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  rw [ha] at hzero
  rw [hzero] at hone
  exact zero_ne_one hone

/-- **Sharpness of Theorem 1 (`t + 2 * s = q`)**: for every `q ≥ 2`, every `t, s : ℕ` with
`t + 2 * s = q`, and **every** erasure-and-syndrome decoder `dec`, there exist an erasure `ε₀`
of size `t` and a `Z`-error `err` with `(err \ ε₀).card = s` (so `t + 2 * s = q = d`) on which
`dec` commits a logical error. -/
theorem theorem1_tight_toricCode2D (q : ℕ) [NeZero q] (hq : 2 ≤ q) (t s : ℕ) (hts : t + 2 * s = q)
    (dec : Finset ((ZMod q × ZMod q) ⊕ (ZMod q × ZMod q)) → Finset (ZMod q × ZMod q) →
      Finset ((ZMod q × ZMod q) ⊕ (ZMod q × ZMod q))) :
    ∃ ε₀ err : Finset ((ZMod q × ZMod q) ⊕ (ZMod q × ZMod q)),
      ε₀.card = t ∧
      (err \ ε₀).card = s ∧
      edgeIndicator (err ∆ dec ε₀ ((toricCode2DGraph q hq).syndromeSet err)) ∉
        (toricCode2DGraph q hq).code.zStabilizerCode := by
  let f : ℕ → ((ZMod q × ZMod q) ⊕ (ZMod q × ZMod q)) := fun i => Sum.inl ((i : ZMod q), 0)
  have hf_inj : ∀ i j, i < q → j < q → f i = f j → i = j := by
    intro i j hi hj heq
    have hz : (i : ZMod q) = (j : ZMod q) := congrArg Prod.fst (Sum.inl.inj heq)
    have hval := congrArg ZMod.val hz
    rw [ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hj] at hval
    exact hval
  let ε₀ := (Finset.range t).image f
  let A := (Finset.Ico t (t + s)).image f
  let B := (Finset.Ico (t + s) q).image f
  have hε₀_card : ε₀.card = t := by
    rw [Finset.card_image_of_injOn]
    · exact Finset.card_range t
    · intro i hi j hj heq
      exact hf_inj i j (by simp only [Finset.mem_coe, Finset.mem_range] at hi; omega)
        (by simp only [Finset.mem_coe, Finset.mem_range] at hj; omega) heq
  have hA_card : A.card = s := by
    rw [Finset.card_image_of_injOn]
    · simp only [Nat.card_Ico]; omega
    · intro i hi j hj heq
      exact hf_inj i j (by simp only [Finset.mem_coe, Finset.mem_Ico] at hi; omega)
        (by simp only [Finset.mem_coe, Finset.mem_Ico] at hj; omega) heq
  have hB_card : B.card = s := by
    rw [Finset.card_image_of_injOn]
    · simp only [Nat.card_Ico]; omega
    · intro i hi j hj heq
      exact hf_inj i j (by simp only [Finset.mem_coe, Finset.mem_Ico] at hi; omega)
        (by simp only [Finset.mem_coe, Finset.mem_Ico] at hj; omega) heq
  have hdisj_εA : Disjoint ε₀ A := by
    refine Finset.disjoint_left.mpr fun e h1 h2 => ?_
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp h2
    rw [Finset.mem_range] at hi
    rw [Finset.mem_Ico] at hj
    have := hf_inj j i (by omega) (by omega) heq
    omega
  have hdisj_εB : Disjoint ε₀ B := by
    refine Finset.disjoint_left.mpr fun e h1 h2 => ?_
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp h2
    rw [Finset.mem_range] at hi
    rw [Finset.mem_Ico] at hj
    have := hf_inj j i (by omega) (by omega) heq
    omega
  have hdisj_AB : Disjoint A B := by
    refine Finset.disjoint_left.mpr fun e h1 h2 => ?_
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp h2
    rw [Finset.mem_Ico] at hi hj
    have := hf_inj j i (by omega) (by omega) heq
    omega
  let err₁ := A
  let err₂ := ε₀ ∪ B
  have hdiff_eq : err₁ ∆ err₂ = toricHorizLoop q := by
    ext e
    simp only [err₁, err₂, Finset.mem_symmDiff, Finset.mem_union]
    constructor
    · rintro (⟨hA, _⟩ | ⟨hε | hB, _⟩)
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hA
        exact Finset.mem_image.mpr ⟨(i : ZMod q), Finset.mem_univ _, rfl⟩
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hε
        exact Finset.mem_image.mpr ⟨(i : ZMod q), Finset.mem_univ _, rfl⟩
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hB
        exact Finset.mem_image.mpr ⟨(i : ZMod q), Finset.mem_univ _, rfl⟩
    · intro he
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp he
      have hxlt : x.val < q := ZMod.val_lt x
      have hfx : f x.val = Sum.inl (x, 0) := by simp [f]
      by_cases h1 : x.val < t
      · right
        have hε : Sum.inl (x, 0) ∈ ε₀ :=
          hfx ▸ Finset.mem_image.mpr ⟨x.val, Finset.mem_range.mpr h1, rfl⟩
        exact ⟨Or.inl hε, Finset.disjoint_left.mp hdisj_εA hε⟩
      · by_cases h2 : x.val < t + s
        · left
          have hA : Sum.inl (x, 0) ∈ A :=
            hfx ▸ Finset.mem_image.mpr ⟨x.val, Finset.mem_Ico.mpr ⟨by omega, h2⟩, rfl⟩
          exact ⟨hA, fun h => h.elim (Finset.disjoint_right.mp hdisj_εA hA)
            (Finset.disjoint_left.mp hdisj_AB hA)⟩
        · right
          have hB : Sum.inl (x, 0) ∈ B :=
            hfx ▸ Finset.mem_image.mpr ⟨x.val, Finset.mem_Ico.mpr ⟨by omega, hxlt⟩, rfl⟩
          exact ⟨Or.inr hB, Finset.disjoint_right.mp hdisj_AB hB⟩
  have hsyn_eq :
      (toricCode2DGraph q hq).syndromeSet err₁ = (toricCode2DGraph q hq).syndromeSet err₂ := by
    have hsd : (toricCode2DGraph q hq).syndromeSet err₁ ∆
        (toricCode2DGraph q hq).syndromeSet err₂ = ∅ := by
      rw [← GraphCSSCode.syndromeSet_symmDiff, hdiff_eq, syndromeSet_toricHorizLoop q hq]
    exact symmDiff_eq_bot.mp hsd
  have hs1 : (err₁ \ ε₀).card = s := by
    rw [Finset.sdiff_eq_self_of_disjoint hdisj_εA.symm]
    exact hA_card
  have hs2 : (err₂ \ ε₀).card = s := by
    have hEq : (ε₀ ∪ B) \ ε₀ = B := by
      rw [Finset.union_sdiff_cancel_left hdisj_εB]
    rw [show err₂ = ε₀ ∪ B from rfl, hEq]
    exact hB_card
  by_cases hgood1 : edgeIndicator (err₁ ∆ dec ε₀ ((toricCode2DGraph q hq).syndromeSet err₁)) ∈
      (toricCode2DGraph q hq).code.zStabilizerCode
  · refine ⟨ε₀, err₂, hε₀_card, hs2, fun hgood2 => ?_⟩
    rw [← hsyn_eq] at hgood2
    have hsum := Submodule.add_mem _ hgood1 hgood2
    rw [← edgeIndicator_symmDiff] at hsum
    have hcancel : (err₁ ∆ dec ε₀ ((toricCode2DGraph q hq).syndromeSet err₁)) ∆
        (err₂ ∆ dec ε₀ ((toricCode2DGraph q hq).syndromeSet err₁)) = toricHorizLoop q := by
      rw [← hdiff_eq]
      ext e
      simp only [Finset.mem_symmDiff]
      tauto
    rw [hcancel] at hsum
    exact edgeIndicator_toricHorizLoop_not_mem_zStabilizerCode q hq hsum
  · exact ⟨ε₀, err₁, hε₀_card, hs1, hgood1⟩

end ToricCode2DTheorem1

end Papers.arxiv_1709_06218
