module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Attila Joó, "On partitioning the edges of
   an infinite digraph into directed cycles", arXiv:1704.08830 (v5),
   https://arxiv.org/abs/1704.08830. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1704_08830.InfiniteExamples
public import Papers.arxiv_1704_08830.TransfiniteSubmodels

import Mathlib.SetTheory.ZFC.Ordinal

/-!
# Directed and Undirected Cycle Partitions (`arXiv:1704.08830v5`)

This module combines the transfinite elementary-submodel partition lemma (`TransfiniteSubmodels`)
with ZFC small-graph isomorphism transfer (`ElementarySubmodel`, `CountablePartition`) to prove
the two main cycle-decomposition characterizations in Attila Joó's paper (`arXiv:1704.08830v5`,
*Advances in Combinatorics*, 2021, No. 2, `doi:10.19086/aic.18702`):

* **Theorem 1** (Nash-Williams 1960; `hasCyclePartition_iff_isCutEvenOrInfinite`,
  `hasCyclePartition_iff_forall_subset_cut_even_or_infinite`): for any undirected multigraph `G`,
  `E(G)` can be partitioned into edge sets of cycles if and only if every edge cut has finite even
  or infinite cardinality.
* **Theorem 2** (`hasDicyclePartition_iff_isCutBalanced`,
  `hasDicyclePartition_iff_forall_subset_card_eq`): for any directed multigraph `(G, o)`, `E(G)`
  can be partitioned into edge sets of directed cycles if and only if every vertex subset
  `X ⊆ V(G)` has equal cardinalities of ingoing and outgoing edges.
* Joint intended-domain non-vacuity and sharpness checks connecting Theorems 1 and 2 to the
  uncountable bouquet witness (`uncountableHubOrientation`, `uncountableHubGraph`) and the
  infinite-cut sharpness witness (`intLineOrientation`).

## Main declarations

* `Papers.arxiv_1704_08830.hasDicyclePartition_iff_isCutBalanced`
* `Papers.arxiv_1704_08830.hasDicyclePartition_iff_forall_subset_card_eq`
* `Papers.arxiv_1704_08830.hasCyclePartition_iff_isCutEvenOrInfinite`
* `Papers.arxiv_1704_08830.hasCyclePartition_iff_forall_subset_cut_even_or_infinite`
* `Papers.arxiv_1704_08830.uncountable_bouquet_main_theorems_witness`
* `Papers.arxiv_1704_08830.intLine_sharpness_witness`

## Source correspondence

Source file: `Dicycle_Partition.tex` (`arXiv:1704.08830v5`):

* Section 1, Theorem 1 (lines 117--119): `hasCyclePartition_iff_isCutEvenOrInfinite`,
  `hasCyclePartition_iff_forall_subset_cut_even_or_infinite`.
* Section 1 & Section 4, Theorem 2 (lines 125--128, 315--345):
  `hasDicyclePartition_iff_isCutBalanced`, `hasDicyclePartition_iff_forall_subset_card_eq`.
-/

public section

namespace Papers.arxiv_1704_08830

open Cardinal Function Set
open scoped Graph ZFSet

universe u v

/-! ### Section 1: Main Cycle-Partition Theorems (Theorem 1 and Theorem 2) -/

section MainTheorems

private lemma hasDicyclePartition_of_eq_graph {α : Type u} {β : Type v}
    {H G : Graph α β} (hHG : H ≤ G) (heq : H = G) (o : G.Orientation)
    (hpart : HasDicyclePartition (o.restrict hHG)) : HasDicyclePartition o := by
  subst heq
  rwa [Graph.Orientation.restrict_rfl] at hpart

private lemma hasCyclePartition_of_eq_graph {α : Type u} {β : Type v}
    {H G : Graph α β} (heq : H = G) (hpart : HasCyclePartition H) : HasCyclePartition G :=
  heq ▸ hpart

private lemma submodelGraph_eq_self_of_subset {α : Type u} {β : Type v}
    {G : Graph α β} {S : Set α} {T : Set β} (hV : V(G) ⊆ S) (hE : E(G) ⊆ T) :
    submodelGraph G S T = G := by
  refine Graph.ext (vertexSet_submodelGraph G S T ▸ inter_eq_left.mpr hV) fun e x y ↦ ?_
  rw [submodelGraph_isLink]
  exact ⟨fun ⟨_, _, _, hl⟩ ↦ hl, fun hl ↦ ⟨hE hl.edge_mem, hV hl.left_mem, hV hl.right_mem, hl⟩⟩

private lemma aleph0_le_union_omega0_card (A : ZFSet.{u}) :
    ℵ₀ ≤ (Ordinal.omega0.toZFSet ∪ A).card := by
  rw [← Ordinal.card_omega0, ← Ordinal.card_toZFSet]
  exact ZFSet.card_mono (fun _ hx ↦ ZFSet.mem_union.mpr (.inl hx))

private theorem hasDicyclePartition_of_isCutBalanced {α : Type u} {β : Type v}
    {G : Graph α β} {o : G.Orientation} (ho : IsCutBalanced o) : HasDicyclePartition o := by
  obtain ⟨G', o', Φ, hG', hΦ⟩ := exists_iso_zfDigraph o
  have ho' : IsCutBalanced o' := (isCutBalanced_iff_of_iso Φ hΦ).mp ho
  let B : ZFSet.{max u v} :=
    Ordinal.omega0.toZFSet ∪
      ({encodeDigraph o' hG'} ∪ encodeVertexSet G' hG' ∪ encodeEdgeSet G' hG')
  obtain ⟨M, hBM, _, _, hMpart⟩ :=
    exists_elementarySubmodel_hasDicyclePartition B (aleph0_le_union_omega0_card _)
  have hzD : encodeDigraph o' hG' ∈ M :=
    hBM (ZFSet.mem_union.mpr (.inr (ZFSet.mem_union.mpr (.inl (ZFSet.mem_union.mpr
      (.inl (ZFSet.mem_singleton.mpr rfl)))))))
  have hV_sub : V(G') ⊆ (M : Set ZFSet.{max u v}) := fun x hx ↦
    hBM (ZFSet.mem_union.mpr (.inr (ZFSet.mem_union.mpr (.inl (ZFSet.mem_union.mpr
      (.inr (mem_encodeVertexSet_iff.mpr hx)))))))
  have hE_sub : E(G') ⊆ (M : Set ZFSet.{max u v}) := fun e he ↦
    hBM (ZFSet.mem_union.mpr (.inr (ZFSet.mem_union.mpr (.inr (mem_encodeEdgeSet_iff.mpr he)))))
  have hpartM := hMpart G' o' hG' hzD ho'
  have heqG' : submodelGraph G' (M : Set ZFSet.{max u v}) (M : Set ZFSet.{max u v}) = G' :=
    submodelGraph_eq_self_of_subset hV_sub hE_sub
  have ho'part : HasDicyclePartition o' :=
    hasDicyclePartition_of_eq_graph (submodelGraph_le G' _ _) heqG' o' hpartM
  exact (hasDicyclePartition_iff_of_iso Φ hΦ).mpr ho'part

/-- **Theorem 2**: the edge set of a directed multigraph `(G, o)` can be
partitioned into edge sets of directed cycles if and only if `o` is cut-balanced (no vertex subset
is overloaded). -/
theorem hasDicyclePartition_iff_isCutBalanced {α : Type u} {β : Type v}
    {G : Graph α β} (o : G.Orientation) :
    HasDicyclePartition o ↔ IsCutBalanced o :=
  ⟨HasDicyclePartition.isCutBalanced, hasDicyclePartition_of_isCutBalanced⟩

/-- **Theorem 2** (cut-cardinality form): the edge set of a directed multigraph
`(G, o)` can be partitioned into edge sets of directed cycles if and only if for every subset
`X ⊆ V(G)`, the ingoing and outgoing edge sets of `X` have the same cardinality. -/
theorem hasDicyclePartition_iff_forall_subset_card_eq {α : Type u} {β : Type v}
    {G : Graph α β} (o : G.Orientation) :
    HasDicyclePartition o ↔ ∀ X ⊆ V(G), #(inEdgeSet o X) = #(outEdgeSet o X) :=
  (hasDicyclePartition_iff_isCutBalanced o).trans isCutBalanced_iff_forall_subset_card_eq

private theorem hasCyclePartition_of_isCutEvenOrInfinite {α : Type u} {β : Type v}
    {G : Graph α β} (hG : IsCutEvenOrInfinite G) : HasCyclePartition G := by
  obtain ⟨G', ⟨Φ⟩, hG'⟩ := exists_iso_zfGraph G
  have hG'_even : IsCutEvenOrInfinite G' := (isCutEvenOrInfinite_iff_of_iso Φ).mp hG
  let B : ZFSet.{max u v} :=
    Ordinal.omega0.toZFSet ∪
      ({encodeGraph G' hG'} ∪ encodeVertexSet G' hG' ∪ encodeEdgeSet G' hG')
  obtain ⟨M, hBM, _, _, hMpart⟩ :=
    exists_elementarySubmodel_hasCyclePartition B (aleph0_le_union_omega0_card _)
  have hzG : encodeGraph G' hG' ∈ M :=
    hBM (ZFSet.mem_union.mpr (.inr (ZFSet.mem_union.mpr (.inl (ZFSet.mem_union.mpr
      (.inl (ZFSet.mem_singleton.mpr rfl)))))))
  have hV_sub : V(G') ⊆ (M : Set ZFSet.{max u v}) := fun x hx ↦
    hBM (ZFSet.mem_union.mpr (.inr (ZFSet.mem_union.mpr (.inl (ZFSet.mem_union.mpr
      (.inr (mem_encodeVertexSet_iff.mpr hx)))))))
  have hE_sub : E(G') ⊆ (M : Set ZFSet.{max u v}) := fun e he ↦
    hBM (ZFSet.mem_union.mpr (.inr (ZFSet.mem_union.mpr (.inr (mem_encodeEdgeSet_iff.mpr he)))))
  have hpartM := hMpart G' hG' hzG hG'_even
  have heqG' : submodelGraph G' (M : Set ZFSet.{max u v}) (M : Set ZFSet.{max u v}) = G' :=
    submodelGraph_eq_self_of_subset hV_sub hE_sub
  exact (hasCyclePartition_iff_of_iso Φ).mpr (hasCyclePartition_of_eq_graph heqG' hpartM)

/-- **Theorem 1** (Nash-Williams 1960): the edge set of an undirected multigraph
`G` can be partitioned into edge sets of cycles if and only if every cut `G.edgeCut X` is either
finite of even cardinality or infinite. -/
theorem hasCyclePartition_iff_isCutEvenOrInfinite {α : Type u} {β : Type v}
    (G : Graph α β) :
    HasCyclePartition G ↔ IsCutEvenOrInfinite G :=
  ⟨HasCyclePartition.isCutEvenOrInfinite, hasCyclePartition_of_isCutEvenOrInfinite⟩

/-- **Theorem 1** (Nash-Williams 1960, vertex-subset cut form): the edge set of an undirected
multigraph `G` can be partitioned into edge sets of cycles if and only if for every subset
`X ⊆ V(G)`, `G.edgeCut X` is either finite of even cardinality or infinite. -/
theorem hasCyclePartition_iff_forall_subset_cut_even_or_infinite {α : Type u} {β : Type v}
    (G : Graph α β) :
    HasCyclePartition G ↔
      ∀ X ⊆ V(G), ((G.edgeCut X).Finite ∧ Even (G.edgeCut X).ncard) ∨ (G.edgeCut X).Infinite :=
  (hasCyclePartition_iff_isCutEvenOrInfinite G).trans isCutEvenOrInfinite_iff_forall_subset

end MainTheorems

/-! ### Section 2: Joint Intended-Domain Non-Vacuity and Sharpness Witnesses -/

section IntendedDomainWitnesses

/-- The connected uncountable bouquet `uncountableHubOrientation` simultaneously satisfies the
uncountability of `#E(G)` and `#(outEdgeSet o {none})`, cut-balance, dicycle partitionability
(verified via `hasDicyclePartition_iff_isCutBalanced`), undirected cut-parity, and undirected cycle
partitionability (verified via `hasCyclePartition_iff_isCutEvenOrInfinite`). -/
theorem uncountable_bouquet_main_theorems_witness :
    uncountableHubGraph.Connected ∧
    ℵ₀ < #E(uncountableHubGraph) ∧
    ℵ₀ < #(outEdgeSet uncountableHubOrientation {none}) ∧
    (∀ X ⊆ V(uncountableHubGraph),
      #(inEdgeSet uncountableHubOrientation X) = #(outEdgeSet uncountableHubOrientation X)) ∧
    HasDicyclePartition uncountableHubOrientation ∧
    IsCutEvenOrInfinite uncountableHubGraph ∧
    HasCyclePartition uncountableHubGraph := by
  have hcut : ∀ X ⊆ V(uncountableHubGraph),
      #(inEdgeSet uncountableHubOrientation X) = #(outEdgeSet uncountableHubOrientation X) :=
    isCutBalanced_iff_forall_subset_card_eq.mp isCutBalanced_uncountableHubOrientation
  have hdicyc : HasDicyclePartition uncountableHubOrientation :=
    (hasDicyclePartition_iff_forall_subset_card_eq uncountableHubOrientation).mpr hcut
  have heven : IsCutEvenOrInfinite uncountableHubGraph := isCutEvenOrInfinite_uncountableHubGraph
  have hcyc : HasCyclePartition uncountableHubGraph :=
    (hasCyclePartition_iff_isCutEvenOrInfinite uncountableHubGraph).mpr heven
  exact ⟨uncountableHubGraph_connected, aleph0_lt_card_edgeSet_uncountableHubGraph,
    aleph0_lt_card_outEdgeSet_hub, hcut, hdicyc, heven, hcyc⟩

/-- The two-way infinite directed line `intLineOrientation` on `ℤ` jointly witnesses connectivity,
degree balance on all singleton vertices `{n}`, violation of cut-balance on `{n : ℤ | 0 ≤ n}`,
and failure of dicycle partitionability via `hasDicyclePartition_iff_forall_subset_card_eq`. -/
theorem intLine_sharpness_witness :
    intLineGraph.Connected ∧
    (∀ n : ℤ, #(inEdgeSet intLineOrientation {n}) = #(outEdgeSet intLineOrientation {n})) ∧
    (∃ X ⊆ V(intLineGraph),
      #(inEdgeSet intLineOrientation X) ≠ #(outEdgeSet intLineOrientation X)) ∧
    ¬ HasDicyclePartition intLineOrientation := by
  have hne : ∃ X ⊆ V(intLineGraph),
      #(inEdgeSet intLineOrientation X) ≠ #(outEdgeSet intLineOrientation X) := by
    refine ⟨{n : ℤ | 0 ≤ n}, vertexSet_intLineGraph ▸ subset_univ _, ?_⟩
    simp [inEdgeSet_nonneg_intLineOrientation, outEdgeSet_nonneg_intLineOrientation]
  have hno : ¬ HasDicyclePartition intLineOrientation := by
    rw [hasDicyclePartition_iff_forall_subset_card_eq]
    push Not
    exact hne
  exact ⟨intLineGraph_connected, card_inEdgeSet_eq_card_outEdgeSet_singleton_intLine, hne, hno⟩

end IntendedDomainWitnesses

end Papers.arxiv_1704_08830
