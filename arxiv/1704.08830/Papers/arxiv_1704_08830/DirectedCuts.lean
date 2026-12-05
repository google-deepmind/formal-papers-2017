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

public import TauCeti.Combinatorics.Graph.Connectivity.Component
public import TauCeti.Combinatorics.Graph.Connectivity.EdgeCut
public import TauCeti.Combinatorics.Graph.Orientation.Subgraph

import PaperLib.Combinatorics.Graph.Degree
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.SetTheory.Cardinal.Arithmetic
import TauCeti.Combinatorics.Graph.Connectivity.Bridge.Basic

/-!
# Directed Cuts, Overloaded Sets, and Component Refinements

This module develops directed and undirected edge cuts, overloaded vertex subsets, cut-balance,
the connected-component refinement proposition for unbalanced digraphs (Proposition 9), and the
undirected cut-parity and odd-cut refinement ingredients for Nash-Williams's cycle-decomposition
theorem (Theorem 1) from Attila Joó's paper (`arXiv:1704.08830v5`, *Advances in Combinatorics*,
2021, No. 2, `doi:10.19086/aic.18702`).

## Main declarations

* `Papers.arxiv_1704_08830.outEdgeSet`, `Papers.arxiv_1704_08830.inEdgeSet`: outgoing and
  ingoing edge sets of a vertex subset under an orientation `o : G.Orientation`.
* `Papers.arxiv_1704_08830.IsOverloaded`, `Papers.arxiv_1704_08830.IsCutBalanced`,
  `Papers.arxiv_1704_08830.isCutBalanced_iff_forall_card_eq`,
  `Papers.arxiv_1704_08830.isCutBalanced_iff_forall_subset_card_eq`: overloaded sets and
  cut-balance characterizations.
* `Papers.arxiv_1704_08830.exists_component_partition_isOverloaded_of_not_isCutBalanced`:
  Proposition 9 — connected-component partition $Z = X \sqcup Y$ witnessing an overloaded cut.
* `Papers.arxiv_1704_08830.IsCycleEdgeSet`, `Papers.arxiv_1704_08830.HasCyclePartition`,
  `Papers.arxiv_1704_08830.IsCutEvenOrInfinite`,
  `Papers.arxiv_1704_08830.HasCyclePartition.isCutEvenOrInfinite`,
  `Papers.arxiv_1704_08830.exists_component_partition_odd_edgeCut_of_not_isCutEvenOrInfinite`:
  undirected cycle partitions, cut-parity necessity, and connected odd-cut refinement.

## Source correspondence

Source file: `Dicycle_Partition.tex` (`arXiv:1704.08830v5`):

* Section 2 (lines 148--173): `outEdgeSet`, `inEdgeSet`, `IsOverloaded`, `IsCutBalanced`,
  `isCutBalanced_iff_forall_card_eq`, `isCutBalanced_iff_forall_subset_card_eq`,
  `outEdgeSet_restrict_deleteEdges`, `inEdgeSet_restrict_deleteEdges`.
* Section 4, Proposition 9 (lines 441--469):
  `exists_component_partition_isOverloaded_of_not_isCutBalanced`.
* Section 1, Theorem 1 (lines 117--119, cut-parity and structural refinement):
  `IsCycleEdgeSet`, `HasCyclePartition`, `IsCutEvenOrInfinite`,
  `HasCyclePartition.isCutEvenOrInfinite`, `IsCutEvenOrInfinite.deleteEdges_of_isCycleEdgeSet`,
  `IsCutEvenOrInfinite.exists_isCycleEdgeSet_mem`,
  `exists_component_partition_odd_edgeCut_of_not_isCutEvenOrInfinite`.
-/

public section

namespace Papers.arxiv_1704_08830

open Cardinal Function Set
open scoped Graph symmDiff

universe u v

/-! ### Private Component and Counting Helpers -/

section PrivateHelpers

private theorem exists_card_lt_of_iUnion_card_lt {ι : Type u} {β : Type v} {A B : ι → Set β}
    (hA : Pairwise (Disjoint on A)) (hB : Pairwise (Disjoint on B))
    (hlt : #(⋃ i, A i) < #(⋃ i, B i)) : ∃ i, #(A i) < #(B i) := by
  by_contra! hle
  have hsum := Cardinal.sum_le_sum _ _ hle
  rw [← Cardinal.mk_iUnion_eq_sum_mk_lift hB, ← Cardinal.mk_iUnion_eq_sum_mk_lift hA,
    Cardinal.lift_le] at hsum
  exact not_le_of_gt hlt hsum

private theorem connectedComponentSubgraph_eq_induce {α : Type u} {β : Type v}
    (H : Graph α β) (C : H.toSimpleGraph.ConnectedComponent) :
    H.connectedComponentSubgraph C = H.induce (H.connectedComponentVertexSet C) :=
  Graph.ext (H.vertexSet_connectedComponentSubgraph C) fun e x y ↦ by
    rw [H.connectedComponentSubgraph_isLink, H.induce_isLink]

private theorem graph_induce_induce_of_subset {α : Type u} {β : Type v} (G : Graph α β)
    {S T : Set α} (hTS : T ⊆ S) : (G.induce S).induce T = G.induce T :=
  Graph.ext rfl fun _ _ _ ↦ ⟨fun ⟨⟨h, _, _⟩, hx, hy⟩ ↦ ⟨h, hx, hy⟩,
    fun ⟨h, hx, hy⟩ ↦ ⟨⟨h, hTS hx, hTS hy⟩, hx, hy⟩⟩

private theorem connectedComponentVertexSet_induce_subset {α : Type u} {β : Type v}
    (G : Graph α β) (S : Set α) (i : (G.induce S).toSimpleGraph.ConnectedComponent) :
    (G.induce S).connectedComponentVertexSet i ⊆ S :=
  fun _ hx ↦ (Graph.mem_connectedComponentVertexSet_iff.mp hx).1

private theorem connected_induce_component_of_induce {α : Type u} {β : Type v} (G : Graph α β)
    (S : Set α) (i : (G.induce S).toSimpleGraph.ConnectedComponent) :
    (G.induce ((G.induce S).connectedComponentVertexSet i)).Connected := by
  have hc := ((G.induce S).connectedComponentSubgraph_isConnectedComponentOf i).connected
  rwa [connectedComponentSubgraph_eq_induce,
    graph_induce_induce_of_subset G (connectedComponentVertexSet_induce_subset G S i)] at hc

private theorem pairwise_disjoint_connectedComponentVertexSet {α : Type u} {β : Type v}
    (H : Graph α β) : Pairwise (Disjoint on H.connectedComponentVertexSet) :=
  fun _ _ hij ↦ disjoint_left.mpr fun _ hxi hxj ↦ hij <|
    SimpleGraph.ConnectedComponent.eq_of_common_vertex
      (Graph.mem_connectedComponentVertexSet_iff.mp hxi).2
      (Graph.mem_connectedComponentVertexSet_iff.mp hxj).2

private theorem iUnion_connectedComponentVertexSet {α : Type u} {β : Type v} (H : Graph α β) :
    (⋃ i, H.connectedComponentVertexSet i) = V(H) := by
  ext x; simp only [mem_iUnion, Graph.mem_connectedComponentVertexSet_iff]
  exact ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦ ⟨H.toSimpleGraph.connectedComponentMk ⟨x, hx⟩, hx,
    SimpleGraph.ConnectedComponent.connectedComponentMk_mem⟩⟩

private theorem eq_of_isLink_connectedComponentVertexSet_induce {α : Type u} {β : Type v}
    {G : Graph α β} {S : Set α} {i j : (G.induce S).toSimpleGraph.ConnectedComponent}
    {e : β} {x y : α} (hlink : G.IsLink e x y)
    (hx : x ∈ (G.induce S).connectedComponentVertexSet i)
    (hy : y ∈ (G.induce S).connectedComponentVertexSet j) : i = j := by
  have hlinkS : (G.induce S).IsLink e x y := ⟨hlink,
    connectedComponentVertexSet_induce_subset G S i hx,
    connectedComponentVertexSet_induce_subset G S j hy⟩
  have hy_mem : y ∈ (G.induce S).connectedComponentVertexSet i := by
    rw [← Graph.vertexSet_connectedComponentSubgraph]
    exact (((G.induce S).connectedComponentSubgraph_isClosedSubgraph i).mem_iff_of_isLink
      hlinkS).mp (by simpa using hx)
  by_contra hij
  exact disjoint_left.mp (pairwise_disjoint_connectedComponentVertexSet _ hij) hy_mem hy

private theorem component_partition_of_induce_compl_component {α : Type u} {β : Type v}
    {G : Graph α β} {X₁ : Set α} (hX₁V : X₁ ⊆ V(G)) (hX₁_conn : (G.induce X₁).Connected)
    (j : (G.induce (V(G) \ X₁)).toSimpleGraph.ConnectedComponent)
    (hcutY : (G.edgeCut ((G.induce (V(G) \ X₁)).connectedComponentVertexSet j)).Nonempty) :
    let Y := (G.induce (V(G) \ X₁)).connectedComponentVertexSet j
    ∃ Z X : Set α,
      (G.induce Z).IsConnectedComponentOf G ∧ (G.induce Z).Connected ∧ G.edgeCut Z = ∅ ∧
        Disjoint X Y ∧ X ∪ Y = Z ∧ (G.induce X).Connected ∧ (G.induce Y).Connected := by
  intro Y
  have hYS₂ : Y ⊆ V(G) \ X₁ := connectedComponentVertexSet_induce_subset G (V(G) \ X₁) j
  have hYV : Y ⊆ V(G) := hYS₂.trans sdiff_subset
  have hY_closed := (G.induce (V(G) \ X₁)).connectedComponentSubgraph_isClosedSubgraph j
  have hY_conn : (G.induce Y).Connected := connected_induce_component_of_induce G (V(G) \ X₁) j
  have hmem_X₁ : ∀ {e a b}, G.IsLink e a b → a ∈ Y → b ∉ Y → b ∈ X₁ := fun hab haY hbY ↦ by
    by_contra hbX₁
    have habS₂ : (G.induce (V(G) \ X₁)).IsLink _ _ _ := ⟨hab, hYS₂ haY, hab.right_mem, hbX₁⟩
    exact hbY (by simpa [Y] using (hY_closed.mem_iff_of_isLink habS₂).mp (by simpa [Y] using haY))
  obtain ⟨y₀, hy₀Y⟩ := hY_conn.nonempty
  have hy₀V : y₀ ∈ V(G) := hYV hy₀Y
  let C_Z := G.toSimpleGraph.connectedComponentMk ⟨y₀, hy₀V⟩
  let Z : Set α := G.connectedComponentVertexSet C_Z
  have hZ_comp : (G.induce Z).IsConnectedComponentOf G :=
    connectedComponentSubgraph_eq_induce G C_Z ▸
      G.connectedComponentSubgraph_isConnectedComponentOf C_Z
  have hZ_conn : (G.induce Z).Connected := hZ_comp.connected
  have hZV : Z ⊆ V(G) := hZ_comp.le.vertexSet_mono
  have hZ_cut : G.edgeCut Z = ∅ := (G.edgeCut_eq_empty_iff hZV).mpr hZ_comp.isClosedSubgraph
  have hy₀Z : y₀ ∈ Z := Graph.mem_connectedComponentVertexSet_iff.mpr
    ⟨hy₀V, SimpleGraph.ConnectedComponent.connectedComponentMk_mem⟩
  have hYZ : Y ⊆ Z := fun y hyY ↦
    ((hY_conn.reachable hy₀Y hyY).mono (G.induce_le hYV)).mem_of_edgeCut_eq_empty hZ_cut hy₀Z
  let X : Set α := Z \ Y
  obtain ⟨u₀, v₀, he₀, hu₀Y, hv₀Y⟩ := Graph.mem_edgeCut_iff.mp hcutY.some_mem
  have hv₀X₁ : v₀ ∈ X₁ := hmem_X₁ he₀ hu₀Y hv₀Y
  have hv₀Z : v₀ ∈ Z := he₀.reachable.mem_of_edgeCut_eq_empty hZ_cut (hYZ hu₀Y)
  have hX₁X : X₁ ⊆ X := fun x₁ hx₁ ↦
    ⟨((hX₁_conn.reachable hv₀X₁ hx₁).mono (G.induce_le hX₁V)).mem_of_edgeCut_eq_empty hZ_cut hv₀Z,
      fun hx₁Y ↦ (hYS₂ hx₁Y).2 hx₁⟩
  have hX₁_le_X : G.induce X₁ ≤ G.induce X :=
    ⟨hX₁X, fun _ _ _ ⟨h, ha, hb⟩ ↦ ⟨h, hX₁X ha, hX₁X hb⟩⟩
  have hwalk_to_v₀ : ∀ {a b : α}, G.Walk a b → a ∈ X → b ∈ Y → (G.induce X).Reachable a v₀ := by
    intro a b p
    induction p with
    | nil => exact fun haX hbY ↦ absurd hbY haX.2
    | @cons a w _ f hfw _ ih =>
      intro haX hbY
      have hwZ : w ∈ Z := hfw.reachable.mem_of_edgeCut_eq_empty hZ_cut haX.1
      by_cases hwY : w ∈ Y
      · exact (hX₁_conn.reachable (hmem_X₁ hfw.symm hwY haX.2) hv₀X₁).mono hX₁_le_X
      · have hwX : w ∈ X := ⟨hwZ, hwY⟩
        have hlinkX : (G.induce X).IsLink f a w := by simp [hfw, haX, hwX]
        exact hlinkX.reachable.trans (ih hwX hbY)
  have hX_conn : (G.induce X).Connected := by
    refine Graph.connected_iff_forall_reachable.mpr ⟨⟨v₀, hX₁X hv₀X₁⟩, fun a b haX hbX ↦ ?_⟩
    obtain ⟨-, ⟨pa⟩⟩ :=
      Graph.reachable_def.mp ((hZ_conn.reachable haX.1 hy₀Z).mono (G.induce_le hZV))
    obtain ⟨-, ⟨pb⟩⟩ :=
      Graph.reachable_def.mp ((hZ_conn.reachable hbX.1 hy₀Z).mono (G.induce_le hZV))
    exact (hwalk_to_v₀ pa haX hy₀Y).trans (hwalk_to_v₀ pb hbX hy₀Y).symm
  exact ⟨Z, X, hZ_comp, hZ_conn, hZ_cut, disjoint_sdiff_left, sdiff_union_of_subset hYZ,
    hX_conn, hY_conn⟩

private theorem even_ncard_of_finite_pairwiseDisjoint_biUnion {ι : Type*} {β : Type v} {I : Set ι}
    {A : ι → Set β} {S : Set β} (hS : S.Finite) (hdisj : I.PairwiseDisjoint A)
    (hne : ∀ i ∈ I, (A i).Nonempty) (hcov : (⋃ i ∈ I, A i) = S)
    (heven : ∀ i ∈ I, Even (A i).ncard) : Even S.ncard := by
  classical
  have hI_fin : I.Finite := by
    have _ : Finite ↥S := hS.to_subtype
    refine Finite.of_injective (fun i : ↥I ↦ (⟨(hne i.1 i.2).choose,
      hcov ▸ mem_biUnion i.2 (hne i.1 i.2).choose_spec⟩ : ↥S)) fun i j hij ↦ ?_
    by_contra hne_ij
    have heq : (hne i.1 i.2).choose = (hne j.1 j.2).choose := congrArg Subtype.val hij
    exact disjoint_left.mp (hdisj i.2 j.2 (Subtype.coe_ne_coe.mpr hne_ij))
      (hne i.1 i.2).choose_spec (heq ▸ (hne j.1 j.2).choose_spec)
  have hcov' : (⋃ i ∈ hI_fin.toFinset, A i) = S := by simpa only [Finite.mem_toFinset] using hcov
  rw [← hcov']
  have hA_fin : ∀ i ∈ hI_fin.toFinset, (A i).Finite := fun i hi ↦
    hS.subset (hcov' ▸ subset_biUnion_of_mem (u := A) hi)
  have hdisj' : (hI_fin.toFinset : Set ι).PairwiseDisjoint A := by rwa [Finite.coe_toFinset]
  have heven' : ∀ i ∈ hI_fin.toFinset, Even (A i).ncard := fun i hi ↦
    heven i (hI_fin.mem_toFinset.mp hi)
  revert hA_fin hdisj' heven'
  induction hI_fin.toFinset using Finset.induction_on with
  | empty => intros; simp
  | @insert a s ha ih =>
    intro hA_fin hdisj' heven'
    have hs_fin : (⋃ i ∈ s, A i).Finite :=
      s.finite_toSet.biUnion fun i hi ↦ hA_fin i (Finset.mem_insert_of_mem hi)
    have hdisj_as : Disjoint (A a) (⋃ i ∈ s, A i) := disjoint_iUnion₂_right.mpr fun i hi ↦
      hdisj' (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi) (fun h ↦ ha (h ▸ hi))
    rw [Finset.set_biUnion_insert,
      Set.ncard_union_eq hdisj_as (hA_fin a (Finset.mem_insert_self a s)) hs_fin]
    exact (heven' a (Finset.mem_insert_self a s)).add
      (ih (fun i hi ↦ hA_fin i (Finset.mem_insert_of_mem hi))
        (hdisj'.subset (Finset.coe_subset.mpr (Finset.subset_insert a s)))
        (fun i hi ↦ heven' i (Finset.mem_insert_of_mem hi)))

end PrivateHelpers

/-! ### Section 1: Directed Cuts, Overloaded Sets, and Cut-Balance -/

section DirectedCuts

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- The set $\mathsf{out}_D(X)$ of outgoing edges of a vertex set `X` under an orientation `o` of
`G`: actual edges of `G` whose chosen tail lies in `X` and whose chosen head lies outside `X`. -/
def outEdgeSet (o : G.Orientation) (X : Set α) : Set β :=
  {e : β | ∃ he : e ∈ E(G), (o.tail ⟨e, he⟩ : α) ∈ X ∧ (o.head ⟨e, he⟩ : α) ∉ X}

/-- The set $\mathsf{in}_D(X)$ of ingoing edges of a vertex set `X` under an orientation `o` of
`G`: actual edges of `G` whose chosen tail lies outside `X` and whose chosen head lies in `X`. -/
def inEdgeSet (o : G.Orientation) (X : Set α) : Set β :=
  {e : β | ∃ he : e ∈ E(G), (o.tail ⟨e, he⟩ : α) ∉ X ∧ (o.head ⟨e, he⟩ : α) ∈ X}

/-- Definitional unfolding for `outEdgeSet`. -/
theorem outEdgeSet_def (o : G.Orientation) (X : Set α) :
    outEdgeSet o X =
      {e : β | ∃ he : e ∈ E(G), (o.tail ⟨e, he⟩ : α) ∈ X ∧ (o.head ⟨e, he⟩ : α) ∉ X} := by
  rfl

/-- Definitional unfolding for `inEdgeSet`. -/
theorem inEdgeSet_def (o : G.Orientation) (X : Set α) :
    inEdgeSet o X =
      {e : β | ∃ he : e ∈ E(G), (o.tail ⟨e, he⟩ : α) ∉ X ∧ (o.head ⟨e, he⟩ : α) ∈ X} := by
  rfl

@[simp, grind =]
theorem mem_outEdgeSet_iff {o : G.Orientation} {X : Set α} {e : β} :
    e ∈ outEdgeSet o X ↔
      ∃ he : e ∈ E(G), (o.tail ⟨e, he⟩ : α) ∈ X ∧ (o.head ⟨e, he⟩ : α) ∉ X := by
  rw [outEdgeSet_def]; rfl

@[simp, grind =]
theorem mem_inEdgeSet_iff {o : G.Orientation} {X : Set α} {e : β} :
    e ∈ inEdgeSet o X ↔
      ∃ he : e ∈ E(G), (o.tail ⟨e, he⟩ : α) ∉ X ∧ (o.head ⟨e, he⟩ : α) ∈ X := by
  rw [inEdgeSet_def]; rfl

@[simp]
theorem outEdgeSet_reverse (o : G.Orientation) (X : Set α) :
    outEdgeSet o.reverse X = inEdgeSet o X := by ext; simp [and_comm]

@[simp]
theorem inEdgeSet_reverse (o : G.Orientation) (X : Set α) :
    inEdgeSet o.reverse X = outEdgeSet o X := by ext; simp [and_comm]

@[simp] theorem outEdgeSet_empty (o : G.Orientation) : outEdgeSet o ∅ = ∅ := by ext; simp
@[simp] theorem inEdgeSet_empty (o : G.Orientation) : inEdgeSet o ∅ = ∅ := by ext; simp

/-- Every outgoing edge of `X` is an actual edge of `G`. -/
theorem outEdgeSet_subset_edgeSet (o : G.Orientation) (X : Set α) : outEdgeSet o X ⊆ E(G) :=
  fun _ h ↦ (mem_outEdgeSet_iff.mp h).1

/-- Every ingoing edge of `X` is an actual edge of `G`. -/
theorem inEdgeSet_subset_edgeSet (o : G.Orientation) (X : Set α) : inEdgeSet o X ⊆ E(G) :=
  fun _ h ↦ (mem_inEdgeSet_iff.mp h).1

@[simp]
theorem outEdgeSet_inter_vertexSet (o : G.Orientation) (X : Set α) :
    outEdgeSet o (X ∩ V(G)) = outEdgeSet o X := by
  ext e; simp only [mem_outEdgeSet_iff, mem_inter_iff]
  exact exists_congr fun he ↦
    ⟨fun ⟨⟨ht, _⟩, hh⟩ ↦ ⟨ht, fun hhX ↦ hh ⟨hhX, (o.head ⟨e, he⟩).2⟩⟩,
      fun ⟨ht, hh⟩ ↦ ⟨⟨ht, (o.tail ⟨e, he⟩).2⟩, fun ⟨hhX, _⟩ ↦ hh hhX⟩⟩

@[simp]
theorem inEdgeSet_inter_vertexSet (o : G.Orientation) (X : Set α) :
    inEdgeSet o (X ∩ V(G)) = inEdgeSet o X := by
  rw [← outEdgeSet_reverse, outEdgeSet_inter_vertexSet, outEdgeSet_reverse]

/-- The outgoing and ingoing edge sets of any vertex set `X` are disjoint. -/
theorem disjoint_outEdgeSet_inEdgeSet (o : G.Orientation) (X : Set α) :
    Disjoint (outEdgeSet o X) (inEdgeSet o X) :=
  disjoint_left.mpr fun _ h₁ h₂ ↦
    (mem_inEdgeSet_iff.mp h₂).2.1 (mem_outEdgeSet_iff.mp h₁).2.1

/-- The outgoing and ingoing edge sets of `X` partition the undirected edge cut `G.edgeCut X`. -/
theorem outEdgeSet_union_inEdgeSet_eq_edgeCut (o : G.Orientation) (X : Set α) :
    outEdgeSet o X ∪ inEdgeSet o X = G.edgeCut X := by
  ext e
  by_cases he : e ∈ E(G)
  · simp only [mem_union, mem_outEdgeSet_iff, mem_inEdgeSet_iff, he, exists_true_left,
      (o.isLink ⟨e, he⟩).mem_edgeCut_iff]; tauto
  · refine iff_of_false ?_ (fun hc ↦ he (G.edgeCut_subset_edgeSet hc))
    rintro (h₁ | h₂)
    · exact he (outEdgeSet_subset_edgeSet o X h₁)
    · exact he (inEdgeSet_subset_edgeSet o X h₂)

@[simp]
theorem outEdgeSet_vertexSet_sdiff (o : G.Orientation) (X : Set α) :
    outEdgeSet o (V(G) \ X) = inEdgeSet o X := by
  ext e; simp only [mem_outEdgeSet_iff, mem_inEdgeSet_iff, mem_sdiff]
  exact exists_congr fun he ↦ by simp [(o.tail ⟨e, he⟩).2, (o.head ⟨e, he⟩).2]

@[simp]
theorem inEdgeSet_vertexSet_sdiff (o : G.Orientation) (X : Set α) :
    inEdgeSet o (V(G) \ X) = outEdgeSet o X := by
  ext e; simp only [mem_inEdgeSet_iff, mem_outEdgeSet_iff, mem_sdiff]
  exact exists_congr fun he ↦ by simp [(o.tail ⟨e, he⟩).2, (o.head ⟨e, he⟩).2]

@[simp]
theorem outEdgeSet_vertexSet (o : G.Orientation) : outEdgeSet o V(G) = ∅ := by
  rw [← sdiff_empty (s := V(G)), outEdgeSet_vertexSet_sdiff, inEdgeSet_empty]

@[simp]
theorem inEdgeSet_vertexSet (o : G.Orientation) : inEdgeSet o V(G) = ∅ := by
  rw [← sdiff_empty (s := V(G)), inEdgeSet_vertexSet_sdiff, outEdgeSet_empty]

/-- Restricting an orientation to a subgraph `H ≤ G` intersects `outEdgeSet` with `E(H)`. -/
theorem outEdgeSet_restrict {H : Graph α β} (o : G.Orientation) (hHG : H ≤ G) (X : Set α) :
    outEdgeSet (o.restrict hHG) X = outEdgeSet o X ∩ E(H) := by
  ext e; simp only [mem_outEdgeSet_iff, mem_inter_iff]
  exact ⟨fun ⟨heH, ht, hh⟩ ↦ ⟨⟨hHG.edgeSet_mono heH, by simpa using ht, by simpa using hh⟩, heH⟩,
    fun ⟨⟨_, ht, hh⟩, heH⟩ ↦ ⟨heH, by simpa using ht, by simpa using hh⟩⟩

/-- Restricting an orientation to a subgraph `H ≤ G` intersects `inEdgeSet` with `E(H)`. -/
theorem inEdgeSet_restrict {H : Graph α β} (o : G.Orientation) (hHG : H ≤ G) (X : Set α) :
    inEdgeSet (o.restrict hHG) X = inEdgeSet o X ∩ E(H) := by
  rw [← outEdgeSet_reverse, Graph.Orientation.reverse_restrict, outEdgeSet_restrict,
    outEdgeSet_reverse]

@[simp]
theorem outEdgeSet_restrict_deleteEdges (o : G.Orientation) (F : Set β) (X : Set α) :
    outEdgeSet (o.restrict (Graph.deleteEdges_le (F := F))) X = outEdgeSet o X \ F := by
  rw [outEdgeSet_restrict o Graph.deleteEdges_le X, Graph.edgeSet_deleteEdges]
  ext e; exact ⟨fun ⟨h, _, hn⟩ ↦ ⟨h, hn⟩, fun ⟨h, hn⟩ ↦ ⟨h, outEdgeSet_subset_edgeSet o X h, hn⟩⟩

@[simp]
theorem inEdgeSet_restrict_deleteEdges (o : G.Orientation) (F : Set β) (X : Set α) :
    inEdgeSet (o.restrict (Graph.deleteEdges_le (F := F))) X = inEdgeSet o X \ F := by
  rw [inEdgeSet_restrict o Graph.deleteEdges_le X, Graph.edgeSet_deleteEdges]
  ext e; exact ⟨fun ⟨h, _, hn⟩ ↦ ⟨h, hn⟩, fun ⟨h, hn⟩ ↦ ⟨h, inEdgeSet_subset_edgeSet o X h, hn⟩⟩

/-- When `G.edgeCut Z = ∅` and `Z` is partitioned into `X` and `Y`, the outgoing edges of `X` are
precisely the edges directed from `X` to `Y`. -/
theorem outEdgeSet_eq_of_edgeCut_eq_empty {Z X Y : Set α} (o : G.Orientation)
    (hZ : G.edgeCut Z = ∅) (hdisj : Disjoint X Y) (hXY : X ∪ Y = Z) :
    outEdgeSet o X =
      {e : β | ∃ he : e ∈ E(G), (o.tail ⟨e, he⟩ : α) ∈ X ∧ (o.head ⟨e, he⟩ : α) ∈ Y} := by
  ext e; simp only [mem_outEdgeSet_iff, mem_ofPred_eq]
  refine exists_congr fun he ↦ ⟨fun ⟨htX, hhX⟩ ↦ ⟨htX, ?_⟩,
    fun ⟨htX, hhY⟩ ↦ ⟨htX, disjoint_right.mp hdisj hhY⟩⟩
  have hhZ := (o.isLink ⟨e, he⟩).reachable.mem_of_edgeCut_eq_empty hZ (hXY ▸ Or.inl htX)
  exact (hXY ▸ hhZ).resolve_left hhX

/-- When `G.edgeCut Z = ∅` and `Z` is partitioned into `X` and `Y`, the ingoing edges of `X` are
precisely the edges directed from `Y` to `X`. -/
theorem inEdgeSet_eq_of_edgeCut_eq_empty {Z X Y : Set α} (o : G.Orientation)
    (hZ : G.edgeCut Z = ∅) (hdisj : Disjoint X Y) (hXY : X ∪ Y = Z) :
    inEdgeSet o X =
      {e : β | ∃ he : e ∈ E(G), (o.tail ⟨e, he⟩ : α) ∈ Y ∧ (o.head ⟨e, he⟩ : α) ∈ X} := by
  simpa only [outEdgeSet_reverse, Graph.Orientation.reverse_tail, Graph.Orientation.reverse_head,
    and_comm] using outEdgeSet_eq_of_edgeCut_eq_empty o.reverse hZ hdisj hXY

/-- A vertex set `X` is overloaded under `o` when `#(outEdgeSet o X) < #(inEdgeSet o X)`. -/
def IsOverloaded (o : G.Orientation) (X : Set α) : Prop := #(outEdgeSet o X) < #(inEdgeSet o X)

/-- Definitional unfolding for `IsOverloaded`. -/
theorem isOverloaded_def (o : G.Orientation) (X : Set α) :
    IsOverloaded o X ↔ #(outEdgeSet o X) < #(inEdgeSet o X) := by
  exact Iff.rfl

@[simp, grind =]
theorem isOverloaded_iff {o : G.Orientation} {X : Set α} :
    IsOverloaded o X ↔ #(outEdgeSet o X) < #(inEdgeSet o X) := by
  rw [isOverloaded_def]

theorem isOverloaded_inter_vertexSet_iff (o : G.Orientation) (X : Set α) :
    IsOverloaded o (X ∩ V(G)) ↔ IsOverloaded o X := by simp

/-- An orientation `o` is cut-balanced if it admits no overloaded vertex subset. -/
def IsCutBalanced (o : G.Orientation) : Prop := ∀ X : Set α, ¬ IsOverloaded o X

/-- Definitional unfolding for `IsCutBalanced`. -/
theorem isCutBalanced_def (o : G.Orientation) :
    IsCutBalanced o ↔ ∀ X : Set α, ¬ IsOverloaded o X := by
  exact Iff.rfl

@[simp, grind =]
theorem isCutBalanced_iff {o : G.Orientation} :
    IsCutBalanced o ↔ ∀ X : Set α, ¬ IsOverloaded o X := by
  rw [isCutBalanced_def]

/-- An orientation is cut-balanced if and only if every vertex subset `X` has equal ingoing and
outgoing edge cardinalities. -/
theorem isCutBalanced_iff_forall_card_eq {o : G.Orientation} :
    IsCutBalanced o ↔ ∀ X : Set α, #(inEdgeSet o X) = #(outEdgeSet o X) := by
  simp only [isCutBalanced_iff, isOverloaded_iff, not_lt]
  refine ⟨fun h X ↦ le_antisymm (h X) ?_, fun h X ↦ (h X).le⟩
  simpa only [outEdgeSet_vertexSet_sdiff, inEdgeSet_vertexSet_sdiff] using h (V(G) \ X)

/-- An orientation is cut-balanced if and only if every subset `X ⊆ V(G)` of actual vertices has
equal ingoing and outgoing edge cardinalities. -/
theorem isCutBalanced_iff_forall_subset_card_eq {o : G.Orientation} :
    IsCutBalanced o ↔ ∀ X ⊆ V(G), #(inEdgeSet o X) = #(outEdgeSet o X) := by
  rw [isCutBalanced_iff_forall_card_eq]
  exact ⟨fun h X _ ↦ h X, fun h X ↦ by
    rw [← inEdgeSet_inter_vertexSet o X, ← outEdgeSet_inter_vertexSet o X]
    exact h (X ∩ V(G)) inter_subset_right⟩

end DirectedCuts

/-! ### Section 2: Connected-Component Refinement of Overloaded Sets -/

section OverloadedComponentPartition

variable {α : Type u} {β : Type v} {G : Graph α β}

private theorem pairwise_disjoint_outEdgeSet_components (o : G.Orientation) (S : Set α) :
    Pairwise (Disjoint on fun i : (G.induce S).toSimpleGraph.ConnectedComponent ↦
      outEdgeSet o ((G.induce S).connectedComponentVertexSet i)) :=
  fun _ _ hij ↦ disjoint_left.mpr fun _ h₁ h₂ ↦
    disjoint_left.mp (pairwise_disjoint_connectedComponentVertexSet (G.induce S) hij)
      (mem_outEdgeSet_iff.mp h₁).2.1 (mem_outEdgeSet_iff.mp h₂).2.1

private theorem pairwise_disjoint_inEdgeSet_components (o : G.Orientation) (S : Set α) :
    Pairwise (Disjoint on fun i : (G.induce S).toSimpleGraph.ConnectedComponent ↦
      inEdgeSet o ((G.induce S).connectedComponentVertexSet i)) := by
  simpa only [outEdgeSet_reverse] using pairwise_disjoint_outEdgeSet_components o.reverse S

private theorem iUnion_outEdgeSet_components (o : G.Orientation) (S : Set α) :
    (⋃ i : (G.induce S).toSimpleGraph.ConnectedComponent,
      outEdgeSet o ((G.induce S).connectedComponentVertexSet i)) = outEdgeSet o S := by
  ext e; simp only [mem_iUnion, mem_outEdgeSet_iff]
  constructor
  · rintro ⟨i, he, hti, hhi⟩
    refine ⟨he, connectedComponentVertexSet_induce_subset G S i hti, fun hhS ↦ hhi ?_⟩
    have hh_mem : (o.head ⟨e, he⟩ : α) ∈ ⋃ j, (G.induce S).connectedComponentVertexSet j := by
      rwa [iUnion_connectedComponentVertexSet, Graph.vertexSet_induce]
    obtain ⟨j, hhj⟩ := mem_iUnion.mp hh_mem
    exact eq_of_isLink_connectedComponentVertexSet_induce (o.isLink ⟨e, he⟩) hti hhj ▸ hhj
  · rintro ⟨he, htS, hhS⟩
    have ht_mem : (o.tail ⟨e, he⟩ : α) ∈ ⋃ i, (G.induce S).connectedComponentVertexSet i := by
      rwa [iUnion_connectedComponentVertexSet, Graph.vertexSet_induce]
    obtain ⟨i, hti⟩ := mem_iUnion.mp ht_mem
    exact ⟨i, he, hti, fun hhi ↦ hhS (connectedComponentVertexSet_induce_subset G S i hhi)⟩

private theorem iUnion_inEdgeSet_components (o : G.Orientation) (S : Set α) :
    (⋃ i : (G.induce S).toSimpleGraph.ConnectedComponent,
      inEdgeSet o ((G.induce S).connectedComponentVertexSet i)) = inEdgeSet o S := by
  simpa only [outEdgeSet_reverse] using iUnion_outEdgeSet_components o.reverse S

/-- Every unbalanced orientation admits a connected component `Z` of `G` and a partition
`Z = X ∪ Y` into disjoint vertex sets inducing connected subgraphs such that `X` is overloaded. -/
theorem exists_component_partition_isOverloaded_of_not_isCutBalanced {o : G.Orientation}
    (h : ¬ IsCutBalanced o) :
    ∃ Z X Y : Set α,
      (G.induce Z).IsConnectedComponentOf G ∧ (G.induce Z).Connected ∧ G.edgeCut Z = ∅ ∧
        Disjoint X Y ∧ X ∪ Y = Z ∧ (G.induce X).Connected ∧ (G.induce Y).Connected ∧
        IsOverloaded o X := by
  rw [isCutBalanced_iff, not_forall] at h; obtain ⟨X₀, hX₀⟩ := h; rw [not_not] at hX₀
  let X' : Set α := X₀ ∩ V(G)
  have hX'_over : #(outEdgeSet o X') < #(inEdgeSet o X') :=
    (isOverloaded_inter_vertexSet_iff o X₀).mpr hX₀
  rw [← iUnion_outEdgeSet_components o X', ← iUnion_inEdgeSet_components o X'] at hX'_over
  obtain ⟨i₀, hi₀⟩ := exists_card_lt_of_iUnion_card_lt
    (pairwise_disjoint_outEdgeSet_components o X')
    (pairwise_disjoint_inEdgeSet_components o X') hX'_over
  let X₁ : Set α := (G.induce X').connectedComponentVertexSet i₀
  have hX₁V : X₁ ⊆ V(G) :=
    (connectedComponentVertexSet_induce_subset G X' i₀).trans inter_subset_right
  let S₂ : Set α := V(G) \ X₁
  have hS₂_lt : #(inEdgeSet o S₂) < #(outEdgeSet o S₂) := by
    rw [inEdgeSet_vertexSet_sdiff, outEdgeSet_vertexSet_sdiff]; exact hi₀
  rw [← iUnion_inEdgeSet_components o S₂, ← iUnion_outEdgeSet_components o S₂] at hS₂_lt
  obtain ⟨j₀, hj₀⟩ := exists_card_lt_of_iUnion_card_lt
    (pairwise_disjoint_inEdgeSet_components o S₂)
    (pairwise_disjoint_outEdgeSet_components o S₂) hS₂_lt
  let Y : Set α := (G.induce S₂).connectedComponentVertexSet j₀
  have houtY_ne : (outEdgeSet o Y).Nonempty :=
    Cardinal.mk_set_ne_zero_iff.mp (ne_of_gt (bot_le.trans_lt hj₀))
  have hcutY_ne : (G.edgeCut Y).Nonempty :=
    outEdgeSet_union_inEdgeSet_eq_edgeCut o Y ▸ houtY_ne.mono subset_union_left
  obtain ⟨Z, X, hZ_comp, hZ_conn, hZ_cut, hdisj, hXY, hX_conn, hY_conn⟩ :=
    component_partition_of_induce_compl_component hX₁V
      (connected_induce_component_of_induce G X' i₀) j₀ hcutY_ne
  have houtXY : outEdgeSet o X = inEdgeSet o Y := by
    rw [outEdgeSet_eq_of_edgeCut_eq_empty o hZ_cut hdisj hXY,
      inEdgeSet_eq_of_edgeCut_eq_empty o hZ_cut hdisj.symm (union_comm X Y ▸ hXY)]
  have hinXY : inEdgeSet o X = outEdgeSet o Y := by
    rw [inEdgeSet_eq_of_edgeCut_eq_empty o hZ_cut hdisj hXY,
      outEdgeSet_eq_of_edgeCut_eq_empty o hZ_cut hdisj.symm (union_comm X Y ▸ hXY)]
  exact ⟨Z, X, Y, hZ_comp, hZ_conn, hZ_cut, hdisj, hXY, hX_conn, hY_conn,
    by rw [isOverloaded_iff, houtXY, hinXY]; exact hj₀⟩

end OverloadedComponentPartition

/-! ### Section 3: Undirected Cycle Partitions and Cut Parity -/

section UndirectedCyclePartitions

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- `C : Set β` is the edge set of an undirected cycle in `G`. -/
def IsCycleEdgeSet (G : Graph α β) (C : Set β) : Prop :=
  ∃ x ∈ V(G), ∃ p : G.Walk x x, p.IsCycle ∧ {e | e ∈ p.edges} = C

/-- Definitional unfolding for `IsCycleEdgeSet`. -/
theorem isCycleEdgeSet_def (G : Graph α β) (C : Set β) :
    IsCycleEdgeSet G C ↔ ∃ x ∈ V(G), ∃ p : G.Walk x x, p.IsCycle ∧ {e | e ∈ p.edges} = C := by
  exact Iff.rfl

@[simp, grind =]
theorem isCycleEdgeSet_iff {C : Set β} :
    IsCycleEdgeSet G C ↔ ∃ x ∈ V(G), ∃ p : G.Walk x x, p.IsCycle ∧ {e | e ∈ p.edges} = C := by
  rw [isCycleEdgeSet_def]

/-- Every edge of a cycle edge set belongs to `E(G)`. -/
theorem IsCycleEdgeSet.subset_edgeSet {C : Set β} (hC : IsCycleEdgeSet G C) : C ⊆ E(G) := by
  obtain ⟨_, _, p, _, rfl⟩ := isCycleEdgeSet_iff.mp hC
  exact fun _ he ↦ p.edges_subset_edgeSet he

/-- Every cycle edge set is finite. -/
theorem IsCycleEdgeSet.finite {C : Set β} (hC : IsCycleEdgeSet G C) : C.Finite := by
  classical
  obtain ⟨_, _, p, _, rfl⟩ := isCycleEdgeSet_iff.mp hC
  exact p.edges.toFinset.finite_toSet.subset fun _ he ↦ List.mem_toFinset.mpr he

/-- Monotonicity of `IsCycleEdgeSet` along subgraph inclusions `H ≤ G`. -/
theorem IsCycleEdgeSet.of_le {H : Graph α β} (hHG : H ≤ G) {C : Set β}
    (hC : IsCycleEdgeSet H C) : IsCycleEdgeSet G C := by
  obtain ⟨x, hxH, p, hp_cyc, rfl⟩ := isCycleEdgeSet_iff.mp hC
  exact isCycleEdgeSet_iff.mpr ⟨x, hHG.vertexSet_mono hxH, p.mapLe hHG,
    (Graph.Walk.isCycle_mapLe hHG p).mpr hp_cyc, by simp⟩

/-- A multigraph `G` admits a cycle partition if `E(G)` is the pairwise-disjoint union of cycle
edge sets of `G`. -/
def HasCyclePartition (G : Graph α β) : Prop :=
  ∃ 𝒞 : Set (Set β), 𝒞.PairwiseDisjoint id ∧ ⋃₀ 𝒞 = E(G) ∧ ∀ C ∈ 𝒞, IsCycleEdgeSet G C

/-- Definitional unfolding for `HasCyclePartition`. -/
theorem hasCyclePartition_def (G : Graph α β) :
    HasCyclePartition G ↔
      ∃ 𝒞 : Set (Set β), 𝒞.PairwiseDisjoint id ∧ ⋃₀ 𝒞 = E(G) ∧
        ∀ C ∈ 𝒞, IsCycleEdgeSet G C := by
  exact Iff.rfl

@[simp, grind =]
theorem hasCyclePartition_iff :
    HasCyclePartition G ↔
      ∃ 𝒞 : Set (Set β), 𝒞.PairwiseDisjoint id ∧ ⋃₀ 𝒞 = E(G) ∧
        ∀ C ∈ 𝒞, IsCycleEdgeSet G C := by
  rw [hasCyclePartition_def]

/-- `G` satisfies the Nash-Williams cut condition if every edge cut `G.edgeCut X` is either finite
of even cardinality or infinite. -/
def IsCutEvenOrInfinite (G : Graph α β) : Prop :=
  ∀ X : Set α, ((G.edgeCut X).Finite ∧ Even (G.edgeCut X).ncard) ∨ (G.edgeCut X).Infinite

/-- Definitional unfolding for `IsCutEvenOrInfinite`. -/
theorem isCutEvenOrInfinite_def (G : Graph α β) :
    IsCutEvenOrInfinite G ↔
      ∀ X : Set α, ((G.edgeCut X).Finite ∧ Even (G.edgeCut X).ncard) ∨ (G.edgeCut X).Infinite := by
  exact Iff.rfl

@[simp, grind =]
theorem isCutEvenOrInfinite_iff :
    IsCutEvenOrInfinite G ↔
      ∀ X : Set α, ((G.edgeCut X).Finite ∧ Even (G.edgeCut X).ncard) ∨ (G.edgeCut X).Infinite := by
  rw [isCutEvenOrInfinite_def]

private theorem edgeCut_inter_vertexSet_eq (G : Graph α β) (X : Set α) :
    G.edgeCut (X ∩ V(G)) = G.edgeCut X := by
  let o := Graph.Orientation.ofEdgeEnds G
  rw [← outEdgeSet_union_inEdgeSet_eq_edgeCut o, ← outEdgeSet_union_inEdgeSet_eq_edgeCut o,
    outEdgeSet_inter_vertexSet, inEdgeSet_inter_vertexSet]

/-- Restricting the cut condition to subsets `X ⊆ V(G)` of actual vertices is equivalent to
`IsCutEvenOrInfinite G`. -/
theorem isCutEvenOrInfinite_iff_forall_subset :
    IsCutEvenOrInfinite G ↔
      ∀ X ⊆ V(G), ((G.edgeCut X).Finite ∧ Even (G.edgeCut X).ncard) ∨ (G.edgeCut X).Infinite :=
  ⟨fun h X _ ↦ isCutEvenOrInfinite_iff.mp h X,
    fun h ↦ isCutEvenOrInfinite_iff.mpr fun X ↦
      edgeCut_inter_vertexSet_eq G X ▸ h (X ∩ V(G)) inter_subset_right⟩

/-- If `E(G)` admits a partition into cycles, then every edge cut of `G` is even or infinite. -/
theorem HasCyclePartition.isCutEvenOrInfinite (h : HasCyclePartition G) :
    IsCutEvenOrInfinite G := by
  obtain ⟨𝒞, hdisj, hcov, hcyc⟩ := hasCyclePartition_iff.mp h
  rw [isCutEvenOrInfinite_iff]; intro X
  rcases (G.edgeCut X).finite_or_infinite with hfin | hinf
  · refine Or.inl ⟨hfin, even_ncard_of_finite_pairwiseDisjoint_biUnion
      (I := {C ∈ 𝒞 | (C ∩ G.edgeCut X).Nonempty}) (A := fun C ↦ C ∩ G.edgeCut X) hfin
      (fun _ h₁ _ h₂ hne ↦ (hdisj h₁.1 h₂.1 hne).mono inter_subset_left inter_subset_left)
      (fun _ hC ↦ hC.2) (Set.ext fun e ↦ ?_) fun C hC ↦ ?_⟩
    · simp only [mem_iUnion, mem_inter_iff]
      exact ⟨fun ⟨_, _, _, heX⟩ ↦ heX, fun heX ↦
        let ⟨C, hC, heC⟩ := mem_sUnion.mp (hcov ▸ G.edgeCut_subset_edgeSet heX)
        ⟨C, ⟨hC, e, heC, heX⟩, heC, heX⟩⟩
    · obtain ⟨_, _, p, hp_cyc, rfl⟩ := isCycleEdgeSet_iff.mp (hcyc C hC.1)
      exact hp_cyc.even_ncard_setOf_mem_edges_inter_edgeCut X
  · exact Or.inr hinf

/-- Deleting the edges of any cycle preserves `IsCutEvenOrInfinite`. -/
theorem IsCutEvenOrInfinite.deleteEdges_of_isCycleEdgeSet (hG : IsCutEvenOrInfinite G)
    {C : Set β} (hC : IsCycleEdgeSet G C) : IsCutEvenOrInfinite (G.deleteEdges C) := by
  rw [isCutEvenOrInfinite_iff] at hG ⊢
  intro X; rw [G.edgeCut_deleteEdges]
  rcases hG X with ⟨hfin, heven⟩ | hinf
  · refine Or.inl ⟨hfin.sdiff, ?_⟩
    obtain ⟨_, _, p, hp_cyc, rfl⟩ := isCycleEdgeSet_iff.mp hC
    have hadd := Set.ncard_inter_add_ncard_sdiff_eq_ncard (G.edgeCut X) {e | e ∈ p.edges} hfin
    obtain ⟨k, hk⟩ := heven
    obtain ⟨m, hm⟩ := inter_comm (G.edgeCut X) {e | e ∈ p.edges} ▸
      hp_cyc.even_ncard_setOf_mem_edges_inter_edgeCut X
    exact ⟨k - m, by omega⟩
  · exact Or.inr (hinf.sdiff hC.finite)

/-- Every edge of a multigraph satisfying `IsCutEvenOrInfinite` lies in a cycle edge set. -/
theorem IsCutEvenOrInfinite.exists_isCycleEdgeSet_mem (hG : IsCutEvenOrInfinite G)
    {e : β} (he : e ∈ E(G)) : ∃ C : Set β, IsCycleEdgeSet G C ∧ e ∈ C := by
  have hnb : ¬ G.IsBridge e := fun hb ↦ by
    obtain ⟨S, hS⟩ := Graph.isEdgeCut_iff.mp hb.isEdgeCut_singleton
    rcases isCutEvenOrInfinite_iff.mp hG S with ⟨_, heven⟩ | hinf
    · rw [hS, ncard_singleton] at heven; exact Nat.not_even_one heven
    · exact hinf (hS ▸ finite_singleton e)
  have hex := (Graph.isBridge_iff_forall_cycle_notMem he).not.mp hnb; push Not at hex
  obtain ⟨u, c, hc, hec⟩ := hex
  exact ⟨{f | f ∈ c.edges}, isCycleEdgeSet_iff.mpr ⟨u, c.support_subset_vertexSet_of_pos
    (Nat.pos_of_ne_zero fun h0 ↦ hc.not_nil (Graph.Walk.length_eq_zero_iff.mp h0)) u
    c.start_mem_support, c, hc, rfl⟩, hec⟩

private theorem exists_component_odd_edgeCut_of_odd_edgeCut {S : Set α}
    (hfin : (G.edgeCut S).Finite) (hodd : Odd (G.edgeCut S).ncard) :
    ∃ i : (G.induce S).toSimpleGraph.ConnectedComponent,
      (G.edgeCut ((G.induce S).connectedComponentVertexSet i)).Finite ∧
        Odd (G.edgeCut ((G.induce S).connectedComponentVertexSet i)).ncard := by
  let o := Graph.Orientation.ofEdgeEnds G
  let compSet := (G.induce S).connectedComponentVertexSet
  have hcov : (⋃ i, G.edgeCut (compSet i)) = G.edgeCut S := by
    ext e; simp only [mem_iUnion, ← outEdgeSet_union_inEdgeSet_eq_edgeCut o, mem_union]
    exact ⟨fun ⟨i, hi⟩ ↦ hi.imp (fun h ↦ iUnion_outEdgeSet_components o S ▸ mem_iUnion.mpr ⟨i, h⟩)
        (fun h ↦ iUnion_inEdgeSet_components o S ▸ mem_iUnion.mpr ⟨i, h⟩),
      fun he ↦ he.elim
        (fun h ↦ let ⟨i, hi⟩ := mem_iUnion.mp (iUnion_outEdgeSet_components o S ▸ h); ⟨i, .inl hi⟩)
        (fun h ↦ let ⟨i, hi⟩ := mem_iUnion.mp (iUnion_inEdgeSet_components o S ▸ h); ⟨i, .inr hi⟩)⟩
  have hdisj : Pairwise (Disjoint on fun i ↦ G.edgeCut (compSet i)) := fun i j hij ↦
    disjoint_left.mpr fun e (hei : e ∈ G.edgeCut (compSet i)) (hej : e ∈ G.edgeCut (compSet j)) ↦ by
      rw [← outEdgeSet_union_inEdgeSet_eq_edgeCut o] at hei hej
      rcases hei with hi | hi <;> rcases hej with hj | hj
      · exact disjoint_left.mp (pairwise_disjoint_connectedComponentVertexSet _ hij)
          (mem_outEdgeSet_iff.mp hi).2.1 (mem_outEdgeSet_iff.mp hj).2.1
      · obtain ⟨he, hti, _⟩ := mem_outEdgeSet_iff.mp hi
        exact hij (eq_of_isLink_connectedComponentVertexSet_induce (o.isLink ⟨e, he⟩) hti
          (mem_inEdgeSet_iff.mp hj).2.2)
      · obtain ⟨he, _, hhi⟩ := mem_inEdgeSet_iff.mp hi
        exact hij (eq_of_isLink_connectedComponentVertexSet_induce (o.isLink ⟨e, he⟩).symm hhi
          (mem_outEdgeSet_iff.mp hj).2.1)
      · exact disjoint_left.mp (pairwise_disjoint_connectedComponentVertexSet _ hij)
          (mem_inEdgeSet_iff.mp hi).2.2 (mem_inEdgeSet_iff.mp hj).2.2
  have hfin_i (i) : (G.edgeCut (compSet i)).Finite :=
    hfin.subset (hcov ▸ subset_iUnion (fun j ↦ G.edgeCut (compSet j)) i)
  by_contra! hall
  let Ipos : Set (G.induce S).toSimpleGraph.ConnectedComponent :=
    {j | (G.edgeCut (compSet j)).Nonempty}
  have hcov_pos : (⋃ i ∈ Ipos, G.edgeCut (compSet i)) = G.edgeCut S := by
    rw [← hcov]; ext e; simp only [Ipos, mem_iUnion, mem_ofPred_eq]
    exact ⟨fun ⟨i, _, hi⟩ ↦ ⟨i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨i, ⟨e, hi⟩, hi⟩⟩
  exact (Nat.not_even_iff_odd.mpr hodd) <|
    even_ncard_of_finite_pairwiseDisjoint_biUnion hfin (fun _ _ _ _ hij ↦ hdisj hij)
      (fun _ hi ↦ hi) hcov_pos fun i _ ↦ hall i (hfin_i i)

/-- Every multigraph failing `IsCutEvenOrInfinite` has a connected component `Z` partitioned into
disjoint vertex sets `X` and `Y` inducing connected subgraphs such that `G.edgeCut X` is finite of
odd cardinality. -/
theorem exists_component_partition_odd_edgeCut_of_not_isCutEvenOrInfinite
    (h : ¬ IsCutEvenOrInfinite G) :
    ∃ Z X Y : Set α,
      (G.induce Z).IsConnectedComponentOf G ∧ (G.induce Z).Connected ∧ G.edgeCut Z = ∅ ∧
        Disjoint X Y ∧ X ∪ Y = Z ∧ (G.induce X).Connected ∧ (G.induce Y).Connected ∧
        (G.edgeCut X).Finite ∧ Odd (G.edgeCut X).ncard := by
  rw [isCutEvenOrInfinite_iff, not_forall] at h; obtain ⟨X₀, hX₀⟩ := h; push Not at hX₀
  obtain ⟨hnot_even, hfin₀⟩ := hX₀
  have hodd₀ : Odd (G.edgeCut X₀).ncard := hnot_even hfin₀
  let X' : Set α := X₀ ∩ V(G)
  rw [← edgeCut_inter_vertexSet_eq G X₀] at hfin₀ hodd₀
  obtain ⟨i₀, hfin₁, hodd₁⟩ := exists_component_odd_edgeCut_of_odd_edgeCut hfin₀ hodd₀
  let X₁ : Set α := (G.induce X').connectedComponentVertexSet i₀
  have hX₁V : X₁ ⊆ V(G) :=
    (connectedComponentVertexSet_induce_subset G X' i₀).trans inter_subset_right
  let S₂ : Set α := V(G) \ X₁
  have hfin_S₂ : (G.edgeCut S₂).Finite := by rwa [G.edgeCut_vertexSet_diff]
  have hodd_S₂ : Odd (G.edgeCut S₂).ncard := by rwa [G.edgeCut_vertexSet_diff]
  obtain ⟨j₀, hfinY, hoddY⟩ := exists_component_odd_edgeCut_of_odd_edgeCut hfin_S₂ hodd_S₂
  let Y : Set α := (G.induce S₂).connectedComponentVertexSet j₀
  have hcutY_ne : (G.edgeCut Y).Nonempty := nonempty_iff_ne_empty.mpr fun hemp ↦ by
    have h0Y : (G.edgeCut Y).ncard = 0 := by rw [hemp, Set.ncard_empty]
    exact Nat.not_odd_zero (h0Y ▸ hoddY)
  obtain ⟨Z, X, hZ_comp, hZ_conn, hZ_cut, hdisj, hXY, hX_conn, hY_conn⟩ :=
    component_partition_of_induce_compl_component hX₁V
      (connected_induce_component_of_induce G X' i₀) j₀ hcutY_ne
  have hcutXY : G.edgeCut X = G.edgeCut Y := by
    have hsymm : X ∆ Y = Z := hXY ▸ hdisj.symmDiff_eq_sup
    have hempty := G.edgeCut_symmDiff (S := X) (S' := Y)
    rw [hsymm, hZ_cut] at hempty
    exact symmDiff_eq_bot.mp hempty.symm
  exact ⟨Z, X, Y, hZ_comp, hZ_conn, hZ_cut, hdisj, hXY, hX_conn, hY_conn,
    hcutXY ▸ hfinY, hcutXY ▸ hoddY⟩

end UndirectedCyclePartitions

end Papers.arxiv_1704_08830
