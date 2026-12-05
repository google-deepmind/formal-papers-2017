module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuriko Pitones, Enrique Reyes, Jonathan
   Toledo, "Monomial ideals of weighted oriented graphs", arXiv:1710.03785v1,
   https://arxiv.org/abs/1710.03785v1, DOI: https://doi.org/10.37236/8479. Original paper
   copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1710_03785.VertexCovers
public import PaperLib.Combinatorics.Digraph.Subgraph
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Data.ZMod.Basic

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Data.Set.Card
import Mathlib.Order.Preorder.Finite

/-!
# Oriented Cycles and Unicycle Oriented Subgraph Decompositions

This module formalizes Section 2.3 of Pitones, Reyes, and Toledo,
*Monomial ideals of weighted oriented graphs* (`arXiv:1710.03785v1`), together with the
counterexample documenting the degree threshold in Definition 2.11(3):

1. **Oriented cycles (Definition 2.10)**: `IsOrientedCycleGraph`, `IsSimpleCycleEdgeSet`, and
   `cycleSubgraphOfEdgeSet`.
2. **Unicycle oriented graphs and subgraphs (Definition 2.11, repaired `2 ≤ deg_G(x)`)**:
   `IsUnicycleOriented`, `IsUnicycleOrientedSubgraph`, isomorphism invariance, oriented-cycle
   embedding, and existence of heavy in-neighbors.
3. **Maximal-subgraph deletion and existence (Lemmas 2.12–2.13)**:
   `isStrongVertexCover_univ_delete_maximal` (`\label{lemma2-V}`) and
   `exists_isUnicycleOrientedSubgraph` (`\label{lemma1-V}`).
4. **Unicycle partition characterization (Proposition 2.14)**:
   `isStrongVertexCover_univ_iff_exists_partition` (`\label{prop-unicycle}`).
5. **Literal Definition 2.11 counterexample**: `IsUnicycleOrientedLiteral`,
   `IsUnicycleOrientedSubgraphLiteral` with `1 ≤ deg_G(x)` and the 4-vertex tournament
   counterexample `erratum_unicycleLiteral_fin4` (see `README.md#formalization-notes`).

## Main declarations

- `Papers.arxiv_1710_03785.IsOrientedCycleGraph`,
  `Papers.arxiv_1710_03785.IsSimpleCycleEdgeSet`,
  `Papers.arxiv_1710_03785.cycleSubgraphOfEdgeSet`
- `Papers.arxiv_1710_03785.IsUnicycleOriented`,
  `Papers.arxiv_1710_03785.IsUnicycleOrientedSubgraph`,
  `Papers.arxiv_1710_03785.IsUnicycleOriented.exists_inNeighbor_heavy`
- `Papers.arxiv_1710_03785.isStrongVertexCover_univ_delete_maximal`,
  `Papers.arxiv_1710_03785.exists_isUnicycleOrientedSubgraph_mem`,
  `Papers.arxiv_1710_03785.exists_isUnicycleOrientedSubgraph`,
  `Papers.arxiv_1710_03785.isStrongVertexCover_univ_iff_exists_partition`
- `Papers.arxiv_1710_03785.IsUnicycleOrientedLiteral`,
  `Papers.arxiv_1710_03785.IsUnicycleOrientedSubgraphLiteral`,
  `Papers.arxiv_1710_03785.erratumUnicycleDigraph`,
  `Papers.arxiv_1710_03785.erratumUnicycleWeights`,
  `Papers.arxiv_1710_03785.erratum_unicycleLiteral_fin4`
-/

public section

namespace Papers.arxiv_1710_03785

open Finset Function Relation

private theorem isStrongVertexCover_univ_iff_exists {V : Type*} (D : Digraph V) (w : V → ℕ) :
    IsStrongVertexCover D w Set.univ ↔ ∀ x : V, ∃ y : V, D.Adj y x ∧ w y ≠ 1 := by
  rw [isStrongVertexCover_univ_iff]
  simp only [Set.Nonempty, Set.mem_inter_iff, Digraph.inNeighborSet_def, Set.mem_ofPred_eq,
    mem_heavyVertices_iff]

/-! ### Section 2.3.1: Oriented Cycles and Simple Cycle Edge Sets -/

section OrientedCycles
variable {V : Type*}

/-- **Definition 2.10**: a digraph `D` on `V` is an *oriented cycle* if there exist `n ≥ 3` and a
bijection `e : ZMod n ≃ V` such that `(u, v)` is an arc of `D` iff `e.symm v = e.symm u + 1`. -/
def IsOrientedCycleGraph (D : Digraph V) : Prop :=
  ∃ (n : ℕ) (_ : 3 ≤ n) (e : ZMod n ≃ V), ∀ i j : ZMod n, D.Adj (e i) (e j) ↔ j = i + 1

/-- Definitional unfolding of `IsOrientedCycleGraph`. -/
lemma isOrientedCycleGraph_def (D : Digraph V) :
    IsOrientedCycleGraph D =
      ∃ (n : ℕ) (_ : 3 ≤ n) (e : ZMod n ≃ V), ∀ i j : ZMod n, D.Adj (e i) (e j) ↔ j = i + 1 := by
  rfl

/-- An oriented cycle graph is finite. -/
theorem IsOrientedCycleGraph.finite {D : Digraph V} (hD : IsOrientedCycleGraph D) : Finite V := by
  rcases hD with ⟨n, hn, e, _⟩
  have : NeZero n := ⟨by omega⟩
  exact Finite.of_equiv (ZMod n) e

/-- An oriented cycle graph is nonempty. -/
theorem IsOrientedCycleGraph.nonempty {D : Digraph V} (hD : IsOrientedCycleGraph D) :
    Nonempty V := by
  rcases hD with ⟨n, hn, e, _⟩
  have : NeZero n := ⟨by omega⟩
  exact ⟨e 0⟩

/-- Every oriented cycle graph is oriented (asymmetric). -/
theorem IsOrientedCycleGraph.isOriented {D : Digraph V} (hD : IsOrientedCycleGraph D) :
    D.IsOriented := by
  rcases hD with ⟨n, hn, e, he⟩
  intro u v huv hvu
  rw [← e.apply_symm_apply u, ← e.apply_symm_apply v, he] at huv hvu
  have h2 : e.symm u = (e.symm u + 1) + 1 := by rw [← huv, hvu]
  have hzero : (2 : ZMod n) = 0 := by
    calc (2 : ZMod n) = 1 + 1 := one_add_one_eq_two.symm
      _ = (e.symm u + (1 + 1)) - e.symm u := by ring
      _ = e.symm u - e.symm u := by rw [← add_assoc, ← h2]
      _ = 0 := sub_self _
  have : NeZero n := ⟨by omega⟩
  have hval := congrArg ZMod.val hzero
  rw [ZMod.val_zero, show (2 : ZMod n) = ((2 : ℕ) : ZMod n) by norm_num, ZMod.val_natCast,
    Nat.mod_eq_of_lt (by omega)] at hval
  omega

/-- Every oriented cycle graph is loopless. -/
theorem IsOrientedCycleGraph.isLoopless {D : Digraph V} (hD : IsOrientedCycleGraph D) :
    D.IsLoopless := hD.isOriented.isLoopless

/-- Every vertex of an oriented cycle graph has a unique out-neighbor and a unique in-neighbor. -/
theorem IsOrientedCycleGraph.existsUnique_adj {D : Digraph V} (hD : IsOrientedCycleGraph D)
    (v : V) : (∃! w : V, D.Adj v w) ∧ (∃! u : V, D.Adj u v) := by
  rcases hD with ⟨n, hn, e, he⟩
  refine ⟨⟨e (e.symm v + 1), ?_, fun w hw ↦ ?_⟩, ⟨e (e.symm v - 1), ?_, fun u hu ↦ ?_⟩⟩
  · simpa using (he (e.symm v) (e.symm v + 1)).mpr rfl
  · nth_rw 1 [← e.apply_symm_apply v, ← e.apply_symm_apply w] at hw
    rw [he] at hw
    rw [← e.apply_symm_apply w, hw]
  · simpa using (he (e.symm v - 1) (e.symm v)).mpr (by abel)
  · nth_rw 1 [← e.apply_symm_apply u, ← e.apply_symm_apply v] at hu
    rw [he] at hu
    rw [← e.apply_symm_apply u, ← eq_sub_iff_add_eq.mpr hu.symm]

/-- The inclusive underlying simple graph of an oriented cycle graph on `n` vertices is isomorphic
to `SimpleGraph.cycleGraph n`. -/
theorem IsOrientedCycleGraph.exists_iso_cycleGraph {D : Digraph V} (hD : IsOrientedCycleGraph D) :
    ∃ (n : ℕ) (_ : 3 ≤ n), Nonempty (D.toSimpleGraphInclusive ≃g SimpleGraph.cycleGraph n) := by
  have hloop : D.IsLoopless := hD.isLoopless
  rcases hD with ⟨n, hn, e, he⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  let f : V ≃ Fin (m + 3) := e.symm
  refine ⟨m + 3, hn, ⟨⟨f, fun {u v} ↦ ?_⟩⟩⟩
  change (SimpleGraph.cycleGraph (m + 3)).Adj (f u) (f v) ↔ D.toSimpleGraphInclusive.Adj u v
  rw [SimpleGraph.cycleGraph_adj, Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
  have h1 : f u - f v = 1 ↔ D.Adj v u := by
    change (e.symm u : ZMod (m + 3)) - e.symm v = 1 ↔ D.Adj v u
    nth_rw 2 [← e.apply_symm_apply v, ← e.apply_symm_apply u]
    rw [he, sub_eq_iff_eq_add', eq_comm]
  have h2 : f v - f u = 1 ↔ D.Adj u v := by
    change (e.symm v : ZMod (m + 3)) - e.symm u = 1 ↔ D.Adj u v
    nth_rw 2 [← e.apply_symm_apply u, ← e.apply_symm_apply v]
    rw [he, sub_eq_iff_eq_add', eq_comm]
  constructor
  · rintro (hsub | hsub)
    · have hvu : D.Adj v u := h1.mp hsub
      exact ⟨(hloop.ne_of_adj hvu).symm, .inr hvu⟩
    · have huv : D.Adj u v := h2.mp hsub
      exact ⟨hloop.ne_of_adj huv, .inl huv⟩
  · rintro ⟨_, huv | hvu⟩
    · exact .inr (h2.mpr huv)
    · exact .inl (h1.mpr hvu)

/-- Every vertex in an oriented cycle graph has undirected degree `2`. -/
theorem IsOrientedCycleGraph.ncard_neighborSet_eq_two {D : Digraph V}
    (hD : IsOrientedCycleGraph D) (v : V) :
    (D.toSimpleGraphInclusive.neighborSet v).ncard = 2 := by
  have hloop : D.IsLoopless := hD.isLoopless
  obtain ⟨⟨w, hvw, hwuniq⟩, ⟨u, huv, huuniq⟩⟩ := hD.existsUnique_adj v
  have hne : w ≠ u := fun heq ↦ hD.isOriented hvw (heq ▸ huv)
  have hset : D.toSimpleGraphInclusive.neighborSet v = {w, u} := by
    ext z
    simp only [SimpleGraph.mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff,
      Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
    exact ⟨fun ⟨_, h⟩ ↦ h.elim (fun h' ↦ .inl (hwuniq z h')) (fun h' ↦ .inr (huuniq z h')),
      fun h ↦ h.elim (fun h' ↦ h' ▸ ⟨hloop.ne_of_adj hvw, .inl hvw⟩)
        (fun h' ↦ h' ▸ ⟨(hloop.ne_of_adj huv).symm, .inr huv⟩)⟩
  rw [hset, Set.ncard_pair hne]

/-- Every oriented cycle graph has a connected inclusive underlying simple graph. -/
theorem IsOrientedCycleGraph.connected_toSimpleGraphInclusive {D : Digraph V}
    (hD : IsOrientedCycleGraph D) : D.toSimpleGraphInclusive.Connected := by
  obtain ⟨n, hn, ⟨φ⟩⟩ := hD.exists_iso_cycleGraph
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact φ.connected_iff.mpr SimpleGraph.connected_cycleGraph_add_one

/-- Every oriented cycle graph has at least `3` vertices. -/
theorem IsOrientedCycleGraph.three_le_ncard {D : Digraph V} (hD : IsOrientedCycleGraph D) :
    3 ≤ Nat.card V := by
  rcases hD with ⟨n, hn, e, _⟩
  have : NeZero n := ⟨by omega⟩
  rw [← Nat.card_eq_of_bijective e e.bijective, Nat.card_eq_fintype_card, ZMod.card]
  exact hn

/-- Transferring an `IsOrientedCycleGraph` structure along a digraph isomorphism. -/
theorem IsOrientedCycleGraph.of_iso {W : Type*} {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) (hD : IsOrientedCycleGraph D) : IsOrientedCycleGraph E := by
  rcases hD with ⟨n, hn, e, he⟩
  exact ⟨n, hn, e.trans φ.toEquiv, fun i j ↦ φ.map_rel_iff.trans (he i j)⟩

/-- An oriented cycle graph admits a spanning cycle walk in its inclusive underlying simple graph
whose edge set is the full undirected edge set. -/
theorem IsOrientedCycleGraph.exists_cycleWalk_edgeSet_eq {D : Digraph V}
    (hD : IsOrientedCycleGraph D) :
    ∃ (v : V) (p : D.toSimpleGraphInclusive.Walk v v),
      p.IsCycle ∧ p.edgeSet = D.toSimpleGraphInclusive.edgeSet := by
  obtain ⟨n, hn, ⟨φ⟩⟩ := hD.exists_iso_cycleGraph
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  let c := SimpleGraph.cycleGraph.cycle m
  have hc : c.IsCycle := SimpleGraph.cycleGraph.isCycle_cycle
  refine ⟨φ.symm 0, c.map φ.symm.toHom, hc.map φ.symm.injective, ?_⟩
  ext e
  rw [SimpleGraph.Walk.mem_edgeSet, SimpleGraph.Walk.edges_map, List.mem_map]
  constructor
  · rintro ⟨e', he', rfl⟩
    induction e' with | h a b =>
    exact (φ.symm.map_rel_iff.mpr (c.edges_subset_edgeSet he') : D.toSimpleGraphInclusive.Adj _ _)
  · intro he
    induction e with | h a b =>
    have hab : (SimpleGraph.cycleGraph (m + 3)).Adj (φ a) (φ b) := φ.map_rel_iff.mpr he
    refine ⟨s(φ a, φ b), ?_, by simp⟩
    have hmem_i : ∀ i : Fin (m + 3), s(i, i + 1) ∈ c.edges := fun i ↦ by
      have hsub := c.toSubgraph.neighborSet_subset i
      have hdeg_c :=
        hc.ncard_neighborSet_toSubgraph_eq_two (SimpleGraph.cycleGraph.mem_support_cycle i)
      have hdeg_g : ((SimpleGraph.cycleGraph (m + 3)).neighborSet i).ncard = 2 := by
        rw [← (SimpleGraph.cycleGraph (m + 3)).coe_neighborFinset i, Set.ncard_coe_finset]
        exact SimpleGraph.cycleGraph_degree_three_le
      have heq := Set.eq_of_subset_of_ncard_le hsub (by omega) (Set.toFinite _)
      have hadj : i + 1 ∈ c.toSubgraph.neighborSet i := by
        rw [heq]; simp [SimpleGraph.cycleGraph_adj]
      exact SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges.mp hadj
    rcases SimpleGraph.cycleGraph_adj.mp hab with hsub | hsub
    · rw [eq_add_of_sub_eq' hsub, Sym2.eq_swap]; exact hmem_i (φ b)
    · rw [eq_add_of_sub_eq' hsub]; exact hmem_i (φ a)

/-- A set of undirected edges `E : Set (Sym2 V)` is a *simple cycle edge set* in `G` if `E` is the
edge set of some cycle walk `p : G.Walk v v` with `p.IsCycle`. -/
def IsSimpleCycleEdgeSet (G : SimpleGraph V) (E : Set (Sym2 V)) : Prop :=
  ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ p.edgeSet = E

/-- Definitional unfolding of `IsSimpleCycleEdgeSet`. -/
lemma isSimpleCycleEdgeSet_def (G : SimpleGraph V) (E : Set (Sym2 V)) :
    IsSimpleCycleEdgeSet G E = ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ p.edgeSet = E := by rfl

/-- Characterization of `IsSimpleCycleEdgeSet`. -/
@[simp, grind =] theorem isSimpleCycleEdgeSet_iff (G : SimpleGraph V) (E : Set (Sym2 V)) :
    IsSimpleCycleEdgeSet G E ↔ ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ p.edgeSet = E := by rfl

/-- Mapping along an injective graph homomorphism preserves simple cycle edge sets. -/
theorem IsSimpleCycleEdgeSet.image_map {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (hinj : Function.Injective f) {E : Set (Sym2 V)}
    (hE : IsSimpleCycleEdgeSet G E) : IsSimpleCycleEdgeSet H (Sym2.map f '' E) := by
  obtain ⟨v, p, hp, rfl⟩ := hE
  refine ⟨f v, p.map f, hp.map hinj, ?_⟩
  ext e; simp [SimpleGraph.Walk.mem_edgeSet]

/-- An oriented cycle graph has a unique simple cycle edge set, namely its full undirected edge
set. -/
theorem IsOrientedCycleGraph.existsUnique_simpleCycleEdgeSet {D : Digraph V}
    (hD : IsOrientedCycleGraph D) :
    ∃! E : Set (Sym2 V), IsSimpleCycleEdgeSet D.toSimpleGraphInclusive E := by
  have : Finite V := hD.finite
  obtain ⟨v₀, p₀, hp₀, hp₀e⟩ := hD.exists_cycleWalk_edgeSet_eq
  refine ⟨D.toSimpleGraphInclusive.edgeSet, ⟨v₀, p₀, hp₀, hp₀e⟩, ?_⟩
  rintro E ⟨v, p, hp, rfl⟩
  have hnbr_eq : ∀ u ∈ p.support,
      p.toSubgraph.neighborSet u = D.toSimpleGraphInclusive.neighborSet u := fun u hu ↦ by
    have hc := hp.ncard_neighborSet_toSubgraph_eq_two hu
    have hg := hD.ncard_neighborSet_eq_two u
    exact Set.eq_of_subset_of_ncard_le (p.toSubgraph.neighborSet_subset u) (by omega)
      (Set.toFinite _)
  have hwalk_mem : ∀ {a b : V} (q : D.toSimpleGraphInclusive.Walk a b),
      a ∈ p.support → b ∈ p.support := by
    intro a b q
    induction q with
    | nil => exact id
    | @cons a b c hab _ ih =>
      intro ha
      have hb : b ∈ p.toSubgraph.neighborSet a := by rw [hnbr_eq a ha]; exact hab
      exact ih (p.mem_support_of_adj_toSubgraph hb.symm)
  ext e
  refine ⟨fun he ↦ p.edges_subset_edgeSet he, ?_⟩
  induction e with | h a b =>
  intro hab
  obtain ⟨q⟩ := hD.connected_toSimpleGraphInclusive v a
  have ha : a ∈ p.support := hwalk_mem q (SimpleGraph.Walk.start_mem_support p)
  have hb : b ∈ p.toSubgraph.neighborSet a := by rw [hnbr_eq a ha]; exact hab
  exact SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges.mp hb

/-- Given a subdigraph `C : D.Subgraph` whose intrinsic digraph is an oriented cycle graph, the
image of `C.coe.toSimpleGraphInclusive.edgeSet` in `Sym2 V` is a simple cycle edge set of
`D.toSimpleGraphInclusive`. -/
theorem IsOrientedCycleGraph.isSimpleCycleEdgeSet {D : Digraph V} {C : D.Subgraph}
    (hC : IsOrientedCycleGraph C.coe) :
    IsSimpleCycleEdgeSet D.toSimpleGraphInclusive
      (Sym2.map Subtype.val '' C.coe.toSimpleGraphInclusive.edgeSet) := by
  obtain ⟨v, p, hp, hpe⟩ := hC.exists_cycleWalk_edgeSet_eq
  let f : C.coe.toSimpleGraphInclusive →g D.toSimpleGraphInclusive :=
    { toFun := Subtype.val
      map_rel' := fun {u w} huw ↦ ⟨Subtype.val_injective.ne huw.1,
        huw.2.elim (fun h ↦ .inl (C.adj_sub h)) (fun h ↦ .inr (C.adj_sub h))⟩ }
  exact hpe ▸ IsSimpleCycleEdgeSet.image_map f Subtype.val_injective ⟨v, p, hp, rfl⟩

/-- The induced-orientation subdigraph of `D` determined by an undirected edge set `E` of
`D.toSimpleGraphInclusive`. -/
def cycleSubgraphOfEdgeSet (D : Digraph V) (E : Set (Sym2 V)) : D.Subgraph where
  verts := {v : V | ∃ w : V, s(v, w) ∈ E}
  Adj u v := D.Adj u v ∧ s(u, v) ∈ E
  adj_sub h := h.1
  head_vert h := ⟨_, h.2⟩
  tail_vert h := ⟨_, Sym2.eq_swap ▸ h.2⟩

/-- Definitional unfolding of `cycleSubgraphOfEdgeSet`. -/
lemma cycleSubgraphOfEdgeSet_def (D : Digraph V) (E : Set (Sym2 V)) :
    cycleSubgraphOfEdgeSet D E =
      ⟨{v : V | ∃ w : V, s(v, w) ∈ E}, fun u v ↦ D.Adj u v ∧ s(u, v) ∈ E,
        fun h ↦ h.1, fun h ↦ ⟨_, h.2⟩, fun h ↦ ⟨_, Sym2.eq_swap ▸ h.2⟩⟩ := by rfl

/-- Membership in `(cycleSubgraphOfEdgeSet D E).verts`. -/
@[simp] theorem mem_verts_cycleSubgraphOfEdgeSet (D : Digraph V) (E : Set (Sym2 V)) (v : V) :
    v ∈ (cycleSubgraphOfEdgeSet D E).verts ↔ ∃ w : V, s(v, w) ∈ E := by rfl

/-- Adjacency in `cycleSubgraphOfEdgeSet D E`. -/
@[simp] theorem adj_cycleSubgraphOfEdgeSet (D : Digraph V) (E : Set (Sym2 V)) (u v : V) :
    (cycleSubgraphOfEdgeSet D E).Adj u v ↔ D.Adj u v ∧ s(u, v) ∈ E := by rfl

/-- If `C : D.Subgraph` is an oriented cycle graph in an oriented digraph `D`, then
`cycleSubgraphOfEdgeSet D E` (where `E` is the undirected edge set of `C`) recovers `C`. -/
theorem cycleSubgraphOfEdgeSet_eq_of_isOrientedCycleGraph {D : Digraph V} (hD : D.IsOriented)
    {C : D.Subgraph} (hC : IsOrientedCycleGraph C.coe) :
    cycleSubgraphOfEdgeSet D
      (Sym2.map Subtype.val '' C.coe.toSimpleGraphInclusive.edgeSet) = C := by
  have hloop : C.coe.IsLoopless := hC.isLoopless
  ext x y
  · simp only [mem_verts_cycleSubgraphOfEdgeSet, Set.mem_image]
    constructor
    · rintro ⟨w, e, _, heq⟩
      induction e with | h a b =>
      simp only [Sym2.map_mk, Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact a.2
      · exact b.2
    · intro hx
      obtain ⟨⟨w, hxw, _⟩, _⟩ := hC.existsUnique_adj ⟨x, hx⟩
      exact ⟨w.1, s(⟨x, hx⟩, w), ⟨hloop.ne_of_adj hxw, .inl hxw⟩, by simp⟩
  · simp only [adj_cycleSubgraphOfEdgeSet, Set.mem_image]
    constructor
    · rintro ⟨hxD, e, he, heq⟩
      induction e with | h a b =>
      obtain ⟨_, hadj⟩ := he
      simp only [Sym2.map_mk, Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hadj.elim id fun hba ↦ (hD (C.adj_sub hba) hxD).elim
      · exact hadj.elim (fun hab ↦ (hD (C.adj_sub hab) hxD).elim) id
    · intro hxy
      exact ⟨C.adj_sub hxy, s(⟨_, C.head_vert hxy⟩, ⟨_, C.tail_vert hxy⟩),
        ⟨hloop.ne_of_adj hxy, .inl hxy⟩, rfl⟩

/-- For an oriented cycle graph `D`, `cycleSubgraphOfEdgeSet D D.toSimpleGraphInclusive.edgeSet`
is the full subdigraph `⊤`. -/
theorem cycleSubgraphOfEdgeSet_edgeSet_of_isOrientedCycleGraph {D : Digraph V}
    (hD : IsOrientedCycleGraph D) :
    cycleSubgraphOfEdgeSet D D.toSimpleGraphInclusive.edgeSet = ⊤ := by
  have hloop : D.IsLoopless := hD.isLoopless
  ext x y
  · simp only [mem_verts_cycleSubgraphOfEdgeSet, Digraph.Subgraph.top_verts, Set.mem_univ,
      iff_true]
    obtain ⟨⟨w, hxw, _⟩, _⟩ := hD.existsUnique_adj x
    exact ⟨w, hloop.ne_of_adj hxw, .inl hxw⟩
  · simp only [adj_cycleSubgraphOfEdgeSet, Digraph.Subgraph.top_adj, and_iff_left_iff_imp]
    exact fun hxy ↦ ⟨hloop.ne_of_adj hxy, .inl hxy⟩

end OrientedCycles

/-! ### Section 2.3.2: Unicycle Oriented Graphs and Subgraphs (Definition 2.11) -/

section UnicycleGraphs
variable {V : Type*}

/-- **Definition 2.11** (repaired degree bound `2 ≤ deg_G(x)`, see Erratum #1):
a weighted digraph `(D, w)` is a *unicycle oriented graph* if:
1. the inclusive underlying simple graph `D.toSimpleGraphInclusive` is connected and has a unique
   simple cycle edge set `E`;
2. `C = cycleSubgraphOfEdgeSet D E` is an oriented cycle and every `y ∉ C.verts` is reachable
   from some `c ∈ C.verts` by a directed path in `D`;
3. every vertex `x` of undirected degree at least `2` satisfies `w x ≠ 1`. -/
def IsUnicycleOriented (D : Digraph V) (w : V → ℕ) : Prop :=
  D.toSimpleGraphInclusive.Connected ∧
    (∃! E : Set (Sym2 V), IsSimpleCycleEdgeSet D.toSimpleGraphInclusive E) ∧
    (∀ E : Set (Sym2 V), IsSimpleCycleEdgeSet D.toSimpleGraphInclusive E →
      IsOrientedCycleGraph (cycleSubgraphOfEdgeSet D E).coe ∧
      ∀ y ∈ Set.univ \ (cycleSubgraphOfEdgeSet D E).verts,
        ∃ c ∈ (cycleSubgraphOfEdgeSet D E).verts, ReflTransGen D.Adj c y) ∧
    (∀ x : V, 2 ≤ (D.toSimpleGraphInclusive.neighborSet x).ncard → w x ≠ 1)

/-- Definitional unfolding of `IsUnicycleOriented`. -/
lemma isUnicycleOriented_def (D : Digraph V) (w : V → ℕ) :
    IsUnicycleOriented D w =
      (D.toSimpleGraphInclusive.Connected ∧
        (∃! E : Set (Sym2 V), IsSimpleCycleEdgeSet D.toSimpleGraphInclusive E) ∧
        (∀ E : Set (Sym2 V), IsSimpleCycleEdgeSet D.toSimpleGraphInclusive E →
          IsOrientedCycleGraph (cycleSubgraphOfEdgeSet D E).coe ∧
          ∀ y ∈ Set.univ \ (cycleSubgraphOfEdgeSet D E).verts,
            ∃ c ∈ (cycleSubgraphOfEdgeSet D E).verts, ReflTransGen D.Adj c y) ∧
        (∀ x : V, 2 ≤ (D.toSimpleGraphInclusive.neighborSet x).ncard → w x ≠ 1)) := by rfl

/-- Characterization of `IsUnicycleOriented`. -/
@[grind =] theorem isUnicycleOriented_iff (D : Digraph V) (w : V → ℕ) :
    IsUnicycleOriented D w ↔
      D.toSimpleGraphInclusive.Connected ∧
        (∃! E : Set (Sym2 V), IsSimpleCycleEdgeSet D.toSimpleGraphInclusive E) ∧
        (∀ E : Set (Sym2 V), IsSimpleCycleEdgeSet D.toSimpleGraphInclusive E →
          IsOrientedCycleGraph (cycleSubgraphOfEdgeSet D E).coe ∧
          ∀ y ∈ Set.univ \ (cycleSubgraphOfEdgeSet D E).verts,
            ∃ c ∈ (cycleSubgraphOfEdgeSet D E).verts, ReflTransGen D.Adj c y) ∧
        (∀ x : V, 2 ≤ (D.toSimpleGraphInclusive.neighborSet x).ncard → w x ≠ 1) := by rfl

/-- A unicycle oriented graph has a connected inclusive underlying simple graph. -/
theorem IsUnicycleOriented.connected {D : Digraph V} {w : V → ℕ} (hD : IsUnicycleOriented D w) :
    D.toSimpleGraphInclusive.Connected := hD.1

/-- A unicycle oriented graph is nonempty. -/
theorem IsUnicycleOriented.nonempty {D : Digraph V} {w : V → ℕ} (hD : IsUnicycleOriented D w) :
    Nonempty V := hD.1.nonempty

private theorem reflTransGen_map {W : Type*} {R : V → V → Prop} {S : W → W → Prop} (f : V → W)
    (hf : ∀ {a b}, R a b → S (f a) (f b)) {a b : V} (h : ReflTransGen R a b) :
    ReflTransGen S (f a) (f b) := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact ih.tail (hf hbc)

private theorem mem_sym2_image_iff {W : Type*} {f : V → W} (hf : Injective f)
    {E : Set (Sym2 V)} {a b : V} : s(f a, f b) ∈ Sym2.map f '' E ↔ s(a, b) ∈ E := by
  constructor
  · rintro ⟨e, he, heq⟩
    induction e with | h u v =>
    simp only [Sym2.map_mk, Sym2.eq_iff] at heq
    rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← hf h1, ← hf h2]; exact he
    · rw [← hf h1, ← hf h2, Sym2.eq_swap]; exact he
  · exact fun h ↦ ⟨s(a, b), h, rfl⟩

private theorem mem_verts_cycleSubgraph_image {W : Type*} {D : Digraph W} {f : V → W}
    {E : Set (Sym2 V)} {x : W} :
    x ∈ (cycleSubgraphOfEdgeSet D (Sym2.map f '' E)).verts ↔
      ∃ u : V, f u = x ∧ ∃ w : V, s(u, w) ∈ E := by
  simp only [mem_verts_cycleSubgraphOfEdgeSet, Set.mem_image]
  constructor
  · rintro ⟨w, e, he, heq⟩
    induction e with | h a b =>
    simp only [Sym2.map_mk, Sym2.eq_iff] at heq
    rcases heq with ⟨ha, _⟩ | ⟨_, hb⟩
    · exact ⟨a, ha, b, he⟩
    · exact ⟨b, hb, a, Sym2.eq_swap ▸ he⟩
  · rintro ⟨u, rfl, w, hw⟩
    exact ⟨f w, s(u, w), hw, rfl⟩

private noncomputable def cycleSubgraphImageIso {W : Type*} {D : Digraph V} {E : Digraph W}
    (f : V → W) (hf : Injective f) (hadj : ∀ a b : V, E.Adj (f a) (f b) ↔ D.Adj a b)
    (S : Set (Sym2 V)) :
    (cycleSubgraphOfEdgeSet D S).coe.Iso
      (cycleSubgraphOfEdgeSet E (Sym2.map f '' S)).coe := by
  classical
  have hmem : ∀ u : V, f u ∈ (cycleSubgraphOfEdgeSet E (Sym2.map f '' S)).verts ↔
      u ∈ (cycleSubgraphOfEdgeSet D S).verts := fun u ↦ by
    rw [mem_verts_cycleSubgraph_image, mem_verts_cycleSubgraphOfEdgeSet]
    exact ⟨fun ⟨a, ha, h⟩ ↦ hf ha ▸ h, fun h ↦ ⟨u, rfl, h⟩⟩
  refine
    { toFun := fun u ↦ ⟨f u.1, (hmem u.1).mpr u.2⟩
      invFun := fun v ↦
        have hv : ∃ u : V, f u = v.1 ∧ ∃ w : V, s(u, w) ∈ S :=
          mem_verts_cycleSubgraph_image.mp v.2
        ⟨Classical.choose hv, (Classical.choose_spec hv).2⟩
      left_inv := fun u ↦ Subtype.ext (hf (Classical.choose_spec
        (mem_verts_cycleSubgraph_image.mp ((hmem u.1).mpr u.2))).1)
      right_inv := fun v ↦ Subtype.ext (Classical.choose_spec
        (mem_verts_cycleSubgraph_image.mp v.2)).1
      map_rel_iff' := fun {a b} ↦ by
        change (E.Adj (f a.1) (f b.1) ∧ s(f a.1, f b.1) ∈ Sym2.map f '' S) ↔
          (D.Adj a.1 b.1 ∧ s(a.1, b.1) ∈ S)
        rw [hadj, mem_sym2_image_iff hf] }

/-- Transferring `IsUnicycleOriented` along a weight-preserving digraph isomorphism. -/
theorem IsUnicycleOriented.of_iso {W : Type*} {D : Digraph V} {E : Digraph W}
    {wD : V → ℕ} {wE : W → ℕ} (φ : D.Iso E) (hw : ∀ v : V, wE (φ v) = wD v)
    (hD : IsUnicycleOriented D wD) : IsUnicycleOriented E wE := by
  rcases hD with ⟨hconn, ⟨E₀, hE₀, hE₀uniq⟩, hcyc, hdeg⟩
  let ψ : D.toSimpleGraphInclusive ≃g E.toSimpleGraphInclusive :=
    { toEquiv := φ.toEquiv
      map_rel_iff' := fun {u v} ↦ by
        simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
        exact ⟨fun ⟨hne, h⟩ ↦ ⟨fun heq ↦ hne (congrArg φ heq),
            h.imp (φ.map_rel_iff.mp) (φ.map_rel_iff.mp)⟩,
          fun ⟨hne, h⟩ ↦ ⟨φ.injective.ne hne, h.imp (φ.map_rel_iff.mpr) (φ.map_rel_iff.mpr)⟩⟩ }
  have hE₀' : IsSimpleCycleEdgeSet E.toSimpleGraphInclusive (Sym2.map φ '' E₀) :=
    hE₀.image_map ψ.toHom φ.injective
  have huniq' : ∀ E', IsSimpleCycleEdgeSet E.toSimpleGraphInclusive E' → E' = Sym2.map φ '' E₀ :=
    fun E' hE' ↦ by
      have hEq : Sym2.map φ.symm '' E' = E₀ :=
        hE₀uniq _ (hE'.image_map ψ.symm.toHom φ.symm.injective)
      rw [← hEq]
      ext x
      simp only [Set.mem_image]
      refine ⟨fun hx ↦ ⟨Sym2.map φ.symm x, ⟨x, hx, rfl⟩, by simp [Sym2.map_map]⟩, ?_⟩
      rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      simpa [Sym2.map_map] using hy
  refine ⟨ψ.connected_iff.mp hconn, ⟨Sym2.map φ '' E₀, hE₀', huniq'⟩, ?_, ?_⟩
  · intro E' hE'
    rw [huniq' E' hE']
    obtain ⟨hC₀, hreach₀⟩ := hcyc E₀ hE₀
    have hmem : ∀ v : V, φ v ∈ (cycleSubgraphOfEdgeSet E (Sym2.map φ '' E₀)).verts ↔
        v ∈ (cycleSubgraphOfEdgeSet D E₀).verts := fun v ↦ by
      rw [mem_verts_cycleSubgraph_image, mem_verts_cycleSubgraphOfEdgeSet]
      exact ⟨fun ⟨a, ha, h⟩ ↦ φ.injective ha ▸ h, fun h ↦ ⟨v, rfl, h⟩⟩
    refine ⟨hC₀.of_iso (cycleSubgraphImageIso φ φ.injective (fun _ _ ↦ φ.map_rel_iff) E₀),
      fun y hy ↦ ?_⟩
    have hy₀ : φ.symm y ∈ Set.univ \ (cycleSubgraphOfEdgeSet D E₀).verts :=
      ⟨Set.mem_univ _, fun h ↦ hy.2 (by simpa using (hmem (φ.symm y)).mpr h)⟩
    obtain ⟨c, hc, hpath⟩ := hreach₀ (φ.symm y) hy₀
    refine ⟨φ c, (hmem c).mpr hc, ?_⟩
    have hmap := reflTransGen_map φ (fun h ↦ φ.map_rel_iff.mpr h) hpath
    simpa using hmap
  · intro x hx
    have hset : E.toSimpleGraphInclusive.neighborSet x =
        φ '' D.toSimpleGraphInclusive.neighborSet (φ.symm x) := by
      ext z
      simp only [SimpleGraph.mem_neighborSet, Set.mem_image]
      refine ⟨fun hxz ↦ ⟨φ.symm z, ψ.symm.map_rel_iff.mpr hxz, φ.apply_symm_apply z⟩, ?_⟩
      rintro ⟨u, hu, rfl⟩
      have hadj : E.toSimpleGraphInclusive.Adj (ψ (φ.symm x)) (ψ u) := ψ.map_rel_iff.mpr hu
      change E.toSimpleGraphInclusive.Adj (φ (φ.symm x)) (φ u) at hadj
      simpa using hadj
    rw [hset, Set.ncard_image_of_injective _ φ.injective] at hx
    rw [← φ.apply_symm_apply x, hw (φ.symm x)]
    exact hdeg (φ.symm x) hx

/-- Every oriented cycle graph whose vertices all have weight `≠ 1` is a unicycle oriented
graph. -/
theorem IsOrientedCycleGraph.isUnicycleOriented {D : Digraph V} {w : V → ℕ}
    (hD : IsOrientedCycleGraph D) (hw : ∀ x : V, w x ≠ 1) : IsUnicycleOriented D w := by
  refine ⟨hD.connected_toSimpleGraphInclusive, hD.existsUnique_simpleCycleEdgeSet, ?_,
    fun x _ ↦ hw x⟩
  intro E hE
  obtain ⟨E₀, _, huniq⟩ := hD.existsUnique_simpleCycleEdgeSet
  obtain ⟨v₀, p₀, hp₀, hp₀e⟩ := hD.exists_cycleWalk_edgeSet_eq
  have hEq : E = D.toSimpleGraphInclusive.edgeSet :=
    (huniq E hE).trans (huniq _ ⟨v₀, p₀, hp₀, hp₀e⟩).symm
  rw [hEq, cycleSubgraphOfEdgeSet_edgeSet_of_isOrientedCycleGraph hD]
  refine ⟨hD.of_iso ⟨⟨fun v ↦ ⟨v, Set.mem_univ v⟩, Subtype.val, fun _ ↦ rfl, fun _ ↦ rfl⟩,
    .rfl⟩, fun _ hy ↦ by simp at hy⟩

private def HasStepPath (R : V → V → Prop) : ℕ → V → V → Prop
  | 0, a, b => a = b
  | n + 1, a, b => ∃ y : V, HasStepPath R n a y ∧ R y b

private theorem exists_hasStepPath_of_reflTransGen {R : V → V → Prop} {a b : V}
    (h : ReflTransGen R a b) : ∃ n : ℕ, HasStepPath R n a b := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | @tail b _ _ hbc ih => obtain ⟨n, hn⟩ := ih; exact ⟨n + 1, b, hn, hbc⟩

/-- In any finite unicycle oriented graph `(D, w)`, every vertex `x` has an in-neighbor `y` with
`D.Adj y x` and `w y ≠ 1` (since `y` either lies on the oriented cycle `C` or is an internal
vertex of a shortest directed path from `C` to `x`, so `2 ≤ deg_G(y)`). -/
theorem IsUnicycleOriented.exists_inNeighbor_heavy [Finite V] {D : Digraph V} {w : V → ℕ}
    (hD : IsUnicycleOriented D w) (x : V) : ∃ y : V, D.Adj y x ∧ w y ≠ 1 := by
  classical
  rcases hD with ⟨_, ⟨E, hE, _⟩, hcyc, hdeg⟩
  obtain ⟨hC, hreach⟩ := hcyc E hE
  set C := cycleSubgraphOfEdgeSet D E
  have hC_deg : ∀ v : C.verts, 2 ≤ (D.toSimpleGraphInclusive.neighborSet v.1).ncard := fun v ↦ by
    have hsub : Subtype.val '' C.coe.toSimpleGraphInclusive.neighborSet v ⊆
        D.toSimpleGraphInclusive.neighborSet v.1 := by
      rintro z ⟨u, hu, rfl⟩
      exact ⟨Subtype.val_injective.ne hu.1,
        hu.2.elim (fun h ↦ .inl (C.adj_sub h)) (fun h ↦ .inr (C.adj_sub h))⟩
    have hcard := Set.ncard_le_ncard hsub (Set.toFinite _)
    rwa [Set.ncard_image_of_injective _ Subtype.val_injective,
      hC.ncard_neighborSet_eq_two v] at hcard
  by_cases hx : x ∈ C.verts
  · obtain ⟨_, ⟨y, hyx, _⟩⟩ := hC.existsUnique_adj ⟨x, hx⟩
    exact ⟨y.1, C.adj_sub hyx, hdeg y.1 (hC_deg y)⟩
  · obtain ⟨c₀, hc₀, hpath₀⟩ := hreach x ⟨Set.mem_univ _, hx⟩
    have hex : ∃ n : ℕ, ∃ c ∈ C.verts, HasStepPath D.Adj n c x := by
      obtain ⟨n, hn⟩ := exists_hasStepPath_of_reflTransGen hpath₀
      exact ⟨n, c₀, hc₀, hn⟩
    set n := Nat.find hex
    have hspec : ∃ c ∈ C.verts, HasStepPath D.Adj n c x := Nat.find_spec hex
    obtain ⟨c, hc, hstep⟩ := hspec
    have hmin : ∀ m < n, ¬ ∃ c' ∈ C.verts, HasStepPath D.Adj m c' x := fun m hm ↦
      Nat.find_min hex hm
    cases hn : n with
    | zero => rw [hn] at hstep; exact (hx (hstep ▸ hc)).elim
    | succ m =>
      rw [hn] at hstep
      obtain ⟨y, hmy, hyx⟩ := hstep
      have hyx_ne : y ≠ x := fun heq ↦ hmin m (by omega) ⟨c, hc, heq ▸ hmy⟩
      cases hm : m with
      | zero =>
        rw [hm] at hmy
        exact ⟨y, hyx, hdeg y (hC_deg ⟨y, hmy ▸ hc⟩)⟩
      | succ k =>
        rw [hm] at hmy
        obtain ⟨z, hkz, hzy⟩ := hmy
        have hzy_ne : z ≠ y := fun heq ↦ hmin (k + 1) (by omega) ⟨c, hc, y, heq ▸ hkz, hyx⟩
        have hzx_ne : z ≠ x := fun heq ↦ hmin k (by omega) ⟨c, hc, heq ▸ hkz⟩
        have hsub : ({z, x} : Set V) ⊆ D.toSimpleGraphInclusive.neighborSet y := by
          rintro u (rfl | rfl)
          · exact ⟨hzy_ne.symm, .inr hzy⟩
          · exact ⟨hyx_ne, .inl hyx⟩
        have hcard := Set.ncard_le_ncard hsub (Set.toFinite _)
        rw [Set.ncard_pair hzx_ne] at hcard
        exact ⟨y, hyx, hdeg y hcard⟩

/-- A subdigraph `H : D.Subgraph` is a *unicycle oriented subgraph* of `(D, w)` if its intrinsic
digraph `H.coe` with restricted weights `fun x : H.verts ↦ w x.1` is a unicycle oriented graph. -/
def IsUnicycleOrientedSubgraph (D : Digraph V) (w : V → ℕ) (H : D.Subgraph) : Prop :=
  IsUnicycleOriented H.coe (fun x : H.verts ↦ w x.1)

/-- Definitional unfolding of `IsUnicycleOrientedSubgraph`. -/
lemma isUnicycleOrientedSubgraph_def (D : Digraph V) (w : V → ℕ) (H : D.Subgraph) :
    IsUnicycleOrientedSubgraph D w H = IsUnicycleOriented H.coe (fun x : H.verts ↦ w x.1) := by
  rfl

/-- Characterization of `IsUnicycleOrientedSubgraph`. -/
@[simp, grind =] theorem isUnicycleOrientedSubgraph_iff (D : Digraph V) (w : V → ℕ)
    (H : D.Subgraph) :
    IsUnicycleOrientedSubgraph D w H ↔ IsUnicycleOriented H.coe (fun x : H.verts ↦ w x.1) := by
  rfl

/-- Every unicycle oriented subgraph has a nonempty vertex set. -/
theorem IsUnicycleOrientedSubgraph.verts_nonempty {D : Digraph V} {w : V → ℕ} {H : D.Subgraph}
    (hH : IsUnicycleOrientedSubgraph D w H) : H.verts.Nonempty :=
  Set.nonempty_coe_sort.mp hH.nonempty

end UnicycleGraphs

/-! ### Section 2.3.3: Leaf Extension and Lemma 2.12 (`\label{lemma2-V}`) -/

section LeafExtensionAndLemma212
variable {V : Type*}

private theorem exists_walk_map_eq {α β : Type*} {G₁ : SimpleGraph α} {G₂ : SimpleGraph β}
    (ι : G₁ →g G₂) (hι_inj : Injective ι) (hι_adj : ∀ a b, G₂.Adj (ι a) (ι b) ↔ G₁.Adj a b) :
    ∀ {u v : β} (p : G₂.Walk u v), (∀ z ∈ p.support, ∃ w : α, ι w = z) →
      ∀ (a b : α) (ha : ι a = u) (hb : ι b = v),
        ∃ p₁ : G₁.Walk a b, p₁.map ι = p.copy ha.symm hb.symm
  | _, _, .nil, _, a, b, ha, hb => by
    have hab : a = b := hι_inj (ha.trans hb.symm)
    subst hab; rcases ha with rfl
    exact ⟨.nil, rfl⟩
  | _, _, .cons (v := m) hadj q, hsupp, a, b, ha, hb => by
    obtain ⟨c, hc⟩ := hsupp m (by simp)
    obtain ⟨q₁, hq₁⟩ := exists_walk_map_eq ι hι_inj hι_adj q
      (fun z hz ↦ hsupp z (by simp [hz])) c b hc hb
    rcases ha with rfl; rcases hc with rfl; rcases hb with rfl
    exact ⟨.cons ((hι_adj a c).mp hadj) q₁, by simpa using hq₁⟩

private theorem isCycle_of_map_eq {α β : Type*} {G₁ : SimpleGraph α} {G₂ : SimpleGraph β}
    (ι : G₁ →g G₂) {a : α} {p₁ : G₁.Walk a a} {p : G₂.Walk (ι a) (ι a)}
    (hmap : p₁.map ι = p) (hp : p.IsCycle) : p₁.IsCycle := by
  have htrail : p₁.IsTrail := ⟨((by rw [← SimpleGraph.Walk.edges_map, hmap]; exact hp.edges_nodup :
    (p₁.edges.map (Sym2.map ι)).Nodup)).of_map⟩
  have hne : p₁ ≠ .nil := fun h ↦ hp.ne_nil (by rw [← hmap, h, SimpleGraph.Walk.map_nil])
  have hsupp : p₁.support.tail.Nodup := by
    have hnodup : (p₁.support.tail.map ι).Nodup := by
      rw [List.map_tail, ← SimpleGraph.Walk.support_map, hmap]
      exact hp.support_nodup
    exact hnodup.of_map
  exact ⟨⟨htrail, hne⟩, hsupp⟩

private def addLeafSubgraph {D : Digraph V} (H : D.Subgraph) (y x : V)
    (hy : y ∈ H.verts) (hyx : D.Adj y x) : D.Subgraph where
  verts := insert x H.verts
  Adj u v := H.Adj u v ∨ (u = y ∧ v = x)
  adj_sub h := h.elim (fun h' ↦ H.adj_sub h') (fun ⟨hu, hv⟩ ↦ hu ▸ hv ▸ hyx)
  head_vert h := h.elim (fun h' ↦ .inr (H.head_vert h')) (fun ⟨hu, _⟩ ↦ .inr (hu ▸ hy))
  tail_vert h := h.elim (fun h' ↦ .inr (H.tail_vert h')) (fun ⟨_, hv⟩ ↦ .inl hv)

private theorem addLeafSubgraph_isUnicycleOriented {D : Digraph V} {w : V → ℕ} {H : D.Subgraph}
    (hH : IsUnicycleOrientedSubgraph D w H) {y x : V} (hy : y ∈ H.verts) (hx : x ∉ H.verts)
    (hyx : D.Adj y x) (hyw : w y ≠ 1) :
    IsUnicycleOrientedSubgraph D w (addLeafSubgraph H y x hy hyx) := by
  let H₂ := addLeafSubgraph H y x hy hyx
  let G₁ := H.coe.toSimpleGraphInclusive
  let G₂ := H₂.coe.toSimpleGraphInclusive
  let x₂ : H₂.verts := ⟨x, .inl rfl⟩
  let y₁ : H.verts := ⟨y, hy⟩
  let y₂ : H₂.verts := ⟨y, .inr hy⟩
  have hxy_ne : x ≠ y := fun h ↦ hx (h ▸ hy)
  let ιFun : H.verts → H₂.verts := fun v ↦ ⟨v.1, .inr v.2⟩
  have hι_inj : Injective ιFun := fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : H₂.verts → V) h)
  have hι_adj_digraph : ∀ a b : H.verts, H₂.coe.Adj (ιFun a) (ιFun b) ↔ H.coe.Adj a b :=
    fun a b ↦ by
      have hb : b.1 ≠ x := fun h ↦ hx (h ▸ b.2)
      simp [H₂, ιFun, addLeafSubgraph, hb]
  have hι_adj : ∀ a b : H.verts, G₂.Adj (ιFun a) (ιFun b) ↔ G₁.Adj a b := fun a b ↦ by
    simp only [G₁, G₂, Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj,
      hι_adj_digraph, hι_inj.ne_iff]
  let ι : G₁ →g G₂ := ⟨ιFun, fun hab ↦ (hι_adj _ _).mpr hab⟩
  have hx₂_adj : ∀ v : H₂.verts, G₂.Adj x₂ v ↔ v = y₂ := fun v ↦ by
    simp only [G₂, H₂, x₂, y₂, addLeafSubgraph, Digraph.toSimpleGraphInclusive]
    constructor
    · rintro ⟨_, (h1 | ⟨h1, _⟩) | (h2 | ⟨h2, _⟩)⟩
      · exact (hx (H.head_vert h1)).elim
      · exact (hxy_ne h1).elim
      · exact (hx (H.tail_vert h2)).elim
      · exact Subtype.ext h2
    · rintro rfl
      exact ⟨fun h ↦ hxy_ne (congrArg Subtype.val h), .inr (.inr ⟨rfl, rfl⟩)⟩
  have hx₂_nbr : G₂.neighborSet x₂ = {y₂} := Set.ext hx₂_adj
  have : Nonempty H₂.verts := ⟨x₂⟩
  have hconn₂ : G₂.Connected := ⟨fun u v ↦ by
    have hreach_y₂ : ∀ z : H₂.verts, G₂.Reachable z y₂ := fun z ↦ by
      rcases z.2 with hzx | hzH
      · exact SimpleGraph.Adj.reachable ((hx₂_adj y₂).mpr rfl) |>
          fun h ↦ (Subtype.ext hzx : z = x₂) ▸ h
      · exact (hH.1 ⟨z.1, hzH⟩ y₁).map ι
    exact (hreach_y₂ u).trans (hreach_y₂ v).symm⟩
  rcases hH with ⟨_, ⟨E₁, hE₁, hE₁uniq⟩, hcyc₁, hdeg₁⟩
  let E₂ : Set (Sym2 H₂.verts) := Sym2.map ιFun '' E₁
  have hE₂ : IsSimpleCycleEdgeSet G₂ E₂ := hE₁.image_map ι hι_inj
  have hE₂uniq : ∀ E', IsSimpleCycleEdgeSet G₂ E' → E' = E₂ := by
    rintro E' ⟨v, p, hp, rfl⟩
    have hx₂_notMem : x₂ ∉ p.support := fun hxmem ↦ by
      have hsub : p.toSubgraph.neighborSet x₂ ⊆ {y₂} := hx₂_nbr ▸ p.toSubgraph.neighborSet_subset x₂
      have hcard := Set.ncard_le_ncard hsub (Set.finite_singleton y₂)
      rw [hp.ncard_neighborSet_toSubgraph_eq_two hxmem, Set.ncard_singleton] at hcard
      omega
    have hsupp : ∀ z ∈ p.support, ∃ w : H.verts, ι w = z := fun z hz ↦ by
      rcases z.2 with hzx | hzH
      · exact (hx₂_notMem ((Subtype.ext hzx : z = x₂) ▸ hz)).elim
      · exact ⟨⟨z.1, hzH⟩, rfl⟩
    obtain ⟨v₁, hv₁⟩ := hsupp v (SimpleGraph.Walk.start_mem_support p)
    rcases hv₁ with rfl
    obtain ⟨p₁, hp₁⟩ := exists_walk_map_eq ι hι_inj hι_adj p hsupp v₁ v₁ rfl rfl
    have hp₁' : p₁.map ι = p := by simpa using hp₁
    have hp₁_eq : p₁.edgeSet = E₁ :=
      hE₁uniq p₁.edgeSet ⟨v₁, p₁, isCycle_of_map_eq ι hp₁' hp, rfl⟩
    rw [← hp₁']
    ext e
    simp only [E₂, ← hp₁_eq, SimpleGraph.Walk.mem_edgeSet, SimpleGraph.Walk.edges_map,
      List.mem_map, Set.mem_image]
    rfl
  refine ⟨hconn₂, ⟨E₂, hE₂, hE₂uniq⟩, ?_, ?_⟩
  · intro E' hE'
    rw [hE₂uniq E' hE']
    obtain ⟨hC₁, hreach₁⟩ := hcyc₁ E₁ hE₁
    have hC₁_mem : ∀ u : H.verts, ιFun u ∈ (cycleSubgraphOfEdgeSet H₂.coe E₂).verts ↔
        u ∈ (cycleSubgraphOfEdgeSet H.coe E₁).verts := fun u ↦ by
      rw [mem_verts_cycleSubgraph_image, mem_verts_cycleSubgraphOfEdgeSet]
      exact ⟨fun ⟨a, ha, h⟩ ↦ hι_inj ha ▸ h, fun h ↦ ⟨u, rfl, h⟩⟩
    refine ⟨hC₁.of_iso (cycleSubgraphImageIso ιFun hι_inj hι_adj_digraph E₁), fun z hz ↦ ?_⟩
    have hmap_path : ∀ {a b : H.verts}, ReflTransGen H.coe.Adj a b →
        ReflTransGen H₂.coe.Adj (ιFun a) (ιFun b) :=
      reflTransGen_map ιFun (fun h ↦ (hι_adj_digraph _ _).mpr h)
    rcases z.2 with hzx | hzH
    · rw [show z = x₂ from Subtype.ext hzx]
      have hy₂x₂ : H₂.coe.Adj y₂ x₂ := .inr ⟨rfl, rfl⟩
      by_cases hyC : y₁ ∈ (cycleSubgraphOfEdgeSet H.coe E₁).verts
      · exact ⟨y₂, (hC₁_mem y₁).mpr hyC, ReflTransGen.single hy₂x₂⟩
      · obtain ⟨c, hc, hpath⟩ := hreach₁ y₁ ⟨Set.mem_univ _, hyC⟩
        exact ⟨ιFun c, (hC₁_mem c).mpr hc, (hmap_path hpath).tail hy₂x₂⟩
    · let z₁ : H.verts := ⟨z.1, hzH⟩
      have hz₁_notMem : z₁ ∉ (cycleSubgraphOfEdgeSet H.coe E₁).verts :=
        fun h ↦ hz.2 ((hC₁_mem z₁).mpr h)
      obtain ⟨c, hc, hpath⟩ := hreach₁ z₁ ⟨Set.mem_univ _, hz₁_notMem⟩
      exact ⟨ιFun c, (hC₁_mem c).mpr hc, hmap_path hpath⟩
  · intro z hz
    by_cases hzx : z = x₂
    · rw [hzx, hx₂_nbr, Set.ncard_singleton] at hz; omega
    · by_cases hzy : z = y₂
      · simpa [hzy, y₂] using hyw
      · have hzH : z.1 ∈ H.verts := z.2.elim (fun h ↦ (hzx (Subtype.ext h)).elim) id
        let z₁ : H.verts := ⟨z.1, hzH⟩
        have hnbr_eq : G₂.neighborSet z = ιFun '' G₁.neighborSet z₁ := by
          ext u
          simp only [SimpleGraph.mem_neighborSet, Set.mem_image]
          refine ⟨fun hzu ↦ ?_, fun ⟨u₁, hu₁, hu⟩ ↦ hu ▸ (hι_adj z₁ u₁).mpr hu₁⟩
          have hu_ne : u ≠ x₂ := fun hu ↦ hzy ((hx₂_adj z).mp (hu ▸ hzu.symm))
          have huH : u.1 ∈ H.verts := u.2.elim (fun h ↦ (hu_ne (Subtype.ext h)).elim) id
          exact ⟨⟨u.1, huH⟩, (hι_adj z₁ ⟨u.1, huH⟩).mp hzu, rfl⟩
        rw [hnbr_eq, Set.ncard_image_of_injective _ hι_inj] at hz
        exact hdeg₁ z₁ hz

/-- **Lemma 2.12** (`\label{lemma2-V}`):
if `Set.univ` is a strong vertex cover of `(D, w)` and `D₁` is a maximal unicycle oriented
subgraph of `(D, w)`, then `Set.univ` is a strong vertex cover of the induced subdigraph
`D.induce D₁.vertsᶜ` with restricted weights. -/
theorem isStrongVertexCover_univ_delete_maximal {D : Digraph V} {w : V → ℕ}
    (hstrong : IsStrongVertexCover D w Set.univ) {D₁ : D.Subgraph}
    (hD₁ : IsUnicycleOrientedSubgraph D w D₁)
    (hmax : ∀ D₂ : D.Subgraph, IsUnicycleOrientedSubgraph D w D₂ → D₁ ≤ D₂ → D₂ = D₁) :
    IsStrongVertexCover (D.induce D₁.vertsᶜ) (fun x ↦ w x.1) Set.univ := by
  rw [isStrongVertexCover_univ_iff_exists] at hstrong ⊢
  intro x
  obtain ⟨y, hyx, hyw⟩ := hstrong x.1
  by_cases hy : y ∈ D₁.verts
  · exfalso
    let D₂ := addLeafSubgraph D₁ y x.1 hy hyx
    have hD₂ := addLeafSubgraph_isUnicycleOriented hD₁ hy x.2 hyx hyw
    have hle : D₁ ≤ D₂ := ⟨Set.subset_insert _ _, fun _ _ h ↦ .inl h⟩
    have hEq : D₂ = D₁ := hmax D₂ hD₂ hle
    have hverts : D₂.verts = D₁.verts := congrArg Digraph.Subgraph.verts hEq
    have hx_in : x.1 ∈ D₂.verts := Set.mem_insert x.1 D₁.verts
    rw [hverts] at hx_in
    exact x.2 hx_in
  · exact ⟨⟨y, hy⟩, Digraph.induce_adj.mpr hyx, hyw⟩

end LeafExtensionAndLemma212

/-! ### Section 2.3.4: Existence of Unicycle Oriented Subgraphs (Lemma 2.13) -/

section Lemma213
variable {V : Type*}

/-- Strengthened **Lemma 2.13** (`\label{lemma1-V}`):
following the backward heavy-in-neighbor walk from any vertex `y₀`, a finite oriented digraph
with `IsStrongVertexCover D w Set.univ` admits a unicycle oriented subgraph containing `y₀`. -/
theorem exists_isUnicycleOrientedSubgraph_mem [Finite V] {D : Digraph V} (hD : D.IsOriented)
    {w : V → ℕ} (hstrong : IsStrongVertexCover D w Set.univ) (y₀ : V) :
    ∃ H : D.Subgraph, IsUnicycleOrientedSubgraph D w H ∧ y₀ ∈ H.verts := by
  classical
  rw [isStrongVertexCover_univ_iff_exists] at hstrong
  choose f hf_adj hf_heavy using fun v : V ↦ hstrong v
  let seq : ℕ → V := fun m ↦ f^[m] y₀
  have hseq_adj : ∀ m : ℕ, D.Adj (seq (m + 1)) (seq m) := fun m ↦ by
    simpa [seq, Function.iterate_succ_apply'] using hf_adj (seq m)
  have hseq_heavy : ∀ m : ℕ, w (seq (m + 1)) ≠ 1 := fun m ↦ by
    simpa [seq, Function.iterate_succ_apply'] using hf_heavy (seq m)
  have hex : ∃ k : ℕ, ∃ j < k, seq j = seq k := by
    obtain ⟨a, b, hab, hseq⟩ := Finite.exists_ne_map_eq_of_infinite seq
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact ⟨b, a, hlt, hseq⟩
    · exact ⟨a, b, hgt, hseq.symm⟩
  set k := Nat.find hex
  have hk_spec : ∃ j < k, seq j = seq k := Nat.find_spec hex
  obtain ⟨j, hjk, hseq_eq⟩ := hk_spec
  have hmin : ∀ m < k, ∀ a < m, seq a ≠ seq m := fun m hm a ham hEq ↦
    Nat.find_min hex hm ⟨a, ham, hEq⟩
  have hseq_inj : ∀ {a b : ℕ}, a < k → b < k → seq a = seq b → a = b := fun {a b} ha hb hEq ↦ by
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · exact (hmin b hb a hlt hEq).elim
    · rfl
    · exact (hmin a ha b hgt hEq.symm).elim
  have h3le : 3 ≤ k - j := by
    by_contra hlt
    rcases (by omega : k = j + 1 ∨ k = j + 2) with hk1 | hk2
    · have h1 := hseq_adj j
      rw [← hk1, ← hseq_eq] at h1
      exact hD.isLoopless (seq j) h1
    · have h2 : D.Adj (seq j) (seq (j + 1)) := by
        have := hseq_adj (j + 1)
        rwa [show j + 1 + 1 = k by omega, ← hseq_eq] at this
      exact hD (hseq_adj j) h2
  set n := k - j
  have : NeZero n := ⟨by omega⟩
  let cyc : ZMod n → V := fun t ↦ seq (j + (-t).val)
  have hcyc_inj : Injective cyc := fun t₁ t₂ hEq ↦ by
    have h1 : j + (-t₁).val < k := by have := ZMod.val_lt (-t₁); omega
    have h2 : j + (-t₂).val < k := by have := ZMod.val_lt (-t₂); omega
    exact neg_inj.mp (ZMod.val_injective n (by have := hseq_inj h1 h2 hEq; omega))
  have hcyc_adj : ∀ t : ZMod n, D.Adj (cyc t) (cyc (t + 1)) := fun t ↦ by
    set r := (-t).val
    have hr : r < n := ZMod.val_lt (-t)
    by_cases hr0 : r = 0
    · have ht0 : t = 0 := neg_eq_zero.mp ((ZMod.val_eq_zero (-t)).mp hr0)
      have hcast : (-(t + 1) : ZMod n) = ((n - 1 : ℕ) : ZMod n) := by
        rw [ht0, zero_add, Nat.cast_sub (by omega), Nat.cast_one, ZMod.natCast_self, zero_sub]
      have hneg1 : (-(t + 1)).val = n - 1 := by
        rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      have hlhs : cyc t = seq (j + (n - 1) + 1) := by
        change seq (j + r) = seq (j + (n - 1) + 1)
        rw [hr0, add_zero, hseq_eq]
        congr 1; omega
      have hrhs : cyc (t + 1) = seq (j + (n - 1)) := by simp only [cyc, hneg1]
      rw [hlhs, hrhs]; exact hseq_adj (j + (n - 1))
    · have hcast : (-(t + 1) : ZMod n) = ((r - 1 : ℕ) : ZMod n) := by
        rw [Nat.cast_sub (by omega), Nat.cast_one, ZMod.natCast_zmod_val]; ring
      have hneg : (-(t + 1)).val = r - 1 := by
        rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      have hlhs : cyc t = seq (j + (r - 1) + 1) := by
        change seq (j + r) = seq (j + (r - 1) + 1); congr 1; omega
      have hrhs : cyc (t + 1) = seq (j + (r - 1)) := by simp only [cyc, hneg]
      rw [hlhs, hrhs]; exact hseq_adj (j + (r - 1))
  let C : D.Subgraph :=
    { verts := Set.range cyc
      Adj := fun u v ↦ ∃ t : ZMod n, u = cyc t ∧ v = cyc (t + 1)
      adj_sub := by rintro _ _ ⟨t, rfl, rfl⟩; exact hcyc_adj t
      head_vert := by rintro _ _ ⟨t, rfl, _⟩; exact ⟨t, rfl⟩
      tail_vert := by rintro _ _ ⟨t, _, rfl⟩; exact ⟨t + 1, rfl⟩ }
  have hC_cyc : IsOrientedCycleGraph C.coe := by
    let e : ZMod n ≃ C.verts := Equiv.ofBijective (fun t ↦ ⟨cyc t, t, rfl⟩)
      ⟨fun _ _ h ↦ hcyc_inj (congrArg Subtype.val h), fun ⟨_, t, ht⟩ ↦ ⟨t, Subtype.ext ht⟩⟩
    refine ⟨n, h3le, e, fun t₁ t₂ ↦ ?_⟩
    simp only [Digraph.Subgraph.coe_adj, C, e]
    exact ⟨fun ⟨t, h1, h2⟩ ↦ (hcyc_inj h2).trans (congrArg (· + 1) (hcyc_inj h1).symm),
      fun h ↦ ⟨t₁, rfl, h ▸ rfl⟩⟩
  have hC_heavy : ∀ v : C.verts, w v.1 ≠ 1 := by
    rintro ⟨_, t, rfl⟩
    change w (cyc t) ≠ 1
    by_cases h0 : j + (-t).val = 0
    · have hj0 : j = 0 := by omega
      have hEq : cyc t = seq ((k - 1) + 1) := by
        simp only [cyc, h0, ← hj0, hseq_eq]; congr 1; omega
      rw [hEq]; exact hseq_heavy (k - 1)
    · have hEq : cyc t = seq ((j + (-t).val - 1) + 1) := by simp only [cyc]; congr 1; omega
      rw [hEq]; exact hseq_heavy (j + (-t).val - 1)
  have hC_verts : C.verts = {v : V | ∃ r : ℕ, j ≤ r ∧ r < k ∧ seq r = v} := by
    ext v
    simp only [C, Set.mem_range, Set.mem_ofPred_eq]
    refine ⟨fun ⟨t, ht⟩ ↦ ⟨j + (-t).val, by omega, by have := ZMod.val_lt (-t); omega, ht⟩, ?_⟩
    rintro ⟨r, hjr, hrk, rfl⟩
    refine ⟨-((r - j : ℕ) : ZMod n), ?_⟩
    have hval : (-(-((r - j : ℕ) : ZMod n))).val = r - j := by
      rw [neg_neg, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    change seq (j + (-(-((r - j : ℕ) : ZMod n))).val) = seq r
    rw [hval]; congr 1; omega
  have hstep_build : ∀ d ≤ j, ∃ H : D.Subgraph, IsUnicycleOrientedSubgraph D w H ∧
      H.verts = {v : V | ∃ r : ℕ, j - d ≤ r ∧ r < k ∧ seq r = v} := by
    intro d
    induction d with
    | zero => exact fun _ ↦ ⟨C, hC_cyc.isUnicycleOriented hC_heavy, by simpa using hC_verts⟩
    | succ d ih =>
      intro hdj
      obtain ⟨H, hH, hHverts⟩ := ih (by omega)
      set m := j - (d + 1)
      have hy_mem : seq (m + 1) ∈ H.verts := by
        rw [hHverts]; exact ⟨m + 1, by omega, by omega, rfl⟩
      have hx_notMem : seq m ∉ H.verts := by
        rw [hHverts]
        rintro ⟨r, hmr, hrk, hr_eq⟩
        have := hseq_inj hrk (by omega) hr_eq
        omega
      refine ⟨addLeafSubgraph H (seq (m + 1)) (seq m) hy_mem (hseq_adj m),
        addLeafSubgraph_isUnicycleOriented hH hy_mem hx_notMem (hseq_adj m) (hseq_heavy m), ?_⟩
      ext v
      simp only [addLeafSubgraph, Set.mem_insert_iff, hHverts, Set.mem_ofPred_eq]
      constructor
      · rintro (rfl | ⟨r, hr1, hr2, rfl⟩)
        · exact ⟨m, le_rfl, by omega, rfl⟩
        · exact ⟨r, by omega, hr2, rfl⟩
      · rintro ⟨r, hr1, hr2, rfl⟩
        by_cases hrm : r = m
        · exact .inl (hrm ▸ rfl)
        · exact .inr ⟨r, by omega, hr2, rfl⟩
  obtain ⟨H, hH, hHverts⟩ := hstep_build j le_rfl
  exact ⟨H, hH, hHverts ▸ ⟨0, by omega, by omega, rfl⟩⟩

/-- **Lemma 2.13** (`\label{lemma1-V}`):
if `Set.univ` is a strong vertex cover of a finite nonempty oriented digraph `(D, w)`, then `D`
contains a unicycle oriented subgraph. -/
theorem exists_isUnicycleOrientedSubgraph [Finite V] [Nonempty V] {D : Digraph V}
    (hD : D.IsOriented) {w : V → ℕ} (hstrong : IsStrongVertexCover D w Set.univ) :
    ∃ H : D.Subgraph, IsUnicycleOrientedSubgraph D w H := by
  obtain ⟨H, hH, _⟩ := exists_isUnicycleOrientedSubgraph_mem hD hstrong (Classical.arbitrary V)
  exact ⟨H, hH⟩

end Lemma213

/-! ### Section 2.3.5: Unicycle Partition Characterization (Proposition 2.14) -/

section Proposition214
variable {V : Type*}

private def liftInducedSubgraph {D : Digraph V} (S : Set V) (K : (D.induce S).Subgraph) :
    D.Subgraph where
  verts := Subtype.val '' K.verts
  Adj u v := ∃ (hu : u ∈ S) (hv : v ∈ S), K.Adj ⟨u, hu⟩ ⟨v, hv⟩
  adj_sub := by rintro _ _ ⟨_, _, h⟩; exact Digraph.induce_adj.mp (K.adj_sub h)
  head_vert := by rintro _ _ ⟨hu, _, h⟩; exact ⟨⟨_, hu⟩, K.head_vert h, rfl⟩
  tail_vert := by rintro _ _ ⟨_, hv, h⟩; exact ⟨⟨_, hv⟩, K.tail_vert h, rfl⟩

private theorem liftInducedSubgraph_isUnicycle {D : Digraph V} {w : V → ℕ} (S : Set V)
    {K : (D.induce S).Subgraph}
    (hK : IsUnicycleOrientedSubgraph (D.induce S) (fun x ↦ w x.1) K) :
    IsUnicycleOrientedSubgraph D w (liftInducedSubgraph S K) := by
  classical
  let φ : K.coe.Iso (liftInducedSubgraph S K).coe :=
    { toFun := fun x ↦ ⟨x.1.1, x.1, x.2, rfl⟩
      invFun := fun y ↦ ⟨Classical.choose y.2, (Classical.choose_spec y.2).1⟩
      left_inv := fun x ↦ Subtype.ext (Subtype.ext (Classical.choose_spec
        (⟨x.1, x.2, rfl⟩ : x.1.1 ∈ Subtype.val '' K.verts)).2)
      right_inv := fun y ↦ Subtype.ext (Classical.choose_spec y.2).2
      map_rel_iff' := fun {a b} ↦ by
        change (∃ (hu : a.1.1 ∈ S) (hv : b.1.1 ∈ S), K.Adj ⟨a.1.1, hu⟩ ⟨b.1.1, hv⟩) ↔
          K.Adj a.1 b.1
        exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨a.1.2, b.1.2, h⟩⟩ }
  exact hK.of_iso φ (fun _ ↦ rfl)

private theorem finite_subgraph [Finite V] (D : Digraph V) : Finite D.Subgraph :=
  Finite.of_injective (fun H : D.Subgraph ↦ (H.verts, H.Adj))
    fun _ _ h ↦ Digraph.Subgraph.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- **Proposition 2.14** (`\label{prop-unicycle}`):
for a finite oriented digraph `D` with weights `w`, `Set.univ` is a strong vertex cover of `D` if
and only if `V` can be partitioned into the vertex sets of finitely many pairwise vertex-disjoint
unicycle oriented subgraphs of `(D, w)`. -/
theorem isStrongVertexCover_univ_iff_exists_partition [Finite V] {D : Digraph V}
    (hD : D.IsOriented) (w : V → ℕ) :
    IsStrongVertexCover D w Set.univ ↔
      ∃ s : Finset D.Subgraph,
        (∀ H ∈ s, IsUnicycleOrientedSubgraph D w H) ∧
        (s : Set D.Subgraph).Pairwise (fun H₁ H₂ ↦ Disjoint H₁.verts H₂.verts) ∧
        (⋃ H ∈ s, H.verts) = Set.univ := by
  classical
  constructor
  · intro hstrong
    have := Fintype.ofFinite V
    have hstep : ∀ S : Finset V,
        IsStrongVertexCover (D.induce (S : Set V)) (fun x ↦ w x.1) Set.univ →
        ∃ s : Finset D.Subgraph,
          (∀ H ∈ s, IsUnicycleOrientedSubgraph D w H) ∧
          (s : Set D.Subgraph).Pairwise (fun H₁ H₂ ↦ Disjoint H₁.verts H₂.verts) ∧
          (⋃ H ∈ s, H.verts) = (S : Set V) := by
      intro S
      induction S using Finset.strongInduction with
      | H S ih =>
        intro hS
        rcases S.eq_empty_or_nonempty with rfl | hSne
        · exact ⟨∅, by simp, by simp, by simp⟩
        · have : Nonempty (S : Set V) := Set.nonempty_coe_sort.mpr hSne
          obtain ⟨K₀, hK₀⟩ := exists_isUnicycleOrientedSubgraph (hD.induce (S : Set V)) hS
          have : Finite (D.induce (S : Set V)).Subgraph := finite_subgraph _
          let T : Set (D.induce (S : Set V)).Subgraph :=
            {K | IsUnicycleOrientedSubgraph (D.induce (S : Set V)) (fun x ↦ w x.1) K}
          obtain ⟨K₁, hK₁, hK₁max⟩ := (Set.toFinite T).exists_maximal ⟨K₀, hK₀⟩
          have hdel := isStrongVertexCover_univ_delete_maximal hS hK₁
            (fun K₂ hK₂ hle ↦ le_antisymm (hK₁max hK₂ hle) hle)
          let H₁ := liftInducedSubgraph (S : Set V) K₁
          have hH₁ := liftInducedSubgraph_isUnicycle (S : Set V) hK₁
          have hH₁sub : H₁.verts ⊆ (S : Set V) := by rintro _ ⟨a, _, rfl⟩; exact a.2
          let S' : Finset V := S.filter (fun v ↦ v ∉ H₁.verts)
          have hS'set : (S' : Set V) = (S : Set V) \ H₁.verts := by ext v; simp [S']
          have hS'ssub : S' ⊂ S := Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.filter_subset _ _, fun hEq ↦ by
              obtain ⟨v, hv⟩ := hH₁.verts_nonempty
              have hvS : v ∈ S := Finset.mem_coe.mp (hH₁sub hv)
              have hvS' : v ∈ S' := hEq ▸ hvS
              exact (Finset.mem_filter.mp hvS').2 hv⟩
          have hS'strong :
              IsStrongVertexCover (D.induce (S' : Set V)) (fun x ↦ w x.1) Set.univ := by
            rw [isStrongVertexCover_univ_iff_exists] at hdel ⊢
            intro x
            have hxS : x.1 ∈ (S : Set V) := (Finset.mem_filter.mp x.2).1
            have hxK₁ : (⟨x.1, hxS⟩ : (S : Set V)) ∈ K₁.vertsᶜ := fun h ↦
              (Finset.mem_filter.mp x.2).2 ⟨⟨x.1, hxS⟩, h, rfl⟩
            obtain ⟨y, hyx, hyw⟩ := hdel ⟨⟨x.1, hxS⟩, hxK₁⟩
            have hyS' : y.1.1 ∈ S' := Finset.mem_filter.mpr
              ⟨y.1.2, fun ⟨a, haK, haeq⟩ ↦ y.2 ((Subtype.ext haeq : a = y.1) ▸ haK)⟩
            have hDyx : D.Adj y.1.1 x.1 := Digraph.induce_adj.mp (Digraph.induce_adj.mp hyx)
            exact ⟨⟨y.1.1, hyS'⟩, Digraph.induce_adj.mpr hDyx, hyw⟩
          obtain ⟨s', hs'uni, hs'disj, hs'union⟩ := ih S' hS'ssub hS'strong
          have hdisj_H₁ : ∀ H ∈ s', Disjoint H₁.verts H.verts := fun H hHs' ↦
            Set.disjoint_left.mpr fun v hv₁ hvH ↦
              (hS'set ▸ hs'union ▸ Set.mem_biUnion hHs' hvH).2 hv₁
          refine ⟨insert H₁ s', fun H hH ↦
            (Finset.mem_insert.mp hH).elim (fun h ↦ h ▸ hH₁) (hs'uni H), ?_, ?_⟩
          · rw [Finset.coe_insert, Set.pairwise_insert]
            exact ⟨hs'disj, fun H hHs' _ ↦ ⟨hdisj_H₁ H hHs', (hdisj_H₁ H hHs').symm⟩⟩
          · ext v
            simp only [Set.mem_iUnion, Finset.mem_insert, exists_prop]
            constructor
            · rintro ⟨H, rfl | hHs', hvH⟩
              · exact hH₁sub hvH
              · exact (hS'set ▸ hs'union ▸ Set.mem_biUnion hHs' hvH).1
            · intro hvS
              by_cases hv₁ : v ∈ H₁.verts
              · exact ⟨H₁, .inl rfl, hv₁⟩
              · have hvS' : v ∈ (S' : Set V) := hS'set.symm ▸ ⟨hvS, hv₁⟩
                rw [← hs'union] at hvS'
                obtain ⟨H, hHs', hvH⟩ := Set.mem_iUnion₂.mp hvS'
                exact ⟨H, .inr hHs', hvH⟩
    have huniv :
        IsStrongVertexCover (D.induce ((Finset.univ : Finset V) : Set V))
          (fun x ↦ w x.1) Set.univ := by
      rw [isStrongVertexCover_univ_iff_exists] at hstrong ⊢
      intro x
      obtain ⟨y, hyx, hyw⟩ := hstrong x.1
      exact ⟨⟨y, Finset.mem_coe.mpr (Finset.mem_univ y)⟩, Digraph.induce_adj.mpr hyx, hyw⟩
    obtain ⟨s, hs1, hs2, hs3⟩ := hstep Finset.univ huniv
    exact ⟨s, hs1, hs2, by simpa using hs3⟩
  · rintro ⟨s, hs_uni, _, hs_union⟩
    rw [isStrongVertexCover_univ_iff_exists]
    intro x
    obtain ⟨H, hHs, hxH⟩ := Set.mem_iUnion₂.mp (hs_union.symm ▸ Set.mem_univ x)
    obtain ⟨y, hyx, hyw⟩ := (hs_uni H hHs).exists_inNeighbor_heavy ⟨x, hxH⟩
    exact ⟨y.1, H.adj_sub hyx, hyw⟩

end Proposition214

/-! ### Section 2.3.6: Erratum #1 — Literal Definition 2.11 and `Fin 4` Counterexample -/

section Erratum1
variable {V : Type*}

/-- Literal **Definition 2.11** from `main.tex` (line 185), using the literal degree condition
`1 ≤ deg_G(x) → w x ≠ 1` rather than `2 ≤ deg_G(x) → w x ≠ 1`. -/
def IsUnicycleOrientedLiteral (D : Digraph V) (w : V → ℕ) : Prop :=
  D.toSimpleGraphInclusive.Connected ∧
    (∃! E : Set (Sym2 V), IsSimpleCycleEdgeSet D.toSimpleGraphInclusive E) ∧
    (∀ E : Set (Sym2 V), IsSimpleCycleEdgeSet D.toSimpleGraphInclusive E →
      IsOrientedCycleGraph (cycleSubgraphOfEdgeSet D E).coe ∧
      ∀ y ∈ Set.univ \ (cycleSubgraphOfEdgeSet D E).verts,
        ∃ c ∈ (cycleSubgraphOfEdgeSet D E).verts, ReflTransGen D.Adj c y) ∧
    (∀ x : V, 1 ≤ (D.toSimpleGraphInclusive.neighborSet x).ncard → w x ≠ 1)

/-- Definitional unfolding of `IsUnicycleOrientedLiteral`. -/
lemma isUnicycleOrientedLiteral_def (D : Digraph V) (w : V → ℕ) :
    IsUnicycleOrientedLiteral D w =
      (D.toSimpleGraphInclusive.Connected ∧
        (∃! E : Set (Sym2 V), IsSimpleCycleEdgeSet D.toSimpleGraphInclusive E) ∧
        (∀ E : Set (Sym2 V), IsSimpleCycleEdgeSet D.toSimpleGraphInclusive E →
          IsOrientedCycleGraph (cycleSubgraphOfEdgeSet D E).coe ∧
          ∀ y ∈ Set.univ \ (cycleSubgraphOfEdgeSet D E).verts,
            ∃ c ∈ (cycleSubgraphOfEdgeSet D E).verts, ReflTransGen D.Adj c y) ∧
        (∀ x : V, 1 ≤ (D.toSimpleGraphInclusive.neighborSet x).ncard → w x ≠ 1)) := by rfl

/-- Characterization of `IsUnicycleOrientedLiteral`. -/
@[grind =] theorem isUnicycleOrientedLiteral_iff (D : Digraph V) (w : V → ℕ) :
    IsUnicycleOrientedLiteral D w ↔
      D.toSimpleGraphInclusive.Connected ∧
        (∃! E : Set (Sym2 V), IsSimpleCycleEdgeSet D.toSimpleGraphInclusive E) ∧
        (∀ E : Set (Sym2 V), IsSimpleCycleEdgeSet D.toSimpleGraphInclusive E →
          IsOrientedCycleGraph (cycleSubgraphOfEdgeSet D E).coe ∧
          ∀ y ∈ Set.univ \ (cycleSubgraphOfEdgeSet D E).verts,
            ∃ c ∈ (cycleSubgraphOfEdgeSet D E).verts, ReflTransGen D.Adj c y) ∧
        (∀ x : V, 1 ≤ (D.toSimpleGraphInclusive.neighborSet x).ncard → w x ≠ 1) := by rfl

/-- Subdigraph predicate for literal Definition 2.11 (`IsUnicycleOrientedLiteral`). -/
def IsUnicycleOrientedSubgraphLiteral (D : Digraph V) (w : V → ℕ) (H : D.Subgraph) : Prop :=
  IsUnicycleOrientedLiteral H.coe (fun x : H.verts ↦ w x.1)

/-- Definitional unfolding of `IsUnicycleOrientedSubgraphLiteral`. -/
lemma isUnicycleOrientedSubgraphLiteral_def (D : Digraph V) (w : V → ℕ) (H : D.Subgraph) :
    IsUnicycleOrientedSubgraphLiteral D w H =
      IsUnicycleOrientedLiteral H.coe (fun x : H.verts ↦ w x.1) := by rfl

/-- Characterization of `IsUnicycleOrientedSubgraphLiteral`. -/
@[simp, grind =] theorem isUnicycleOrientedSubgraphLiteral_iff (D : Digraph V) (w : V → ℕ)
    (H : D.Subgraph) :
    IsUnicycleOrientedSubgraphLiteral D w H ↔
      IsUnicycleOrientedLiteral H.coe (fun x : H.verts ↦ w x.1) := by rfl

/-- Every vertex of a finite literal unicycle oriented graph has weight `≠ 1`, because the graph
contains an oriented cycle (hence at least two distinct vertices) and is connected. -/
theorem IsUnicycleOrientedLiteral.weight_ne_one [Finite V] {D : Digraph V} {w : V → ℕ}
    (hD : IsUnicycleOrientedLiteral D w) (x : V) : w x ≠ 1 := by
  rcases hD with ⟨hconn, ⟨E, hE, _⟩, hcyc, hdeg⟩
  obtain ⟨⟨n, hn, e, _⟩, _⟩ := hcyc E hE
  have : NeZero n := ⟨by omega⟩
  have h01 : (e 0).1 ≠ (e 1).1 := fun hEq ↦ by
    have h01' : (0 : ZMod n) = 1 := e.injective (Subtype.ext hEq)
    have hval := congrArg ZMod.val h01'
    rw [ZMod.val_zero, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)] at hval
    omega
  have hne : ∃ y : V, y ≠ x := by
    by_cases h0 : (e 0).1 = x
    · exact ⟨(e 1).1, fun h1 ↦ h01 (h0.trans h1.symm)⟩
    · exact ⟨(e 0).1, h0⟩
  obtain ⟨y, hyx⟩ := hne
  obtain ⟨p⟩ := hconn x y
  cases p with
  | nil => exact (hyx rfl).elim
  | @cons _ z _ hxz _ =>
    have hcard := Set.ncard_le_ncard (Set.singleton_subset_iff.mpr hxz :
      ({z} : Set V) ⊆ D.toSimpleGraphInclusive.neighborSet x) (Set.toFinite _)
    exact hdeg x (by simpa using hcard)

/-- Counterexample digraph for Erratum #1: the 4-vertex tournament with oriented 3-cycle
`0 → 1 → 2 → 0` and arcs `0 → 3, 1 → 3, 2 → 3` into the sink `3`. -/
def erratumUnicycleDigraph : Digraph (Fin 4) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨
    (u = 0 ∧ v = 3) ∨ (u = 1 ∧ v = 3) ∨ (u = 2 ∧ v = 3)

/-- Definitional unfolding of `erratumUnicycleDigraph`. -/
lemma erratumUnicycleDigraph_def :
    erratumUnicycleDigraph =
      ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨
        (u = 0 ∧ v = 3) ∨ (u = 1 ∧ v = 3) ∨ (u = 2 ∧ v = 3)⟩ := by rfl

/-- Adjacency characterization of `erratumUnicycleDigraph`. -/
@[simp, grind =] theorem erratumUnicycleDigraph_adj (u v : Fin 4) :
    erratumUnicycleDigraph.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨
        (u = 0 ∧ v = 3) ∨ (u = 1 ∧ v = 3) ∨ (u = 2 ∧ v = 3) := by rfl

/-- Counterexample vertex weights for Erratum #1: `w = ![2, 2, 2, 1]`. -/
def erratumUnicycleWeights : Fin 4 → ℕ := ![2, 2, 2, 1]

/-- Definitional unfolding of `erratumUnicycleWeights`. -/
lemma erratumUnicycleWeights_def : erratumUnicycleWeights = ![2, 2, 2, 1] := by rfl

/-- Evaluation of `erratumUnicycleWeights`. -/
@[simp, grind =] theorem erratumUnicycleWeights_apply (x : Fin 4) :
    erratumUnicycleWeights x = ![2, 2, 2, 1] x := by rfl

/-- **Erratum #1 counterexample**: on the source-normalized positive-weight 4-vertex tournament
`(erratumUnicycleDigraph, erratumUnicycleWeights)`, `Set.univ` is a strong vertex cover, yet under
the literal degree bound `1 ≤ deg_G(x)` in Definition 2.11(3), both Lemma 2.12 and
Proposition 2.14 fail. -/
theorem erratum_unicycleLiteral_fin4 :
    erratumUnicycleDigraph.IsOriented ∧
    IsPosWeight erratumUnicycleWeights ∧
    IsSourceNormalized erratumUnicycleDigraph erratumUnicycleWeights ∧
    IsStrongVertexCover erratumUnicycleDigraph erratumUnicycleWeights Set.univ ∧
    (∃ H₁ : erratumUnicycleDigraph.Subgraph,
      IsUnicycleOrientedSubgraphLiteral erratumUnicycleDigraph erratumUnicycleWeights H₁ ∧
      (∀ H₂ : erratumUnicycleDigraph.Subgraph,
        IsUnicycleOrientedSubgraphLiteral erratumUnicycleDigraph erratumUnicycleWeights H₂ →
        H₁ ≤ H₂ → H₂ = H₁) ∧
      ¬ IsStrongVertexCover (erratumUnicycleDigraph.induce H₁.vertsᶜ)
          (fun x ↦ erratumUnicycleWeights x.1) Set.univ) ∧
    ¬ ∃ s : Finset erratumUnicycleDigraph.Subgraph,
      (∀ H ∈ s, IsUnicycleOrientedSubgraphLiteral erratumUnicycleDigraph
        erratumUnicycleWeights H) ∧
      (s : Set erratumUnicycleDigraph.Subgraph).Pairwise
        (fun H₁ H₂ ↦ Disjoint H₁.verts H₂.verts) ∧
      (⋃ H ∈ s, H.verts) = Set.univ := by
  have hori : erratumUnicycleDigraph.IsOriented := by
    intro u v huv hvu
    fin_cases u <;> fin_cases v <;> simp at huv hvu
  have hpos : IsPosWeight erratumUnicycleWeights := by
    rw [isPosWeight_iff]; intro x; fin_cases x <;> simp
  have hnorm : IsSourceNormalized erratumUnicycleDigraph erratumUnicycleWeights := by
    rw [isSourceNormalized_iff]; intro x hx
    fin_cases x
    · exact (hx 2 (by simp)).elim
    · exact (hx 0 (by simp)).elim
    · exact (hx 1 (by simp)).elim
    · exact (hx 0 (by simp)).elim
  have hstrong : IsStrongVertexCover erratumUnicycleDigraph erratumUnicycleWeights Set.univ := by
    rw [isStrongVertexCover_univ_iff_exists]; intro x
    fin_cases x
    · exact ⟨2, by simp, by simp⟩
    · exact ⟨0, by simp, by simp⟩
    · exact ⟨1, by simp, by simp⟩
    · exact ⟨0, by simp, by simp⟩
  have hno3 : ∀ H : erratumUnicycleDigraph.Subgraph,
      IsUnicycleOrientedSubgraphLiteral erratumUnicycleDigraph erratumUnicycleWeights H →
      (3 : Fin 4) ∉ H.verts := fun H hH h3 ↦ by
    have hne := hH.weight_ne_one ⟨3, h3⟩; simp at hne
  let H₁ : erratumUnicycleDigraph.Subgraph :=
    { verts := {x : Fin 4 | x ≠ 3}
      Adj := fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0)
      adj_sub := fun h ↦ by rcases h with h | h | h <;> simp [h]
      head_vert := by rintro _ _ (⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩) <;> decide
      tail_vert := by rintro _ _ (⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩) <;> decide }
  have hH₁_cyc : IsOrientedCycleGraph H₁.coe := by
    let e : ZMod 3 ≃ H₁.verts :=
      { toFun := fun t ↦ ⟨⟨t.val, by have := ZMod.val_lt t; omega⟩, by
          have := ZMod.val_lt t; intro h; have := congrArg Fin.val h; simp at this; omega⟩
        invFun := fun x ↦ (x.1.val : ZMod 3)
        left_inv := fun t ↦ by simp
        right_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (Fin.ext (by
          have : x.val ≠ 3 := fun h ↦ hx (Fin.ext h)
          have : x.val < 4 := x.isLt
          simpa using Nat.mod_eq_of_lt (by omega : x.val < 3))) }
    refine ⟨3, le_rfl, e, fun i j ↦ ?_⟩
    have hfin : ∀ a b : Fin 3,
        ((a.val = 0 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 0)) ↔
          b = a + 1 := by decide
    change H₁.Adj (e i).1 (e j).1 ↔ j = i + 1
    simp only [H₁, e, Equiv.coe_fn_mk, Fin.ext_iff]
    exact hfin i j
  have hH₁_heavy : ∀ x : H₁.verts, erratumUnicycleWeights x.1 ≠ 1 := fun ⟨x, hx⟩ ↦ by
    fin_cases x
    · simp
    · simp
    · simp
    · exact (hx rfl).elim
  have hH₁_lit :
      IsUnicycleOrientedSubgraphLiteral erratumUnicycleDigraph erratumUnicycleWeights H₁ := by
    have huni := hH₁_cyc.isUnicycleOriented hH₁_heavy
    exact ⟨huni.1, huni.2.1, huni.2.2.1, fun x _ ↦ hH₁_heavy x⟩
  have hH₁_max : ∀ H₂ : erratumUnicycleDigraph.Subgraph,
      IsUnicycleOrientedSubgraphLiteral erratumUnicycleDigraph erratumUnicycleWeights H₂ →
      H₁ ≤ H₂ → H₂ = H₁ := fun H₂ hH₂ hle ↦ by
    have h3 := hno3 H₂ hH₂
    refine le_antisymm (Digraph.Subgraph.le_iff.mpr
      ⟨fun v hv hv3 ↦ h3 (hv3 ▸ hv), fun u v huv ↦ ?_⟩) hle
    have hu : u ≠ 3 := fun h ↦ h3 (h ▸ H₂.head_vert huv)
    have hv : v ≠ 3 := fun h ↦ h3 (h ▸ H₂.tail_vert huv)
    have hDuv := H₂.adj_sub huv
    fin_cases u <;> fin_cases v <;> simp_all [H₁]
  have hH₁_fail : ¬ IsStrongVertexCover (erratumUnicycleDigraph.induce H₁.vertsᶜ)
      (fun x ↦ erratumUnicycleWeights x.1) Set.univ := by
    rw [isStrongVertexCover_univ_iff_exists]
    intro h
    obtain ⟨⟨y, hyc⟩, hy3, _⟩ := h ⟨3, by simp [H₁]⟩
    have hy3_eq : y = 3 := by simpa [H₁] using hyc
    subst hy3_eq
    simp at hy3
  have hno_part : ¬ ∃ s : Finset erratumUnicycleDigraph.Subgraph,
      (∀ H ∈ s, IsUnicycleOrientedSubgraphLiteral erratumUnicycleDigraph
        erratumUnicycleWeights H) ∧
      (s : Set erratumUnicycleDigraph.Subgraph).Pairwise
        (fun H₁ H₂ ↦ Disjoint H₁.verts H₂.verts) ∧
      (⋃ H ∈ s, H.verts) = Set.univ := by
    rintro ⟨s, hs_lit, _, hs_union⟩
    obtain ⟨H, hHs, h3H⟩ := Set.mem_iUnion₂.mp (hs_union.symm ▸ Set.mem_univ (3 : Fin 4))
    exact hno3 H (hs_lit H hHs) h3H
  exact ⟨hori, hpos, hnorm, hstrong, ⟨H₁, hH₁_lit, hH₁_max, hH₁_fail⟩, hno_part⟩

end Erratum1

end Papers.arxiv_1710_03785
