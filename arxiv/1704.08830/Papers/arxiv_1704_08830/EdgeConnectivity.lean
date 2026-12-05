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

public import Mathlib.SetTheory.Cardinal.Basic
public import TauCeti.Combinatorics.Graph.Connectivity.EdgeCut
public import TauCeti.Combinatorics.Graph.Connectivity.Walk.Decomposition

import Mathlib.SetTheory.Cardinal.Arithmetic
import TauCeti.Combinatorics.Graph.Connectivity.Walk.Maps
import TauCeti.Combinatorics.Graph.Delete

/-!
# Vertex Separation, Cardinal Edge-Connectivity, and Path Segment Splitting

This module formalizes edge-set vertex separation (`SeparatesVertices`), cardinal-valued local
edge-connectivity $\lambda_G(u, v)$ (`cardEdgeConn`), its attainment and cut characterization, and
first/last path-intersection splitting for Soukup's separation lemma (Proposition 6) in Attila
Joó's paper (`arXiv:1704.08830v5`, *Advances in Combinatorics*, 2021, No. 2,
`doi:10.19086/aic.18702`).

## Main declarations

* `Papers.arxiv_1704_08830.SeparatesVertices`,
  `Papers.arxiv_1704_08830.separatesVertices_iff_exists_edgeCut_subset`: edge-set separation
  and characterization via edge cuts.
* `Papers.arxiv_1704_08830.cardEdgeConn`,
  `Papers.arxiv_1704_08830.exists_subset_edgeSet_separatesVertices_card_eq`,
  `Papers.arxiv_1704_08830.cardEdgeConn_pos_iff_reachable`,
  `Papers.arxiv_1704_08830.reachable_deleteEdges_of_card_lt_cardEdgeConn`: cardinal local
  edge-connectivity $\lambda_G(u, v)$ and its basic properties.
* `Papers.arxiv_1704_08830.exists_disjoint_segments_of_path_mem_edges`: splitting a path `p`
  using an edge `e ∈ M` whose endpoints lie in `S` into disjoint prefix and suffix segments
  avoiding `M` up to `x' ≠ y' ∈ S`.

## Source correspondence

Source file: `Dicycle_Partition.tex` (`arXiv:1704.08830v5`):

* Section 2 (lines 163--169) and Section 3, Propositions 5 and 6 (lines 255--307):
  `SeparatesVertices`, `separatesVertices_iff_exists_edgeCut_subset`, `cardEdgeConn`,
  `exists_subset_edgeSet_separatesVertices_card_eq`, `cardEdgeConn_pos_iff_reachable`,
  `reachable_deleteEdges_of_card_lt_cardEdgeConn`, `exists_disjoint_segments_of_path_mem_edges`.
-/

public section

namespace Papers.arxiv_1704_08830

open Cardinal Function Set
open scoped Graph

universe u v

section CardEdgeConnectivity

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- An edge set `F` separates vertices `u` and `v` in `G` if `u` and `v` are not reachable from
each other in `G.deleteEdges F`. -/
def SeparatesVertices (G : Graph α β) (F : Set β) (u v : α) : Prop :=
  ¬ (G.deleteEdges F).Reachable u v

/-- Definitional unfolding for `SeparatesVertices`. -/
theorem separatesVertices_def (G : Graph α β) (F : Set β) (u v : α) :
    SeparatesVertices G F u v ↔ ¬ (G.deleteEdges F).Reachable u v := by
  exact Iff.rfl

@[simp, grind =]
theorem separatesVertices_iff {F : Set β} {u v : α} :
    SeparatesVertices G F u v ↔ ¬ (G.deleteEdges F).Reachable u v := by
  rw [separatesVertices_def]

/-- Symmetry of `SeparatesVertices` in the vertex pair. -/
theorem SeparatesVertices.symm {F : Set β} {u v : α} (h : SeparatesVertices G F u v) :
    SeparatesVertices G F v u := by
  rw [separatesVertices_iff] at h ⊢; exact fun hvu ↦ h hvu.symm

/-- Monotonicity of `SeparatesVertices` in the separating edge set. -/
theorem SeparatesVertices.mono {F₁ F₂ : Set β} {u v : α} (hF : F₁ ⊆ F₂)
    (h : SeparatesVertices G F₁ u v) : SeparatesVertices G F₂ u v := by
  rw [separatesVertices_iff] at h ⊢
  exact fun h₂ ↦ h (h₂.mono (G.deleteEdges_anti_right hF))

/-- Deleting `F ∩ E(G)` yields the same multigraph as deleting `F`. -/
theorem deleteEdges_inter_edgeSet (G : Graph α β) (F : Set β) :
    G.deleteEdges (F ∩ E(G)) = G.deleteEdges F := by
  refine Graph.ext (by simp) fun e x y ↦ ?_
  simp only [Graph.deleteEdges_isLink, mem_inter_iff]
  exact ⟨fun ⟨h, hn⟩ ↦ ⟨h, fun hf ↦ hn ⟨hf, h.edge_mem⟩⟩,
    fun ⟨h, hn⟩ ↦ ⟨h, fun ⟨hf, _⟩ ↦ hn hf⟩⟩

theorem separatesVertices_inter_edgeSet_iff (G : Graph α β) (F : Set β) (u v : α) :
    SeparatesVertices G (F ∩ E(G)) u v ↔ SeparatesVertices G F u v := by
  simp only [separatesVertices_iff, deleteEdges_inter_edgeSet]

theorem separatesVertices_deleteEdges_iff (G : Graph α β) (M F : Set β) (u v : α) :
    SeparatesVertices (G.deleteEdges M) F u v ↔ SeparatesVertices G (M ∪ F) u v := by
  simp [G.deleteEdges_deleteEdges]

/-- The full edge set `E(G)` separates any pair of distinct vertices `u ≠ v`. -/
theorem separatesVertices_edgeSet_of_ne {u v : α} (huv : u ≠ v) :
    SeparatesVertices G E(G) u v := by
  rw [separatesVertices_iff]
  intro hreach; obtain ⟨_, ⟨p⟩⟩ := Graph.reachable_def.mp hreach
  cases p with
  | nil => exact huv rfl
  | cons e h _ => have he := h.edge_mem; simp at he

/-- For an actual vertex `u ∈ V(G)` and any `v : α`, an edge set `F` separates `u` and `v` if and
only if `F` contains the edge cut of some subset `U ⊆ V(G)` containing `u` and missing `v`. -/
theorem separatesVertices_iff_exists_edgeCut_subset {F : Set β} {u v : α} (hu : u ∈ V(G)) :
    SeparatesVertices G F u v ↔ ∃ U ⊆ V(G), u ∈ U ∧ v ∉ U ∧ G.edgeCut U ⊆ F := by
  rw [separatesVertices_iff]
  exact ⟨fun hsep ↦ ⟨{y | (G.deleteEdges F).Reachable u y}, fun _ hy ↦ by simpa using hy.right_mem,
      Graph.Reachable.refl (by simpa using hu), hsep,
      G.edgeCut_setOf_reachable_deleteEdges_subset F u⟩,
    fun ⟨_, _, huU, hvU, hcut⟩ hreach ↦
      G.not_reachable_deleteEdges_edgeCut huU hvU (hreach.mono (G.deleteEdges_anti_right hcut))⟩

/-- Cardinal-valued local edge-connectivity $\lambda_G(u, v)$: the minimum cardinality of a subset
`F ⊆ E(G)` separating `u` and `v` in `G`. -/
noncomputable def cardEdgeConn (G : Graph α β) (u v : α) : Cardinal.{v} :=
  sInf ((fun F : Set β ↦ #F) '' {F : Set β | F ⊆ E(G) ∧ SeparatesVertices G F u v})

/-- Definitional unfolding for `cardEdgeConn`. -/
theorem cardEdgeConn_def (G : Graph α β) (u v : α) :
    cardEdgeConn G u v =
      sInf ((fun F : Set β ↦ #F) '' {F : Set β | F ⊆ E(G) ∧ SeparatesVertices G F u v}) := by
  rfl

/-- Set-builder form of `cardEdgeConn`. -/
theorem cardEdgeConn_eq_sInf_setOf (G : Graph α β) (u v : α) :
    cardEdgeConn G u v =
      sInf {κ : Cardinal.{v} | ∃ F ⊆ E(G), SeparatesVertices G F u v ∧ #F = κ} := by
  rw [cardEdgeConn_def]; congr 1; ext κ; simp [and_assoc]

/-- Whenever `u ≠ v`, the set of cardinalities of separating edge subsets `F ⊆ E(G)` is
nonempty. -/
theorem nonempty_image_card_separatesVertices_of_ne {u v : α} (huv : u ≠ v) :
    ((fun F : Set β ↦ #F) '' {F : Set β | F ⊆ E(G) ∧ SeparatesVertices G F u v}).Nonempty :=
  ⟨#E(G), E(G), ⟨Subset.rfl, separatesVertices_edgeSet_of_ne huv⟩, rfl⟩

/-- Symmetry of cardinal local edge-connectivity. -/
theorem cardEdgeConn_comm (G : Graph α β) (u v : α) :
    cardEdgeConn G u v = cardEdgeConn G v u := by
  simp only [cardEdgeConn_def]; congr 2; ext F
  exact and_congr_right fun _ ↦ ⟨SeparatesVertices.symm, SeparatesVertices.symm⟩

/-- Every separating edge set bounds `cardEdgeConn G u v` from above. -/
theorem cardEdgeConn_le_of_separatesVertices {F : Set β} {u v : α}
    (hsep : SeparatesVertices G F u v) : cardEdgeConn G u v ≤ #(F ∩ E(G) : Set β) :=
  csInf_le' ⟨F ∩ E(G), ⟨inter_subset_right,
    (separatesVertices_inter_edgeSet_iff G F u v).mpr hsep⟩, rfl⟩

/-- Every separating edge set `F` has `#F ≥ cardEdgeConn G u v`. -/
theorem cardEdgeConn_le_mk_of_separatesVertices {F : Set β} {u v : α}
    (hsep : SeparatesVertices G F u v) : cardEdgeConn G u v ≤ #F :=
  (cardEdgeConn_le_of_separatesVertices hsep).trans
    (Cardinal.mk_le_mk_of_subset inter_subset_left)

/-- For any distinct vertices `u ≠ v`, the minimum cardinal `cardEdgeConn G u v` is attained by an
explicit separating subset `E' ⊆ E(G)`. -/
theorem exists_subset_edgeSet_separatesVertices_card_eq {u v : α} (huv : u ≠ v) :
    ∃ E' ⊆ E(G), SeparatesVertices G E' u v ∧ #E' = cardEdgeConn G u v := by
  obtain ⟨E', ⟨hE', hsep⟩, hcard⟩ :=
    csInf_mem (nonempty_image_card_separatesVertices_of_ne (G := G) huv)
  exact ⟨E', hE', hsep, hcard⟩

/-- Deleting a set `F` with `#(F ∩ E(G)) < cardEdgeConn G u v` leaves `u` and `v` reachable. -/
theorem reachable_deleteEdges_of_card_inter_lt_cardEdgeConn {F : Set β} {u v : α}
    (hlt : #(F ∩ E(G) : Set β) < cardEdgeConn G u v) : (G.deleteEdges F).Reachable u v := by
  by_contra hsep
  exact not_le_of_gt hlt (cardEdgeConn_le_of_separatesVertices (separatesVertices_iff.mpr hsep))

/-- Deleting fewer than `cardEdgeConn G u v` edges leaves `u` and `v` reachable. -/
theorem reachable_deleteEdges_of_card_lt_cardEdgeConn {F : Set β} {u v : α}
    (hlt : #F < cardEdgeConn G u v) : (G.deleteEdges F).Reachable u v :=
  reachable_deleteEdges_of_card_inter_lt_cardEdgeConn
    ((Cardinal.mk_le_mk_of_subset inter_subset_left).trans_lt hlt)

/-- For distinct vertices `u ≠ v`, `0 < cardEdgeConn G u v` if and only if `u` and `v` are
reachable in `G`. -/
theorem cardEdgeConn_pos_iff_reachable {u v : α} (huv : u ≠ v) :
    0 < cardEdgeConn G u v ↔ G.Reachable u v := by
  refine ⟨fun hpos ↦ ?_, fun hreach ↦ ?_⟩
  · have h0 : #(∅ : Set β) < cardEdgeConn G u v := by simpa using hpos
    simpa only [G.deleteEdges_empty] using reachable_deleteEdges_of_card_lt_cardEdgeConn h0
  · obtain ⟨E', _, hsep, hcard⟩ := exists_subset_edgeSet_separatesVertices_card_eq (G := G) huv
    rw [← hcard, pos_iff_ne_zero]; intro h0
    rw [Cardinal.mk_set_eq_zero_iff.mp h0] at hsep
    exact (separatesVertices_iff.mp hsep) (by simpa only [G.deleteEdges_empty] using hreach)

/-- For distinct vertices `u ≠ v`, `cardEdgeConn G u v = 0` if and only if `u` and `v` are not
reachable in `G`. -/
theorem cardEdgeConn_eq_zero_iff_not_reachable {u v : α} (huv : u ≠ v) :
    cardEdgeConn G u v = 0 ↔ ¬ G.Reachable u v := by
  rw [← cardEdgeConn_pos_iff_reachable huv, not_lt, nonpos_iff_eq_zero]

private theorem exists_initialSegment_avoiding_of_isPath {a c : α} {p' : G.Walk a c}
    (hp' : p'.IsPath) {M : Set β} {S : Set α}
    (hS_end : ∀ ⦃f u v⦄, G.IsLink f u v → f ∈ M → u ∈ S ∧ v ∈ S) (hcS : c ∈ S) :
    ∃ a' ∈ S, ∃ q : G.Walk a a',
      a' ∈ p'.support ∧ (∀ f ∈ q.edges, f ∈ p'.edges ∧ f ∉ M) := by
  by_cases haS : a ∈ S
  · exact ⟨a, haS, .nil, p'.start_mem_support, fun _ hf ↦ absurd hf (by simp)⟩
  · obtain ⟨a', q, hq_path, ha'S, hq_int, hq_sup, hq_edg⟩ := hp'.exists_initialSegment_to_set hcS
    refine ⟨a', ha'S, q, hq_sup q.end_mem_support, fun f hf ↦ ⟨hq_edg hf, fun hfM ↦ ?_⟩⟩
    obtain ⟨w₁, w₂, hw, r₁, r₂, rfl⟩ := Graph.Walk.mem_edges_iff_exists_append.mp hf
    have hwS := hS_end hw hfM
    have hw₁_ne_a : w₁ ≠ a := fun h ↦ haS (h ▸ hwS.1)
    have hw₂_ne_a : w₂ ≠ a := fun h ↦ haS (h ▸ hwS.2)
    have hnodup := hq_path.support_nodup
    rw [Graph.Walk.support_append, Graph.Walk.support_cons, List.tail_cons,
      List.nodup_append] at hnodup
    have hw₁_ne_w₂ : w₁ ≠ w₂ :=
      hnodup.2.2 _ r₁.end_mem_support _ r₂.start_mem_support
    have hw₁_mem : w₁ ∈ (r₁.append (.cons f hw r₂)).support := by
      simp [Graph.Walk.support_append]
    have hw₂_mem : w₂ ∈ (r₁.append (.cons f hw r₂)).support := by
      simp [Graph.Walk.support_append]
    have hw₁_eq : w₁ = a' := by_contra fun hne ↦ hq_int w₁ hw₁_mem hw₁_ne_a hne hwS.1
    have hw₂_eq : w₂ = a' := by_contra fun hne ↦ hq_int w₂ hw₂_mem hw₂_ne_a hne hwS.2
    exact hw₁_ne_w₂ (hw₁_eq.trans hw₂_eq.symm)

/-- Given a path `p : G.Walk x y` (`x ∈ V(G)`) that traverses an edge `e ∈ M`, where every edge in
`E(G) ∩ M` has both endpoints in `S : Set α`, there exist distinct vertices `x', y' ∈ S ∩ V(G)`
and walks `q₁ : G.Walk x x'` and `q₂ : G.Walk y' y` whose edges lie in `p.edges` and avoid `M`. -/
theorem exists_disjoint_segments_of_path_mem_edges {x y : α} (hx : x ∈ V(G))
    {p : G.Walk x y} (hp : p.IsPath) {M : Set β} {S : Set α}
    (hS_end : ∀ ⦃f a b⦄, G.IsLink f a b → f ∈ M → a ∈ S ∧ b ∈ S)
    {e : β} (he_mem : e ∈ p.edges) (heM : e ∈ M) :
    ∃ x' y' : α, x' ∈ S ∧ x' ∈ V(G) ∧ y' ∈ S ∧ y' ∈ V(G) ∧ x' ≠ y' ∧
      ∃ (q₁ : G.Walk x x') (q₂ : G.Walk y' y),
        (∀ f ∈ q₁.edges, f ∈ p.edges ∧ f ∉ M) ∧
        (∀ f ∈ q₂.edges, f ∈ p.edges ∧ f ∉ M) := by
  obtain ⟨u, v, huv, p₁, p₂, rfl⟩ := Graph.Walk.mem_edges_iff_exists_append.mp he_mem
  have hp_sup := hp.support_nodup
  rw [Graph.Walk.support_append, Graph.Walk.support_cons, List.tail_cons,
    List.nodup_append] at hp_sup
  have hdisj : ∀ a ∈ p₁.support, ∀ b ∈ p₂.support, a ≠ b := hp_sup.2.2
  have hp₁ : p₁.IsPath := by
    rw [Graph.Walk.isPath_def]; exact hp_sup.1
  have hp₂ : p₂.IsPath := by
    rw [Graph.Walk.isPath_def]; exact hp_sup.2.1
  have huvS : u ∈ S ∧ v ∈ S := hS_end huv heM
  obtain ⟨x', hx'S, q₁, hx'p₁, hq₁⟩ :=
    exists_initialSegment_avoiding_of_isPath hp₁ hS_end huvS.1
  obtain ⟨y', hy'S, q₂', hy'p₂_rev, hq₂'⟩ :=
    exists_initialSegment_avoiding_of_isPath ((Graph.Walk.isPath_reverse p₂).mpr hp₂) hS_end huvS.2
  have hy'p₂ : y' ∈ p₂.support := by simpa [Graph.Walk.support_reverse] using hy'p₂_rev
  have hne : x' ≠ y' := hdisj x' hx'p₁ y' hy'p₂
  have hx'V : x' ∈ V(G) :=
    (p₁.append (.cons e huv p₂)).support_subset_vertexSet hx x'
      (by simp [Graph.Walk.support_append, hx'p₁])
  have hy'V : y' ∈ V(G) :=
    (p₁.append (.cons e huv p₂)).support_subset_vertexSet hx y'
      (by simp [Graph.Walk.support_append, hy'p₂])
  refine ⟨x', y', hx'S, hx'V, hy'S, hy'V, hne, q₁, q₂'.reverse,
    fun f hf ↦ ?_, fun f hf ↦ ?_⟩
  · have ⟨hf₁, hfM⟩ := hq₁ f hf
    exact ⟨by simp [Graph.Walk.edges_append, hf₁], hfM⟩
  · have hf' : f ∈ q₂'.edges := by simpa [Graph.Walk.edges_reverse] using hf
    have ⟨hf₂_rev, hfM⟩ := hq₂' f hf'
    have hf₂ : f ∈ p₂.edges := by simpa [Graph.Walk.edges_reverse] using hf₂_rev
    exact ⟨by simp [Graph.Walk.edges_append, hf₂], hfM⟩

end CardEdgeConnectivity

end Papers.arxiv_1704_08830
