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

public import Papers.arxiv_1709_06218.Defs
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

import Mathlib.Data.Finset.SymmDiff
import Mathlib.Tactic.Ring

/-!
# Even vs. Odd Clusters (Lemma 1) and the Spanning-Forest Peeling Decoder

This module formalizes Lemma 1 (`\label{lemma:erasure_decoding_parity_condition}`,
`main.tex:337-342`) and the spanning-forest peeling erasure decoder (`main.tex:314-325, 397,
452-454, 670-671, 724`) of Nicolas Delfosse and Naomi H. Nickerson, *"Almost-linear time decoding
algorithm for topological codes"* (`arXiv:1709.06218`).

## Main definitions

* `Papers.arxiv_1709_06218.GraphCSSCode.IsForestEdges`: a subset of edges `F ⊆ E` with no
  parallel edges whose underlying simple graph `G.erasureGraph F` is acyclic.
* `Papers.arxiv_1709_06218.GraphCSSCode.AllClustersEven`: every connected component of
  `G.erasureGraph ε` contains an even number of syndrome vertices from `σ`.
* `Papers.arxiv_1709_06218.GraphCSSCode.spanningForestList` / `spanningForest`: greedy
  spanning-forest extraction inside an erasure `ε`.
* `Papers.arxiv_1709_06218.GraphCSSCode.peelForestWithSteps` / `peelForest` / `peelingDecoder`:
  executable leaf-peeling erasure decoder returning a correction `corr ⊆ ε` together with its
  exact step count.

## Main results

* `GraphCSSCode.even_card_syndromeSet`: every `Z`-error has even syndrome cardinality.
* `GraphCSSCode.allClustersEven_of_subset`: if `err ⊆ ε`, every cluster of `ε` has even
  intersection with `G.syndromeSet err`.
* `GraphCSSCode.eq_empty_of_syndromeSet_eq_empty_of_isForestEdges`: no nonempty `Z`-cycle is
  supported inside a forest.
* `GraphCSSCode.peelingDecoder_subset`, `GraphCSSCode.peelingDecoder_syndrome`,
  `GraphCSSCode.peelingDecoderSteps_le`, `GraphCSSCode.peelingDecoder_correct_of_no_logical`:
  correctness, optimality against erasures supporting no nontrivial logical operator, and linear
  `≤ |V|` leaf-peeling step bound.
* `GraphCSSCode.exists_error_subset_syndrome_iff_even_card`: **Lemma 1**
  (`\label{lemma:erasure_decoding_parity_condition}`): for a connected subset of edges `ε` and a
  syndrome `σ ⊆ V(ε)`, there exists a `Z`-error `err ⊆ ε` with syndrome `σ` iff `Even σ.card`.
-/

public section

namespace Papers.arxiv_1709_06218

open QuantumCoding
open scoped symmDiff

namespace GraphCSSCode

variable {V E F : Type*}

/-! ### Parity Conservation and Even Clusters -/

private lemma even_card_symmDiff_iff [DecidableEq V] (A B : Finset V) :
    Even (A ∆ B).card ↔ (Even A.card ↔ Even B.card) := by
  have hcard : (A ∆ B).card + 2 * (A ∩ B).card = A.card + B.card := by
    have hdisj : Disjoint (A \ B) (B \ A) :=
      Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
    have h1 : (A ∆ B).card = (A \ B).card + (B \ A).card := by
      rw [Finset.symmDiff_def, Finset.card_union_of_disjoint hdisj]
    have h2 : (A \ B).card + (A ∩ B).card = A.card := Finset.card_sdiff_add_card_inter A B
    have h3 : (B \ A).card + (B ∩ A).card = B.card := Finset.card_sdiff_add_card_inter B A
    rw [Finset.inter_comm] at h3
    omega
  rw [Nat.even_iff, Nat.even_iff, Nat.even_iff]
  omega

/-- Every `Z`-error on a `GraphCSSCode` has even syndrome cardinality (Handshaking lemma mod 2). -/
theorem even_card_syndromeSet [Fintype V] [Fintype E] [DecidableEq E]
    (G : GraphCSSCode V E F) (err : Finset E) :
    Even (G.syndromeSet err).card := by
  classical
  induction err using Finset.induction_on with
  | empty =>
    rw [syndromeSet_empty, Finset.card_empty]
    exact ⟨0, rfl⟩
  | @insert e s he ih =>
    have hins : insert e s = {e} ∆ s := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_symmDiff, Finset.mem_singleton]
      by_cases hx : x = e
      · subst hx; simp [he]
      · simp [hx]
    rw [hins, syndromeSet_symmDiff, even_card_symmDiff_iff]
    obtain ⟨u, v, huv, hend⟩ := G.exists_distinct_ends e
    have hsing : Even (G.syndromeSet {e}).card := by
      rw [G.syndromeSet_singleton hend, Finset.card_pair huv]
      exact ⟨1, rfl⟩
    exact iff_of_true hsing ih

/-- A vertex set `C` is closed under edges in `ε` if every edge in `ε` has either both endpoints
in `C` or neither endpoint in `C`. -/
def IsEdgeClosed (G : GraphCSSCode V E F) (ε : Finset E) (C : Finset V) : Prop :=
  ∀ e ∈ ε, ∀ u v, G.ends e = s(u, v) → (u ∈ C ↔ v ∈ C)

/-- Characterization of `GraphCSSCode.IsEdgeClosed`. -/
theorem isEdgeClosed_iff (G : GraphCSSCode V E F) (ε : Finset E) (C : Finset V) :
    G.IsEdgeClosed ε C ↔ ∀ e ∈ ε, ∀ u v, G.ends e = s(u, v) → (u ∈ C ↔ v ∈ C) := by
  rfl

/-- Any error supported inside `ε` produces an even number of syndrome vertices in every
`ε`-closed vertex set `C` (in particular, in every connected component of `G.erasureGraph ε`). -/
theorem even_card_syndromeSet_inter_of_isEdgeClosed [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] {G : GraphCSSCode V E F} {ε err : Finset E} {C : Finset V}
    (herr : err ⊆ ε) (hC : G.IsEdgeClosed ε C) :
    Even (G.syndromeSet err ∩ C).card := by
  induction err using Finset.induction_on with
  | empty =>
    rw [syndromeSet_empty, Finset.empty_inter, Finset.card_empty]
    exact ⟨0, rfl⟩
  | @insert e s he ih =>
    have heε : e ∈ ε := herr (Finset.mem_insert_self e s)
    have hsε : s ⊆ ε := Finset.Subset.trans (Finset.subset_insert e s) herr
    have hins : insert e s = {e} ∆ s := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_symmDiff, Finset.mem_singleton]
      by_cases hx : x = e
      · subst hx; simp [he]
      · simp [hx]
    have hinter : (G.syndromeSet {e} ∆ G.syndromeSet s) ∩ C =
        (G.syndromeSet {e} ∩ C) ∆ (G.syndromeSet s ∩ C) := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_symmDiff]
      tauto
    rw [hins, syndromeSet_symmDiff, hinter, even_card_symmDiff_iff]
    obtain ⟨u, v, huv, hend⟩ := G.exists_distinct_ends e
    have huvC : u ∈ C ↔ v ∈ C := hC e heε u v hend
    have hsing : Even (G.syndromeSet {e} ∩ C).card := by
      rw [G.syndromeSet_singleton hend]
      by_cases hu : u ∈ C
      · have hv : v ∈ C := huvC.mp hu
        have heq : ({u, v} : Finset V) ∩ C = {u, v} := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
            and_iff_left_iff_imp]
          rintro (rfl | rfl) <;> assumption
        rw [heq, Finset.card_pair huv]
        exact ⟨1, rfl⟩
      · have hv : v ∉ C := mt huvC.mpr hu
        have heq : ({u, v} : Finset V) ∩ C = ∅ := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
            Finset.notMem_empty, iff_false, not_and]
          rintro (rfl | rfl) <;> assumption
        rw [heq, Finset.card_empty]
        exact ⟨0, rfl⟩
    exact iff_of_true hsing (ih hsε)

/-- The connected component (cluster) of vertex `v` in `G.erasureGraph ε`. -/
noncomputable def clusterOf [Fintype V] (G : GraphCSSCode V E F) (ε : Finset E) (v : V) :
    Finset V := by
  classical
  exact Finset.univ.filter fun w ↦ (G.erasureGraph ε).Reachable v w

/-- Membership in `G.clusterOf ε v`. -/
theorem mem_clusterOf_iff [Fintype V] (G : GraphCSSCode V E F) (ε : Finset E) (v w : V) :
    w ∈ G.clusterOf ε v ↔ (G.erasureGraph ε).Reachable v w := by
  classical
  simp [clusterOf]

/-- Every connected component of `G.erasureGraph ε` is `ε`-closed. -/
theorem isEdgeClosed_clusterOf [Fintype V] (G : GraphCSSCode V E F) (ε : Finset E) (v : V) :
    G.IsEdgeClosed ε (G.clusterOf ε v) := by
  intro e he a b hend
  rw [mem_clusterOf_iff, mem_clusterOf_iff]
  have hadj : (G.erasureGraph ε).Adj a b := (G.erasureGraph_adj ε).mpr ⟨e, he, hend⟩
  exact ⟨fun h => h.trans hadj.reachable, fun h => h.trans hadj.symm.reachable⟩

/-- Every cluster (connected component of `(V, ε)`) supports an even number of syndrome vertices
from `σ`. -/
def AllClustersEven [Fintype V] [DecidableEq V] (G : GraphCSSCode V E F)
    (ε : Finset E) (σ : Finset V) : Prop :=
  ∀ v : V, Even (σ ∩ G.clusterOf ε v).card

/-- Characterization of `GraphCSSCode.AllClustersEven`. -/
theorem allClustersEven_iff [Fintype V] [DecidableEq V] (G : GraphCSSCode V E F)
    (ε : Finset E) (σ : Finset V) :
    G.AllClustersEven ε σ ↔ ∀ v : V, Even (σ ∩ G.clusterOf ε v).card := by
  rfl

/-- If `err ⊆ ε`, then every cluster of `ε` has even intersection with `G.syndromeSet err`. -/
theorem allClustersEven_of_subset [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : GraphCSSCode V E F} {ε err : Finset E} (herr : err ⊆ ε) :
    G.AllClustersEven ε (G.syndromeSet err) :=
  fun v => even_card_syndromeSet_inter_of_isEdgeClosed herr (G.isEdgeClosed_clusterOf ε v)

/-! ### Forest Edge Subsets, Leaves, and Spanning Forest Extraction -/

/-- A subset of edges `F ⊆ E` is a forest if it has no parallel edges and its induced simple graph
`G.erasureGraph F` is acyclic. -/
structure IsForestEdges (G : GraphCSSCode V E F) (Fset : Finset E) : Prop where
  /-- No two distinct edges in `Fset` share the same endpoints. -/
  noParallel : ∀ e₁ ∈ Fset, ∀ e₂ ∈ Fset, G.ends e₁ = G.ends e₂ → e₁ = e₂
  /-- The underlying simple graph `(V, Fset)` contains no cycles. -/
  acyclic : (G.erasureGraph Fset).IsAcyclic

/-- Any subset of a forest edge set is a forest edge set. -/
theorem IsForestEdges.subset {G : GraphCSSCode V E F} {F₁ F₂ : Finset E}
    (hF₂ : G.IsForestEdges F₂) (hsub : F₁ ⊆ F₂) : G.IsForestEdges F₁ where
  noParallel e₁ h₁ e₂ h₂ := hF₂.noParallel e₁ (hsub h₁) e₂ (hsub h₂)
  acyclic := hF₂.acyclic.anti (G.erasureGraph_mono hsub)

/-- The empty edge set is a forest. -/
theorem isForestEdges_empty (G : GraphCSSCode V E F) : G.IsForestEdges ∅ where
  noParallel _ h := False.elim (Finset.notMem_empty _ h)
  acyclic := by
    intro v c hc
    cases c with
    | nil => exact hc.ne_nil rfl
    | cons hadj _ =>
      obtain ⟨e, he, _⟩ := (G.erasureGraph_adj ∅).mp hadj
      exact Finset.notMem_empty e he

private def transferWalkAvoid {G : SimpleGraph V} {u v : V} :
    ∀ {a b : V} (q : (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).Walk a b),
      s(u, v) ∉ q.edges → G.Walk a b
  | _, _, .nil, _ => .nil
  | _, _, .cons hab q', hnm =>
    have hne : s(_, _) ≠ s(u, v) := fun heq =>
      hnm (by rw [SimpleGraph.Walk.edges_cons, heq]; exact List.mem_cons_self)
    have habG : G.Adj _ _ := by
      rcases hab with h | ⟨hmem, _⟩
      · exact h
      · exact False.elim (hne (Set.mem_singleton_iff.mp hmem))
    .cons habG (transferWalkAvoid q' fun hm =>
      hnm (by rw [SimpleGraph.Walk.edges_cons]; exact List.mem_cons_of_mem _ hm))

private lemma transferWalkAvoid_edges {G : SimpleGraph V} {u v : V} :
    ∀ {a b : V} (q : (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).Walk a b) (hnm : s(u, v) ∉ q.edges),
      (transferWalkAvoid q hnm).edges = q.edges
  | _, _, .nil, _ => rfl
  | _, _, .cons _ q', hnm => by
    simp only [transferWalkAvoid, SimpleGraph.Walk.edges_cons]
    rw [transferWalkAvoid_edges q']

private lemma transferWalkAvoid_support {G : SimpleGraph V} {u v : V} :
    ∀ {a b : V} (q : (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).Walk a b) (hnm : s(u, v) ∉ q.edges),
      (transferWalkAvoid q hnm).support = q.support
  | _, _, .nil, _ => rfl
  | _, _, .cons _ q', hnm => by
    simp only [transferWalkAvoid, SimpleGraph.Walk.support_cons]
    rw [transferWalkAvoid_support q']

/-- Adding a single edge between unreachable vertices of an acyclic simple graph preserves
acyclicity. -/
theorem isAcyclic_sup_edge_of_not_reachable {G : SimpleGraph V} (hG : G.IsAcyclic)
    {u v : V} (hnot : ¬ G.Reachable u v) :
    (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).IsAcyclic := by
  let H := G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}
  intro w c hc
  by_cases huses : s(u, v) ∈ c.edges
  · -- Split the closed trail `c` at its unique occurrence of `s(u, v)` into two walks avoiding
    -- `s(u, v)`, whose concatenation joins `u` to `v` inside `G`.
    have hsplit : ∀ {x y : V} (q : H.Walk x y), q.edges.Nodup → s(u, v) ∈ q.edges →
        ((∃ r : H.Walk x u, s(u, v) ∉ r.edges) ∧ (∃ r : H.Walk v y, s(u, v) ∉ r.edges)) ∨
        ((∃ r : H.Walk x v, s(u, v) ∉ r.edges) ∧ (∃ r : H.Walk u y, s(u, v) ∉ r.edges)) := by
      intro x y q
      induction q with
      | nil => intro _ hm; simp at hm
      | @cons a b d hab q' ih =>
        intro hnd hm
        rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnd
        rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at hm
        rcases hm with hhead | htail
        · rcases Sym2.eq_iff.mp hhead with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl ⟨⟨.nil, by simp⟩, ⟨q', hnd.1⟩⟩
          · exact Or.inr ⟨⟨.nil, by simp⟩, ⟨q', Sym2.eq_swap ▸ hnd.1⟩⟩
        · have hhead_ne : s(a, b) ≠ s(u, v) := fun heq => hnd.1 (heq ▸ htail)
          rcases ih hnd.2 htail with ⟨⟨r1, hr1⟩, ⟨r2, hr2⟩⟩ | ⟨⟨r1, hr1⟩, ⟨r2, hr2⟩⟩
          · refine Or.inl ⟨⟨.cons hab r1, ?_⟩, ⟨r2, hr2⟩⟩
            rw [SimpleGraph.Walk.edges_cons, List.mem_cons]
            rintro (h1 | h2)
            · exact hhead_ne h1.symm
            · exact hr1 h2
          · refine Or.inr ⟨⟨.cons hab r1, ?_⟩, ⟨r2, hr2⟩⟩
            rw [SimpleGraph.Walk.edges_cons, List.mem_cons]
            rintro (h1 | h2)
            · exact hhead_ne h1.symm
            · exact hr1 h2
    have hreach_H : ∃ p : H.Walk u v, s(u, v) ∉ p.edges := by
      rcases hsplit c hc.edges_nodup huses with ⟨⟨r1, hr1⟩, ⟨r2, hr2⟩⟩ | ⟨⟨r1, hr1⟩, ⟨r2, hr2⟩⟩
      · refine ⟨(r2.append r1).reverse, ?_⟩
        rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse, SimpleGraph.Walk.edges_append,
          List.mem_append]
        rintro (h | h)
        · exact hr2 h
        · exact hr1 h
      · refine ⟨r2.append r1, ?_⟩
        rw [SimpleGraph.Walk.edges_append, List.mem_append]
        rintro (h | h)
        · exact hr2 h
        · exact hr1 h
    obtain ⟨p, hp⟩ := hreach_H
    exact hnot ⟨transferWalkAvoid p hp⟩
  · let cG : G.Walk w w := transferWalkAvoid c huses
    have hcG : cG.IsCycle := by
      refine ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
      · rw [transferWalkAvoid_edges]; exact hc.edges_nodup
      · intro hnil
        have hlen : cG.edges = [] := by rw [hnil]; rfl
        rw [transferWalkAvoid_edges] at hlen
        have hc_nil : c.Nil := SimpleGraph.Walk.edges_eq_nil.mp hlen
        exact hc.ne_nil (SimpleGraph.Walk.eq_nil_iff_nil.mpr hc_nil)
      · rw [transferWalkAvoid_support]; exact hc.support_nodup
    exact hG cG hcG

/-- Inserting an edge `e` whose endpoints are unreachable in a forest `Fset` yields a forest. -/
theorem IsForestEdges.insert_of_not_reachable [DecidableEq E] {G : GraphCSSCode V E F}
    {Fset : Finset E} (hF : G.IsForestEdges Fset) {e : E} {u v : V}
    (hend : G.ends e = s(u, v)) (hnot : ¬ (G.erasureGraph Fset).Reachable u v) :
    G.IsForestEdges (insert e Fset) where
  noParallel e₁ h₁ e₂ h₂ heq := by
    have hnot_in : ∀ e' ∈ Fset, G.ends e' ≠ s(u, v) := by
      intro e' he' hEq
      exact hnot (SimpleGraph.Adj.reachable ((G.erasureGraph_adj Fset).mpr ⟨e', he', hEq⟩))
    rcases Finset.mem_insert.mp h₁ with rfl | h₁' <;>
      rcases Finset.mem_insert.mp h₂ with rfl | h₂'
    · rfl
    · exact False.elim (hnot_in e₂ h₂' (heq.symm.trans hend))
    · exact False.elim (hnot_in e₁ h₁' (heq.trans hend))
    · exact hF.noParallel e₁ h₁' e₂ h₂' heq
  acyclic := by
    have hgraph : G.erasureGraph (insert e Fset) =
        G.erasureGraph Fset ⊔ SimpleGraph.fromEdgeSet {s(u, v)} := by
      ext a b
      simp only [erasureGraph_adj, Finset.mem_insert, SimpleGraph.sup_adj,
        SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff]
      constructor
      · rintro ⟨e', rfl | he', h⟩
        · right
          refine ⟨h.symm.trans hend, ?_⟩
          intro hab
          subst hab
          exact G.loopless e' (h ▸ Sym2.mk_isDiag_iff.mpr rfl)
        · exact Or.inl ⟨e', he', h⟩
      · rintro (⟨e', he', h⟩ | ⟨h, _⟩)
        · exact ⟨e', Or.inr he', h⟩
        · exact ⟨e, Or.inl rfl, hend.trans h.symm⟩
    rw [hgraph]
    exact isAcyclic_sup_edge_of_not_reachable hF.acyclic hnot

/-- Every nonempty finite forest edge set `Fset` has a leaf vertex incident to a unique edge in
`Fset`. -/
theorem IsForestEdges.exists_leaf [Finite V] [DecidableEq V] {G : GraphCSSCode V E F}
    {Fset : Finset E} (hF : G.IsForestEdges Fset) (hne : Fset.Nonempty) :
    ∃ v : V, (Fset.filter fun e ↦ v ∈ G.ends e).card = 1 := by
  classical
  cases nonempty_fintype V
  let H := G.erasureGraph Fset
  let S : Finset ℕ := (Finset.range (Fintype.card V + 1)).filter fun k ↦
    ∃ a b : V, ∃ p : H.Walk a b, p.IsPath ∧ p.length = k
  have h1_mem : 1 ∈ S := by
    obtain ⟨e₀, he₀⟩ := hne
    obtain ⟨u₀, v₀, huv₀, hend₀⟩ := G.exists_distinct_ends e₀
    have hadj : H.Adj u₀ v₀ := (G.erasureGraph_adj Fset).mpr ⟨e₀, he₀, hend₀⟩
    have h2 : 2 ≤ Fintype.card V := by
      have : ({u₀, v₀} : Finset V).card ≤ Fintype.card V := Finset.card_le_univ _
      rw [Finset.card_pair huv₀] at this
      exact this
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      u₀, v₀, SimpleGraph.Walk.cons hadj .nil,
      SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [huv₀]), rfl⟩
  have hS_ne : S.Nonempty := ⟨1, h1_mem⟩
  let m := S.max' hS_ne
  have hm_mem : m ∈ S := Finset.max'_mem S hS_ne
  obtain ⟨_, a, b, p, hp_path, hp_len⟩ := Finset.mem_filter.mp hm_mem
  have hm_pos : 1 ≤ m := Finset.le_max' S 1 h1_mem
  let pr := p.reverse
  have hpr_path : pr.IsPath := hp_path.reverse
  have hpr_len : pr.length = m := by simp [pr, hp_len]
  cases hpr : pr with
  | nil =>
    rw [hpr, SimpleGraph.Walk.length_nil] at hpr_len
    omega
  | @cons _ b' _ hab' q =>
    have hcons_path : (SimpleGraph.Walk.cons hab' q).IsPath := hpr ▸ hpr_path
    have huniq_nbr : ∀ w : V, H.Adj b w → w = b' := by
      intro w hbw
      by_contra hwb'
      by_cases hw_supp : w ∈ pr.support
      · have hw_q : w ∈ q.support := by
          rw [hpr, SimpleGraph.Walk.support_cons, List.mem_cons] at hw_supp
          exact hw_supp.resolve_left (H.ne_of_adj hbw).symm
        let q1 := q.takeUntil w hw_q
        have hq1_path : q1.IsPath := (hcons_path.of_cons).takeUntil hw_q
        let walk_bw : H.Walk b w := .cons hab' q1
        have hwalk_path : walk_bw.IsPath := by
          refine SimpleGraph.Walk.IsPath.cons hq1_path ?_
          intro hb_in
          have hb_q : b ∈ q.support :=
            SimpleGraph.Walk.support_takeUntil_subset_support q hw_q hb_in
          have hnd := hcons_path.support_nodup
          rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
          exact hnd.1 hb_q
        have hne_edge : s(w, b) ∉ walk_bw.edges := by
          rw [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or]
          refine ⟨?_, ?_⟩
          · intro hEq
            rcases Sym2.eq_iff.mp hEq with ⟨rfl, _⟩ | ⟨hEq1, _⟩
            · exact H.loopless.irrefl _ hbw
            · exact hwb' hEq1
          · intro hmem
            have hb_in : b ∈ q1.support :=
              SimpleGraph.Walk.snd_mem_support_of_mem_edges q1 hmem
            have hb_q : b ∈ q.support :=
              SimpleGraph.Walk.support_takeUntil_subset_support q hw_q hb_in
            have hnd := hcons_path.support_nodup
            rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
            exact hnd.1 hb_q
        let cyc : H.Walk w w := .cons hbw.symm walk_bw
        have hcyc : cyc.IsCycle := by
          refine ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
          · rw [SimpleGraph.Walk.edges_cons, List.nodup_cons]
            exact ⟨hne_edge, hwalk_path.edges_nodup⟩
          · intro hnil
            have := congrArg SimpleGraph.Walk.length hnil
            simp [cyc] at this
          · simp only [cyc, SimpleGraph.Walk.support_cons, List.tail_cons]
            exact hwalk_path.support_nodup
        exact hF.acyclic cyc hcyc
      · let extP : H.Walk w a := .cons hbw.symm pr
        have hext_path : extP.IsPath := SimpleGraph.Walk.IsPath.cons hpr_path hw_supp
        have hext_len : extP.length = m + 1 := by simp [extP, hpr_len]
        have hbound : extP.length < Fintype.card V + 1 := by
          have h1 : extP.support.length ≤ Fintype.card V :=
            List.Nodup.length_le_card hext_path.support_nodup
          rw [SimpleGraph.Walk.length_support] at h1
          omega
        have hm1_mem : m + 1 ∈ S := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (hext_len ▸ hbound), w, a, extP, hext_path, hext_len⟩
        have hle := Finset.le_max' S (m + 1) hm1_mem
        omega
    obtain ⟨e, heF, hend⟩ := (G.erasureGraph_adj Fset).mp hab'
    refine ⟨b, ?_⟩
    have hfilt : (Fset.filter fun e' ↦ b ∈ G.ends e') = {e} := by
      ext e'
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨he'F, hb_mem⟩
        obtain ⟨u₁, u₂, _, hend'⟩ := G.exists_distinct_ends e'
        rw [hend', Sym2.mem_iff] at hb_mem
        rcases hb_mem with rfl | rfl
        · have hadj' : H.Adj b u₂ := (G.erasureGraph_adj Fset).mpr ⟨e', he'F, hend'⟩
          have hu2 : u₂ = b' := huniq_nbr u₂ hadj'
          subst hu2
          exact hF.noParallel e' he'F e heF (hend'.trans hend.symm)
        · have hadj' : H.Adj b u₁ :=
            (G.erasureGraph_adj Fset).mpr ⟨e', he'F, hend'.trans Sym2.eq_swap⟩
          have hu1 : u₁ = b' := huniq_nbr u₁ hadj'
          subst hu1
          exact hF.noParallel e' he'F e heF (hend'.trans (Sym2.eq_swap.trans hend.symm))
      · rintro rfl
        exact ⟨heF, hend ▸ Sym2.mem_mk_left b b'⟩
    rw [hfilt, Finset.card_singleton]

/-- No nonempty `Z`-cycle (zero-syndrome error) can be supported inside a forest. -/
theorem eq_empty_of_syndromeSet_eq_empty_of_isForestEdges [Fintype V] [Fintype E]
    [DecidableEq E] {G : GraphCSSCode V E F} {Fset S : Finset E}
    (hF : G.IsForestEdges Fset) (hsub : S ⊆ Fset) (hsyn : G.syndromeSet S = ∅) :
    S = ∅ := by
  classical
  by_contra hne
  obtain ⟨v, hv⟩ := (hF.subset hsub).exists_leaf (Finset.nonempty_iff_ne_empty.mpr hne)
  have hmem : v ∈ G.syndromeSet S := by
    rw [mem_syndromeSet_iff_odd, hv]
    exact odd_one
  rw [hsyn] at hmem
  exact Finset.notMem_empty v hmem

/-- Greedy spanning-forest extraction over a list of edges `es`: keeps an edge iff its endpoints
are not yet reachable via previously kept edges. -/
noncomputable def spanningForestList [DecidableEq E] (G : GraphCSSCode V E F) :
    List E → Finset E
  | [] => ∅
  | e :: es =>
    let Frest := G.spanningForestList es
    by
      classical
      exact if ∃ u v, G.ends e = s(u, v) ∧ ¬ (G.erasureGraph Frest).Reachable u v then
        insert e Frest
      else
        Frest

/-- `spanningForestList` returns a subset of the input edges. -/
theorem spanningForestList_subset [DecidableEq E] (G : GraphCSSCode V E F) (es : List E) :
    G.spanningForestList es ⊆ es.toFinset := by
  induction es with
  | nil => simp [spanningForestList]
  | cons e es ih =>
    simp only [spanningForestList, List.toFinset_cons]
    split_ifs
    · exact Finset.insert_subset_insert e ih
    · exact Finset.Subset.trans ih (Finset.subset_insert e _)

/-- `spanningForestList` always produces a forest. -/
theorem isForestEdges_spanningForestList [DecidableEq E] (G : GraphCSSCode V E F) (es : List E) :
    G.IsForestEdges (G.spanningForestList es) := by
  induction es with
  | nil => exact G.isForestEdges_empty
  | cons e es ih =>
    simp only [spanningForestList]
    split_ifs with h
    · obtain ⟨u, v, hend, hnot⟩ := h
      exact ih.insert_of_not_reachable hend hnot
    · exact ih

/-- `spanningForestList` preserves vertex reachability of the full edge list. -/
theorem reachable_spanningForestList_iff [DecidableEq E] (G : GraphCSSCode V E F) (es : List E)
    (a b : V) :
    (G.erasureGraph (G.spanningForestList es)).Reachable a b ↔
      (G.erasureGraph es.toFinset).Reachable a b := by
  induction es generalizing a b with
  | nil => simp [spanningForestList]
  | cons e es ih =>
    refine ⟨fun h => h.mono (G.erasureGraph_mono (G.spanningForestList_subset (e :: es))), ?_⟩
    intro h
    have hadj_reach : ∀ x y, (G.erasureGraph (e :: es).toFinset).Adj x y →
        (G.erasureGraph (G.spanningForestList (e :: es))).Reachable x y := by
      intro x y hxy
      obtain ⟨e', he', hend'⟩ := (G.erasureGraph_adj _).mp hxy
      rw [List.toFinset_cons, Finset.mem_insert] at he'
      simp only [spanningForestList]
      rcases he' with rfl | he'_es
      · split_ifs with hcond
        · exact SimpleGraph.Adj.reachable
            ((G.erasureGraph_adj _).mpr ⟨e', Finset.mem_insert_self _ _, hend'⟩)
        · push Not at hcond
          exact hcond x y hend'
      · have hr : (G.erasureGraph (G.spanningForestList es)).Reachable x y :=
          (ih x y).mpr (SimpleGraph.Adj.reachable ((G.erasureGraph_adj _).mpr ⟨e', he'_es, hend'⟩))
        split_ifs
        · exact hr.mono (G.erasureGraph_mono (Finset.subset_insert _ _))
        · exact hr
    obtain ⟨w⟩ := h
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | cons hadj _ ihw => exact (hadj_reach _ _ hadj).trans ihw

/-- A spanning forest of an erasure `ε : Finset E`. -/
noncomputable def spanningForest [DecidableEq E] (G : GraphCSSCode V E F) (ε : Finset E) :
    Finset E :=
  G.spanningForestList ε.toList

theorem spanningForest_subset [DecidableEq E] (G : GraphCSSCode V E F) (ε : Finset E) :
    G.spanningForest ε ⊆ ε := by
  simpa [spanningForest] using G.spanningForestList_subset ε.toList

theorem isForestEdges_spanningForest [DecidableEq E] (G : GraphCSSCode V E F) (ε : Finset E) :
    G.IsForestEdges (G.spanningForest ε) :=
  G.isForestEdges_spanningForestList ε.toList

theorem reachable_spanningForest_iff [DecidableEq E] (G : GraphCSSCode V E F) (ε : Finset E)
    (a b : V) :
    (G.erasureGraph (G.spanningForest ε)).Reachable a b ↔ (G.erasureGraph ε).Reachable a b := by
  simpa [spanningForest] using G.reachable_spanningForestList_iff ε.toList a b

theorem clusterOf_spanningForest [Fintype V] [DecidableEq E] (G : GraphCSSCode V E F)
    (ε : Finset E) (v : V) :
    G.clusterOf (G.spanningForest ε) v = G.clusterOf ε v := by
  ext w
  rw [mem_clusterOf_iff, mem_clusterOf_iff, reachable_spanningForest_iff]

/-- Any forest on `V` has at most `|V|` edges. -/
theorem IsForestEdges.card_le_card_verts [Fintype V] {G : GraphCSSCode V E F} {Fset : Finset E}
    (hF : G.IsForestEdges Fset) :
    Fset.card ≤ Fintype.card V := by
  classical
  suffices haux : ∀ n (S : Finset E), S.card = n → G.IsForestEdges S →
      S.card ≤ (G.erasureVertices S).card from
    (haux Fset.card Fset rfl hF).trans (Finset.card_le_univ _)
  intro n
  induction n with
  | zero => intro S hS _; omega
  | succ k ih =>
    intro S hS hSF
    obtain ⟨v, hv⟩ := hSF.exists_leaf (Finset.card_pos.mp (by omega))
    obtain ⟨e, he_filt⟩ := Finset.card_eq_one.mp hv
    have he_in : e ∈ S.filter fun x ↦ v ∈ G.ends x := he_filt ▸ Finset.mem_singleton_self e
    have heS : e ∈ S := (Finset.mem_filter.mp he_in).1
    have hv_e : v ∈ G.ends e := (Finset.mem_filter.mp he_in).2
    have hv_not : v ∉ G.erasureVertices (S.erase e) := by
      rw [mem_erasureVertices_iff]
      rintro ⟨e', he', hv'⟩
      have hmem : e' ∈ S.filter (fun x ↦ v ∈ G.ends x) :=
        Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase he', hv'⟩
      rw [he_filt, Finset.mem_singleton] at hmem
      exact (Finset.ne_of_mem_erase he') hmem
    have hsub_v : insert v (G.erasureVertices (S.erase e)) ⊆ G.erasureVertices S := by
      intro x hx
      rw [Finset.mem_insert] at hx
      rcases hx with rfl | hx'
      · exact (mem_erasureVertices_iff G S x).mpr ⟨e, heS, hv_e⟩
      · obtain ⟨e', he', hx'⟩ := (mem_erasureVertices_iff G (S.erase e) x).mp hx'
        exact (mem_erasureVertices_iff G S x).mpr ⟨e', Finset.mem_of_mem_erase he', hx'⟩
    have hrec := ih (S.erase e) (by rw [Finset.card_erase_of_mem heS, hS]; omega)
      (hSF.subset (Finset.erase_subset e S))
    have hcard_le := Finset.card_le_card hsub_v
    rw [Finset.card_insert_of_notMem hv_not] at hcard_le
    rw [Finset.card_erase_of_mem heS] at hrec
    omega

/-! ### Executable Leaf-Peeling Decoder -/

private lemma erasureGraph_erase_leaf_reachable_iff [DecidableEq E]
    {G : GraphCSSCode V E F} {Fset : Finset E} {v : V} {e : E}
    (hv_e : v ∈ G.ends e)
    (huniq : ∀ e' ∈ Fset, v ∈ G.ends e' → e' = e)
    {x y : V} (hx : x ≠ v) (hy : y ≠ v) :
    (G.erasureGraph (Fset.erase e)).Reachable x y ↔ (G.erasureGraph Fset).Reachable x y := by
  classical
  constructor
  · exact SimpleGraph.Reachable.mono (G.erasureGraph_mono (Finset.erase_subset e Fset))
  · rintro ⟨w⟩
    let p := w.toPath
    have hp_path : p.1.IsPath := p.2
    have hv_not : v ∉ p.1.support := by
      intro hv_mem
      have hmid : ∀ {a b : V} (q : (G.erasureGraph Fset).Walk a b),
          q.IsPath → a ≠ v → b ≠ v → v ∈ q.support → False := by
        intro a b q hq
        induction q with
        | nil =>
          intro ha _ hm
          simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hm
          exact ha hm.symm
        | @cons a b' c hab' q' ih =>
          intro ha hc hm
          rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hm
          rcases hm with rfl | hm'
          · exact ha rfl
          · by_cases hb' : b' = v
            · subst hb'
              cases q' with
              | nil => exact hc rfl
              | @cons _ d _ hvd q'' =>
                obtain ⟨e₁, he₁, hend₁⟩ := (G.erasureGraph_adj Fset).mp hab'
                obtain ⟨e₂, he₂, hend₂⟩ := (G.erasureGraph_adj Fset).mp hvd
                have h1 : e₁ = e := huniq e₁ he₁ (hend₁ ▸ Sym2.mem_mk_right _ _)
                have h2 : e₂ = e := huniq e₂ he₂ (hend₂ ▸ Sym2.mem_mk_left _ _)
                have heq_ends : s(a, b') = s(b', d) :=
                  hend₁.symm.trans (by rw [h1, ← h2]; exact hend₂)
                have had : a = d := by
                  rcases Sym2.eq_iff.mp heq_ends with ⟨h', _⟩ | ⟨h', _⟩
                  · exact False.elim (ha h')
                  · exact h'
                subst had
                have hnd := hq.support_nodup
                simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons] at hnd
                exact hnd.1 (Or.inr (SimpleGraph.Walk.start_mem_support q''))
            · exact ih hq.of_cons hb' hc hm'
      exact hmid p.1 hp_path hx hy hv_mem
    suffices hwalk : ∀ {a b : V} (q : (G.erasureGraph Fset).Walk a b),
        v ∉ q.support → (G.erasureGraph (Fset.erase e)).Reachable a b from
      hwalk p.1 hv_not
    intro a b q
    induction q with
    | nil => intro _; exact SimpleGraph.Reachable.refl _
    | @cons a b' c hab' q' ih =>
      intro hnot
      rw [SimpleGraph.Walk.support_cons, List.mem_cons, not_or] at hnot
      have hb'_ne : b' ≠ v := fun hb => hnot.2 (hb ▸ SimpleGraph.Walk.start_mem_support q')
      obtain ⟨e', he'F, hend'⟩ := (G.erasureGraph_adj Fset).mp hab'
      have he'_ne : e' ≠ e := by
        rintro rfl
        rw [hend', Sym2.mem_iff] at hv_e
        rcases hv_e with h1 | h2
        · exact hnot.1 h1
        · exact hb'_ne h2.symm
      have hadj' : (G.erasureGraph (Fset.erase e)).Adj a b' :=
        (G.erasureGraph_adj _).mpr ⟨e', Finset.mem_erase.mpr ⟨he'_ne, he'F⟩, hend'⟩
      exact hadj'.reachable.trans (ih hnot.2)

private lemma clusterOf_erase_leaf [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : GraphCSSCode V E F} {Fset : Finset E} {v : V} {e : E}
    (hv_e : v ∈ G.ends e)
    (huniq : ∀ e' ∈ Fset, v ∈ G.ends e' → e' = e) :
    G.clusterOf (Fset.erase e) v = {v} ∧
    ∀ x : V, x ≠ v → G.clusterOf (Fset.erase e) x = (G.clusterOf Fset x).erase v := by
  have hv_iso : ∀ y, ¬ (G.erasureGraph (Fset.erase e)).Adj v y := by
    intro y hadj
    obtain ⟨e', he', hend'⟩ := (G.erasureGraph_adj _).mp hadj
    have he'_eq : e' = e := huniq e' (Finset.mem_of_mem_erase he') (hend' ▸ Sym2.mem_mk_left v y)
    exact Finset.ne_of_mem_erase he' he'_eq
  have hreach_v : ∀ y, (G.erasureGraph (Fset.erase e)).Reachable v y ↔ y = v := by
    intro y
    constructor
    · rintro ⟨w⟩
      cases w with
      | nil => rfl
      | cons hadj _ => exact False.elim (hv_iso _ hadj)
    · rintro rfl; exact SimpleGraph.Reachable.refl _
  refine ⟨?_, ?_⟩
  · ext y
    rw [mem_clusterOf_iff, Finset.mem_singleton, hreach_v]
  · intro x hx
    ext y
    rw [mem_clusterOf_iff, Finset.mem_erase, mem_clusterOf_iff]
    by_cases hy : y = v
    · subst hy
      simp only [ne_eq, not_true_eq_false, false_and, iff_false]
      intro hr
      exact hx ((hreach_v x).mp hr.symm)
    · simp only [hy, ne_eq, not_false_eq_true, true_and]
      exact erasureGraph_erase_leaf_reachable_iff hv_e huniq hx hy

private lemma allClustersEven_peel_step [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : GraphCSSCode V E F} {Fset : Finset E} {σ : Finset V} {v : V} {e : E}
    (heF : e ∈ Fset) (hv_e : v ∈ G.ends e)
    (huniq : ∀ e' ∈ Fset, v ∈ G.ends e' → e' = e)
    (heven : G.AllClustersEven Fset σ) :
    G.AllClustersEven (Fset.erase e) (if v ∈ σ then σ ∆ G.syndromeSet {e} else σ) := by
  have hcl := clusterOf_erase_leaf hv_e huniq
  let w := G.otherEnd e hv_e
  have hend : G.ends e = s(v, w) := G.ends_eq_otherEnd e hv_e
  have hvw : w ≠ v := G.otherEnd_ne e hv_e
  have hsyn_e : G.syndromeSet {e} = {v, w} := G.syndromeSet_singleton hend
  have hadj_vw : (G.erasureGraph Fset).Adj v w := (G.erasureGraph_adj Fset).mpr ⟨e, heF, hend⟩
  intro x
  by_cases hxv : x = v
  · rw [hxv, hcl.1]
    split_ifs with hvσ
    · have hnot : v ∉ σ ∆ G.syndromeSet {e} := by
        rw [hsyn_e, Finset.mem_symmDiff]
        simp [hvσ]
      have hemp : (σ ∆ G.syndromeSet {e}) ∩ {v} = ∅ := by
        ext y
        simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
        rintro h1 rfl
        exact hnot h1
      rw [hemp, Finset.card_empty]
      exact ⟨0, rfl⟩
    · have hemp : σ ∩ {v} = ∅ := by
        ext y
        simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
        rintro h1 rfl
        exact hvσ h1
      rw [hemp, Finset.card_empty]
      exact ⟨0, rfl⟩
  · rw [hcl.2 x hxv]
    split_ifs with hvσ
    · by_cases hrxv : (G.erasureGraph Fset).Reachable x v
      · have hrxw : (G.erasureGraph Fset).Reachable x w := hrxv.trans hadj_vw.reachable
        have hv_in : v ∈ G.clusterOf Fset x := (mem_clusterOf_iff G Fset x v).mpr hrxv
        have hw_cl : w ∈ G.clusterOf Fset x := (mem_clusterOf_iff G Fset x w).mpr hrxw
        have hset : (σ ∆ G.syndromeSet {e}) ∩ (G.clusterOf Fset x).erase v =
            (σ ∩ G.clusterOf Fset x) ∆ {v, w} := by
          ext y
          simp only [hsyn_e, Finset.mem_inter, Finset.mem_symmDiff, Finset.mem_erase,
            Finset.mem_insert, Finset.mem_singleton]
          by_cases hyv : y = v
          · subst hyv; simp [hvσ, hv_in]
          · by_cases hyw : y = w
            · subst hyw; simp [hyv, hw_cl]
            · simp [hyv, hyw]
        rw [hset, even_card_symmDiff_iff]
        exact iff_of_true (heven x) (by rw [Finset.card_pair hvw.symm]; exact ⟨1, rfl⟩)
      · have hv_not : v ∉ G.clusterOf Fset x := by
          rw [mem_clusterOf_iff]; exact hrxv
        have hw_not : w ∉ G.clusterOf Fset x := by
          rw [mem_clusterOf_iff]
          intro hrxw; exact hrxv (hrxw.trans hadj_vw.symm.reachable)
        have hset : (σ ∆ G.syndromeSet {e}) ∩ (G.clusterOf Fset x).erase v =
            σ ∩ G.clusterOf Fset x := by
          ext y
          simp only [hsyn_e, Finset.mem_inter, Finset.mem_symmDiff, Finset.mem_erase,
            Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨h1, hyv, hycl⟩
            have hyw : y ≠ w := fun h => hw_not (h ▸ hycl)
            simp only [hyv, hyw, or_self, not_false_eq_true, and_true, false_and, or_false] at h1
            exact ⟨h1, hycl⟩
          · rintro ⟨hyσ, hycl⟩
            have hyv : y ≠ v := fun h => hv_not (h ▸ hycl)
            have hyw : y ≠ w := fun h => hw_not (h ▸ hycl)
            exact ⟨Or.inl ⟨hyσ, by simp [hyv, hyw]⟩, hyv, hycl⟩
        rw [hset]
        exact heven x
    · have hset : σ ∩ (G.clusterOf Fset x).erase v = σ ∩ G.clusterOf Fset x := by
        ext y
        simp only [Finset.mem_inter, Finset.mem_erase]
        refine ⟨fun ⟨h1, _, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨h1, ?_, h3⟩⟩
        rintro rfl
        exact hvσ h1
      rw [hset]
      exact heven x

/-- Core leaf-peeling recursion on a forest `Fset`, returning `(correction, stepCount)`. -/
noncomputable def peelForestWithSteps [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : GraphCSSCode V E F) (Fset : Finset E) (σ : Finset V) : Finset E × ℕ :=
  if hleaf : ∃ v : V, (Fset.filter fun e ↦ v ∈ G.ends e).card = 1 then
    let v := hleaf.choose
    have hv1 : (Fset.filter fun e ↦ v ∈ G.ends e).card = 1 := hleaf.choose_spec
    let e := (Finset.card_eq_one.mp hv1).choose
    have he_eq : (Fset.filter fun e' ↦ v ∈ G.ends e') = {e} :=
      (Finset.card_eq_one.mp hv1).choose_spec
    have he_mem : e ∈ Fset :=
      (Finset.mem_filter.mp (he_eq ▸ Finset.mem_singleton_self e)).1
    have _hdec : (Fset.erase e).card < Fset.card := Finset.card_erase_lt_of_mem he_mem
    let σ' := if v ∈ σ then σ ∆ G.syndromeSet {e} else σ
    let res := G.peelForestWithSteps (Fset.erase e) σ'
    (if v ∈ σ then insert e res.1 else res.1, res.2 + 1)
  else
    (∅, 0)
termination_by Fset.card

/-- The correction returned by leaf-peeling on a forest `Fset`. -/
noncomputable def peelForest [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : GraphCSSCode V E F) (Fset : Finset E) (σ : Finset V) : Finset E :=
  (G.peelForestWithSteps Fset σ).1

/-- The spanning-forest peeling erasure decoder (Step 8 of Algorithm 1 / Step 12 of Algorithm 2,
`main.tex:397, 724`): extracts a spanning forest of `ε` and peels it leaf-by-leaf. -/
noncomputable def peelingDecoder [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : GraphCSSCode V E F) (ε : Finset E) (σ : Finset V) : Finset E :=
  G.peelForest (G.spanningForest ε) σ

/-- The exact leaf-peeling step count of `peelingDecoder G ε σ`. -/
noncomputable def peelingDecoderSteps [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : GraphCSSCode V E F) (ε : Finset E) (σ : Finset V) : ℕ :=
  (G.peelForestWithSteps (G.spanningForest ε) σ).2

/-- Joint specification of `peelForestWithSteps` on a forest `Fset` whose clusters all have even
syndrome intersection: returns a correction `corr ⊆ Fset` with exact syndrome `σ` in exactly
`Fset.card` peeling steps. -/
theorem peelForestWithSteps_spec [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : GraphCSSCode V E F} {Fset : Finset E} {σ : Finset V}
    (hF : G.IsForestEdges Fset) (heven : G.AllClustersEven Fset σ) :
    (G.peelForestWithSteps Fset σ).1 ⊆ Fset ∧
    G.syndromeSet (G.peelForestWithSteps Fset σ).1 = σ ∧
    (G.peelForestWithSteps Fset σ).2 = Fset.card := by
  suffices haux : ∀ n (Fset : Finset E) (σ : Finset V), Fset.card = n →
      G.IsForestEdges Fset → G.AllClustersEven Fset σ →
      (G.peelForestWithSteps Fset σ).1 ⊆ Fset ∧
      G.syndromeSet (G.peelForestWithSteps Fset σ).1 = σ ∧
      (G.peelForestWithSteps Fset σ).2 = Fset.card from
    haux Fset.card Fset σ rfl hF heven
  intro n
  induction n with
  | zero =>
    intro Fset σ hcard _ heven
    have hemp : Fset = ∅ := Finset.card_eq_zero.mp hcard
    subst hemp
    have hno : ¬ ∃ v : V, ((∅ : Finset E).filter fun e ↦ v ∈ G.ends e).card = 1 := by
      rintro ⟨v, hv⟩; simp at hv
    rw [peelForestWithSteps]
    simp only [hno, ↓reduceDIte, Finset.empty_subset, syndromeSet_empty, Finset.card_empty,
      true_and, and_true]
    ext v
    simp only [Finset.notMem_empty, false_iff]
    intro hvσ
    have hcl : G.clusterOf (∅ : Finset E) v = {v} := by
      ext w
      rw [mem_clusterOf_iff, Finset.mem_singleton]
      constructor
      · rintro ⟨p⟩
        cases p with
        | nil => rfl
        | cons hadj _ =>
          obtain ⟨e, he, _⟩ := (G.erasureGraph_adj ∅).mp hadj
          exact False.elim (Finset.notMem_empty e he)
      · rintro rfl; exact SimpleGraph.Reachable.refl _
    have hev := heven v
    rw [hcl] at hev
    have hinter : σ ∩ {v} = {v} := by
      ext y
      simp only [Finset.mem_inter, Finset.mem_singleton]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ hvσ, h⟩⟩
    rw [hinter, Finset.card_singleton] at hev
    exact Nat.not_even_one hev
  | succ k ih =>
    intro Fset σ hcard hF heven
    have hleaf : ∃ v : V, (Fset.filter fun e ↦ v ∈ G.ends e).card = 1 :=
      hF.exists_leaf (Finset.card_pos.mp (by omega))
    let v := hleaf.choose
    have hv1 : (Fset.filter fun e ↦ v ∈ G.ends e).card = 1 := hleaf.choose_spec
    let e := (Finset.card_eq_one.mp hv1).choose
    have he_eq : (Fset.filter fun e' ↦ v ∈ G.ends e') = {e} :=
      (Finset.card_eq_one.mp hv1).choose_spec
    have he_in : e ∈ Fset.filter fun e' ↦ v ∈ G.ends e' := he_eq ▸ Finset.mem_singleton_self e
    have heF : e ∈ Fset := (Finset.mem_filter.mp he_in).1
    have hv_e : v ∈ G.ends e := (Finset.mem_filter.mp he_in).2
    have huniq : ∀ e' ∈ Fset, v ∈ G.ends e' → e' = e := by
      intro e' he'F hv'
      have hmem : e' ∈ Fset.filter fun x ↦ v ∈ G.ends x := Finset.mem_filter.mpr ⟨he'F, hv'⟩
      rw [he_eq, Finset.mem_singleton] at hmem
      exact hmem
    have hcard' : (Fset.erase e).card = k := by rw [Finset.card_erase_of_mem heF, hcard]; omega
    have hF' : G.IsForestEdges (Fset.erase e) := hF.subset (Finset.erase_subset e Fset)
    let σ' := if v ∈ σ then σ ∆ G.syndromeSet {e} else σ
    have hstep : G.peelForestWithSteps Fset σ =
        (if v ∈ σ then insert e (G.peelForestWithSteps (Fset.erase e) σ').1
          else (G.peelForestWithSteps (Fset.erase e) σ').1,
         (G.peelForestWithSteps (Fset.erase e) σ').2 + 1) := by
      rw [peelForestWithSteps]
      simp only [hleaf, ↓reduceDIte]
      rfl
    have heven' : G.AllClustersEven (Fset.erase e) σ' :=
      allClustersEven_peel_step heF hv_e huniq heven
    obtain ⟨hsub', hsyn', hsteps'⟩ := ih (Fset.erase e) σ' hcard' hF' heven'
    rw [hstep]
    refine ⟨?_, ?_, ?_⟩
    · by_cases hvσ : v ∈ σ
      · simp only [hvσ, ↓reduceIte]
        exact Finset.insert_subset heF (hsub'.trans (Finset.erase_subset e Fset))
      · simp only [hvσ, ↓reduceIte]
        exact hsub'.trans (Finset.erase_subset e Fset)
    · by_cases hvσ : v ∈ σ
      · simp only [hvσ, ↓reduceIte]
        have he_not : e ∉ (G.peelForestWithSteps (Fset.erase e) σ').1 :=
          fun hm => Finset.notMem_erase e Fset (hsub' hm)
        have hins : insert e (G.peelForestWithSteps (Fset.erase e) σ').1 =
            {e} ∆ (G.peelForestWithSteps (Fset.erase e) σ').1 := by
          ext x
          simp only [Finset.mem_insert, Finset.mem_symmDiff, Finset.mem_singleton]
          by_cases hx : x = e
          · subst hx; simp [he_not]
          · simp [hx]
        rw [hins, syndromeSet_symmDiff, hsyn']
        simp only [σ', hvσ, ↓reduceIte]
        rw [symmDiff_comm σ, symmDiff_symmDiff_cancel_left]
      · simp only [hvσ, ↓reduceIte]
        rw [hsyn']
        simp only [σ', hvσ, ↓reduceIte]
    · simp only [hsteps', hcard', hcard]

/-- The peeling decoder always outputs a correction supported inside the erasure `ε`. -/
theorem peelingDecoder_subset [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : GraphCSSCode V E F} {ε : Finset E} {σ : Finset V}
    (heven : G.AllClustersEven ε σ) :
    G.peelingDecoder ε σ ⊆ ε := by
  have hevenF : G.AllClustersEven (G.spanningForest ε) σ := by
    intro v
    rw [clusterOf_spanningForest]
    exact heven v
  exact ((peelForestWithSteps_spec (G.isForestEdges_spanningForest ε) hevenF).1).trans
    (G.spanningForest_subset ε)

/-- Whenever every cluster of `ε` has even syndrome intersection, `peelingDecoder G ε σ` produces
a correction with exact syndrome `σ`. -/
theorem peelingDecoder_syndrome [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : GraphCSSCode V E F} {ε : Finset E} {σ : Finset V}
    (heven : G.AllClustersEven ε σ) :
    G.syndromeSet (G.peelingDecoder ε σ) = σ := by
  have hevenF : G.AllClustersEven (G.spanningForest ε) σ := by
    intro v
    rw [clusterOf_spanningForest]
    exact heven v
  exact (peelForestWithSteps_spec (G.isForestEdges_spanningForest ε) hevenF).2.1

private lemma peelForestWithSteps_steps_le [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : GraphCSSCode V E F} (Fset : Finset E) (σ : Finset V) :
    (G.peelForestWithSteps Fset σ).2 ≤ Fset.card := by
  suffices h : ∀ k (Fset : Finset E) (σ : Finset V),
      Fset.card = k → (G.peelForestWithSteps Fset σ).2 ≤ k from
    h _ Fset σ rfl
  intro k
  induction k with
  | zero =>
    intro Fset σ hcard
    have hno : ¬ ∃ v : V, (Fset.filter fun e ↦ v ∈ G.ends e).card = 1 := by
      rintro ⟨v, hv⟩
      have hle := Finset.card_le_card (Finset.filter_subset (fun e ↦ v ∈ G.ends e) Fset)
      omega
    rw [peelForestWithSteps]
    simp [hno]
  | succ k ih =>
    intro Fset σ hcard
    rw [peelForestWithSteps]
    by_cases hleaf : ∃ v : V, (Fset.filter fun e ↦ v ∈ G.ends e).card = 1
    · simp only [hleaf, ↓reduceDIte]
      let v := hleaf.choose
      have hv1 : (Fset.filter fun e ↦ v ∈ G.ends e).card = 1 := hleaf.choose_spec
      let e := (Finset.card_eq_one.mp hv1).choose
      have he_eq : (Fset.filter fun e' ↦ v ∈ G.ends e') = {e} :=
        (Finset.card_eq_one.mp hv1).choose_spec
      have heF : e ∈ Fset := (Finset.mem_filter.mp (he_eq ▸ Finset.mem_singleton_self e)).1
      have hcard' : (Fset.erase e).card = k := by rw [Finset.card_erase_of_mem heF, hcard]; omega
      exact Nat.succ_le_succ (ih (Fset.erase e) _ hcard')
    · simp [hleaf]

/-- Unconditional linear step bound for the leaf-peeling stage: at most `|V|` leaf-peeling steps. -/
theorem peelingDecoderSteps_le [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : GraphCSSCode V E F) (ε : Finset E) (σ : Finset V) :
    G.peelingDecoderSteps ε σ ≤ Fintype.card V :=
  (peelForestWithSteps_steps_le (G.spanningForest ε) σ).trans
    (G.isForestEdges_spanningForest ε).card_le_card_verts

/-- **Optimality of the peeling erasure decoder** (`delfosse2017:linear_decoding`,
`main.tex:452-454`): if `err ⊆ ε` and every `Z`-normalizer word supported in `ε` lies in
`G.code.zStabilizerCode`, then `peelingDecoder G ε (G.syndromeSet err)` corrects `err` up to a
`Z`-stabilizer. -/
theorem peelingDecoder_correct_of_no_logical [Fintype V] [Fintype E] [Fintype F]
    [DecidableEq V] [DecidableEq E] {G : GraphCSSCode V E F} {ε err : Finset E}
    (herr : err ⊆ ε)
    (hnoLog : ∀ z : Finset E, z ⊆ ε → edgeIndicator z ∈ G.code.zNormalizerCode →
      edgeIndicator z ∈ G.code.zStabilizerCode) :
    edgeIndicator err + edgeIndicator (G.peelingDecoder ε (G.syndromeSet err)) ∈
      G.code.zStabilizerCode := by
  have heven : G.AllClustersEven ε (G.syndromeSet err) := allClustersEven_of_subset herr
  have hsub : G.peelingDecoder ε (G.syndromeSet err) ⊆ ε := peelingDecoder_subset heven
  have hsyn : G.syndromeSet (G.peelingDecoder ε (G.syndromeSet err)) = G.syndromeSet err :=
    peelingDecoder_syndrome heven
  rw [← edgeIndicator_symmDiff]
  refine hnoLog (err ∆ G.peelingDecoder ε (G.syndromeSet err)) ?_
    (edgeIndicator_symmDiff_mem_zNormalizerCode hsyn)
  intro e he
  rw [Finset.mem_symmDiff] at he
  rcases he with ⟨h1, _⟩ | ⟨h2, _⟩
  · exact herr h1
  · exact hsub h2

/-- Pure-erasure performance corollary (`main.tex:419-420, 437-438`): whenever
`ε.card < G.code.zDistENat`, the peeling decoder corrects every `Z`-error supported in `ε`. -/
theorem peelingDecoder_correct_of_card_lt_zDistENat [Fintype V] [Fintype E] [Fintype F]
    [DecidableEq V] [DecidableEq E] {G : GraphCSSCode V E F} {ε err : Finset E}
    (herr : err ⊆ ε) (hlt : (ε.card : ℕ∞) < G.code.zDistENat) :
    edgeIndicator err + edgeIndicator (G.peelingDecoder ε (G.syndromeSet err)) ∈
      G.code.zStabilizerCode := by
  refine peelingDecoder_correct_of_no_logical herr fun z hz hnorm => ?_
  refine CSSCode.mem_zStabilizerCode_of_mem_zNormalizerCode_of_lt_zDistENat hnorm ?_
  rw [hammingNorm_edgeIndicator]
  exact lt_of_le_of_lt (Nat.cast_le.mpr (Finset.card_le_card hz)) hlt

/-! ### Lemma 1: Even vs. Odd Clusters (`\label{lemma:erasure_decoding_parity_condition}`) -/

/-- A subset of edges `ε ⊆ E` is connected if every pair of vertices incident to `ε` is connected
by a path inside `G.erasureGraph ε`. -/
def IsConnectedEdges [Fintype V] [DecidableEq V] (G : GraphCSSCode V E F) (ε : Finset E) : Prop :=
  ∀ u ∈ G.erasureVertices ε, ∀ v ∈ G.erasureVertices ε, (G.erasureGraph ε).Reachable u v

/-- Semantic characterization of `IsConnectedEdges`. -/
theorem isConnectedEdges_iff [Fintype V] [DecidableEq V] (G : GraphCSSCode V E F) (ε : Finset E) :
    G.IsConnectedEdges ε ↔
      ∀ u ∈ G.erasureVertices ε, ∀ v ∈ G.erasureVertices ε, (G.erasureGraph ε).Reachable u v := by
  rfl

/-- **Lemma 1 (Even vs. odd clusters)** (`\label{lemma:erasure_decoding_parity_condition}`,
`main.tex:337-342`): Let `ε` be a connected subset of edges and let `σ` be a set of syndrome
vertices included in `ε` (i.e., `σ ⊆ G.erasureVertices ε`). There exists a `Z`-error `err ⊆ ε`
of syndrome `σ` if and only if the cardinality of `σ` is even. -/
theorem exists_error_subset_syndrome_iff_even_card [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] {G : GraphCSSCode V E F} {ε : Finset E} {σ : Finset V}
    (hconn : G.IsConnectedEdges ε) (hσ : σ ⊆ G.erasureVertices ε) :
    (∃ err ⊆ ε, G.syndromeSet err = σ) ↔ Even σ.card := by
  constructor
  · rintro ⟨err, _, rfl⟩
    exact G.even_card_syndromeSet err
  · intro heven
    have hall : G.AllClustersEven ε σ := by
      intro v
      by_cases hv : v ∈ G.erasureVertices ε
      · have hinter : σ ∩ G.clusterOf ε v = σ := by
          ext w
          simp only [Finset.mem_inter, and_iff_left_iff_imp]
          intro hw
          exact (mem_clusterOf_iff G ε v w).mpr (hconn v hv w (hσ hw))
        rw [hinter]
        exact heven
      · have hinter : σ ∩ G.clusterOf ε v = ∅ := by
          ext w
          simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
          intro hw hcl
          obtain ⟨p⟩ := ((mem_clusterOf_iff G ε v w).mp hcl)
          cases p with
          | nil => exact hv (hσ hw)
          | cons hadj _ =>
            obtain ⟨e, he, hend⟩ := (G.erasureGraph_adj ε).mp hadj
            exact hv ((mem_erasureVertices_iff G ε v).mpr ⟨e, he, hend ▸ Sym2.mem_mk_left _ _⟩)
        rw [hinter, Finset.card_empty]
        exact ⟨0, rfl⟩
    exact ⟨G.peelingDecoder ε σ, peelingDecoder_subset hall, peelingDecoder_syndrome hall⟩

/-- General multi-component version of Lemma 1 (covering isolated syndrome vertices as well as
connected edge clusters, `main.tex:346-352`): there exists a `Z`-error `err ⊆ ε` of syndrome `σ`
if and only if every connected component of `(V, ε)` contains an even number of vertices of `σ`. -/
theorem exists_error_subset_syndrome_iff_allClustersEven [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (G : GraphCSSCode V E F) (ε : Finset E) (σ : Finset V) :
    (∃ err ⊆ ε, G.syndromeSet err = σ) ↔ G.AllClustersEven ε σ :=
  ⟨fun ⟨_, herr, hsyn⟩ => hsyn ▸ allClustersEven_of_subset herr,
    fun hall => ⟨G.peelingDecoder ε σ, peelingDecoder_subset hall, peelingDecoder_syndrome hall⟩⟩

end GraphCSSCode

end Papers.arxiv_1709_06218
