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

public import PaperLib.Combinatorics.GraphMinor.Treewidth

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.Linarith
import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Adjacent-Step Nice Tree Decompositions, Leaf Pruning, and Lemma `lem:path`

This module formalizes the tree-decomposition preliminaries and Lemma `lem:path` of Section 4.2 of
Borradaile and Shirley (`arXiv:1706.01508`, `main.tex:287-309`) unconditionally under standard
Lean axioms:

1. **Adjacent-step nice tree decompositions** (`IsAdjacentStepNice`,
   `exists_isAdjacentStepNice_of_hasTreewidthLe`): every graph with `HasTreewidthLe w` admits a
   finite tree decomposition `(T, X)` of width `≤ w` in which adjacent bags coincide or differ by
   a single vertex (`main.tex:288`).
2. **Leaf pruning (Assumption A2)** (`LeafStrictSuperset`, `exists_nice_leafStrictSuperset`):
   repeatedly removing leaf bags `X_i ⊆ X_j` preserves width `≤ w` and `IsAdjacentStepNice`.
3. **Leaf exclusivity & Lemma `lem:path`** (`leaf_exclusive_vertex`, `lem_path`,
   `main.tex:301-304`): under `IsAdjacentStepNice`, A2, and A3 (`2 ≤ |I|`), either `T` is
   isomorphic to `pathGraph |I|` or there is a leaf bag `X_i` whose exclusive vertex `v ∈ X_i \ X_j`
   is a non-terminal.

## Main definitions

* `Papers.arxiv_1706_01508.IsAdjacentStepNice`.
* `Papers.arxiv_1706_01508.LeafStrictSuperset`.

## Main results

* `Papers.arxiv_1706_01508.exists_isAdjacentStepNice_of_hasTreewidthLe`.
* `Papers.arxiv_1706_01508.exists_nice_leafStrictSuperset`.
* `Papers.arxiv_1706_01508.leaf_exclusive_vertex`.
* `Papers.arxiv_1706_01508.lem_path`.
-/

public section

namespace Papers.arxiv_1706_01508

/-! ### Adjacent-Step Nice Tree Decompositions (`main.tex:288`) -/

/-- A tree decomposition `(T, X)` of `G` of width at most `w` is *adjacent-step nice*
(`main.tex:288`) if every pair of adjacent bags either coincides or differs by a single vertex. -/
def IsAdjacentStepNice {V I : Type*} (G : SimpleGraph V) (T : SimpleGraph I) (X : I → Set V)
    (w : ℕ) : Prop :=
  G.IsTreeDecompositionOfWidthLe T X w ∧
    ∀ ⦃i j : I⦄, T.Adj i j →
      X i = X j ∨ (∃ v : V, v ∉ X j ∧ X i = insert v (X j)) ∨
        (∃ v : V, v ∉ X i ∧ X j = insert v (X i))

/-- Equivalence characterizing `IsAdjacentStepNice`. -/
theorem isAdjacentStepNice_iff {V I : Type*} {G : SimpleGraph V} {T : SimpleGraph I}
    {X : I → Set V} {w : ℕ} :
    IsAdjacentStepNice G T X w ↔
      G.IsTreeDecompositionOfWidthLe T X w ∧
        ∀ ⦃i j : I⦄, T.Adj i j →
          X i = X j ∨ (∃ v : V, v ∉ X j ∧ X i = insert v (X j)) ∨
            (∃ v : V, v ∉ X i ∧ X j = insert v (X i)) := by
  rfl

/-- Assumption A2 (`main.tex:293`): every leaf bag `X_i` with unique neighbor `j` satisfies
`¬ (X i ⊆ X j)` (under `IsAdjacentStepNice`, equivalently `X_i ⊃neq X_j`). -/
def LeafStrictSuperset {V I : Type*} (T : SimpleGraph I) (X : I → Set V) : Prop :=
  ∀ ⦃i j : I⦄, T.Adj i j → (∀ k : I, T.Adj i k → k = j) → ¬ (X i ⊆ X j)

/-- Equivalence characterizing `LeafStrictSuperset`. -/
theorem leafStrictSuperset_iff {V I : Type*} {T : SimpleGraph I} {X : I → Set V} :
    LeafStrictSuperset T X ↔
      ∀ ⦃i j : I⦄, T.Adj i j → (∀ k : I, T.Adj i k → k = j) → ¬ (X i ⊆ X j) := by
  rfl

/-- Subdividing an edge `{a, b}` of `T` by inserting a new vertex `none` adjacent only to
`some a` and `some b`. -/
private def subdivideEdge {I : Type*} (T : SimpleGraph I) (a b : I) :
    SimpleGraph (Option I) where
  Adj x y := match x, y with
    | some i, some j => T.Adj i j ∧ s(i, j) ≠ s(a, b)
    | none, some j => j = a ∨ j = b
    | some i, none => i = a ∨ i = b
    | none, none => False
  symm := ⟨fun x y h ↦ by
    cases x <;> cases y
    · exact h
    · exact h
    · exact h
    · exact ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
  loopless := ⟨fun x h ↦ by
    cases x
    · exact h
    · exact T.loopless.irrefl _ h.1⟩

/-- Helper: mapping a walk of `(subdivideEdge T a b).deleteEdges {s(some u, some v)}` under
`Option.getD · a` yields reachability in `T.deleteEdges {s(u, v)}`. -/
private theorem reachable_contract_subdivide {I : Type*} {T : SimpleGraph I} {a b u v : I}
    (hab : T.Adj a b) (hne : s(a, b) ≠ s(u, v)) :
    ∀ {x y : Option I},
      ((subdivideEdge T a b).deleteEdges {s(some u, some v)}).Reachable x y →
        (T.deleteEdges {s(u, v)}).Reachable (x.getD a) (y.getD a) := by
  intro x y hreach
  obtain ⟨w⟩ := hreach
  induction w with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons p q r hpq _ ih =>
    have hstep : (T.deleteEdges {s(u, v)}).Reachable (p.getD a) (q.getD a) := by
      rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at hpq
      obtain ⟨hadj, hne_e⟩ := hpq
      cases p with
      | none =>
        cases q with
        | none => exact hadj.elim
        | some j =>
          rcases hadj with hj | hj
          · rw [hj]; exact SimpleGraph.Reachable.refl a
          · rw [hj]
            exact SimpleGraph.Adj.reachable
              (SimpleGraph.deleteEdges_adj.mpr ⟨hab, by simpa only [Set.mem_singleton_iff]⟩)
      | some i =>
        cases q with
        | none =>
          rcases hadj with hi | hi
          · rw [hi]; exact SimpleGraph.Reachable.refl a
          · rw [hi]
            exact SimpleGraph.Adj.reachable
              (SimpleGraph.deleteEdges_adj.mpr
                ⟨hab.symm, by simpa only [Set.mem_singleton_iff, Sym2.eq_swap]⟩)
        | some j =>
          have hij_ne : s(i, j) ≠ s(u, v) := by
            intro h
            apply hne_e
            rw [Sym2.eq_iff] at h ⊢
            rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl ⟨congrArg some h1, congrArg some h2⟩
            · exact Or.inr ⟨congrArg some h1, congrArg some h2⟩
          exact SimpleGraph.Adj.reachable
            (SimpleGraph.deleteEdges_adj.mpr ⟨hadj.1, by simpa only [Set.mem_singleton_iff]⟩)
    exact hstep.trans ih

/-- Helper: a walk in `subdivideEdge T a b` avoiding `none` lifts to `T.deleteEdges {s(a, b)}`. -/
private theorem reachable_of_subdivide_avoid_none {I : Type*} {T : SimpleGraph I} {a b : I} :
    ∀ {x y : Option I} (w : (subdivideEdge T a b).Walk x y),
      none ∉ w.support →
      ∀ {i j : I}, x = some i → y = some j →
        (T.deleteEdges {s(a, b)}).Reachable i j := by
  intro x y w
  induction w with
  | nil =>
    intro _ i j hi hj
    have hij : i = j := Option.some.inj (hi.symm.trans hj)
    subst hij
    exact SimpleGraph.Reachable.refl i
  | @cons p q r hpq tail ih =>
    intro hnot i j hp hr
    subst hp
    cases q with
    | none =>
      exact (hnot (by
        rw [SimpleGraph.Walk.support_cons]
        exact List.mem_cons_of_mem _ tail.start_mem_support)).elim
    | some k =>
      have htail : none ∉ tail.support := fun h ↦ hnot (by
        rw [SimpleGraph.Walk.support_cons]
        exact List.mem_cons_of_mem _ h)
      have hik : (T.deleteEdges {s(a, b)}).Adj i k :=
        SimpleGraph.deleteEdges_adj.mpr ⟨hpq.1, by simpa only [Set.mem_singleton_iff] using hpq.2⟩
      exact (SimpleGraph.Adj.reachable hik).trans (ih htail rfl hr)

/-- Subdividing an edge of a tree produces a tree. -/
private theorem isTree_subdivideEdge {I : Type*} {T : SimpleGraph I} (hT : T.IsTree)
    {a b : I} (hab : T.Adj a b) : (subdivideEdge T a b).IsTree := by
  have hTconn : T.Connected := hT.1
  have hTacyc : T.IsAcyclic := hT.2
  have hlift : ∀ {i j : I}, (subdivideEdge T a b).Reachable (some i) (some j) := by
    intro i j
    obtain ⟨p⟩ := hTconn.preconnected i j
    induction p with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons x y z hxy r ih =>
      by_cases he : s(x, y) = s(a, b)
      · rw [Sym2.eq_iff] at he
        rcases he with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · have h1 : (subdivideEdge T a b).Adj (some x) none := Or.inl hx
          have h2 : (subdivideEdge T a b).Adj none (some y) := Or.inr hy
          exact ((SimpleGraph.Adj.reachable h1).trans (SimpleGraph.Adj.reachable h2)).trans ih
        · have h1 : (subdivideEdge T a b).Adj (some x) none := Or.inr hx
          have h2 : (subdivideEdge T a b).Adj none (some y) := Or.inl hy
          exact ((SimpleGraph.Adj.reachable h1).trans (SimpleGraph.Adj.reachable h2)).trans ih
      · have h1 : (subdivideEdge T a b).Adj (some x) (some y) := ⟨hxy, he⟩
        exact (SimpleGraph.Adj.reachable h1).trans ih
  have hconn : (subdivideEdge T a b).Connected := by
    have : Nonempty (Option I) := ⟨none⟩
    refine SimpleGraph.Connected.mk fun x y ↦ ?_
    have hna : (subdivideEdge T a b).Reachable none (some a) :=
      SimpleGraph.Adj.reachable (Or.inl rfl)
    cases x with
    | none =>
      cases y with
      | none => exact SimpleGraph.Reachable.refl none
      | some j => exact hna.trans hlift
    | some i =>
      cases y with
      | none => exact hlift.trans hna.symm
      | some j => exact hlift
  have hnone_bridge : ∀ {j : I}, (subdivideEdge T a b).Adj none (some j) →
      ¬ ((subdivideEdge T a b).deleteEdges {s(none, some j)}).Reachable none (some j) := by
    intro j hj hreach
    obtain ⟨p, hp⟩ := hreach.exists_isPath
    cases p with
    | @cons _ z _ hnz q =>
      have hnz_adj : (subdivideEdge T a b).Adj none z ∧ s(none, z) ≠ s(none, some j) := by
        simpa only [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] using hnz
      have hnot_none : none ∉ q.support := by
        have hnd := hp.support_nodup
        rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
        exact hnd.1
      let hq_T' : (subdivideEdge T a b).Walk z (some j) :=
        q.mapLe (SimpleGraph.deleteEdges_le _)
      have hnot_none' : none ∉ hq_T'.support := by
        simpa only [hq_T', SimpleGraph.Walk.mapLe, SimpleGraph.Walk.support_map, List.mem_map,
          SimpleGraph.Hom.ofLE_apply, exists_eq_right] using hnot_none
      cases z with
      | none => exact hnz_adj.1
      | some k =>
        have hkj_ne : k ≠ j := fun h ↦ hnz_adj.2 (by rw [h])
        have hdel := reachable_of_subdivide_avoid_none hq_T' hnot_none' rfl rfl
        have hbr : ¬ (T.deleteEdges {s(a, b)}).Reachable a b :=
          SimpleGraph.isBridge_iff.mp
            (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hTacyc hab)
        rcases hj with hj' | hj'
        · rcases hnz_adj.1 with hk' | hk'
          · exact hkj_ne (hk'.trans hj'.symm)
          · subst hj'; subst hk'; exact hbr hdel.symm
        · rcases hnz_adj.1 with hk' | hk'
          · subst hj'; subst hk'; exact hbr hdel
          · exact hkj_ne (hk'.trans hj'.symm)
  have hacyc : (subdivideEdge T a b).IsAcyclic := by
    rw [SimpleGraph.isAcyclic_iff_forall_adj_isBridge]
    intro x y hxy
    rw [SimpleGraph.isBridge_iff]
    cases x with
    | none =>
      cases y with
      | none => exact hxy.elim
      | some j => exact hnone_bridge hxy
    | some i =>
      cases y with
      | none =>
        intro hreach
        refine hnone_bridge hxy ?_
        rw [Sym2.eq_swap]; exact hreach.symm
      | some j =>
        intro hreach
        have hdel := reachable_contract_subdivide hab hxy.2.symm hreach
        have hbr : ¬ (T.deleteEdges {s(i, j)}).Reachable i j :=
          SimpleGraph.isBridge_iff.mp
            (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hTacyc hxy.1)
        exact hbr hdel
  exact ⟨hconn, hacyc⟩

/-- Symmetric difference cardinality of two sets. -/
private noncomputable def symmDiffNcard {V : Type*} (A B : Set V) : ℕ :=
  ((A \ B) ∪ (B \ A)).ncard

/-- If `symmDiffNcard A B ≤ 1`, then `A` and `B` coincide or differ by a single vertex. -/
private theorem eq_or_insert_of_symmDiffNcard_le_one {V : Type*} {A B : Set V}
    (hA : A.Finite) (hB : B.Finite) (h : symmDiffNcard A B ≤ 1) :
    A = B ∨ (∃ v : V, v ∉ B ∧ A = insert v B) ∨ (∃ v : V, v ∉ A ∧ B = insert v A) := by
  have hfin : ((A \ B) ∪ (B \ A)).Finite := hA.sdiff.union hB.sdiff
  by_cases h0 : symmDiffNcard A B = 0
  · left
    have hempty : (A \ B) ∪ (B \ A) = ∅ := (Set.ncard_eq_zero hfin).mp h0
    ext x
    constructor
    · intro hx
      by_contra hxB
      have : x ∈ (A \ B) ∪ (B \ A) := Or.inl ⟨hx, hxB⟩
      rw [hempty] at this; exact this
    · intro hx
      by_contra hxA
      have : x ∈ (A \ B) ∪ (B \ A) := Or.inr ⟨hx, hxA⟩
      rw [hempty] at this; exact this
  · right
    have h1 : ((A \ B) ∪ (B \ A)).ncard = 1 := by unfold symmDiffNcard at h h0; omega
    obtain ⟨v, hv⟩ := Set.ncard_eq_one.mp h1
    have hv_mem : v ∈ (A \ B) ∪ (B \ A) := by rw [hv]; exact Set.mem_singleton v
    rcases hv_mem with ⟨hvA, hvB⟩ | ⟨hvB, hvA⟩
    · left
      refine ⟨v, hvB, ?_⟩
      ext x
      simp only [Set.mem_insert_iff]
      constructor
      · intro hxA
        by_cases hxB : x ∈ B
        · exact Or.inr hxB
        · have hx_mem : x ∈ ({v} : Set V) := hv ▸ Or.inl ⟨hxA, hxB⟩
          exact Or.inl (Set.mem_singleton_iff.mp hx_mem)
      · rintro (rfl | hxB)
        · exact hvA
        · by_contra hxA
          have hx_mem : x ∈ ({v} : Set V) := hv ▸ Or.inr ⟨hxB, hxA⟩
          have hxv : x = v := Set.mem_singleton_iff.mp hx_mem
          exact hxA (hxv ▸ hvA)
    · right
      refine ⟨v, hvA, ?_⟩
      ext x
      simp only [Set.mem_insert_iff]
      constructor
      · intro hxB
        by_cases hxA : x ∈ A
        · exact Or.inr hxA
        · have hx_mem : x ∈ ({v} : Set V) := hv ▸ Or.inr ⟨hxB, hxA⟩
          exact Or.inl (Set.mem_singleton_iff.mp hx_mem)
      · rintro (rfl | hxA)
        · exact hvB
        · by_contra hxB
          have hx_mem : x ∈ ({v} : Set V) := hv ▸ Or.inl ⟨hxA, hxB⟩
          have hxv : x = v := Set.mem_singleton_iff.mp hx_mem
          exact hxB (hxv ▸ hvB)

/-- Total adjacent-bag excess `∑_{i ∼ j} (symmDiffNcard (X i) (X j) - 1)` of a finite tree
decomposition. -/
private noncomputable def bagStepBadness {V I : Type*} [Fintype I]
    (T : SimpleGraph I) (X : I → Set V) : ℕ := by
  classical
  exact ∑ i : I, ∑ j : I, if T.Adj i j then symmDiffNcard (X i) (X j) - 1 else 0

/-- One subdivision step along a bad edge `{a, b}` strictly reduces `bagStepBadness` while
preserving `G.IsTreeDecompositionOfWidthLe _ _ w`. -/
private theorem subdivide_step_reduces_badness {V I : Type*} [Fintype I]
    {G : SimpleGraph V} {T : SimpleGraph I} {X : I → Set V} {w : ℕ}
    (hTD : G.IsTreeDecompositionOfWidthLe T X w)
    {a b : I} (hab : T.Adj a b) {v : V} (hvA : v ∈ X a) (hvB : v ∉ X b)
    (hge : 2 ≤ symmDiffNcard (X a) (X b)) :
    let T' := subdivideEdge T a b
    let X' : Option I → Set V := fun o ↦ match o with
      | some i => X i
      | none => X a \ {v}
    G.IsTreeDecompositionOfWidthLe T' X' w ∧
      bagStepBadness T' X' < bagStepBadness T X := by
  classical
  intro T' X'
  obtain ⟨hdec, hW⟩ := hTD
  have hT : T.IsTree := hdec.isTree
  have hT' : T'.IsTree := isTree_subdivideEdge hT hab
  have hTD' : G.IsTreeDecompositionOfWidthLe T' X' w := by
    refine ⟨?_, ?_⟩
    · rw [SimpleGraph.isTreeDecomposition_iff]
      refine ⟨hT', ?_, ?_, ?_⟩
      · ext x
        simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        obtain ⟨i, hi⟩ := hdec.exists_mem_of_vertex x
        exact ⟨some i, hi⟩
      · intro x y hxy
        obtain ⟨i, hx, hy⟩ := hdec.exists_bag_of_adj hxy
        exact ⟨some i, hx, hy⟩
      · intro x
        by_cases hxa : x ∈ X a ∧ x ≠ v
        · have hx_none : x ∈ X' none := ⟨hxa.1, hxa.2⟩
          have hlift_walk : ∀ {p q : {t : I | x ∈ X t}},
              (T.induce {t : I | x ∈ X t}).Walk p q →
              (T'.induce {t : Option I | x ∈ X' t}).Reachable ⟨some p.1, p.2⟩ ⟨some q.1, q.2⟩ := by
            intro p q w'
            induction w' with
            | nil => exact SimpleGraph.Reachable.refl _
            | @cons p₁ p₂ p₃ h12 r ih =>
              by_cases he : s(p₁.1, p₂.1) = s(a, b)
              · rw [Sym2.eq_iff] at he
                rcases he with ⟨ha1, hb2⟩ | ⟨hb1, ha2⟩
                · have hs1 : (T'.induce {t : Option I | x ∈ X' t}).Adj
                      ⟨some p₁.1, p₁.2⟩ ⟨none, hx_none⟩ := Or.inl ha1
                  have hs2 : (T'.induce {t : Option I | x ∈ X' t}).Adj
                      ⟨none, hx_none⟩ ⟨some p₂.1, p₂.2⟩ := Or.inr hb2
                  exact ((SimpleGraph.Adj.reachable hs1).trans
                    (SimpleGraph.Adj.reachable hs2)).trans ih
                · have hs1 : (T'.induce {t : Option I | x ∈ X' t}).Adj
                      ⟨some p₁.1, p₁.2⟩ ⟨none, hx_none⟩ := Or.inr hb1
                  have hs2 : (T'.induce {t : Option I | x ∈ X' t}).Adj
                      ⟨none, hx_none⟩ ⟨some p₂.1, p₂.2⟩ := Or.inl ha2
                  exact ((SimpleGraph.Adj.reachable hs1).trans
                    (SimpleGraph.Adj.reachable hs2)).trans ih
              · have hs : (T'.induce {t : Option I | x ∈ X' t}).Adj
                    ⟨some p₁.1, p₁.2⟩ ⟨some p₂.1, p₂.2⟩ := ⟨h12, he⟩
                exact (SimpleGraph.Adj.reachable hs).trans ih
          have hlift_fib : ∀ {i j : I} (hi : x ∈ X i) (hj : x ∈ X j),
              (T'.induce {t : Option I | x ∈ X' t}).Reachable ⟨some i, hi⟩ ⟨some j, hj⟩ := by
            intro i j hi hj
            obtain ⟨q⟩ := hdec.preconnected_fiber x ⟨i, hi⟩ ⟨j, hj⟩
            exact hlift_walk q
          have hna : (T'.induce {t : Option I | x ∈ X' t}).Reachable
              ⟨none, hx_none⟩ ⟨some a, hxa.1⟩ :=
            SimpleGraph.Adj.reachable (Or.inl rfl)
          rintro ⟨o₁, ho₁⟩ ⟨o₂, ho₂⟩
          cases o₁ with
          | none =>
            cases o₂ with
            | none => exact SimpleGraph.Reachable.refl _
            | some j => exact hna.trans (hlift_fib hxa.1 ho₂)
          | some i =>
            cases o₂ with
            | none => exact (hlift_fib ho₁ hxa.1).trans hna.symm
            | some j => exact hlift_fib ho₁ ho₂
        · have hx_not_none : x ∉ X' none := fun ⟨h1, h2⟩ ↦ hxa ⟨h1, h2⟩
          have hx_not_ab : ¬ (x ∈ X a ∧ x ∈ X b) := by
            rintro ⟨h1, h2⟩
            by_cases hxv : x = v
            · exact hvB (hxv ▸ h2)
            · exact hxa ⟨h1, hxv⟩
          have hlift_walk : ∀ {p q : {t : I | x ∈ X t}},
              (T.induce {t : I | x ∈ X t}).Walk p q →
              (T'.induce {t : Option I | x ∈ X' t}).Reachable ⟨some p.1, p.2⟩ ⟨some q.1, q.2⟩ := by
            intro p q w'
            induction w' with
            | nil => exact SimpleGraph.Reachable.refl _
            | @cons p₁ p₂ p₃ h12 r ih =>
              have hne : s(p₁.1, p₂.1) ≠ s(a, b) := by
                intro he
                rw [Sym2.eq_iff] at he
                rcases he with ⟨ha1, hb2⟩ | ⟨hb1, ha2⟩
                · exact hx_not_ab ⟨ha1 ▸ p₁.2, hb2 ▸ p₂.2⟩
                · exact hx_not_ab ⟨ha2 ▸ p₂.2, hb1 ▸ p₁.2⟩
              have hs : (T'.induce {t : Option I | x ∈ X' t}).Adj
                  ⟨some p₁.1, p₁.2⟩ ⟨some p₂.1, p₂.2⟩ := ⟨h12, hne⟩
              exact (SimpleGraph.Adj.reachable hs).trans ih
          rintro ⟨o₁, ho₁⟩ ⟨o₂, ho₂⟩
          cases o₁ with
          | none => exact (hx_not_none ho₁).elim
          | some i =>
            cases o₂ with
            | none => exact (hx_not_none ho₂).elim
            | some j =>
              obtain ⟨q⟩ := hdec.preconnected_fiber x ⟨i, ho₁⟩ ⟨j, ho₂⟩
              exact hlift_walk q
    · intro o
      cases o with
      | some i => exact hW i
      | none =>
        refine ⟨(hW a).1.sdiff, ?_⟩
        exact (Set.ncard_le_ncard Set.sdiff_subset (hW a).1).trans (hW a).2
  refine ⟨hTD', ?_⟩
  have hsd_na : symmDiffNcard (X' none) (X a) = 1 := by
    unfold symmDiffNcard
    have heq : ((X a \ {v}) \ X a) ∪ (X a \ (X a \ {v})) = {v} := by
      ext x
      rcases eq_or_ne x v with rfl | hne
      · simp [hvA]
      · simp [hne]
    rw [heq, Set.ncard_singleton]
  have hsd_an : symmDiffNcard (X a) (X' none) = 1 := by
    unfold symmDiffNcard; rw [Set.union_comm]; exact hsd_na
  have hsd_nb : symmDiffNcard (X' none) (X b) + 1 = symmDiffNcard (X a) (X b) := by
    unfold symmDiffNcard
    have heq : insert v (((X a \ {v}) \ X b) ∪ (X b \ (X a \ {v}))) =
        (X a \ X b) ∪ (X b \ X a) := by
      ext x
      rcases eq_or_ne x v with rfl | hne
      · simp [hvA, hvB]
      · simp [hne]
    have hv_not : v ∉ ((X a \ {v}) \ X b) ∪ (X b \ (X a \ {v})) := by
      simp [hvB]
    have hfin_nb : (((X a \ {v}) \ X b) ∪ (X b \ (X a \ {v}))).Finite :=
      ((hW a).1.sdiff.sdiff).union (hW b).1.sdiff
    rw [← heq, Set.ncard_insert_of_notMem hv_not hfin_nb]
  have hsd_bn : symmDiffNcard (X b) (X' none) + 1 = symmDiffNcard (X a) (X b) := by
    unfold symmDiffNcard at hsd_nb ⊢; rw [Set.union_comm]; exact hsd_nb
  have hsd_ba : symmDiffNcard (X b) (X a) = symmDiffNcard (X a) (X b) := by
    unfold symmDiffNcard; rw [Set.union_comm]
  let f : Option I → Option I → ℕ :=
    fun x y ↦ if T'.Adj x y then symmDiffNcard (X' x) (X' y) - 1 else 0
  let g : I → I → ℕ :=
    fun i j ↦ if T.Adj i j then symmDiffNcard (X i) (X j) - 1 else 0
  have hT'_sum : bagStepBadness T' X' =
      (∑ j : I, f none (some j)) + (∑ i : I, f (some i) none) +
        ∑ i : I, ∑ j : I, f (some i) (some j) := by
    change ∑ x : Option I, ∑ y : Option I, f x y = _
    rw [Fintype.sum_option]
    have hnone_none : f none none = 0 := by simp [f, T', subdivideEdge]
    rw [Fintype.sum_option, hnone_none, zero_add]
    have hinner : ∑ i : I, ∑ y : Option I, f (some i) y =
        (∑ i : I, f (some i) none) + ∑ i : I, ∑ j : I, f (some i) (some j) := by
      simp only [Fintype.sum_option, Finset.sum_add_distrib]
    rw [hinner, add_assoc]
  have hrow_none : ∑ j : I, f none (some j) = symmDiffNcard (X' none) (X b) - 1 := by
    rw [Finset.sum_eq_single b]
    · simp only [f, T', X', subdivideEdge, or_true, ↓reduceIte]
    · intro j _ hjb
      by_cases hja : j = a
      · subst hja
        simp only [f, T', X', subdivideEdge, true_or, ↓reduceIte]
        rw [hsd_na]; rfl
      · have hnot : ¬ T'.Adj none (some j) := by
          simp only [T', subdivideEdge, not_or]; exact ⟨hja, hjb⟩
        simp only [f, hnot, ↓reduceIte]
    · intro hb; exact (hb (Finset.mem_univ b)).elim
  have hcol_none : ∑ i : I, f (some i) none = symmDiffNcard (X b) (X' none) - 1 := by
    rw [Finset.sum_eq_single b]
    · simp only [f, T', X', subdivideEdge, or_true, ↓reduceIte]
    · intro i _ hib
      by_cases hia : i = a
      · subst hia
        simp only [f, T', X', subdivideEdge, true_or, ↓reduceIte]
        rw [hsd_an]; rfl
      · have hnot : ¬ T'.Adj (some i) none := by
          simp only [T', subdivideEdge, not_or]; exact ⟨hia, hib⟩
        simp only [f, hnot, ↓reduceIte]
    · intro hb; exact (hb (Finset.mem_univ b)).elim
  have hab_ne : a ≠ b := hab.ne
  have hsome_sum : (∑ i : I, ∑ j : I, f (some i) (some j)) +
      (g a b + g b a) = ∑ i : I, ∑ j : I, g i j := by
    have hdiff : ∀ i j : I,
        f (some i) (some j) + (if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then g i j else 0) =
          g i j := by
      intro i j
      by_cases he : (i = a ∧ j = b) ∨ (i = b ∧ j = a)
      · have hs : s(i, j) = s(a, b) := Sym2.eq_iff.mpr he
        have hnot : ¬ T'.Adj (some i) (some j) := fun h ↦ h.2 hs
        simp only [f, hnot, ↓reduceIte, he, zero_add]
      · have hs : s(i, j) ≠ s(a, b) := fun h ↦ he (Sym2.eq_iff.mp h)
        have hiff : T'.Adj (some i) (some j) ↔ T.Adj i j :=
          ⟨fun h ↦ h.1, fun h ↦ ⟨h, hs⟩⟩
        simp only [f, g, hiff, he, ↓reduceIte, add_zero, X']
    have htot : (∑ i : I, ∑ j : I, f (some i) (some j)) +
        ∑ i : I, ∑ j : I, (if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then g i j else 0) =
        ∑ i : I, ∑ j : I, g i j := by
      simp only [← Finset.sum_add_distrib, hdiff]
    have hextra : ∑ i : I, ∑ j : I, (if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then g i j else 0) =
        g a b + g b a := by
      rw [Finset.sum_eq_add a b hab_ne]
      · congr 1
        · rw [Finset.sum_eq_single b]
          · simp only [true_and, true_or, ↓reduceIte]
          · intro j _ hjb
            simp only [hjb, and_false, false_or, hab_ne, false_and, ↓reduceIte]
          · intro hb; exact (hb (Finset.mem_univ b)).elim
        · rw [Finset.sum_eq_single a]
          · simp only [true_and, or_true, ↓reduceIte]
          · intro j _ hja
            simp only [hab_ne.symm, false_and, hja, and_false, or_self, ↓reduceIte]
          · intro ha; exact (ha (Finset.mem_univ a)).elim
      · intro i _ ⟨hia, hib⟩
        exact Finset.sum_eq_zero fun j _ ↦ by
          simp only [hia, hib, false_and, or_self, ↓reduceIte]
      · intro ha; exact (ha (Finset.mem_univ a)).elim
      · intro hb; exact (hb (Finset.mem_univ b)).elim
    rwa [hextra] at htot
  have hgab : g a b = symmDiffNcard (X a) (X b) - 1 := by simp [g, hab]
  have hgba : g b a = symmDiffNcard (X a) (X b) - 1 := by simp [g, hab.symm, hsd_ba]
  have hT_eq : bagStepBadness T X = ∑ i : I, ∑ j : I, g i j := rfl
  rw [hT'_sum, hrow_none, hcol_none, hT_eq, ← hsome_sum, hgab, hgba]
  omega

/-- Every finite graph of treewidth at most `w` admits an adjacent-step nice tree decomposition of
width at most `w` (`main.tex:288`). -/
theorem exists_isAdjacentStepNice_of_hasTreewidthLe {V : Type*} {G : SimpleGraph V} {w : ℕ}
    (hw : G.HasTreewidthLe w) :
    ∃ (m : ℕ) (T : SimpleGraph (Fin m)) (X : Fin m → Set V), IsAdjacentStepNice G T X w := by
  have haux : ∀ (B : ℕ) {I : Type} [Fintype I] (T : SimpleGraph I) (X : I → Set V),
      G.IsTreeDecompositionOfWidthLe T X w → bagStepBadness T X ≤ B →
      ∃ (m : ℕ) (T' : SimpleGraph (Fin m)) (X' : Fin m → Set V), IsAdjacentStepNice G T' X' w := by
    intro B
    induction B using Nat.strong_induction_on with
    | _ B ih =>
      intro I _ T X hTD hB
      by_cases hbad : ∃ i j : I, T.Adj i j ∧ 2 ≤ symmDiffNcard (X i) (X j)
      · obtain ⟨i, j, hij, hge⟩ := hbad
        have hne : ((X i \ X j) ∪ (X j \ X i)).Nonempty := by
          by_contra hempty
          rw [Set.not_nonempty_iff_eq_empty] at hempty
          have : symmDiffNcard (X i) (X j) = 0 := by
            unfold symmDiffNcard; rw [hempty, Set.ncard_empty]
          omega
        obtain ⟨v, hv⟩ := hne
        rcases hv with ⟨hvi, hvj⟩ | ⟨hvj, hvi⟩
        · obtain ⟨hTD', hlt⟩ := subdivide_step_reduces_badness hTD hij hvi hvj hge
          exact ih _ (lt_of_lt_of_le hlt hB) _ _ hTD' le_rfl
        · have hge' : 2 ≤ symmDiffNcard (X j) (X i) := by
            unfold symmDiffNcard at hge ⊢; rwa [Set.union_comm]
          obtain ⟨hTD', hlt⟩ := subdivide_step_reduces_badness hTD hij.symm hvj hvi hge'
          exact ih _ (lt_of_lt_of_le hlt hB) _ _ hTD' le_rfl
      · push Not at hbad
        let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
        let T' : SimpleGraph (Fin (Fintype.card I)) := T.comap e
        let iso : T' ≃g T :=
          { toEquiv := e
            map_rel_iff' := Iff.rfl }
        refine ⟨Fintype.card I, T', X ∘ e, ⟨hTD.1.comap_treeIso iso, fun t ↦ hTD.2 (e t)⟩, ?_⟩
        intro a b hab
        have hle : symmDiffNcard (X (e a)) (X (e b)) ≤ 1 := by
          have := hbad (e a) (e b) hab
          omega
        exact eq_or_insert_of_symmDiffNcard_le_one (hTD.2 (e a)).1 (hTD.2 (e b)).1 hle
  obtain ⟨m, T, X, hTD⟩ := SimpleGraph.hasTreewidthLe_iff.mp hw
  exact haux (bagStepBadness T X) T X hTD le_rfl

/-! ### Leaf Pruning (Assumption A2) -/

/-- Deleting a leaf `i` (with unique neighbor `j`) from a tree `T` produces a tree on
`{t : I // t ≠ i}`. -/
private theorem isTree_induce_ne_leaf {I : Type*} {T : SimpleGraph I} (hT : T.IsTree)
    {i j : I} (hij : T.Adj i j) (huniq : ∀ k : I, T.Adj i k → k = j) :
    (T.induce {t : I | t ≠ i}).IsTree := by
  classical
  have hTconn : T.Connected := hT.1
  have hTacyc : T.IsAcyclic := hT.2
  have hji : j ≠ i := hij.ne'
  have hnot_mem : ∀ {u v : I} (hu : u ≠ i) (hv : v ≠ i) (p : T.Walk u v),
      p.IsPath → i ∉ p.support := by
    intro u v hu hv p hp hi
    have hspec : (p.takeUntil i hi).append (p.dropUntil i hi) = p :=
      SimpleGraph.Walk.take_spec p hi
    cases h1 : p.takeUntil i hi with
    | nil => exact hu rfl
    | @cons _ _ _ _ r1 =>
      have hlen1 : 1 ≤ (p.takeUntil i hi).length := by rw [h1]; simp
      cases h2 : p.dropUntil i hi with
      | nil => exact hv rfl
      | @cons _ w₂ _ hiw₂ r2 =>
        have hw₂ : w₂ = j := huniq w₂ hiw₂
        let rev1 := (p.takeUntil i hi).reverse
        have hrev_len : 1 ≤ rev1.length := by
          dsimp only [rev1]; rw [SimpleGraph.Walk.length_reverse]; exact hlen1
        cases hrev : rev1 with
        | nil => simp [hrev] at hrev_len
        | @cons _ w₁ _ hiw₁ r1' =>
          have hw₁ : w₁ = j := huniq w₁ hiw₁
          have hw₁_mem : w₁ ∈ (p.takeUntil i hi).support.dropLast := by
            have hrev_supp : (p.takeUntil i hi).support.reverse = rev1.support :=
              (SimpleGraph.Walk.support_reverse _).symm
            rw [hrev, SimpleGraph.Walk.support_cons] at hrev_supp
            have hmem_tail : w₁ ∈ (p.takeUntil i hi).support.reverse.tail := by
              rw [hrev_supp, List.tail_cons]
              exact r1'.start_mem_support
            have hdl : (p.takeUntil i hi).support.reverse.tail =
                (p.takeUntil i hi).support.dropLast.reverse := by
              have hne := SimpleGraph.Walk.support_ne_nil (p.takeUntil i hi)
              have hrev_dl := List.dropLast_append_getLast hne
              have := congrArg List.reverse hrev_dl
              simp only [List.reverse_append, List.reverse_singleton,
                List.singleton_append] at this
              rw [← this, List.tail_cons]
            rw [hdl, List.mem_reverse] at hmem_tail
            exact hmem_tail
          have hw₂_mem : w₂ ∈ (p.dropUntil i hi).support.tail := by
            rw [h2, SimpleGraph.Walk.support_cons, List.tail_cons]
            exact r2.start_mem_support
          have hsupp : p.support =
              (p.takeUntil i hi).support.dropLast ++ (p.dropUntil i hi).support := by
            conv_lhs => rw [← hspec]
            rw [SimpleGraph.Walk.support_append]
            have hne1 := SimpleGraph.Walk.support_ne_nil (p.takeUntil i hi)
            have hne2 := SimpleGraph.Walk.support_ne_nil (p.dropUntil i hi)
            have hlast : (p.takeUntil i hi).support.dropLast ++ [i] =
                (p.takeUntil i hi).support := by
              simpa only [SimpleGraph.Walk.getLast_support] using List.dropLast_append_getLast hne1
            have hhead : i :: (p.dropUntil i hi).support.tail = (p.dropUntil i hi).support := by
              simpa only [SimpleGraph.Walk.head_support] using List.cons_head_tail hne2
            conv_lhs => rw [← hlast]
            rw [List.append_assoc, List.singleton_append, hhead]
          have hnd := hp.support_nodup
          rw [hsupp, List.nodup_append] at hnd
          exact hnd.2.2 j (hw₁ ▸ hw₁_mem) j (List.mem_of_mem_tail (hw₂ ▸ hw₂_mem)) rfl
  have : Nonempty ({t : I | t ≠ i} : Set I) := ⟨⟨j, hji⟩⟩
  refine ⟨SimpleGraph.Connected.mk fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_, ?_⟩
  · obtain ⟨p, hp⟩ := (hTconn.preconnected u v).exists_isPath
    have hi_not : i ∉ p.support := hnot_mem hu hv p hp
    have hlift : ∀ {a b : I} (q : T.Walk a b) (ha : a ≠ i) (hb : b ≠ i),
        i ∉ q.support → (T.induce {t : I | t ≠ i}).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
      intro a b q
      induction q with
      | nil => intro ha hb _; exact SimpleGraph.Reachable.refl _
      | @cons x y z hxy r ih =>
        intro hx hz hnot
        have hy : y ≠ i := fun h ↦ hnot (by
          rw [SimpleGraph.Walk.support_cons]
          exact List.mem_cons_of_mem _ (h ▸ r.start_mem_support))
        have hr : i ∉ r.support := fun h ↦ hnot (by
          rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ h)
        have hadj' : (T.induce {t : I | t ≠ i}).Adj ⟨x, hx⟩ ⟨y, hy⟩ := hxy
        exact (SimpleGraph.Adj.reachable hadj').trans (ih hy hz hr)
    exact hlift p hu hv hi_not
  · intro ⟨u, hu⟩ c hc
    let emb := (SimpleGraph.Embedding.induce (G := T) {t : I | t ≠ i}).toHom
    have hcyc : (c.map emb).IsCycle :=
      SimpleGraph.Walk.IsCycle.map (SimpleGraph.Embedding.induce (G := T) _).injective hc
    exact hTacyc (c.map emb) hcyc

/-- Every adjacent-step nice tree decomposition of width `≤ w` can be pruned to satisfy
Assumption A2 (`LeafStrictSuperset`) without increasing width. -/
theorem exists_nice_leafStrictSuperset.{u, v} {V : Type u} {I : Type v} [Finite I]
    {G : SimpleGraph V} {T : SimpleGraph I} {X : I → Set V} {w : ℕ}
    (hnice : IsAdjacentStepNice G T X w) :
    ∃ (m : ℕ) (T' : SimpleGraph (Fin m)) (X' : Fin m → Set V),
      IsAdjacentStepNice G T' X' w ∧ LeafStrictSuperset T' X' := by
  have haux : ∀ (n : ℕ) {J : Type v} [Fintype J] (T : SimpleGraph J) (X : J → Set V),
      Fintype.card J = n → IsAdjacentStepNice G T X w →
      ∃ (m : ℕ) (T' : SimpleGraph (Fin m)) (X' : Fin m → Set V),
        IsAdjacentStepNice G T' X' w ∧ LeafStrictSuperset T' X' := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro J _ T X hcard hnice'
      by_cases hA2 : LeafStrictSuperset T X
      · let e : Fin n ≃ J := (Fintype.equivFinOfCardEq hcard).symm
        let T' : SimpleGraph (Fin n) := T.comap e
        let iso : T' ≃g T :=
          { toEquiv := e
            map_rel_iff' := Iff.rfl }
        refine ⟨n, T', X ∘ e, ⟨⟨hnice'.1.1.comap_treeIso iso, fun t ↦ hnice'.1.2 (e t)⟩,
          fun a b hab ↦ hnice'.2 hab⟩, ?_⟩
        intro a b hab huniq
        exact hA2 hab (fun k hk ↦ by
          have hk' : T'.Adj a (e.symm k) := by
            simpa only [T', SimpleGraph.comap_adj, e.apply_symm_apply] using hk
          have := huniq (e.symm k) hk'
          simpa only [e.apply_symm_apply] using congrArg e this)
      · unfold LeafStrictSuperset at hA2
        push Not at hA2
        obtain ⟨i, j, hij, huniq, hsub⟩ := hA2
        let J' := ({t : J | t ≠ i} : Set J)
        let _ : DecidableEq J := Classical.decEq J
        let _ : Fintype J' := Fintype.ofFinite J'
        let T' : SimpleGraph J' := T.induce {t : J | t ≠ i}
        let X' : J' → Set V := fun t ↦ X t.1
        have hT' : T'.IsTree := isTree_induce_ne_leaf hnice'.1.1.isTree hij huniq
        have hji : j ≠ i := hij.ne'
        have hTD' : G.IsTreeDecompositionOfWidthLe T' X' w := by
          refine ⟨?_, fun t ↦ hnice'.1.2 t.1⟩
          rw [SimpleGraph.isTreeDecomposition_iff]
          refine ⟨hT', ?_, ?_, ?_⟩
          · ext v
            simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
            obtain ⟨t, ht⟩ := hnice'.1.1.exists_mem_of_vertex v
            by_cases hti : t = i
            · subst hti; exact ⟨⟨j, hji⟩, hsub ht⟩
            · exact ⟨⟨t, hti⟩, ht⟩
          · intro u v huv
            obtain ⟨t, hu, hv⟩ := hnice'.1.1.exists_bag_of_adj huv
            by_cases hti : t = i
            · subst hti; exact ⟨⟨j, hji⟩, hsub hu, hsub hv⟩
            · exact ⟨⟨t, hti⟩, hu, hv⟩
          · intro v
            rw [SimpleGraph.IsTree.preconnected_induce_iff_forall_isPath_subset hT']
            intro a b ha hb p hp c hc
            let emb := (SimpleGraph.Embedding.induce (G := T) {t : J | t ≠ i}).toHom
            have hpT : (p.map emb).IsPath :=
              SimpleGraph.Walk.IsPath.map (SimpleGraph.Embedding.induce (G := T) _).injective hp
            have hcT : c.1 ∈ (p.map emb).support := by
              rw [SimpleGraph.Walk.support_map, List.mem_map]
              exact ⟨c, hc, rfl⟩
            have hfib := (SimpleGraph.IsTree.preconnected_induce_iff_forall_isPath_subset
              hnice'.1.1.isTree).mp (hnice'.1.1.preconnected_fiber v)
            exact hfib ha hb hpT hcT
        have hnice_sub : IsAdjacentStepNice G T' X' w := ⟨hTD', fun a b hab ↦ hnice'.2 hab⟩
        have hcard_lt : Fintype.card J' < n := by
          rw [← hcard, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
          dsimp only [J']
          have h1 : ({t : J | t ≠ i} : Set J) = Set.univ \ {i} := by ext t; simp
          rw [h1, Set.ncard_sdiff (Set.singleton_subset_iff.mpr (Set.mem_univ i)) (Set.toFinite _),
            Set.ncard_singleton, Set.ncard_univ]
          have hpos : 0 < Nat.card J := by
            rw [Nat.card_eq_fintype_card]; exact Fintype.card_pos_iff.mpr ⟨i⟩
          omega
        exact ih (Fintype.card J') hcard_lt T' X' rfl hnice_sub
  let _ : Fintype I := Fintype.ofFinite I
  exact haux (Fintype.card I) T X rfl hnice

/-! ### Leaf Exclusivity and Lemma `lem:path` (`main.tex:301-304`) -/

/-- Under `IsAdjacentStepNice` and `LeafStrictSuperset`, any leaf `i` with unique neighbor `j`
contains a vertex `v ∈ X i \ X j` that appears in NO other bag `X t` (`t ≠ i`). -/
theorem leaf_exclusive_vertex {V I : Type*} {G : SimpleGraph V} {T : SimpleGraph I}
    {X : I → Set V} {w : ℕ} (hnice : IsAdjacentStepNice G T X w)
    (hA2 : LeafStrictSuperset T X) {i j : I} (hij : T.Adj i j)
    (huniq : ∀ k : I, T.Adj i k → k = j) :
    ∃ v : V, v ∉ X j ∧ X i = insert v (X j) ∧ ∀ t : I, t ≠ i → v ∉ X t := by
  have hnot_sub : ¬ (X i ⊆ X j) := hA2 hij huniq
  rcases hnice.2 hij with heq | ⟨v, hvj, hXi⟩ | ⟨v, _, hXj⟩
  · exact (hnot_sub heq.subset).elim
  · refine ⟨v, hvj, hXi, ?_⟩
    intro t hti hvt
    obtain ⟨p, hp⟩ := (hnice.1.1.isTree.1.preconnected i t).exists_isPath
    cases p with
    | nil => exact hti rfl
    | @cons _ k _ hik q =>
      have hkj : k = j := huniq k hik
      have hj_mem : j ∈ (SimpleGraph.Walk.cons hik q).support := by
        rw [SimpleGraph.Walk.support_cons]
        exact List.mem_cons_of_mem _ (hkj ▸ q.start_mem_support)
      have hfib := (SimpleGraph.IsTree.preconnected_induce_iff_forall_isPath_subset
        hnice.1.1.isTree).mp (hnice.1.1.preconnected_fiber v)
      have hvi : v ∈ X i := hXi ▸ Set.mem_insert v (X j)
      exact hvj (hfib hvi hvt hp hj_mem)
  · exact (hnot_sub (hXj ▸ Set.subset_insert v (X i))).elim

/-- Any finite tree with at least 2 vertices and a vertex of degree `≥ 3` has at least 3 leaves. -/
private theorem three_le_card_leaves_of_exists_three_le_degree {I : Type*} [Fintype I]
    {T : SimpleGraph I} [DecidableRel T.Adj] (hT : T.IsTree) (hcard : 2 ≤ Fintype.card I)
    {r : I} (hr : 3 ≤ T.degree r) :
    3 ≤ (Finset.univ.filter fun i : I ↦ T.degree i = 1).card := by
  classical
  have hdeg_pos : ∀ i : I, 1 ≤ T.degree i := by
    intro i
    have hex : ∃ j : I, j ≠ i := by
      by_contra hall
      push Not at hall
      have hle : Fintype.card I ≤ 1 :=
        Fintype.card_le_one_iff.mpr fun a b ↦ (hall a).trans (hall b).symm
      omega
    obtain ⟨j, hji⟩ := hex
    obtain ⟨p⟩ := hT.1.preconnected i j
    cases p with
    | nil => exact (hji rfl).elim
    | @cons _ k _ hik _ =>
      have hk : k ∈ T.neighborFinset i := (T.mem_neighborFinset i k).mpr hik
      exact Finset.card_pos.mpr ⟨k, hk⟩
  have hE : T.edgeFinset.card + 1 = Fintype.card I := hT.card_edgeFinset
  have hsum : ∑ i : I, T.degree i = 2 * (Fintype.card I - 1) := by
    rw [SimpleGraph.sum_degrees_eq_twice_card_edges]; omega
  let L := Finset.univ.filter fun i : I ↦ T.degree i = 1
  let M := Finset.univ.filter fun i : I ↦ T.degree i ≠ 1
  have hLM_part : ∑ i : I, T.degree i = (∑ i ∈ L, T.degree i) + ∑ i ∈ M, T.degree i := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : I ↦ T.degree i = 1)]
  have hLM_card : L.card + M.card = Fintype.card I := by
    have hdisj : Disjoint L M := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
    rw [← Finset.card_union_of_disjoint hdisj]
    have hunion : L ∪ M = Finset.univ := by
      ext i; simp only [L, M, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      exact eq_or_ne _ _
    rw [hunion, Finset.card_univ]
  have hL_sum : ∑ i ∈ L, T.degree i = L.card := by
    calc ∑ i ∈ L, T.degree i = ∑ _i ∈ L, 1 :=
          Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2
    _ = L.card := by simp
  have hrM : r ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ r, by omega⟩
  have hM_sum : 2 * M.card + 1 ≤ ∑ i ∈ M, T.degree i := by
    have hsplit : ∑ i ∈ M, T.degree i = T.degree r + ∑ i ∈ M.erase r, T.degree i :=
      (Finset.add_sum_erase M (fun i ↦ T.degree i) hrM).symm
    have herase : 2 * (M.erase r).card ≤ ∑ i ∈ M.erase r, T.degree i := by
      calc 2 * (M.erase r).card = ∑ _i ∈ M.erase r, 2 := by simp [mul_comm]
      _ ≤ ∑ i ∈ M.erase r, T.degree i := Finset.sum_le_sum fun i hi ↦ by
            have h1 := hdeg_pos i
            have hne := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hi)).2
            omega
    have hMc : (M.erase r).card + 1 = M.card := by
      have := Finset.card_erase_add_one hrM; omega
    omega
  change 3 ≤ L.card
  omega

/-- **Lemma `lem:path`** (`arXiv:1706.01508`, `main.tex:301-304`): given an adjacent-step nice tree
decomposition `(T, X)` of width `w` satisfying Assumptions A2 (`LeafStrictSuperset`) and A3
(`2 ≤ |I|`), either `T` is isomorphic to `pathGraph |I|` or there is a leaf bag `X_i` with unique
neighbor `j` whose exclusive vertex `v ∈ X_i \ X_j` is a non-terminal. -/
theorem lem_path {V I : Type*} [Fintype I] {G : SimpleGraph V} {T : SimpleGraph I}
    {X : I → Set V} {w : ℕ} (hnice : IsAdjacentStepNice G T X w)
    (hA2 : LeafStrictSuperset T X) (hA3 : 2 ≤ Fintype.card I) (s d : V) :
    Nonempty (T ≃g SimpleGraph.pathGraph (Fintype.card I)) ∨
      ∃ (i j : I) (v : V), T.Adj i j ∧ (∀ k : I, T.Adj i k → k = j) ∧
        v ∉ X j ∧ X i = insert v (X j) ∧ v ≠ s ∧ v ≠ d := by
  classical
  by_cases hdeg : ∀ i : I, T.degree i ≤ 2
  · exact Or.inl (SimpleGraph.IsTree.nonempty_iso_pathGraph_of_degree_le_two hnice.1.1.isTree hdeg)
  · right
    push Not at hdeg
    obtain ⟨r, hr⟩ := hdeg
    let L := Finset.univ.filter fun i : I ↦ T.degree i = 1
    have hL3 : 3 ≤ L.card :=
      three_le_card_leaves_of_exists_three_le_degree hnice.1.1.isTree hA3 hr
    have hexcl : ∀ i : I, i ∈ L →
        ∃ p : I × V, T.Adj i p.1 ∧ (∀ k : I, T.Adj i k → k = p.1) ∧
          p.2 ∉ X p.1 ∧ X i = insert p.2 (X p.1) ∧ ∀ t : I, t ≠ i → p.2 ∉ X t := by
      intro i hi
      have hd1 : (T.neighborFinset i).card = 1 := (Finset.mem_filter.mp hi).2
      obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hd1
      have hij : T.Adj i j :=
        (T.mem_neighborFinset i j).mp (by rw [hj]; exact Finset.mem_singleton_self j)
      have huniq : ∀ k : I, T.Adj i k → k = j := fun k hk ↦
        Finset.mem_singleton.mp (hj ▸ (T.mem_neighborFinset i k).mpr hk)
      obtain ⟨v, hvj, hXi, honly⟩ := leaf_exclusive_vertex hnice hA2 hij huniq
      exact ⟨(j, v), hij, huniq, hvj, hXi, honly⟩
    by_contra hnone
    push Not at hnone
    let f : I → V := fun i ↦ if hi : i ∈ L then (hexcl i hi).choose.2 else s
    have hf_inj : Set.InjOn f (L : Set I) := by
      intro i₁ hi₁ i₂ hi₂ hfeq
      have hi₁' : i₁ ∈ L := hi₁
      have hi₂' : i₂ ∈ L := hi₂
      simp only [f, hi₁', hi₂', ↓reduceDIte] at hfeq
      set p₁ := (hexcl i₁ hi₁').choose
      set p₂ := (hexcl i₂ hi₂').choose
      have hspec₁ := (hexcl i₁ hi₁').choose_spec
      have hspec₂ := (hexcl i₂ hi₂').choose_spec
      by_contra hne
      have hv_in₂ : p₂.2 ∈ X i₂ := by
        have hmem : p₂.2 ∈ insert p₂.2 (X p₂.1) := Set.mem_insert _ _
        rwa [← hspec₂.2.2.2.1] at hmem
      rw [← hfeq] at hv_in₂
      exact hspec₁.2.2.2.2 i₂ (Ne.symm hne) hv_in₂
    have hf_sub : L.image f ⊆ ({s, d} : Finset V) := by
      intro v hv
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
      simp only [f, hi, ↓reduceDIte, Finset.mem_insert, Finset.mem_singleton]
      have hspec := (hexcl i hi).choose_spec
      by_cases hvs : (hexcl i hi).choose.2 = s
      · exact Or.inl hvs
      · exact Or.inr (hnone i (hexcl i hi).choose.1 (hexcl i hi).choose.2
          hspec.1 hspec.2.1 hspec.2.2.1 hspec.2.2.2.1 hvs)
    have hcard_im : (L.image f).card = L.card := Finset.card_image_of_injOn hf_inj
    have hcard_sd : ({s, d} : Finset V).card ≤ 2 := Finset.card_le_two
    have hle := Finset.card_le_card hf_sub
    omega

end Papers.arxiv_1706_01508
