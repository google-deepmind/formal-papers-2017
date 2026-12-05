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
public import Papers.arxiv_1706_01508.FHSLemma

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import TauCeti.Combinatorics.SimpleGraph.Connectivity.EdgeSide

/-!
# Polynomial Breakpoint Bounds for Bounded-Treewidth Graphs (`clm:same`, `thm:bounds`)

This module formalizes Section 3 of Borradaile and Shirley (`arXiv:1706.01508`, `main.tex:191-248`)
completely unconditionally under standard Lean axioms:

1. **Balanced `2/3`-separator from treewidth** (`exists_balanced_separation_of_treewidth`):
   a direct tree-centroid argument on `SimpleGraph.IsTreeDecompositionOfWidthLe` from
   `PaperLib.Combinatorics.GraphMinor.Treewidth` yields a `1/2`-balanced separator of size
   `≤ w + 1`, and greedy 2-way component bipartition gives a separation triple `(V₁, S, V₂)` with
   `|S| ≤ w + 1`, `3 * |V₁| ≤ 2 * n`, and `3 * |V₂| ≤ 2 * n`.
2. **Separator-compressed graph `G'` and Claim `clm:same`** (`separatorCompressedGraph`,
   `clm_same`, `clm_same_breakpoints`): compressing `G` onto `V' = S ∪ {s, d}` via 2-parallel
   induced-subgraph arrival functions preserves `endToEndArrival s d` identically.
3. **Acyclic (`treewidth ≤ 1`) breakpoint bound**
   (`breakpointCount_le_totalEdgeBreakpoints_of_treewidth_le_one`):
   by `SimpleGraph.treewidth_le_one_iff_isAcyclic` and `SimpleGraph.IsAcyclic.subsingleton_path`,
   any forest has `breakpointCount ≤ totalEdgeBreakpoints ≤ totalPieces`.
4. **Theorem `thm:bounds`** (`thm_bounds_linear`, `thm_bounds`, `thm_bounds_pieceCount`):
   strong induction on `n` with threshold `6 * (w + 1)` and shrinkage factor `5 / 6` proves
   - for linear edges: `(G.endToEndArrival s d).pieceCount ≤ n ^ (1000 * (Real.log w) ^ 2)`,
   - for general piecewise-linear edges:
     `(G.endToEndArrival s d).breakpointCount ≤ G.totalPieces * n ^ (1000 * (Real.log w) ^ 2)`
   uniformly for all `w ≥ 0` and all `n ≥ 1`.

## Main definitions

* `Papers.arxiv_1706_01508.IsSeparationTriple`.
* `Papers.arxiv_1706_01508.separatorSideArrival`,
  `Papers.arxiv_1706_01508.separatorCompressedGraph`.

## Main results

* `Papers.arxiv_1706_01508.treewidth_induce_le`.
* `Papers.arxiv_1706_01508.exists_balanced_separation_of_treewidth`.
* `Papers.arxiv_1706_01508.clm_same`, `Papers.arxiv_1706_01508.clm_same_breakpoints`.
* `Papers.arxiv_1706_01508.thm_bounds_linear`, `Papers.arxiv_1706_01508.thm_bounds`,
  `Papers.arxiv_1706_01508.thm_bounds_pieceCount`.
-/

public section

namespace Papers.arxiv_1706_01508

open scoped ENNReal

/-! ### Separation Triples, Induced Treewidth, and Balanced `2/3`-Separator -/

/-- A vertex separation triple `(V₁, S, V₂)` of a graph `G` with separator size at most `k`:
`V₁, S, V₂` pairwise disjoint, `V₁ ∪ S ∪ V₂ = Set.univ`, `S.ncard ≤ k`, and no edge between
`V₁` and `V₂`. -/
structure IsSeparationTriple {V : Type*} (G : SimpleGraph V) (k : ℕ)
    (V₁ S V₂ : Set V) : Prop where
  /-- The separator `S` has at most `k` vertices. -/
  ncard_le : S.ncard ≤ k
  /-- `V₁` and `S` are disjoint. -/
  disjoint_left_mid : Disjoint V₁ S
  /-- `V₁` and `V₂` are disjoint. -/
  disjoint_left_right : Disjoint V₁ V₂
  /-- `S` and `V₂` are disjoint. -/
  disjoint_mid_right : Disjoint S V₂
  /-- `V₁`, `S`, and `V₂` partition the vertex set. -/
  union_eq_univ : V₁ ∪ S ∪ V₂ = Set.univ
  /-- No edge of `G` connects `V₁` directly to `V₂`. -/
  not_adj : ∀ ⦃u v : V⦄, u ∈ V₁ → v ∈ V₂ → ¬ G.Adj u v

/-- Passing to an induced subgraph does not increase treewidth. -/
theorem treewidth_induce_le {V : Type*} [Finite V] (G : SimpleGraph V) (U : Set V) :
    (G.induce U).treewidth ≤ G.treewidth := by
  rw [SimpleGraph.treewidth_le_iff]
  obtain ⟨m, T, X, hTD, hW⟩ := SimpleGraph.hasTreewidthLe_treewidth G
  refine ⟨m, T, fun t ↦ Subtype.val ⁻¹' X t, ?_, ?_⟩
  · rw [SimpleGraph.isTreeDecomposition_iff]
    refine ⟨hTD.isTree, ?_, ?_, ?_⟩
    · ext ⟨v, hv⟩
      simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_univ, iff_true]
      exact hTD.exists_mem_of_vertex v
    · intro ⟨u, hu⟩ ⟨v, hv⟩ hadj
      exact hTD.exists_bag_of_adj hadj
    · intro ⟨v, hv⟩
      exact hTD.preconnected_fiber v
  · intro t
    obtain ⟨hfin, hcard⟩ := hW t
    refine ⟨hfin.preimage (Subtype.val_injective (p := (· ∈ U))).injOn, ?_⟩
    have hEq : ((Subtype.val : U → V) ⁻¹' X t).ncard =
        ((Subtype.val : U → V) '' ((Subtype.val : U → V) ⁻¹' X t)).ncard :=
      (Set.ncard_image_of_injective _ Subtype.val_injective).symm
    rw [hEq]
    exact (Set.ncard_le_ncard (Set.image_preimage_subset (Subtype.val : U → V) (X t)) hfin).trans
      hcard

/-- If an undirected edge `s(u, t)` appears in a walk `p`, then `t` lies in `p.support`. -/
private theorem mem_support_of_s_mem_edges {I : Type*} {T : SimpleGraph I} {a b u t : I} :
    ∀ (p : T.Walk a b), s(u, t) ∈ p.edges → t ∈ p.support
  | .nil, h => by simp at h
  | .cons hxy r, h => by
    simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at h
    rcases h with heq | hr
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, h⟩ | ⟨_, h⟩
      · rw [h, SimpleGraph.Walk.support_cons]
        exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support r)
      · rw [h]
        exact SimpleGraph.Walk.start_mem_support (SimpleGraph.Walk.cons hxy r)
    · rw [SimpleGraph.Walk.support_cons]
      exact List.mem_cons_of_mem _ (mem_support_of_s_mem_edges r hr)

/-- Any walk in `T` avoiding a vertex `u` remains valid in `T.deleteEdges {s(u, t)}`. -/
private theorem walk_to_deleteEdges_of_notMem_support {I : Type*} {T : SimpleGraph I}
    {u t a b : I} (q : T.Walk a b) (hnot : u ∉ q.support) :
    (T.deleteEdges {s(u, t)}).Reachable a b := by
  induction q with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons x y z hxy r ih =>
    have hx : x ≠ u := fun h ↦ hnot (by subst h; exact SimpleGraph.Walk.start_mem_support _)
    have hy : y ≠ u := fun h ↦ hnot (by
      rw [SimpleGraph.Walk.support_cons]
      exact List.mem_cons_of_mem _ (h ▸ SimpleGraph.Walk.start_mem_support r))
    have hr : u ∉ r.support := fun h ↦ hnot (by
      rw [SimpleGraph.Walk.support_cons]
      exact List.mem_cons_of_mem _ h)
    have hxy' : (T.deleteEdges {s(u, t)}).Adj x y := by
      rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
      refine ⟨hxy, ?_⟩
      intro heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hx h1
      · exact hy h2
    exact (SimpleGraph.Adj.reachable hxy').trans (ih hr)

/-- Along two consecutive distinct tree edges `t - u - v`, `T.edgeSide v u ⊂ T.edgeSide u t`. -/
private theorem edgeSide_ssubset_of_adj {I : Type*} [Fintype I]
    {T : SimpleGraph I} (hT : T.IsTree) {t u v : I}
    (huv : T.Adj u v) (hvt : v ≠ t) :
    T.edgeSide v u ⊂ T.edgeSide u t := by
  classical
  have hbr_vu : T.IsBridge s(v, u) :=
    SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic huv.symm
  have hsub : T.edgeSide v u ⊆ T.edgeSide u t := by
    intro x hx
    rw [SimpleGraph.mem_edgeSide] at hx ⊢
    obtain ⟨q⟩ := hx
    have hnot_u : u ∉ q.support := by
      intro hu
      exact hbr_vu.notMem_edgeSide (SimpleGraph.mem_edgeSide.mpr ⟨q.takeUntil u hu⟩)
    let hq_T : T.Walk v x := q.mapLe (SimpleGraph.deleteEdges_le _)
    have hnot_u' : u ∉ hq_T.support := by
      simpa only [hq_T, SimpleGraph.Walk.mapLe, SimpleGraph.Walk.support_map, List.mem_map,
        SimpleGraph.Hom.ofLE_apply, exists_eq_right] using hnot_u
    have hdel := walk_to_deleteEdges_of_notMem_support (t := t) hq_T hnot_u'
    have huv_del : (T.deleteEdges {s(u, t)}).Adj u v := by
      rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
      refine ⟨huv, ?_⟩
      intro heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact hvt h2
      · exact huv.ne h2.symm
    exact (SimpleGraph.Adj.reachable huv_del).trans hdel
  refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ ?_⟩
  have hu_mem : u ∈ T.edgeSide u t := SimpleGraph.self_mem_edgeSide T u t
  rw [← heq] at hu_mem
  exact hbr_vu.notMem_edgeSide hu_mem

/-- Every finite graph of treewidth at most `w` has a bag separator `S` with `|S| ≤ w + 1` whose
removal leaves every connected component with at most `n / 2` vertices. -/
private theorem exists_half_balanced_separator_of_treewidth {V : Type*} [Fintype V]
    (G : SimpleGraph V) {w : ℕ} (hw : G.treewidth ≤ w) :
    ∃ S : Set V, S.ncard ≤ w + 1 ∧
      ∀ C : (G.induce Sᶜ).ConnectedComponent,
        2 * (Subtype.val '' C.supp).ncard ≤ Fintype.card V := by
  classical
  obtain ⟨m, T, X, hTD, hWidth⟩ := SimpleGraph.treewidth_le_iff.mp hw
  have hT : T.IsTree := hTD.isTree
  have hTconn : T.Connected := hT.1
  have hTacyc : T.IsAcyclic := hT.2
  set n := Fintype.card V
  let sideVerts : Fin m → Fin m → Set V :=
    fun t u ↦ (⋃ i ∈ T.edgeSide u t, X i) \ X t
  have hside_disj : ∀ {t u : Fin m}, T.Adj t u → Disjoint (sideVerts t u) (sideVerts u t) := by
    intro t u htu
    have hbr : T.IsBridge s(u, t) :=
      SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hTacyc htu.symm
    rw [Set.disjoint_left]
    rintro v ⟨hvi, hvt⟩ ⟨hvj, _⟩
    obtain ⟨i, hi, hviX⟩ := Set.mem_iUnion₂.mp hvi
    obtain ⟨j, hj, hvjX⟩ := Set.mem_iUnion₂.mp hvj
    have hj_not : j ∉ T.edgeSide u t :=
      Finset.disjoint_right.mp hbr.disjoint_edgeSide hj
    obtain ⟨p, hp⟩ := (hTconn.preconnected i j).exists_isPath
    have hedge : s(u, t) ∈ p.edges :=
      (SimpleGraph.Walk.IsPath.mem_edges_iff_notMem_edgeSide hTacyc hp hi).mpr hj_not
    have ht_mem : t ∈ p.support := mem_support_of_s_mem_edges p hedge
    have hfib := (SimpleGraph.IsTree.preconnected_induce_iff_forall_isPath_subset hT).mp
      (hTD.preconnected_fiber v)
    exact hvt (hfib hviX hvjX hp ht_mem)
  let Dir : Fin m → Fin m → Prop := fun t u ↦ T.Adj t u ∧ n < 2 * (sideVerts t u).ncard
  have hDir_asymm : ∀ {t u : Fin m}, Dir t u → ¬ Dir u t := by
    intro t u htu hut
    have hdisj := hside_disj htu.1
    have hsum : (sideVerts t u).ncard + (sideVerts u t).ncard ≤ n := by
      rw [← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]
      have hle := Set.ncard_le_ncard (Set.subset_univ (sideVerts t u ∪ sideVerts u t))
        (Set.toFinite _)
      rwa [Set.ncard_univ, Nat.card_eq_fintype_card] at hle
    omega
  have hsink : ∃ t₀ : Fin m, ∀ u : Fin m, ¬ Dir t₀ u := by
    by_cases hany : ∃ t u : Fin m, Dir t u
    · have haux : ∀ k : ℕ, ∀ t u : Fin m, Dir t u → (T.edgeSide u t).card ≤ k →
          ∃ t₀ : Fin m, ∀ v : Fin m, ¬ Dir t₀ v := by
        intro k
        induction k using Nat.strong_induction_on with
        | _ k ih =>
          intro t u htu hcard
          by_cases hu : ∃ v : Fin m, Dir u v
          · obtain ⟨v, huv⟩ := hu
            have hvt : v ≠ t := fun h ↦ hDir_asymm htu (h ▸ huv)
            have hlt : (T.edgeSide v u).card < (T.edgeSide u t).card :=
              Finset.card_lt_card (edgeSide_ssubset_of_adj hT huv.1 hvt)
            exact ih (T.edgeSide v u).card (lt_of_lt_of_le hlt hcard) u v huv le_rfl
          · push Not at hu
            exact ⟨u, hu⟩
      obtain ⟨t, u, htu⟩ := hany
      exact haux (T.edgeSide u t).card t u htu le_rfl
    · push Not at hany
      obtain ⟨t₀⟩ := hTconn.nonempty
      exact ⟨t₀, hany t₀⟩
  obtain ⟨t₀, ht₀_sink⟩ := hsink
  refine ⟨X t₀, (hWidth t₀).2, ?_⟩
  intro C
  let A : Set V := Subtype.val '' C.supp
  have hA_disj : Disjoint A (X t₀) := by
    rw [Set.disjoint_left]
    rintro v ⟨⟨w, hw⟩, _, rfl⟩ hmem
    exact hw hmem
  have hA_ne : A.Nonempty := by
    obtain ⟨w, hw⟩ := C.nonempty_supp
    exact ⟨w.1, w, hw, rfl⟩
  have hA_preconn : (G.induce A).Preconnected := by
    rintro ⟨a, ⟨a', ha', rfl⟩⟩ ⟨b, ⟨b', hb', rfl⟩⟩
    have hreach : (G.induce (X t₀)ᶜ).Reachable a' b' :=
      SimpleGraph.ConnectedComponent.eq.mp (ha'.trans hb'.symm)
    obtain ⟨q⟩ := hreach
    have hlift : ∀ {x y : ((X t₀)ᶜ : Set V)} (r : (G.induce (X t₀)ᶜ).Walk x y)
        (hx : x ∈ C.supp) (hy : y ∈ C.supp),
        (G.induce A).Reachable ⟨x.1, x, hx, rfl⟩ ⟨y.1, y, hy, rfl⟩ := by
      intro x y r
      induction r with
      | nil => intro hx hy; exact SimpleGraph.Reachable.refl _
      | @cons x₁ x₂ x₃ h12 r' ih =>
        intro hx₁ hx₃
        have hx₂ : x₂ ∈ C.supp := by
          change (G.induce (X t₀)ᶜ).connectedComponentMk x₂ = C
          rw [← hx₁]
          exact SimpleGraph.ConnectedComponent.eq.mpr (SimpleGraph.Adj.reachable h12.symm)
        have hadj : (G.induce A).Adj ⟨x₁.1, x₁, hx₁, rfl⟩ ⟨x₂.1, x₂, hx₂, rfl⟩ := h12
        exact (SimpleGraph.Adj.reachable hadj).trans (ih hx₂ hx₃)
    exact hlift q ha' hb'
  obtain ⟨t₁, ht₁⟩ := hTD.bagFiber_nonempty hA_ne
  have ht₀_not : t₀ ∉ SimpleGraph.bagFiber X A := by
    intro hmem
    obtain ⟨v, hvX, hvA⟩ := SimpleGraph.mem_bagFiber_iff.mp hmem
    exact Set.disjoint_left.mp hA_disj hvA hvX
  have ht₁_ne : t₁ ≠ t₀ := fun h ↦ ht₀_not (h ▸ ht₁)
  obtain ⟨u, ht₀u, ht₁_side⟩ :=
    SimpleGraph.Reachable.exists_adj_mem_edgeSide (hTconn.preconnected t₀ t₁) ht₁_ne
  have hfib_sub : SimpleGraph.bagFiber X A ⊆ (T.edgeSide u t₀ : Set (Fin m)) := by
    intro t₂ ht₂
    have hreach_fib : (T.induce (SimpleGraph.bagFiber X A)).Reachable ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩ :=
      hTD.preconnected_bagFiber hA_preconn ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩
    obtain ⟨q⟩ := hreach_fib
    let emb := (SimpleGraph.Embedding.induce (G := T) (SimpleGraph.bagFiber X A)).toHom
    have ht₀_not_q : t₀ ∉ (q.map emb).support := by
      intro hmem
      rw [SimpleGraph.Walk.support_map, List.mem_map] at hmem
      obtain ⟨⟨z, hz⟩, _, hzeq⟩ := hmem
      exact ht₀_not (hzeq ▸ hz)
    have hdel : (T.deleteEdges {s(u, t₀)}).Reachable t₁ t₂ := by
      have h1 := walk_to_deleteEdges_of_notMem_support (t := u) (q.map emb) ht₀_not_q
      rwa [Sym2.eq_swap] at h1
    exact SimpleGraph.mem_edgeSide.mpr ((SimpleGraph.mem_edgeSide.mp ht₁_side).trans hdel)
  have hA_sub : A ⊆ sideVerts t₀ u := by
    intro v hvA
    refine ⟨?_, fun hvX ↦ Set.disjoint_left.mp hA_disj hvA hvX⟩
    obtain ⟨t₂, hvt₂⟩ := hTD.exists_mem_of_vertex v
    have ht₂_fib : t₂ ∈ SimpleGraph.bagFiber X A :=
      SimpleGraph.mem_bagFiber_iff.mpr ⟨v, hvt₂, hvA⟩
    exact Set.mem_iUnion₂.mpr ⟨t₂, hfib_sub ht₂_fib, hvt₂⟩
  have hcard_le : A.ncard ≤ (sideVerts t₀ u).ncard :=
    Set.ncard_le_ncard hA_sub (Set.toFinite _)
  have hnot_dir := ht₀_sink u
  have hnot_lt : ¬ (n < 2 * (sideVerts t₀ u).ncard) := fun hlt ↦ hnot_dir ⟨ht₀u, hlt⟩
  change 2 * A.ncard ≤ n
  omega

/-- Greedy balanced bipartition of a weighted finset whose items each have weight `≤ B`. -/
private theorem exists_balanced_finset_bipartition {α : Type*} [DecidableEq α]
    (T : Finset α) (wt : α → ℕ) {B : ℕ} (hB : ∀ x ∈ T, wt x ≤ B) :
    ∃ T₁ T₂ : Finset α, Disjoint T₁ T₂ ∧ T₁ ∪ T₂ = T ∧
      (∑ x ∈ T₁, wt x ≤ ∑ x ∈ T₂, wt x + B) ∧
      (∑ x ∈ T₂, wt x ≤ ∑ x ∈ T₁, wt x + B) := by
  induction T using Finset.induction_on with
  | empty => exact ⟨∅, ∅, Finset.disjoint_empty_left _, rfl, by simp, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨A, C, hdisj, hunion, hAC, hCA⟩ := ih fun x hx ↦ hB x (Finset.mem_insert_of_mem hx)
    have haA : a ∉ A := fun h ↦ ha (hunion ▸ Finset.mem_union_left _ h)
    have haC : a ∉ C := fun h ↦ ha (hunion ▸ Finset.mem_union_right _ h)
    have hwa : wt a ≤ B := hB a (Finset.mem_insert_self a s)
    by_cases hle : ∑ x ∈ A, wt x ≤ ∑ x ∈ C, wt x
    · refine ⟨insert a A, C, Finset.disjoint_insert_left.mpr ⟨haC, hdisj⟩, ?_, ?_, ?_⟩
      · rw [Finset.insert_union, hunion]
      · rw [Finset.sum_insert haA]; omega
      · rw [Finset.sum_insert haA]; omega
    · refine ⟨A, insert a C, Finset.disjoint_insert_right.mpr ⟨haA, hdisj⟩, ?_, ?_, ?_⟩
      · rw [Finset.union_insert, hunion]
      · rw [Finset.sum_insert haC]; omega
      · rw [Finset.sum_insert haC]; omega

/-- **Balanced `2/3`-separator for bounded treewidth** (`main.tex:200`):
any finite graph `G` with `G.treewidth ≤ w` admits a separation triple `(V₁, S, V₂)` with
`|S| ≤ w + 1`, `3 * |V₁| ≤ 2 * n`, and `3 * |V₂| ≤ 2 * n` (where `n = Fintype.card V`). -/
theorem exists_balanced_separation_of_treewidth {V : Type*} [Fintype V]
    (G : SimpleGraph V) {w : ℕ} (hw : G.treewidth ≤ w) :
    ∃ V₁ S V₂ : Set V,
      IsSeparationTriple G (w + 1) V₁ S V₂ ∧
      3 * V₁.ncard ≤ 2 * Fintype.card V ∧
      3 * V₂.ncard ≤ 2 * Fintype.card V := by
  classical
  obtain ⟨S, hS_card, hwt_half⟩ := exists_half_balanced_separator_of_treewidth G hw
  set n := Fintype.card V
  let _ : Finite ((G.induce Sᶜ).ConnectedComponent) :=
    Finite.of_surjective (SimpleGraph.connectedComponentMk (G := G.induce Sᶜ))
      fun C ↦ C.exists_rep
  let _ : Fintype ((G.induce Sᶜ).ConnectedComponent) := Fintype.ofFinite _
  let compSet : (G.induce Sᶜ).ConnectedComponent → Set V := fun C ↦ Subtype.val '' C.supp
  let wt : (G.induce Sᶜ).ConnectedComponent → ℕ := fun C ↦ (compSet C).ncard
  have hwt_half' : ∀ C : (G.induce Sᶜ).ConnectedComponent, 2 * wt C ≤ n := hwt_half
  have hdisj_comp : Pairwise fun C₁ C₂ : (G.induce Sᶜ).ConnectedComponent ↦
      Disjoint (compSet C₁) (compSet C₂) := by
    intro C₁ C₂ hne
    rw [Set.disjoint_left]
    rintro x ⟨⟨v₁, hv₁S⟩, hv₁C, rfl⟩ ⟨⟨v₂, hv₂S⟩, hv₂C, hv_eq⟩
    have hsub : (⟨v₁, hv₁S⟩ : (Sᶜ : Set V)) = ⟨v₂, hv₂S⟩ := Subtype.ext hv_eq.symm
    rw [← hsub] at hv₂C
    have h1 : (G.induce Sᶜ).connectedComponentMk ⟨v₁, hv₁S⟩ = C₁ := hv₁C
    have h2 : (G.induce Sᶜ).connectedComponentMk ⟨v₁, hv₁S⟩ = C₂ := hv₂C
    exact hne (h1.symm.trans h2)
  have hncard_biUnion : ∀ T : Finset ((G.induce Sᶜ).ConnectedComponent),
      (⋃ C ∈ T, compSet C).ncard = ∑ C ∈ T, wt C := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty,
        Set.ncard_empty, Finset.sum_empty]
    | @insert C s hCs ih =>
      rw [Finset.sum_insert hCs]
      have heq : (⋃ C' ∈ insert C s, compSet C') = compSet C ∪ ⋃ C' ∈ s, compSet C' := by
        ext x; simp only [Finset.mem_insert, Set.mem_iUnion, Set.mem_union]
        constructor
        · rintro ⟨C', rfl | hC's, hx⟩
          · exact Or.inl hx
          · exact Or.inr ⟨C', hC's, hx⟩
        · rintro (hx | ⟨C', hC's, hx⟩)
          · exact ⟨C, Or.inl rfl, hx⟩
          · exact ⟨C', Or.inr hC's, hx⟩
      rw [heq, Set.ncard_union_eq _ (Set.toFinite _) (Set.toFinite _), ih]
      rw [Set.disjoint_right]
      intro x hx hxC
      obtain ⟨C', hC's, hxC'⟩ := Set.mem_iUnion₂.mp hx
      have hne : C ≠ C' := fun h ↦ hCs (h ▸ hC's)
      exact Set.disjoint_left.mp (hdisj_comp hne) hxC hxC'
  have hsum_univ : ∑ C : (G.induce Sᶜ).ConnectedComponent, wt C ≤ n := by
    rw [← hncard_biUnion Finset.univ]
    have hle : (⋃ C ∈ (Finset.univ : Finset ((G.induce Sᶜ).ConnectedComponent)), compSet C).ncard ≤
        (Set.univ : Set V).ncard :=
      Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
    rwa [Set.ncard_univ, Nat.card_eq_fintype_card] at hle
  -- Bipartition components into `T₁, T₂` with both total weights `≤ 2n/3`
  have hpart : ∃ T₁ T₂ : Finset ((G.induce Sᶜ).ConnectedComponent),
      Disjoint T₁ T₂ ∧ T₁ ∪ T₂ = Finset.univ ∧
      3 * (∑ C ∈ T₁, wt C) ≤ 2 * n ∧ 3 * (∑ C ∈ T₂, wt C) ≤ 2 * n := by
    by_cases hbig : ∃ C₀ : (G.induce Sᶜ).ConnectedComponent, n ≤ 3 * wt C₀
    · obtain ⟨C₀, hC₀⟩ := hbig
      refine ⟨{C₀}, Finset.univ.erase C₀,
        Finset.disjoint_singleton_left.mpr (Finset.notMem_erase _ _),
        by ext C; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_erase,
          Finset.mem_univ, iff_true]; tauto, ?_, ?_⟩
      · rw [Finset.sum_singleton]
        have := hwt_half' C₀
        omega
      · have htot : wt C₀ + ∑ C ∈ Finset.univ.erase C₀, wt C =
            ∑ C : (G.induce Sᶜ).ConnectedComponent, wt C :=
          Finset.add_sum_erase Finset.univ wt (Finset.mem_univ C₀)
        omega
    · push Not at hbig
      have hsmall : ∀ C ∈ (Finset.univ : Finset ((G.induce Sᶜ).ConnectedComponent)),
          wt C ≤ n / 3 := fun C _ ↦ by have := hbig C; omega
      obtain ⟨T₁, T₂, hdisj, hunion, h12, h21⟩ :=
        exists_balanced_finset_bipartition Finset.univ wt hsmall
      have htot : (∑ C ∈ T₁, wt C) + (∑ C ∈ T₂, wt C) ≤ n := by
        rw [← Finset.sum_union hdisj, hunion]
        exact hsum_univ
      refine ⟨T₁, T₂, hdisj, hunion, by omega, by omega⟩
  obtain ⟨T₁, T₂, hT_disj, hT_union, hT₁_le, hT₂_le⟩ := hpart
  let V₁ : Set V := ⋃ C ∈ T₁, compSet C
  let V₂ : Set V := ⋃ C ∈ T₂, compSet C
  have hV₁_sub : V₁ ⊆ Sᶜ := by
    rintro x hx
    obtain ⟨C, _, ⟨v, hvS⟩, _, rfl⟩ := Set.mem_iUnion₂.mp hx
    exact hvS
  have hV₂_sub : V₂ ⊆ Sᶜ := by
    rintro x hx
    obtain ⟨C, _, ⟨v, hvS⟩, _, rfl⟩ := Set.mem_iUnion₂.mp hx
    exact hvS
  refine ⟨V₁, S, V₂, ?_, ?_, ?_⟩
  · refine ⟨hS_card,
      Set.disjoint_left.mpr fun x hx1 hxS ↦ hV₁_sub hx1 hxS,
      ?_,
      Set.disjoint_right.mpr fun x hx2 hxS ↦ hV₂_sub hx2 hxS,
      ?_, ?_⟩
    · rw [Set.disjoint_left]
      intro x hx1 hx2
      obtain ⟨C₁, hC₁, hxC₁⟩ := Set.mem_iUnion₂.mp hx1
      obtain ⟨C₂, hC₂, hxC₂⟩ := Set.mem_iUnion₂.mp hx2
      have hne : C₁ ≠ C₂ := fun h ↦ Finset.disjoint_left.mp hT_disj hC₁ (h ▸ hC₂)
      exact Set.disjoint_left.mp (hdisj_comp hne) hxC₁ hxC₂
    · ext x
      simp only [Set.mem_union, Set.mem_univ, iff_true]
      by_cases hxS : x ∈ S
      · exact Or.inl (Or.inr hxS)
      · let C := (G.induce Sᶜ).connectedComponentMk ⟨x, hxS⟩
        have hC_mem : C ∈ T₁ ∪ T₂ := hT_union ▸ Finset.mem_univ C
        rcases Finset.mem_union.mp hC_mem with h1 | h2
        · exact Or.inl (Or.inl (Set.mem_iUnion₂.mpr ⟨C, h1, ⟨x, hxS⟩, rfl, rfl⟩))
        · exact Or.inr (Set.mem_iUnion₂.mpr ⟨C, h2, ⟨x, hxS⟩, rfl, rfl⟩)
    · intro u v hu hv hadj
      obtain ⟨C₁, hC₁, ⟨u', hu'S⟩, hu'C, rfl⟩ := Set.mem_iUnion₂.mp hu
      obtain ⟨C₂, hC₂, ⟨v', hv'S⟩, hv'C, rfl⟩ := Set.mem_iUnion₂.mp hv
      have hreach : (G.induce Sᶜ).Reachable ⟨u', hu'S⟩ ⟨v', hv'S⟩ :=
        SimpleGraph.Adj.reachable hadj
      have heq_C : C₁ = C₂ := by
        have h1 : (G.induce Sᶜ).connectedComponentMk ⟨u', hu'S⟩ = C₁ := hu'C
        have h2 : (G.induce Sᶜ).connectedComponentMk ⟨v', hv'S⟩ = C₂ := hv'C
        rw [← h1, ← h2]
        exact SimpleGraph.ConnectedComponent.eq.mpr hreach
      exact Finset.disjoint_left.mp hT_disj hC₁ (heq_C ▸ hC₂)
  · rw [hncard_biUnion T₁]; exact hT₁_le
  · rw [hncard_biUnion T₂]; exact hT₂_le

/-! ### Separator-Compressed Graph and Claim `clm:same` (`main.tex:203-238`) -/

/-- Arrival function between two vertices of `V' = S ∪ {s, d}` restricted to one side `U`
(`V₁ ∪ S` or `V₂ ∪ S`) of the separator (`∞` if either endpoint lies outside `U` or `u = v`). -/
noncomputable def separatorSideArrival {V : Type*} (G : TDGraph V) (U V' : Set V)
    (u v : V') : ArrivalFn := by
  classical
  exact if u = v then ArrivalFn.infty
    else if hu : u.1 ∈ U then
      if hv : v.1 ∈ U then (G.induce U).endToEndArrival ⟨u.1, hu⟩ ⟨v.1, hv⟩
      else ArrivalFn.infty
    else ArrivalFn.infty

/-- The compressed graph `G'` on `V' = S ∪ {s, d}` (`main.tex:203`), whose edge arrival function
between distinct `u, v ∈ V'` is the minimum of the two parallel arrival functions derived from
`G[V₁ ∪ S]` and `G[V₂ ∪ S]`. -/
noncomputable def separatorCompressedGraph {V : Type*} (G : TDGraph V)
    (V₁ S V₂ : Set V) (s d : V) : TDGraph (S ∪ ({s, d} : Set V) : Set V) where
  graph := ⊤
  arrival u v :=
    (separatorSideArrival G (V₁ ∪ S) (S ∪ {s, d}) u v).pointMin
      (separatorSideArrival G (V₂ ∪ S) (S ∪ {s, d}) u v)
  arrival_eq_infty_of_not_adj u v h := by
    have huv : u = v := by by_contra hne; exact h hne
    subst huv
    simp only [separatorSideArrival, ↓reduceIte, ArrivalFn.pointMin_infty]

/-- Evaluation formula for `separatorCompressedGraph`'s edge arrival function. -/
theorem separatorCompressedGraph_arrival {V : Type*} (G : TDGraph V)
    (V₁ S V₂ : Set V) (s d : V) (u v : (S ∪ ({s, d} : Set V) : Set V)) :
    (separatorCompressedGraph G V₁ S V₂ s d).arrival u v =
      (separatorSideArrival G (V₁ ∪ S) (S ∪ {s, d}) u v).pointMin
        (separatorSideArrival G (V₂ ∪ S) (S ∪ {s, d}) u v) := by
  rfl

/-- Every `separatorSideArrival` is bounded below by `G.endToEndArrival`. -/
private theorem endToEndArrival_le_separatorSideArrival {V : Type*} (G : TDGraph V)
    (U V' : Set V) (u v : V') :
    G.endToEndArrival u.1 v.1 ≤ separatorSideArrival G U V' u v := by
  classical
  unfold separatorSideArrival
  split_ifs with huv hu hv
  · exact fun _ ↦ by rw [ArrivalFn.infty_apply]; exact le_top
  · exact G.endToEndArrival_le_induce U ⟨u.1, hu⟩ ⟨v.1, hv⟩
  · exact fun _ ↦ by rw [ArrivalFn.infty_apply]; exact le_top
  · exact fun _ ↦ by rw [ArrivalFn.infty_apply]; exact le_top

/-- A walk in `G` whose internal vertices avoid `S` lies entirely in `V₁ ∪ S` or entirely in
`V₂ ∪ S`. -/
private theorem walk_support_subset_side {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {V₁ S V₂ : Set V} (hsep : IsSeparationTriple G k V₁ S V₂) :
    ∀ {u v : V} (p : G.Walk u v),
      (∀ w ∈ p.support.tail.dropLast, w ∉ S) →
      (∀ x ∈ p.support, x ∈ V₁ ∪ S) ∨ (∀ x ∈ p.support, x ∈ V₂ ∪ S) := by
  have hmem_tri : ∀ x : V, x ∈ V₁ ∨ x ∈ S ∨ x ∈ V₂ := by
    intro x
    have hx : x ∈ V₁ ∪ S ∪ V₂ := by rw [hsep.union_eq_univ]; trivial
    rcases hx with (h1 | hS) | h2
    · exact Or.inl h1
    · exact Or.inr (Or.inl hS)
    · exact Or.inr (Or.inr h2)
  have hadj_side : ∀ {x y : V}, G.Adj x y →
      (x ∈ V₁ → y ∈ V₁ ∪ S) ∧ (x ∈ V₂ → y ∈ V₂ ∪ S) := by
    intro x y hadj
    constructor
    · intro hx
      rcases hmem_tri y with h1 | hS | h2
      · exact Or.inl h1
      · exact Or.inr hS
      · exact (hsep.not_adj hx h2 hadj).elim
    · intro hx
      rcases hmem_tri y with h1 | hS | h2
      · exact (hsep.not_adj h1 hx hadj.symm).elim
      · exact Or.inr hS
      · exact Or.inl h2
  intro u v p
  induction p with
  | @nil a =>
    intro _
    rcases hmem_tri a with h1 | hS | h2
    · exact Or.inl fun x hx ↦ by rw [List.mem_singleton.mp hx]; exact Or.inl h1
    · exact Or.inl fun x hx ↦ by rw [List.mem_singleton.mp hx]; exact Or.inr hS
    · exact Or.inr fun x hx ↦ by rw [List.mem_singleton.mp hx]; exact Or.inl h2
  | @cons a b c hab q ih =>
    intro hint
    cases q with
    | nil =>
      rcases hmem_tri a with ha1 | haS | ha2
      · refine Or.inl fun x hx ↦ ?_
        simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
          List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact Or.inl ha1
        · exact (hadj_side hab).1 ha1
      · rcases hmem_tri b with hb1 | hbS | hb2
        · refine Or.inl fun x hx ↦ ?_
          simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
            List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact Or.inr haS
          · exact Or.inl hb1
        · refine Or.inl fun x hx ↦ ?_
          simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
            List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact Or.inr haS
          · exact Or.inr hbS
        · refine Or.inr fun x hx ↦ ?_
          simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
            List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact Or.inr haS
          · exact Or.inl hb2
      · refine Or.inr fun x hx ↦ ?_
        simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
          List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact Or.inl ha2
        · exact (hadj_side hab).2 ha2
    | @cons _ d _ hbd r =>
      -- `b` is an internal vertex of `a - b - d - ... - c`, so `b ∉ S`!
      have hb_not_S : b ∉ S := by
        apply hint b
        simp only [SimpleGraph.Walk.support_cons, List.tail_cons, List.dropLast_cons_of_ne_nil
          (SimpleGraph.Walk.support_ne_nil r), List.mem_cons, true_or]
      have hq_int : ∀ w ∈ (SimpleGraph.Walk.cons hbd r).support.tail.dropLast, w ∉ S := by
        intro w hw
        apply hint w
        simp only [SimpleGraph.Walk.support_cons, List.tail_cons, List.dropLast_cons_of_ne_nil
          (SimpleGraph.Walk.support_ne_nil r), List.mem_cons]
        exact Or.inr hw
      rcases ih hq_int with hq1 | hq2
      · have hb1 : b ∈ V₁ := by
          rcases hq1 b (SimpleGraph.Walk.start_mem_support _) with hbV1 | hbS
          · exact hbV1
          · exact (hb_not_S hbS).elim
        refine Or.inl fun x hx ↦ ?_
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
        rcases hx with rfl | hxq
        · exact (hadj_side hab.symm).1 hb1
        · exact hq1 x hxq
      · have hb2 : b ∈ V₂ := by
          rcases hq2 b (SimpleGraph.Walk.start_mem_support _) with hbV2 | hbS
          · exact hbV2
          · exact (hb_not_S hbS).elim
        refine Or.inr fun x hx ↦ ?_
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
        rcases hx with rfl | hxq
        · exact (hadj_side hab.symm).2 hb2
        · exact hq2 x hxq

/-- Split a walk at any internal vertex `w ∈ p.support.tail.dropLast` into two strictly shorter
nonempty subwalks. -/
private theorem exists_walk_split_internal {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v) {w : V}, w ∈ p.support.tail.dropLast →
      ∃ (p₁ : G.Walk u w) (p₂ : G.Walk w v),
        1 ≤ p₁.length ∧ 1 ≤ p₂.length ∧ p₁.length + p₂.length = p.length ∧ p₁.append p₂ = p
  | _, _, .nil, _, hw => by simp at hw
  | _, _, .cons _ .nil, _, hw => by simp at hw
  | u, v, .cons hab (.cons hbd r), w, hw => by
    simp only [SimpleGraph.Walk.support_cons, List.tail_cons, List.dropLast_cons_of_ne_nil
      (SimpleGraph.Walk.support_ne_nil r), List.mem_cons] at hw
    rcases hw with rfl | hwr
    · refine ⟨.cons hab .nil, .cons hbd r, by simp, by simp, ?_, rfl⟩
      simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil]
      omega
    · obtain ⟨q₁, q₂, h1, h2, hlen, happ⟩ := exists_walk_split_internal (.cons hbd r) hwr
      refine ⟨.cons hab q₁, q₂, by simp, h2, ?_, ?_⟩
      · simp only [SimpleGraph.Walk.length_cons] at hlen ⊢; omega
      · simp only [SimpleGraph.Walk.cons_append, happ]

/-- **Claim `clm:same`** (`main.tex:205-238`): the `s`-to-`d` end-to-end arrival function in the
separator-compressed graph `G'` equals that in `G`. -/
theorem clm_same {V : Type*} [Finite V] (G : TDGraph V) {k : ℕ}
    {V₁ S V₂ : Set V} (hsep : IsSeparationTriple G.graph k V₁ S V₂) (s d : V) :
    (separatorCompressedGraph G V₁ S V₂ s d).endToEndArrival
      ⟨s, Set.mem_union_right S (Set.mem_insert s {d})⟩
      ⟨d, Set.mem_union_right S (Set.mem_insert_of_mem s rfl)⟩ =
      G.endToEndArrival s d := by
  classical
  set V' : Set V := S ∪ {s, d}
  set G' := separatorCompressedGraph G V₁ S V₂ s d
  let s' : V' := ⟨s, Set.mem_union_right S (Set.mem_insert s {d})⟩
  let d' : V' := ⟨d, Set.mem_union_right S (Set.mem_insert_of_mem s rfl)⟩
  apply le_antisymm
  · -- Direction 2: `G'.endToEndArrival s' d' ≤ G.endToEndArrival s d`
    -- By strong induction on `L = p.length`, every walk `p : G.graph.Walk u v` with `u, v ∈ V'`
    -- satisfies `G'.endToEndArrival ⟨u, hu⟩ ⟨v, hv⟩ ≤ G.walkArrival p`.
    have hwalk : ∀ (L : ℕ) {u v : V} (hu : u ∈ V') (hv : v ∈ V') (p : G.graph.Walk u v),
        p.length ≤ L → G'.endToEndArrival ⟨u, hu⟩ ⟨v, hv⟩ ≤ G.walkArrival p := by
      intro L
      induction L using Nat.strong_induction_on with
      | _ L ih =>
        intro u v hu hv p hlen
        by_cases hint : ∃ w ∈ p.support.tail.dropLast, w ∈ S
        · obtain ⟨w, hw_mem, hwS⟩ := hint
          obtain ⟨p₁, p₂, h1, h2, hsum, happ⟩ := exists_walk_split_internal p hw_mem
          have hwV' : w ∈ V' := Set.mem_union_left _ hwS
          have hle1 := ih p₁.length (by omega) hu hwV' p₁ le_rfl
          have hle2 := ih p₂.length (by omega) hwV' hv p₂ le_rfl
          have hcomp : (G'.endToEndArrival ⟨w, hwV'⟩ ⟨v, hv⟩).comp
              (G'.endToEndArrival ⟨u, hu⟩ ⟨w, hwV'⟩) ≤
              (G.walkArrival p₂).comp (G.walkArrival p₁) :=
            ArrivalFn.comp_le_comp hle2 hle1
          rw [← TDGraph.walkArrival_append, happ] at hcomp
          exact (G'.endToEndArrival_triangle ⟨u, hu⟩ ⟨w, hwV'⟩ ⟨v, hv⟩).trans hcomp
        · push Not at hint
          by_cases huv : u = v
          · subst huv
            rw [TDGraph.endToEndArrival_self]
            exact fun t ↦ by rw [ArrivalFn.id_apply]; exact (G.walkArrival p).le_apply t
          · rcases walk_support_subset_side hsep p hint with hsub1 | hsub2
            · have hu1 : u ∈ V₁ ∪ S := hsub1 u (SimpleGraph.Walk.start_mem_support p)
              have hv1 : v ∈ V₁ ∪ S := hsub1 v (SimpleGraph.Walk.end_mem_support p)
              have hne : (⟨u, hu⟩ : V') ≠ ⟨v, hv⟩ := fun h ↦ huv (congrArg Subtype.val h)
              have hstep1 : G'.endToEndArrival ⟨u, hu⟩ ⟨v, hv⟩ ≤ G'.arrival ⟨u, hu⟩ ⟨v, hv⟩ :=
                G'.endToEndArrival_le_arrival ⟨u, hu⟩ ⟨v, hv⟩
              have hstep2 : G'.arrival ⟨u, hu⟩ ⟨v, hv⟩ ≤
                  (G.induce (V₁ ∪ S)).endToEndArrival ⟨u, hu1⟩ ⟨v, hv1⟩ := by
                intro t
                rw [separatorCompressedGraph_arrival, ArrivalFn.pointMin_apply]
                refine (min_le_left _ _).trans ?_
                simp only [separatorSideArrival, hne, ↓reduceIte, hu1, hv1, ↓reduceDIte, le_rfl]
              have hstep3 : (G.induce (V₁ ∪ S)).endToEndArrival ⟨u, hu1⟩ ⟨v, hv1⟩ ≤
                  G.walkArrival p := by
                have hwalk_ind := TDGraph.walkArrival_induce G (V₁ ∪ S) p hsub1
                rw [← hwalk_ind]
                exact (G.induce (V₁ ∪ S)).endToEndArrival_le_walkArrival _
              exact hstep1.trans (hstep2.trans hstep3)
            · have hu2 : u ∈ V₂ ∪ S := hsub2 u (SimpleGraph.Walk.start_mem_support p)
              have hv2 : v ∈ V₂ ∪ S := hsub2 v (SimpleGraph.Walk.end_mem_support p)
              have hne : (⟨u, hu⟩ : V') ≠ ⟨v, hv⟩ := fun h ↦ huv (congrArg Subtype.val h)
              have hstep1 : G'.endToEndArrival ⟨u, hu⟩ ⟨v, hv⟩ ≤ G'.arrival ⟨u, hu⟩ ⟨v, hv⟩ :=
                G'.endToEndArrival_le_arrival ⟨u, hu⟩ ⟨v, hv⟩
              have hstep2 : G'.arrival ⟨u, hu⟩ ⟨v, hv⟩ ≤
                  (G.induce (V₂ ∪ S)).endToEndArrival ⟨u, hu2⟩ ⟨v, hv2⟩ := by
                intro t
                rw [separatorCompressedGraph_arrival, ArrivalFn.pointMin_apply]
                refine (min_le_right _ _).trans ?_
                simp only [separatorSideArrival, hne, ↓reduceIte, hu2, hv2, ↓reduceDIte, le_rfl]
              have hstep3 : (G.induce (V₂ ∪ S)).endToEndArrival ⟨u, hu2⟩ ⟨v, hv2⟩ ≤
                  G.walkArrival p := by
                have hwalk_ind := TDGraph.walkArrival_induce G (V₂ ∪ S) p hsub2
                rw [← hwalk_ind]
                exact (G.induce (V₂ ∪ S)).endToEndArrival_le_walkArrival _
              exact hstep1.trans (hstep2.trans hstep3)
    intro t
    conv_rhs => rw [TDGraph.endToEndArrival_eq_iInf_walk, ArrivalFn.iInf_apply]
    exact le_iInf fun p ↦ hwalk p.length s'.2 d'.2 p le_rfl t
  · -- Direction 1: `G.endToEndArrival s d ≤ G'.endToEndArrival s' d'`
    have hwalk' : ∀ {u v : V'} (p' : G'.graph.Walk u v),
        G.endToEndArrival u.1 v.1 ≤ G'.walkArrival p' := by
      intro u v p'
      induction p' with
      | nil =>
        rw [TDGraph.walkArrival_nil, TDGraph.endToEndArrival_self]
      | @cons a b c hab q ih =>
        rw [TDGraph.walkArrival_cons]
        have hedge : G.endToEndArrival a.1 b.1 ≤ G'.arrival a b := by
          intro t
          rw [separatorCompressedGraph_arrival, ArrivalFn.pointMin_apply]
          exact le_min (endToEndArrival_le_separatorSideArrival G (V₁ ∪ S) V' a b t)
            (endToEndArrival_le_separatorSideArrival G (V₂ ∪ S) V' a b t)
        exact (G.endToEndArrival_triangle a.1 b.1 c.1).trans (ArrivalFn.comp_le_comp ih hedge)
    intro t
    conv_rhs => rw [TDGraph.endToEndArrival_eq_iInf_walk, ArrivalFn.iInf_apply]
    exact le_iInf fun p' ↦ hwalk' p' t

/-- Breakpoint-count corollary of Claim `clm:same` (`main.tex:206`). -/
theorem clm_same_breakpoints {V : Type*} [Finite V] (G : TDGraph V) {k : ℕ}
    {V₁ S V₂ : Set V} (hsep : IsSeparationTriple G.graph k V₁ S V₂) (s d : V) :
    ((separatorCompressedGraph G V₁ S V₂ s d).endToEndArrival
      ⟨s, Set.mem_union_right S (Set.mem_insert s {d})⟩
      ⟨d, Set.mem_union_right S (Set.mem_insert_of_mem s rfl)⟩).breakpointCount =
      (G.endToEndArrival s d).breakpointCount :=
  congrArg ArrivalFn.breakpointCount (clm_same G hsep s d)

/-! ### Acyclic (`treewidth ≤ 1`) Case -/

/-- Breakpoint count of a simple path is bounded by the sum of its edge breakpoint counts over
distinct directed edges, hence by `G.totalEdgeBreakpoints`. -/
private theorem breakpointCount_walkArrival_le_of_isPath {V : Type*} [Fintype V] [DecidableEq V]
    (G : TDGraph V) (hPL : G.IsPLEdges) :
    ∀ {u v : V} (p : G.graph.Walk u v), p.IsPath →
      (G.walkArrival p).breakpointCount ≤
        ∑ a ∈ (p.support.dropLast).toFinset, ∑ b : V, (G.arrival a b).breakpointCount := by
  intro u v p
  induction p with
  | nil =>
    intro _
    rw [TDGraph.walkArrival_nil, ArrivalFn.breakpointCount_id]
    exact Nat.zero_le _
  | @cons a b c hab q ih =>
    intro hp
    have hq_path : q.IsPath := hp.of_cons
    have ha_not_q : a ∉ q.support := by
      have hnd := hp.support_nodup
      rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1
    have ha_not_dl : a ∉ (q.support.dropLast).toFinset := by
      rw [List.mem_toFinset]
      exact fun h ↦ ha_not_q (List.dropLast_subset _ h)
    have hpl_q : (G.walkArrival q).IsPiecewiseLinear := by
      clear ih ha_not_q ha_not_dl hp hq_path hab
      induction q with
      | nil => rw [TDGraph.walkArrival_nil]; exact ArrivalFn.isPiecewiseLinear_id
      | cons _ _ ihq =>
        rw [TDGraph.walkArrival_cons]
        exact ArrivalFn.IsPiecewiseLinear.comp ihq (hPL.apply _ _)
    rw [TDGraph.walkArrival_cons]
    have hcomp := ArrivalFn.breakpointCount_comp_le hpl_q (hPL.apply a b)
    have hdl : ((SimpleGraph.Walk.cons hab q).support.dropLast).toFinset =
        insert a (q.support.dropLast).toFinset := by
      ext x
      simp only [SimpleGraph.Walk.support_cons, List.dropLast_cons_of_ne_nil
        (SimpleGraph.Walk.support_ne_nil q), List.toFinset_cons, Finset.mem_insert]
    rw [hdl, Finset.sum_insert ha_not_dl]
    have hab_le : (G.arrival a b).breakpointCount ≤ ∑ x : V, (G.arrival a x).breakpointCount :=
      Finset.single_le_sum (f := fun x ↦ (G.arrival a x).breakpointCount)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ b)
    have ihq := ih hq_path
    omega

/-- In any forest (`G.graph.treewidth ≤ 1`), every end-to-end arrival function has at most
`G.totalEdgeBreakpoints` (hence at most `G.totalPieces`) breakpoints. -/
theorem breakpointCount_le_totalEdgeBreakpoints_of_treewidth_le_one {V : Type*} [Fintype V]
    (G : TDGraph V) (hPL : G.IsPLEdges) (hw : G.graph.treewidth ≤ 1) (s d : V) :
    (G.endToEndArrival s d).breakpointCount ≤ G.totalEdgeBreakpoints := by
  classical
  have hacyc : G.graph.IsAcyclic := SimpleGraph.treewidth_le_one_iff_isAcyclic.mp hw
  by_cases hreach : G.graph.Reachable s d
  · obtain ⟨p, hp⟩ := hreach.exists_isPath
    have hEq : G.endToEndArrival s d = G.walkArrival p := by
      apply le_antisymm
      · exact G.endToEndArrival_le_walkArrival p
      · intro t
        rw [TDGraph.endToEndArrival_eq_iInf_walk, ArrivalFn.iInf_apply]
        refine le_iInf fun q ↦ ?_
        have huniq : (⟨q.bypass, q.bypass_isPath⟩ : G.graph.Path s d) = ⟨p, hp⟩ :=
          (hacyc.subsingleton_path s d).elim _ _
        have hqeq : q.bypass = p := congrArg Subtype.val huniq
        rw [← hqeq]
        exact G.walkArrival_bypass_le q t
    rw [hEq, TDGraph.totalEdgeBreakpoints_eq]
    exact (breakpointCount_walkArrival_le_of_isPath G hPL p hp).trans
      (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _)
  · rw [G.endToEndArrival_eq_infty_of_not_reachable hreach, ArrivalFn.breakpointCount_infty]
    exact Nat.zero_le _

/-! ### Analytic Helpers for the Recurrence in Theorem `thm:bounds` -/

/-- `3 * Nat.clog 2 n ≤ 10 * Real.log n` for `2 ≤ n`. -/
private theorem three_mul_clog_le_ten_log {n : ℕ} (hn : 2 ≤ n) :
    (3 * Nat.clog 2 n : ℝ) ≤ 10 * Real.log (n : ℝ) := by
  have hn_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog2 : (0.69 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hlogn_ge : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) hn_r
  have hclog_pos : 1 ≤ Nat.clog 2 n := by
    by_contra h0
    have hz : Nat.clog 2 n = 0 := by omega
    have h1 := Nat.le_pow_clog (by norm_num : 1 < 2) n
    rw [hz, pow_zero] at h1
    omega
  have hlt_pow : (2 : ℕ) ^ (Nat.clog 2 n - 1) < n :=
    (Nat.lt_clog_iff_pow_lt (by norm_num : 1 < 2)).mp
      (show Nat.clog 2 n - 1 < Nat.clog 2 n by omega)
  have hlt_r : (2 : ℝ) ^ (Nat.clog 2 n - 1 : ℕ) < (n : ℝ) := by exact_mod_cast hlt_pow
  have hlog_lt : ((Nat.clog 2 n - 1 : ℕ) : ℝ) * Real.log 2 < Real.log (n : ℝ) := by
    rw [← Real.log_pow]
    exact Real.log_lt_log (by positivity) hlt_r
  have hsub_cast : ((Nat.clog 2 n - 1 : ℕ) : ℝ) = (Nat.clog 2 n : ℝ) - 1 := by
    rw [Nat.cast_sub hclog_pos, Nat.cast_one]
  rw [hsub_cast] at hlog_lt
  nlinarith

/-- Base-case bound: for `2 ≤ w`, `2 ≤ n ≤ 6 * (w + 1)`,
`2 * (2 * n ^ 2) ^ Nat.clog 2 n ≤ n ^ (1000 * (Real.log w) ^ 2)`. -/
private theorem base_bound_rpow {w n : ℕ} (hw : 2 ≤ w) (hn2 : 2 ≤ n) (hn : n ≤ 6 * (w + 1)) :
    (2 * (2 * (n : ℝ) ^ 2) ^ Nat.clog 2 n) ≤ (n : ℝ) ^ (1000 * (Real.log (w : ℝ)) ^ 2) := by
  have hn_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hw_r : (2 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
  have h2n2 : 2 * (n : ℝ) ^ 2 ≤ (n : ℝ) ^ (3 : ℕ) := by nlinarith
  have hpow1 : 2 * (2 * (n : ℝ) ^ 2) ^ Nat.clog 2 n ≤
      (n : ℝ) ^ (1 + 3 * Nat.clog 2 n) := by
    calc
      2 * (2 * (n : ℝ) ^ 2) ^ Nat.clog 2 n
          ≤ (n : ℝ) * ((n : ℝ) ^ (3 : ℕ)) ^ Nat.clog 2 n :=
            mul_le_mul hn_r (pow_le_pow_left₀ (by positivity) h2n2 _) (by positivity) (by linarith)
      _ = (n : ℝ) ^ (1 + 3 * Nat.clog 2 n) := by rw [← pow_mul, pow_add, pow_one]
  refine hpow1.trans ?_
  rw [← Real.rpow_natCast]
  refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
  have hlog2 : (0.69 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hlogw_ge : Real.log 2 ≤ Real.log (w : ℝ) := Real.log_le_log (by norm_num) hw_r
  have hlogn_ge : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) hn_r
  have hclog := three_mul_clog_le_ten_log hn2
  -- `n ≤ 6 * (w + 1) ≤ w ^ 5` for `w ≥ 2`, so `Real.log n ≤ 5 * Real.log w`
  have hn_le_w5 : (n : ℝ) ≤ (w : ℝ) ^ (5 : ℕ) := by
    have hnat : n ≤ w ^ 5 := by
      have h1 : 6 * (w + 1) ≤ 9 * w := by omega
      have h2 : 9 ≤ w ^ 4 := by
        calc 9 ≤ 2 ^ 4 := by norm_num
        _ ≤ w ^ 4 := Nat.pow_le_pow_left hw 4
      calc n ≤ 9 * w := hn.trans h1
      _ ≤ w ^ 4 * w := Nat.mul_le_mul_right w h2
      _ = w ^ 5 := by ring
    exact_mod_cast hnat
  have hlogn_le : Real.log (n : ℝ) ≤ 5 * Real.log (w : ℝ) := by
    calc Real.log (n : ℝ) ≤ Real.log ((w : ℝ) ^ (5 : ℕ)) :=
          Real.log_le_log (by linarith) hn_le_w5
    _ = 5 * Real.log (w : ℝ) := by rw [Real.log_pow]; norm_num
  push_cast
  nlinarith

/-- Inductive-step factor bound: for `2 ≤ w`,
`((2 * (w + 3) ^ 2 + 1) * (6 * (2 * (w + 3) ^ 2) ^ Nat.clog 2 (w + 3)) : ℝ) ≤
  (6 / 5 : ℝ) ^ (1000 * (Real.log (w : ℝ)) ^ 2)`. -/
private theorem step_factor_le_rpow {w : ℕ} (hw : 2 ≤ w) :
    ((2 * (w + 3) ^ 2 + 1 : ℝ) *
      (6 * (2 * (w + 3 : ℝ) ^ 2) ^ Nat.clog 2 (w + 3))) ≤
      (6 / 5 : ℝ) ^ (1000 * (Real.log (w : ℝ)) ^ 2) := by
  set u : ℕ := w + 3
  have hu5 : 5 ≤ u := by omega
  have hu_r : (5 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu5
  have hw_r : (2 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
  have hlog2 : (0.69 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hlogw_ge : Real.log 2 ≤ Real.log (w : ℝ) := Real.log_le_log (by norm_num) hw_r
  -- Bound LHS by `u ^ (5 + 3 * Nat.clog 2 u)`
  have hpre : (2 * (u : ℝ) ^ 2 + 1) * 6 ≤ (u : ℝ) ^ (5 : ℕ) := by
    have h1 : 2 * (u : ℝ) ^ 2 + 1 ≤ 3 * (u : ℝ) ^ 2 := by nlinarith
    have h2 : 18 ≤ (u : ℝ) ^ (3 : ℕ) := by
      have : (5 : ℝ) ^ (3 : ℕ) ≤ (u : ℝ) ^ (3 : ℕ) := pow_le_pow_left₀ (by norm_num) hu_r 3
      norm_num at this; linarith
    calc (2 * (u : ℝ) ^ 2 + 1) * 6 ≤ 3 * (u : ℝ) ^ 2 * 6 := by linarith
    _ = 18 * (u : ℝ) ^ 2 := by ring
    _ ≤ (u : ℝ) ^ (3 : ℕ) * (u : ℝ) ^ 2 := by nlinarith
    _ = (u : ℝ) ^ (5 : ℕ) := by ring
  have h2u2 : 2 * (u : ℝ) ^ 2 ≤ (u : ℝ) ^ (3 : ℕ) := by nlinarith
  have hlhs_le : ((2 * (w + 3) ^ 2 + 1 : ℝ) *
      (6 * (2 * (w + 3 : ℝ) ^ 2) ^ Nat.clog 2 (w + 3))) ≤
      (u : ℝ) ^ (5 + 3 * Nat.clog 2 u) := by
    have hcast : (w + 3 : ℝ) = (u : ℝ) := by push_cast [u]; ring
    rw [hcast]
    calc (2 * (u : ℝ) ^ 2 + 1) * (6 * (2 * (u : ℝ) ^ 2) ^ Nat.clog 2 u)
        = ((2 * (u : ℝ) ^ 2 + 1) * 6) * (2 * (u : ℝ) ^ 2) ^ Nat.clog 2 u := by ring
    _ ≤ (u : ℝ) ^ (5 : ℕ) * ((u : ℝ) ^ (3 : ℕ)) ^ Nat.clog 2 u :=
          mul_le_mul hpre (pow_le_pow_left₀ (by positivity) h2u2 _) (by positivity) (by positivity)
    _ = (u : ℝ) ^ (5 + 3 * Nat.clog 2 u) := by rw [← pow_mul, pow_add]
  refine hlhs_le.trans ?_
  -- Take logs: suffices `(5 + 3 * clog 2 u) * log u ≤ 1000 * (log w)^2 * log (6 / 5)`
  rw [← Real.exp_log (by positivity : (0 : ℝ) < (u : ℝ) ^ (5 + 3 * Nat.clog 2 u)),
    Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 6 / 5)]
  apply Real.exp_le_exp.mpr
  rw [Real.log_pow]
  -- `1 / 6 ≤ Real.log (6 / 5)` from `Real.add_one_le_exp (-1 / 6)`
  have hlog65 : (1 / 6 : ℝ) ≤ Real.log (6 / 5 : ℝ) := by
    have hexp : (5 / 6 : ℝ) ≤ Real.exp (-(1 / 6 : ℝ)) := by
      have := Real.add_one_le_exp (-(1 / 6 : ℝ)); linarith
    have hexp' : Real.exp (1 / 6 : ℝ) ≤ 6 / 5 := by
      rw [Real.exp_neg] at hexp
      have hpos : (0 : ℝ) < Real.exp (1 / 6 : ℝ) := Real.exp_pos _
      rw [le_inv_comm₀ (by norm_num) hpos] at hexp
      linarith
    calc (1 / 6 : ℝ) = Real.log (Real.exp (1 / 6 : ℝ)) := (Real.log_exp _).symm
    _ ≤ Real.log (6 / 5 : ℝ) := Real.log_le_log (Real.exp_pos _) hexp'
  have hclog := three_mul_clog_le_ten_log (show 2 ≤ u by omega)
  have hlogu_ge : (1 : ℝ) ≤ Real.log (u : ℝ) := by
    have h4u : (4 : ℝ) ≤ (u : ℝ) := by linarith
    have h4 : Real.log 4 ≤ Real.log (u : ℝ) := Real.log_le_log (by norm_num) h4u
    have h4eq : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
    linarith
  have hu_le_w3 : (u : ℝ) ≤ (w : ℝ) ^ (3 : ℕ) := by
    have hnat : u ≤ w ^ 3 := by
      have h1 : w + 3 ≤ 3 * w := by omega
      have h2 : 3 ≤ w ^ 2 := by nlinarith
      calc u ≤ 3 * w := h1
      _ ≤ w ^ 2 * w := Nat.mul_le_mul_right w h2
      _ = w ^ 3 := by ring
    exact_mod_cast hnat
  have hlogu_le : Real.log (u : ℝ) ≤ 3 * Real.log (w : ℝ) := by
    calc Real.log (u : ℝ) ≤ Real.log ((w : ℝ) ^ (3 : ℕ)) :=
          Real.log_le_log (by linarith) hu_le_w3
    _ = 3 * Real.log (w : ℝ) := by rw [Real.log_pow]; norm_num
  have hleft_le : ((5 + 3 * Nat.clog 2 u : ℕ) : ℝ) * Real.log (u : ℝ) ≤
      15 * (Real.log (u : ℝ)) ^ 2 := by
    push_cast
    nlinarith
  have hsq_le : (Real.log (u : ℝ)) ^ 2 ≤ 9 * (Real.log (w : ℝ)) ^ 2 := by nlinarith
  nlinarith

/-! ### Core Strong-Induction Engine and Theorem `thm:bounds` (`main.tex:191-248`) -/

/-- Unified separator-induction engine proving `pieceCount ≤ K * n ^ (1000 * (Real.log w) ^ 2)`
for any hereditary class `P` of piecewise-linear graphs (`w ≥ 2`) whose small instances
(`n ≤ 6 * (w + 1)`) satisfy the base-case bound with factor `K ≥ 1`. -/
private theorem pieceCount_le_of_hereditary_separator.{u} {w K : ℕ} (hw : 2 ≤ w) (hK : 1 ≤ K)
    (P : ∀ {W : Type u}, [Fintype W] → TDGraph W → Prop)
    (hP_pl : ∀ {W : Type u} [Fintype W] (H : TDGraph W), P H → H.IsPLEdges)
    (hP_induce : ∀ {W : Type u} [Fintype W] (H : TDGraph W) (U : Set W) [Fintype U],
      P H → P (H.induce U))
    (hbase : ∀ {W : Type u} [Fintype W] (H : TDGraph W) (s d : W),
      P H → H.graph.treewidth ≤ w → Fintype.card W ≤ 6 * (w + 1) →
      (H.endToEndArrival s d).pieceCount ≤
        K * (2 * (2 * Fintype.card W ^ 2) ^ Nat.clog 2 (Fintype.card W))) :
    ∀ (n : ℕ) {W : Type u} [Fintype W] (H : TDGraph W) (s d : W),
      Fintype.card W = n → P H → H.graph.treewidth ≤ w →
      ((H.endToEndArrival s d).pieceCount : ℝ) ≤
        (K : ℝ) * (n : ℝ) ^ (1000 * (Real.log (w : ℝ)) ^ 2) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro W _ H s d hn hPH htw
    have hn_pos : 1 ≤ n := by rw [← hn]; exact Fintype.card_pos_iff.mpr ⟨s⟩
    by_cases hsmall : n ≤ 6 * (w + 1)
    · -- Base case (`1 ≤ n ≤ 6 * (w + 1)`)
      by_cases hn1 : n = 1
      · have hsd : s = d := Fintype.card_le_one_iff.mp (by omega) s d
        subst hsd
        rw [TDGraph.endToEndArrival_self, ArrivalFn.pieceCount_eq, ArrivalFn.breakpointCount_id,
          hn1]
        simp only [zero_add, Nat.cast_one, Real.one_rpow, mul_one]
        exact_mod_cast hK
      · have hn2 : 2 ≤ n := by omega
        have hb := hbase H s d hPH htw (hn.symm ▸ hsmall)
        rw [hn] at hb
        have hbr : ((H.endToEndArrival s d).pieceCount : ℝ) ≤
            (K : ℝ) * (2 * (2 * (n : ℝ) ^ 2) ^ Nat.clog 2 n) := by exact_mod_cast hb
        exact hbr.trans (mul_le_mul_of_nonneg_left (base_bound_rpow hw hn2 hsmall) (by positivity))
    · -- Inductive step (`n > 6 * (w + 1)`)
      push Not at hsmall
      obtain ⟨V₁, S, V₂, hsep, hV₁_card, hV₂_card⟩ :=
        exists_balanced_separation_of_treewidth H.graph htw
      rw [hn] at hV₁_card hV₂_card
      have hS_le : S.ncard ≤ w + 1 := hsep.ncard_le
      have hU₁_le : 6 * (V₁ ∪ S).ncard ≤ 5 * n := by
        have h1 := Set.ncard_union_le V₁ S
        omega
      have hU₂_le : 6 * (V₂ ∪ S).ncard ≤ 5 * n := by
        have h1 := Set.ncard_union_le V₂ S
        omega
      let V' : Set W := S ∪ {s, d}
      let _ : Fintype V' := Fintype.ofFinite V'
      let _ : Fintype (V₁ ∪ S : Set W) := Fintype.ofFinite _
      let _ : Fintype (V₂ ∪ S : Set W) := Fintype.ofFinite _
      have hV'_card : Fintype.card V' ≤ w + 3 := by
        rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
        have h1 := Set.ncard_union_le S ({s, d} : Set W)
        have h2 : ({s, d} : Set W).ncard ≤ 2 := by
          have := Set.ncard_insert_le s ({d} : Set W)
          rw [Set.ncard_singleton] at this
          exact this
        dsimp only [V']
        omega
      have hU₁_lt : Fintype.card (V₁ ∪ S : Set W) < n := by
        have hEq : Fintype.card (V₁ ∪ S : Set W) = (V₁ ∪ S).ncard := by
          rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
        omega
      have hU₂_lt : Fintype.card (V₂ ∪ S : Set W) < n := by
        have hEq : Fintype.card (V₂ ∪ S : Set W) = (V₂ ∪ S).ncard := by
          rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
        omega
      have hU₁_frac : 6 * Fintype.card (V₁ ∪ S : Set W) ≤ 5 * n := by
        have hEq : Fintype.card (V₁ ∪ S : Set W) = (V₁ ∪ S).ncard := by
          rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
        omega
      have hU₂_frac : 6 * Fintype.card (V₂ ∪ S : Set W) ≤ 5 * n := by
        have hEq : Fintype.card (V₂ ∪ S : Set W) = (V₂ ∪ S).ncard := by
          rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
        omega
      -- Bound every edge of `A₁` and `A₂` by `K * (5 * n / 6) ^ (1000 * (log w)^2)`
      set B_side : ℝ := (K : ℝ) * ((5 / 6 : ℝ) * (n : ℝ)) ^ (1000 * (Real.log (w : ℝ)) ^ 2)
      have hB_side_ge1 : (1 : ℝ) ≤ B_side := by
        have hK_r : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
        have h56 : (1 : ℝ) ≤ (5 / 6 : ℝ) * (n : ℝ) := by
          have : (18 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 18 ≤ n by omega)
          linarith
        have hpow : (1 : ℝ) ≤ ((5 / 6 : ℝ) * (n : ℝ)) ^ (1000 * (Real.log (w : ℝ)) ^ 2) :=
          Real.one_le_rpow h56 (by positivity)
        nlinarith
      let A₁ := separatorSideArrival H (V₁ ∪ S) V'
      let A₂ := separatorSideArrival H (V₂ ∪ S) V'
      have hPL₁ : ∀ u v : V', (A₁ u v).IsPiecewiseLinear := by
        intro u v
        dsimp only [A₁, separatorSideArrival]
        split_ifs
        · exact ArrivalFn.isPiecewiseLinear_infty
        · exact (H.induce (V₁ ∪ S)).isPiecewiseLinear_endToEndArrival
            ((hP_pl H hPH).induce (V₁ ∪ S)) _ _
        · exact ArrivalFn.isPiecewiseLinear_infty
        · exact ArrivalFn.isPiecewiseLinear_infty
      have hPL₂ : ∀ u v : V', (A₂ u v).IsPiecewiseLinear := by
        intro u v
        dsimp only [A₂, separatorSideArrival]
        split_ifs
        · exact ArrivalFn.isPiecewiseLinear_infty
        · exact (H.induce (V₂ ∪ S)).isPiecewiseLinear_endToEndArrival
            ((hP_pl H hPH).induce (V₂ ∪ S)) _ _
        · exact ArrivalFn.isPiecewiseLinear_infty
        · exact ArrivalFn.isPiecewiseLinear_infty
      have hA₁_le : ∀ u v : V', ((A₁ u v).breakpointCount : ℝ) ≤ B_side := by
        intro u v
        dsimp only [A₁, separatorSideArrival]
        split_ifs with huv hu hv
        · rw [ArrivalFn.breakpointCount_infty, Nat.cast_zero]; linarith
        · have htw1 : (H.induce (V₁ ∪ S)).graph.treewidth ≤ w :=
            (treewidth_induce_le H.graph (V₁ ∪ S)).trans htw
          have hih := ih (Fintype.card (V₁ ∪ S : Set W)) hU₁_lt (H.induce (V₁ ∪ S))
            ⟨u.1, hu⟩ ⟨v.1, hv⟩ rfl (hP_induce H (V₁ ∪ S) hPH) htw1
          have hbp_le :
              (((H.induce (V₁ ∪ S)).endToEndArrival ⟨u.1, hu⟩ ⟨v.1, hv⟩).breakpointCount : ℝ) ≤
              (((H.induce (V₁ ∪ S)).endToEndArrival ⟨u.1, hu⟩ ⟨v.1, hv⟩).pieceCount : ℝ) := by
            rw [ArrivalFn.pieceCount_eq]; push_cast; linarith
          have hbase_le : (Fintype.card (V₁ ∪ S : Set W) : ℝ) ≤ (5 / 6 : ℝ) * (n : ℝ) := by
            have h1 : (6 * Fintype.card (V₁ ∪ S : Set W) : ℝ) ≤ (5 * n : ℝ) := by
              exact_mod_cast hU₁_frac
            linarith
          have hrpow_le :
              (Fintype.card (V₁ ∪ S : Set W) : ℝ) ^ (1000 * (Real.log (w : ℝ)) ^ 2) ≤
              ((5 / 6 : ℝ) * (n : ℝ)) ^ (1000 * (Real.log (w : ℝ)) ^ 2) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hbase_le (by positivity)
          exact hbp_le.trans (hih.trans (mul_le_mul_of_nonneg_left hrpow_le (by positivity)))
        · rw [ArrivalFn.breakpointCount_infty, Nat.cast_zero]; linarith
        · rw [ArrivalFn.breakpointCount_infty, Nat.cast_zero]; linarith
      have hA₂_le : ∀ u v : V', ((A₂ u v).breakpointCount : ℝ) ≤ B_side := by
        intro u v
        dsimp only [A₂, separatorSideArrival]
        split_ifs with huv hu hv
        · rw [ArrivalFn.breakpointCount_infty, Nat.cast_zero]; linarith
        · have htw2 : (H.induce (V₂ ∪ S)).graph.treewidth ≤ w :=
            (treewidth_induce_le H.graph (V₂ ∪ S)).trans htw
          have hih := ih (Fintype.card (V₂ ∪ S : Set W)) hU₂_lt (H.induce (V₂ ∪ S))
            ⟨u.1, hu⟩ ⟨v.1, hv⟩ rfl (hP_induce H (V₂ ∪ S) hPH) htw2
          have hbp_le :
              (((H.induce (V₂ ∪ S)).endToEndArrival ⟨u.1, hu⟩ ⟨v.1, hv⟩).breakpointCount : ℝ) ≤
              (((H.induce (V₂ ∪ S)).endToEndArrival ⟨u.1, hu⟩ ⟨v.1, hv⟩).pieceCount : ℝ) := by
            rw [ArrivalFn.pieceCount_eq]; push_cast; linarith
          have hbase_le : (Fintype.card (V₂ ∪ S : Set W) : ℝ) ≤ (5 / 6 : ℝ) * (n : ℝ) := by
            have h1 : (6 * Fintype.card (V₂ ∪ S : Set W) : ℝ) ≤ (5 * n : ℝ) := by
              exact_mod_cast hU₂_frac
            linarith
          have hrpow_le :
              (Fintype.card (V₂ ∪ S : Set W) : ℝ) ^ (1000 * (Real.log (w : ℝ)) ^ 2) ≤
              ((5 / 6 : ℝ) * (n : ℝ)) ^ (1000 * (Real.log (w : ℝ)) ^ 2) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hbase_le (by positivity)
          exact hbp_le.trans (hih.trans (mul_le_mul_of_nonneg_left hrpow_le (by positivity)))
        · rw [ArrivalFn.breakpointCount_infty, Nat.cast_zero]; linarith
        · rw [ArrivalFn.breakpointCount_infty, Nat.cast_zero]; linarith
      -- Apply `clm_same` + `lem_k_times_more_twoParallel` on `G' = separatorCompressedGraph`
      let G' := separatorCompressedGraph H V₁ S V₂ s d
      let s' : V' := ⟨s, Set.mem_union_right S (Set.mem_insert s {d})⟩
      let d' : V' := ⟨d, Set.mem_union_right S (Set.mem_insert_of_mem s rfl)⟩
      have hsame : H.endToEndArrival s d = G'.endToEndArrival s' d' := (clm_same H hsep s d).symm
      have h2p := lem_k_times_more_twoParallel G' A₁ A₂ hPL₁ hPL₂
        (fun u v ↦ separatorCompressedGraph_arrival H V₁ S V₂ s d u v) s' d'
      rw [← hsame] at h2p
      have h2p_r : ((H.endToEndArrival s d).pieceCount : ℝ) ≤
          (((∑ u : V', ∑ v : V', (A₁ u v).breakpointCount : ℕ) : ℝ) +
           ((∑ u : V', ∑ v : V', (A₂ u v).breakpointCount : ℕ) : ℝ) + 1) *
            (6 * (2 * (Fintype.card V' : ℝ) ^ 2) ^ Nat.clog 2 (Fintype.card V')) := by
        exact_mod_cast h2p
      have hsum₁ : ((∑ u : V', ∑ v : V', (A₁ u v).breakpointCount : ℕ) : ℝ) ≤
          (w + 3 : ℝ) ^ 2 * B_side := by
        push_cast
        calc ∑ u : V', ∑ v : V', ((A₁ u v).breakpointCount : ℝ)
            ≤ ∑ _u : V', ∑ _v : V', B_side :=
              Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ hA₁_le u v
        _ = (Fintype.card V' : ℝ) ^ 2 * B_side := by
              simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
        _ ≤ (w + 3 : ℝ) ^ 2 * B_side := by
              have hcard_r : (Fintype.card V' : ℝ) ≤ (w + 3 : ℝ) := by exact_mod_cast hV'_card
              exact mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard_r 2) (by linarith)
      have hsum₂ : ((∑ u : V', ∑ v : V', (A₂ u v).breakpointCount : ℕ) : ℝ) ≤
          (w + 3 : ℝ) ^ 2 * B_side := by
        push_cast
        calc ∑ u : V', ∑ v : V', ((A₂ u v).breakpointCount : ℝ)
            ≤ ∑ _u : V', ∑ _v : V', B_side :=
              Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ hA₂_le u v
        _ = (Fintype.card V' : ℝ) ^ 2 * B_side := by
              simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
        _ ≤ (w + 3 : ℝ) ^ 2 * B_side := by
              have hcard_r : (Fintype.card V' : ℝ) ≤ (w + 3 : ℝ) := by exact_mod_cast hV'_card
              exact mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard_r 2) (by linarith)
      have hV'_r : (Fintype.card V' : ℝ) ≤ (w + 3 : ℝ) := by exact_mod_cast hV'_card
      have hclog_le : Nat.clog 2 (Fintype.card V') ≤ Nat.clog 2 (w + 3) :=
        Nat.clog_mono_right 2 hV'_card
      have h1_le_base : (1 : ℝ) ≤ 2 * (w + 3 : ℝ) ^ 2 := by nlinarith
      have hpow_V' :
          (6 * (2 * (Fintype.card V' : ℝ) ^ 2) ^ Nat.clog 2 (Fintype.card V')) ≤
          (6 * (2 * (w + 3 : ℝ) ^ 2) ^ Nat.clog 2 (w + 3)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        calc (2 * (Fintype.card V' : ℝ) ^ 2) ^ Nat.clog 2 (Fintype.card V')
            ≤ (2 * (w + 3 : ℝ) ^ 2) ^ Nat.clog 2 (Fintype.card V') :=
              pow_le_pow_left₀ (by positivity)
                (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hV'_r 2)
                  (by norm_num)) _
        _ ≤ (2 * (w + 3 : ℝ) ^ 2) ^ Nat.clog 2 (w + 3) :=
              pow_le_pow_right₀ h1_le_base hclog_le
      have hfactor := step_factor_le_rpow hw
      have hcombine : ((H.endToEndArrival s d).pieceCount : ℝ) ≤
          (6 / 5 : ℝ) ^ (1000 * (Real.log (w : ℝ)) ^ 2) * B_side := by
        calc ((H.endToEndArrival s d).pieceCount : ℝ)
            ≤ ((2 * (w + 3 : ℝ) ^ 2 + 1) * B_side) *
                (6 * (2 * (w + 3 : ℝ) ^ 2) ^ Nat.clog 2 (w + 3)) := by
              refine h2p_r.trans (mul_le_mul (by linarith) hpow_V' (by positivity) (by positivity))
        _ = ((2 * (w + 3 : ℝ) ^ 2 + 1) *
              (6 * (2 * (w + 3 : ℝ) ^ 2) ^ Nat.clog 2 (w + 3))) * B_side := by ring
        _ ≤ (6 / 5 : ℝ) ^ (1000 * (Real.log (w : ℝ)) ^ 2) * B_side :=
              mul_le_mul_of_nonneg_right hfactor (by linarith)
      refine hcombine.trans (le_of_eq ?_)
      dsimp only [B_side]
      have hrpow_mul :
          (6 / 5 : ℝ) ^ (1000 * (Real.log (w : ℝ)) ^ 2) *
            ((5 / 6 : ℝ) * (n : ℝ)) ^ (1000 * (Real.log (w : ℝ)) ^ 2) =
          (n : ℝ) ^ (1000 * (Real.log (w : ℝ)) ^ 2) := by
        rw [← Real.mul_rpow (by norm_num) (by positivity)]
        congr 1
        ring
      calc (6 / 5 : ℝ) ^ (1000 * (Real.log (w : ℝ)) ^ 2) *
            ((K : ℝ) * ((5 / 6 : ℝ) * (n : ℝ)) ^ (1000 * (Real.log (w : ℝ)) ^ 2))
          = (K : ℝ) * ((6 / 5 : ℝ) ^ (1000 * (Real.log (w : ℝ)) ^ 2) *
              ((5 / 6 : ℝ) * (n : ℝ)) ^ (1000 * (Real.log (w : ℝ)) ^ 2)) := by ring
      _ = (K : ℝ) * (n : ℝ) ^ (1000 * (Real.log (w : ℝ)) ^ 2) := by rw [hrpow_mul]

/-- **Linear-edge version of Theorem `thm:bounds`** (`main.tex:247`): for any `n`-vertex graph of
treewidth at most `w` with linear edge arrival functions, every end-to-end arrival function has at
most `n ^ (1000 * (Real.log w) ^ 2)` pieces (and breakpoints), i.e., `b_w(n) = n ^ O(log^2 w)`. -/
theorem thm_bounds_linear {V : Type*} [Fintype V] (G : TDGraph V)
    (hlin : G.IsLinearEdges) {w : ℕ} (hw : G.graph.treewidth ≤ w) (s d : V) :
    ((G.endToEndArrival s d).pieceCount : ℝ) ≤
      (Fintype.card V : ℝ) ^ (1000 * (Real.log (w : ℝ)) ^ 2) := by
  by_cases hw2 : 2 ≤ w
  · have h := pieceCount_le_of_hereditary_separator hw2 (K := 1) le_rfl
      (P := fun {_} _ H ↦ H.IsLinearEdges)
      (fun _ hH ↦ hH.isPLEdges)
      (fun _ U _ hH ↦ hH.induce U)
      (fun H s' d' hH _ _ ↦ by
        rw [one_mul]
        exact (thm_n_to_the_log_n_pieces H hH s' d').trans (Nat.le_mul_of_pos_left _ (by norm_num)))
      (Fintype.card V) G s d rfl hlin hw
    simpa only [Nat.cast_one, one_mul] using h
  · -- `w ≤ 1`: forest, so `G.graph.IsAcyclic` and every edge has `0` breakpoints!
    have hbp : (G.endToEndArrival s d).breakpointCount ≤ G.totalEdgeBreakpoints :=
      breakpointCount_le_totalEdgeBreakpoints_of_treewidth_le_one G hlin.isPLEdges (by omega) s d
    have hzero : G.totalEdgeBreakpoints = 0 := by
      rw [TDGraph.totalEdgeBreakpoints_eq]
      exact Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦
        ArrivalFn.breakpointCount_eq_zero_of_isLinear (hlin.apply u v)
    have hbp0 : (G.endToEndArrival s d).breakpointCount = 0 := by omega
    rw [ArrivalFn.pieceCount_eq, hbp0, zero_add, Nat.cast_one]
    have hlog0 : Real.log (w : ℝ) = 0 := by
      have hw01 : w = 0 ∨ w = 1 := by omega
      rcases hw01 with rfl | rfl <;> simp
    rw [hlog0]
    simp

/-- **Piece-count version of Theorem `thm:bounds`** (`main.tex:191-193`): for any `n`-vertex graph
of treewidth at most `w` with piecewise-linear edge arrival functions and `K = max 1 G.totalPieces`
linear pieces, every end-to-end arrival function has at most `K * n ^ (1000 * (Real.log w) ^ 2)`
pieces. -/
theorem thm_bounds_pieceCount {V : Type*} [Fintype V] (G : TDGraph V)
    (hPL : G.IsPLEdges) {w : ℕ} (hw : G.graph.treewidth ≤ w) (s d : V) :
    ((G.endToEndArrival s d).pieceCount : ℝ) ≤
      (max 1 G.totalPieces : ℝ) * (Fintype.card V : ℝ) ^ (1000 * (Real.log (w : ℝ)) ^ 2) := by
  by_cases hw2 : 2 ≤ w
  · set K := max 1 G.totalPieces
    have hK : 1 ≤ K := le_max_left 1 _
    have h := pieceCount_le_of_hereditary_separator hw2 hK
      (P := fun {_} _ H ↦ H.IsPLEdges ∧ H.totalPieces ≤ K)
      (fun _ hH ↦ hH.1)
      (fun H U _ hH ↦ ⟨hH.1.induce U, (H.totalPieces_induce_le U).trans hH.2⟩)
      (fun {W'} _ H s' d' hH _ _ ↦ by
        have h1 := lem_k_times_more_explicit H hH.1 s' d'
        by_cases hedge : ∃ u v, H.graph.Adj u v
        · obtain ⟨u, v, huv⟩ := hedge
          have hle : H.totalEdgeBreakpoints + 1 ≤ K :=
            (H.totalEdgeBreakpoints_add_one_le_totalPieces huv).trans hH.2
          exact h1.trans (Nat.mul_le_mul_right _ hle)
        · push Not at hedge
          have hbp0 : (H.endToEndArrival s' d').breakpointCount = 0 := by
            by_cases hsd : s' = d'
            · subst hsd; rw [TDGraph.endToEndArrival_self, ArrivalFn.breakpointCount_id]
            · have hnr : ¬ H.graph.Reachable s' d' := by
                rintro ⟨p⟩
                cases p with
                | nil => exact hsd rfl
                | cons hab _ => exact hedge _ _ hab
              rw [H.endToEndArrival_eq_infty_of_not_reachable hnr, ArrivalFn.breakpointCount_infty]
          rw [ArrivalFn.pieceCount_eq, hbp0, zero_add]
          have hn : 1 ≤ Fintype.card W' := Fintype.card_pos_iff.mpr ⟨s'⟩
          have hpow : 1 ≤ (2 * Fintype.card W' ^ 2) ^ Nat.clog 2 (Fintype.card W') :=
            Nat.one_le_pow _ _ (by nlinarith)
          nlinarith)
      (Fintype.card V) G s d rfl ⟨hPL, le_max_right 1 _⟩ hw
    simpa only [K, Nat.cast_max, Nat.cast_one] using h
  · -- `w ≤ 1`: forest, so `breakpointCount ≤ totalEdgeBreakpoints ≤ totalPieces`
    have hbp : (G.endToEndArrival s d).breakpointCount ≤ G.totalEdgeBreakpoints :=
      breakpointCount_le_totalEdgeBreakpoints_of_treewidth_le_one G hPL (by omega) s d
    have hlog0 : Real.log (w : ℝ) = 0 := by
      have hw01 : w = 0 ∨ w = 1 := by omega
      rcases hw01 with rfl | rfl <;> simp
    rw [hlog0]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      Real.rpow_zero, mul_one, ArrivalFn.pieceCount_eq]
    by_cases hedge : ∃ u v, G.graph.Adj u v
    · obtain ⟨u, v, huv⟩ := hedge
      have h1 : G.totalEdgeBreakpoints + 1 ≤ G.totalPieces :=
        G.totalEdgeBreakpoints_add_one_le_totalPieces huv
      have h2 : (G.endToEndArrival s d).breakpointCount + 1 ≤ max 1 G.totalPieces :=
        le_trans (Nat.add_le_add_right hbp 1) (h1.trans (le_max_right 1 _))
      exact_mod_cast h2
    · push Not at hedge
      have hbp0 : (G.endToEndArrival s d).breakpointCount = 0 := by
        by_cases hsd : s = d
        · subst hsd; rw [TDGraph.endToEndArrival_self, ArrivalFn.breakpointCount_id]
        · have hnr : ¬ G.graph.Reachable s d := by
            rintro ⟨p⟩
            cases p with
            | nil => exact hsd rfl
            | cons hab _ => exact hedge _ _ hab
          rw [G.endToEndArrival_eq_infty_of_not_reachable hnr, ArrivalFn.breakpointCount_infty]
      rw [hbp0, zero_add, Nat.cast_one]
      exact le_max_left 1 _

/-- **Theorem `thm:bounds`** (`arXiv:1706.01508`, Section 3, `main.tex:191-193`):
for any `n`-vertex graph `G` of treewidth at most `w` with piecewise-linear edge arrival functions
and `K = G.totalPieces` total linear pieces, every end-to-end arrival function `A^G_{(s, d)}` has
at most `K * n ^ (1000 * (Real.log w) ^ 2)` breakpoints (i.e. `b_w(n) = K * n ^ O(log^2 w)`). -/
theorem thm_bounds {V : Type*} [Fintype V] (G : TDGraph V)
    (hPL : G.IsPLEdges) {w : ℕ} (hw : G.graph.treewidth ≤ w) (s d : V) :
    ((G.endToEndArrival s d).breakpointCount : ℝ) ≤
      (G.totalPieces : ℝ) * (Fintype.card V : ℝ) ^ (1000 * (Real.log (w : ℝ)) ^ 2) := by
  by_cases hK0 : G.totalPieces = 0
  · -- Edgeless graph: `breakpointCount = 0`!
    have hno_edge : ∀ u v : V, ¬ G.graph.Adj u v := by
      intro u v huv
      have := G.totalEdgeBreakpoints_add_one_le_totalPieces huv
      omega
    have hbp0 : (G.endToEndArrival s d).breakpointCount = 0 := by
      by_cases hsd : s = d
      · subst hsd; rw [TDGraph.endToEndArrival_self, ArrivalFn.breakpointCount_id]
      · have hnr : ¬ G.graph.Reachable s d := by
          rintro ⟨p⟩
          cases p with
          | nil => exact hsd rfl
          | cons hab _ => exact hno_edge _ _ hab
        rw [G.endToEndArrival_eq_infty_of_not_reachable hnr, ArrivalFn.breakpointCount_infty]
    rw [hbp0, Nat.cast_zero]
    positivity
  · have hK1 : 1 ≤ G.totalPieces := by omega
    have hpc := thm_bounds_pieceCount G hPL hw s d
    have hmax : (max 1 G.totalPieces : ℝ) = (G.totalPieces : ℝ) :=
      max_eq_right (by exact_mod_cast hK1)
    rw [hmax, ArrivalFn.pieceCount_eq] at hpc
    push_cast at hpc
    linarith

end Papers.arxiv_1706_01508
