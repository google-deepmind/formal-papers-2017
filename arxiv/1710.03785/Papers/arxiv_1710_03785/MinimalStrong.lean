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

public import PaperLib.Combinatorics.VertexSpan.Metric
public import Papers.arxiv_1710_03785.VertexCovers
public import Papers.arxiv_1710_03785.WellCoveredGraphs

import Mathlib.Data.Fintype.Card
import Mathlib.Order.Zorn

/-!
# Minimal-Strong Property, c-Minors, Connected Components, Whiskers, and Bipartite Digraphs

Combinatorial core of Section 4 of Pitones, Reyes, and Toledo, *Monomial ideals of weighted
oriented graphs* (`arXiv:1710.03785v1`), proved under standard Lean axioms: minimal-strong property,
closed-neighborhood deletion and c-minors, connected-component decompositions, whisker graphs and
weighted oriented whiskers, and bipartite characterizations.

## Source correspondence

- `main.tex` (Section 4, lines 442–582): Definitions 4.3, 4.5,
  4.14–4.15; Remarks 4.4, 4.10; Lemmas 4.6, 4.11–4.12; Propositions 4.7, 4.9; Corollary 4.13;
  Theorems 4.8, 4.16–4.17.
-/

public section

namespace Papers.arxiv_1710_03785

open Function

universe u

private theorem mem_coverL3_iff_nbhd {V : Type*} {D : Digraph V} {C : Set V} {x : V} :
    x ∈ coverL3 D C ↔ x ∈ C ∧ neighborhood D x ⊆ C := by rw [coverL3_eq]; rfl

private theorem mem_coverL2_union_coverL3_of_out {V : Type*} {D : Digraph V} {C : Set V} {x : V}
    (hx : x ∈ C) (hout : D.outNeighborSet x ⊆ C) : x ∈ coverL2 D C ∪ coverL3 D C := by
  rw [← diff_coverL1_eq_coverL2_union_coverL3]
  exact ⟨hx, fun h1 ↦ let ⟨_, u, hxu, huC⟩ := mem_coverL1_iff.mp h1
    huC (hout (by simpa [Digraph.outNeighborSet_def] using hxu))⟩

/-! ### Section 1: Minimal-Strong Property -/

section MinimalStrongProperty
variable {V W : Type*}

/-- A weighted digraph `(D, w)` has the *minimal-strong property* if every strong vertex cover
of `D` is a minimal vertex cover of `D`. -/
def HasMinimalStrongProperty (D : Digraph V) (w : V → ℕ) : Prop :=
  ∀ C : Set V, IsStrongVertexCover D w C → IsMinimalVertexCover D C

/-- Definitional unfolding of `HasMinimalStrongProperty`. -/
lemma hasMinimalStrongProperty_def (D : Digraph V) (w : V → ℕ) :
    HasMinimalStrongProperty D w =
      ∀ C : Set V, IsStrongVertexCover D w C → IsMinimalVertexCover D C := by rfl

/-- Characterization of `HasMinimalStrongProperty`. -/
@[grind =] theorem hasMinimalStrongProperty_iff {D : Digraph V} {w : V → ℕ} :
    HasMinimalStrongProperty D w ↔
      ∀ C : Set V, IsStrongVertexCover D w C → IsMinimalVertexCover D C := by rfl

/-- Under looplessness, the minimal-strong property says strong and minimal covers agree. -/
theorem hasMinimalStrongProperty_iff_strong_iff_minimal {D : Digraph V} (hD : D.IsLoopless)
    {w : V → ℕ} :
    HasMinimalStrongProperty D w ↔
      ∀ C : Set V, IsStrongVertexCover D w C ↔ IsMinimalVertexCover D C :=
  ⟨fun h C ↦ ⟨h C, fun hmin ↦ hmin.isStrongVertexCover hD⟩, fun h C hC ↦ (h C).mp hC⟩

/-- On a loopless digraph with the minimal-strong property, strong and minimal covers coincide. -/
theorem HasMinimalStrongProperty.isStrongVertexCover_iff_isMinimalVertexCover {D : Digraph V}
    (hD : D.IsLoopless) {w : V → ℕ} (h : HasMinimalStrongProperty D w) {C : Set V} :
    IsStrongVertexCover D w C ↔ IsMinimalVertexCover D C :=
  (hasMinimalStrongProperty_iff_strong_iff_minimal hD).mp h C

/-- A loopless digraph has the minimal-strong property iff `coverL3 D C = ∅` for every strong
vertex cover `C`. -/
theorem hasMinimalStrongProperty_iff_coverL3_empty {D : Digraph V} (hD : D.IsLoopless)
    {w : V → ℕ} :
    HasMinimalStrongProperty D w ↔
      ∀ C : Set V, IsStrongVertexCover D w C → coverL3 D C = ∅ :=
  ⟨fun h C hC ↦ (coverL3_eq_empty_iff hD hC.isVertexCover).mpr (h C hC),
    fun h C hC ↦ (coverL3_eq_empty_iff hD hC.isVertexCover).mp (h C hC)⟩

private theorem isVertexCover_preimage_iso {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    {C : Set W} : IsVertexCover D (φ ⁻¹' C) ↔ IsVertexCover E C := by
  simp only [isVertexCover_iff, Set.mem_preimage]
  exact φ.toEquiv.forall_congr fun _ ↦ φ.toEquiv.forall_congr fun _ ↦ by simp [φ.map_rel_iff]

private theorem isMinimalVertexCover_preimage_iso_digraph {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) {C : Set W} : IsMinimalVertexCover D (φ ⁻¹' C) ↔ IsMinimalVertexCover E C := by
  rw [isMinimalVertexCover_iff, isMinimalVertexCover_iff, isVertexCover_preimage_iso φ]
  refine and_congr_right fun _ ↦ ⟨fun h A hA hAC w hw ↦ ?_, fun h A hA hAC v hv ↦ ?_⟩
  · obtain ⟨v, rfl⟩ := φ.surjective w
    exact h ((isVertexCover_preimage_iso φ).mpr hA) (Set.preimage_mono hAC) hw
  · have hA' := (isVertexCover_preimage_iso φ).mp (by rwa [Set.preimage_image_eq A φ.injective])
    obtain ⟨u, hu, huv⟩ := h hA' (fun _ ⟨u, hu, heq⟩ ↦ heq ▸ hAC hu) hv
    exact φ.injective huv ▸ hu

private theorem mem_coverL2_preimage_iso {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    {C : Set W} {x : V} : x ∈ coverL2 D (φ ⁻¹' C) ↔ φ x ∈ coverL2 E C := by
  simp only [mem_coverL2_iff, Set.mem_preimage]
  exact and_congr_right fun _ ↦ and_congr
    (φ.toEquiv.forall_congr fun _ ↦ by simp [φ.map_rel_iff])
    (φ.toEquiv.exists_congr fun _ ↦ by simp [φ.map_rel_iff])

private theorem mem_coverL3_preimage_iso {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    {C : Set W} {x : V} : x ∈ coverL3 D (φ ⁻¹' C) ↔ φ x ∈ coverL3 E C := by
  simp only [mem_coverL3_iff, Set.mem_preimage]
  exact and_congr_right fun _ ↦ and_congr
    (φ.toEquiv.forall_congr fun _ ↦ by simp [φ.map_rel_iff])
    (φ.toEquiv.forall_congr fun _ ↦ by simp [φ.map_rel_iff])

private theorem isStrongVertexCover_preimage_iso {D : Digraph V} {E : Digraph W}
    {wD : V → ℕ} {wE : W → ℕ} (φ : D.Iso E) (hw : ∀ x : V, wD x = wE (φ x)) {C : Set W} :
    IsStrongVertexCover D wD (φ ⁻¹' C) ↔ IsStrongVertexCover E wE C := by
  simp only [isStrongVertexCover_iff, isVertexCover_preimage_iso φ]
  refine and_congr_right fun _ ↦ φ.toEquiv.forall_congr fun x ↦ ?_
  simp only [mem_coverL3_preimage_iso, RelIso.coe_fn_toEquiv]
  refine imp_congr_right fun _ ↦ φ.toEquiv.exists_congr fun y ↦ ?_
  simp only [RelIso.coe_fn_toEquiv, φ.map_rel_iff, Set.mem_union, mem_coverL2_preimage_iso,
    mem_coverL3_preimage_iso, mem_heavyVertices_iff, hw y]

/-- A weight-preserving digraph isomorphism transfers the minimal-strong property. -/
theorem HasMinimalStrongProperty.of_iso {D : Digraph V} {E : Digraph W}
    {wD : V → ℕ} {wE : W → ℕ} (φ : D.Iso E) (hw : ∀ x : V, wD x = wE (φ x))
    (hD : HasMinimalStrongProperty D wD) : HasMinimalStrongProperty E wE :=
  fun C hC ↦ (isMinimalVertexCover_preimage_iso_digraph φ).mp
    (hD (φ ⁻¹' C) ((isStrongVertexCover_preimage_iso φ hw).mpr hC))

/-- The minimal-strong property is invariant under weight-preserving digraph isomorphisms. -/
theorem HasMinimalStrongProperty.iso_iff {D : Digraph V} {E : Digraph W}
    {wD : V → ℕ} {wE : W → ℕ} (φ : D.Iso E) (hw : ∀ x : V, wD x = wE (φ x)) :
    HasMinimalStrongProperty D wD ↔ HasMinimalStrongProperty E wE :=
  ⟨fun h ↦ h.of_iso φ hw, fun h ↦ h.of_iso φ.symm fun y ↦ by rw [hw (φ.symm y), φ.apply_symm_apply]⟩

/-- If `Set.univ` is a strong cover of a nonempty loopless digraph, minimal-strong fails. -/
theorem not_hasMinimalStrongProperty_of_isStrongVertexCover_univ [Nonempty V] {D : Digraph V}
    (hD : D.IsLoopless) {w : V → ℕ} (hV : IsStrongVertexCover D w Set.univ) :
    ¬ HasMinimalStrongProperty D w := fun h ↦ not_isMinimalVertexCover_univ hD (h Set.univ hV)

/-- If every vertex of a nonempty source-normalized loopless digraph is heavy, minimal-strong
fails. -/
theorem not_hasMinimalStrongProperty_of_heavyVertices_eq_univ [Nonempty V] {D : Digraph V}
    (hD : D.IsLoopless) {w : V → ℕ} (hnorm : IsSourceNormalized D w)
    (hheavy : heavyVertices w = Set.univ) : ¬ HasMinimalStrongProperty D w :=
  not_hasMinimalStrongProperty_of_isStrongVertexCover_univ hD <|
    (isStrongVertexCover_univ_iff D w).mpr fun x ↦
      let ⟨y, hyx⟩ := hnorm.exists_adj_of_mem_heavyVertices (hheavy.symm ▸ Set.mem_univ x)
      ⟨y, by simpa [Digraph.inNeighborSet_def] using hyx, hheavy.symm ▸ Set.mem_univ y⟩

end MinimalStrongProperty

/-! ### Section 2: c-Minors and Closed-Neighborhood Deletion -/

section CMinors
variable {V W : Type*}

private theorem setClosedNeighborSet_insert {V : Type*} (G : SimpleGraph V) (x : V) (S : Set V) :
    G.setClosedNeighborSet (insert x S) = G.closedNeighborSet x ∪ G.setClosedNeighborSet S := by
  ext y
  simp only [SimpleGraph.mem_setClosedNeighborSet, Set.mem_insert_iff, Set.mem_union,
    SimpleGraph.mem_closedNeighborSet]
  constructor
  · rintro ((rfl | hy) | ⟨z, rfl | hz, h⟩)
    exacts [.inl (.inl rfl), .inr (.inl hy), .inl (.inr h), .inr (.inr ⟨z, hz, h⟩)]
  · rintro ((rfl | h) | (hy | ⟨z, hz, h⟩))
    exacts [.inl (.inl rfl), .inr ⟨x, .inl rfl, h⟩, .inl (.inr hy), .inr ⟨z, .inr hz, h⟩]

/-- The digraph obtained by deleting the closed neighborhood of `S` in `D.toSimpleGraphInclusive`.
-/
def cMinorDigraph (D : Digraph V) (S : Set V) :
    Digraph ↥(D.toSimpleGraphInclusive.setClosedNeighborSet S)ᶜ :=
  D.induce (D.toSimpleGraphInclusive.setClosedNeighborSet S)ᶜ

/-- Definitional unfolding of `cMinorDigraph`. -/
lemma cMinorDigraph_def (D : Digraph V) (S : Set V) :
    cMinorDigraph D S = D.induce (D.toSimpleGraphInclusive.setClosedNeighborSet S)ᶜ := by rfl

/-- Adjacency characterization for `cMinorDigraph D S`. -/
@[simp, grind =] theorem cMinorDigraph_adj {D : Digraph V} {S : Set V}
    {u v : ↥(D.toSimpleGraphInclusive.setClosedNeighborSet S)ᶜ} :
    (cMinorDigraph D S).Adj u v ↔ D.Adj u.1 v.1 := by rw [cMinorDigraph_def, Digraph.induce_adj]

/-- A weighted digraph `(D', w')` is a *c-minor* of `(D, w)` if it is weight-preservingly
isomorphic to `cMinorDigraph D S` for some independent set `S` of `D.toSimpleGraphInclusive`. -/
def IsCMinor (D : Digraph V) (w : V → ℕ) (D' : Digraph W) (w' : W → ℕ) : Prop :=
  ∃ (S : Set V), D.toSimpleGraphInclusive.IsIndepSet S ∧
    ∃ φ : D'.Iso (cMinorDigraph D S), ∀ x : W, w' x = w (φ x).1

/-- Definitional unfolding of `IsCMinor`. -/
lemma isCMinor_def (D : Digraph V) (w : V → ℕ) (D' : Digraph W) (w' : W → ℕ) :
    IsCMinor D w D' w' =
      (∃ (S : Set V), D.toSimpleGraphInclusive.IsIndepSet S ∧
        ∃ φ : D'.Iso (cMinorDigraph D S), ∀ x : W, w' x = w (φ x).1) := by rfl

/-- Characterization of `IsCMinor`. -/
@[grind =] theorem isCMinor_iff {D : Digraph V} {w : V → ℕ} {D' : Digraph W} {w' : W → ℕ} :
    IsCMinor D w D' w' ↔
      ∃ (S : Set V), D.toSimpleGraphInclusive.IsIndepSet S ∧
        ∃ φ : D'.Iso (cMinorDigraph D S), ∀ x : W, w' x = w (φ x).1 := by rfl

private theorem toSimpleGraphInclusive_induce (D : Digraph V) (U : Set V) :
    (D.induce U).toSimpleGraphInclusive = D.toSimpleGraphInclusive.induce U := by
  ext u v; simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj,
    SimpleGraph.induce_adj, Digraph.induce_adj, ne_eq, Subtype.ext_iff]

/-- A digraph isomorphism induces an isomorphism of inclusive underlying simple graphs. -/
def isoToSimpleGraphInclusive {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    D.toSimpleGraphInclusive ≃g E.toSimpleGraphInclusive where
  toEquiv := φ.toEquiv
  map_rel_iff' := fun {_ _} ↦ by simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj,
    RelIso.coe_fn_toEquiv, ne_eq, EmbeddingLike.apply_eq_iff_eq, φ.map_rel_iff]

/-- Deleting the closed neighborhood of a single vertex preserves the minimal-strong property on
a loopless digraph. -/
theorem HasMinimalStrongProperty.induce_compl_closedNeighborSet {D : Digraph V}
    (hD : D.IsLoopless) {w : V → ℕ} (hMS : HasMinimalStrongProperty D w) (x : V) :
    HasMinimalStrongProperty (D.induce (D.toSimpleGraphInclusive.closedNeighborSet x)ᶜ)
      (fun v ↦ w v.1) := by
  let G := D.toSimpleGraphInclusive
  let U : Set V := (G.closedNeighborSet x)ᶜ
  let D' := D.induce U
  rw [hasMinimalStrongProperty_iff_coverL3_empty (hD.induce U)]; intro C' hC'
  let C : Set V := (Subtype.val '' C') ∪ neighborhood D x
  have hNx : ∀ {u : V}, u ∈ neighborhood D x ↔ G.Adj x u := fun {u} ↦ by
    rw [neighborhood_eq_neighborSet hD x, SimpleGraph.mem_neighborSet]
  have hxC : x ∉ C := by
    rintro (⟨u, _, hux⟩ | hxx)
    · exact u.2 (hux.symm ▸ G.self_mem_closedNeighborSet x)
    · exact notMem_neighborhood_self hD x hxx
  have hCcov : IsVertexCover D C := isVertexCover_iff.mpr fun u v huv ↦ by
    by_cases hu : u ∈ G.closedNeighborSet x
    · rcases (G.mem_closedNeighborSet x u).mp hu with rfl | hxu
      · exact .inr (.inr (mem_neighborhood_iff.mpr (.inl huv)))
      · exact .inl (.inr (hNx.mpr hxu))
    · by_cases hv : v ∈ G.closedNeighborSet x
      · rcases (G.mem_closedNeighborSet x v).mp hv with rfl | hxv
        · exact .inl (.inr (mem_neighborhood_iff.mpr (.inr huv)))
        · exact .inr (.inr (hNx.mpr hxv))
      · exact ((isVertexCover_iff.mp hC'.isVertexCover)
            (x := ⟨u, hu⟩) (y := ⟨v, hv⟩) (Digraph.induce_adj.mpr huv)).imp
          (fun h ↦ .inl ⟨⟨u, hu⟩, h, rfl⟩) (fun h ↦ .inl ⟨⟨v, hv⟩, h, rfl⟩)
  have hL3 : coverL3 D C = Subtype.val '' coverL3 D' C' := by
    ext y; refine ⟨fun hy ↦ ?_, fun ⟨y', hy', hy⟩ ↦ hy ▸ ?_⟩
    · obtain ⟨hyC, hyN⟩ := mem_coverL3_iff_nbhd.mp hy
      have hyNx : y ∉ neighborhood D x := fun h ↦
        hxC (hyN (mem_neighborhood_iff.mpr ((mem_neighborhood_iff.mp h).elim .inr .inl)))
      obtain ⟨y', hy'C', rfl⟩ := hyC.resolve_right hyNx
      refine ⟨y', mem_coverL3_iff_nbhd.mpr ⟨hy'C', fun z' hz' ↦ ?_⟩, rfl⟩
      have hzC : z'.1 ∈ C := hyN (mem_neighborhood_iff.mpr ((mem_neighborhood_iff.mp hz').elim
        (fun h ↦ .inl (Digraph.induce_adj.mp h)) (fun h ↦ .inr (Digraph.induce_adj.mp h))))
      obtain ⟨u', hu'C', huz⟩ :=
        hzC.resolve_right fun h ↦ z'.2 (G.neighborSet_subset_closedNeighborSet x (hNx.mp h))
      exact Subtype.val_injective huz ▸ hu'C'
    · obtain ⟨hy'C', hy'N⟩ := mem_coverL3_iff_nbhd.mp hy'
      refine mem_coverL3_iff_nbhd.mpr ⟨.inl ⟨y', hy'C', rfl⟩, fun z hz ↦ ?_⟩
      by_cases hzU : z ∈ G.closedNeighborSet x
      · rcases (G.mem_closedNeighborSet x z).mp hzU with rfl | hxz
        · exact (y'.2 (G.neighborSet_subset_closedNeighborSet z (neighborhood_eq_neighborSet hD z ▸
            mem_neighborhood_iff.mpr ((mem_neighborhood_iff.mp hz).elim .inr .inl)))).elim
        · exact .inr (hNx.mpr hxz)
      · exact .inl ⟨⟨z, hzU⟩, hy'N (mem_neighborhood_iff.mpr ((mem_neighborhood_iff.mp hz).elim
          (fun h ↦ .inl (Digraph.induce_adj.mpr h)) (fun h ↦ .inr (Digraph.induce_adj.mpr h)))),
          rfl⟩
  have hCstr : IsStrongVertexCover D w C := isStrongVertexCover_iff.mpr ⟨hCcov, fun y hy ↦ by
    rw [hL3] at hy; obtain ⟨y', hy', rfl⟩ := hy
    obtain ⟨z', hz'y', hz'23, hz'w⟩ := (isStrongVertexCover_iff.mp hC').2 y' hy'
    have hz'C' : z' ∈ C' ∧ z' ∉ coverL1 D' C' := by
      rw [← Set.mem_sdiff, diff_coverL1_eq_coverL2_union_coverL3]; exact hz'23
    have hz1 : z'.1 ∉ coverL1 D C := by
      rw [mem_coverL1_iff]; rintro ⟨_, u, hz'u, huC⟩
      have huU : u ∉ G.closedNeighborSet x := fun hu ↦ by
        rcases (G.mem_closedNeighborSet x u).mp hu with rfl | hxu
        · exact z'.2 (G.neighborSet_subset_closedNeighborSet u
            (neighborhood_eq_neighborSet hD u ▸ mem_neighborhood_iff.mpr (.inr hz'u)))
        · exact huC (.inr (hNx.mpr hxu))
      exact hz'C'.2 (mem_coverL1_iff.mpr
        ⟨hz'C'.1, ⟨u, huU⟩, Digraph.induce_adj.mpr hz'u, fun h ↦ huC (.inl ⟨⟨u, huU⟩, h, rfl⟩)⟩)
    exact ⟨z'.1, Digraph.induce_adj.mp hz'y',
      diff_coverL1_eq_coverL2_union_coverL3 D C ▸ ⟨.inl ⟨z', hz'C'.1, rfl⟩, hz1⟩,
      mem_heavyVertices_iff.mpr ((mem_heavyVertices_iff (w := fun v : ↥U ↦ w v.1)).mp hz'w)⟩⟩
  exact Set.image_eq_empty.mp (hL3 ▸ (hasMinimalStrongProperty_iff_coverL3_empty hD).mp hMS C hCstr)

private theorem sdiff_subset_compl_closedNeighborSet {G : SimpleGraph V} {S : Set V}
    (hS : G.IsIndepSet S) {a : V} (haS : a ∈ S) : S \ {a} ⊆ (G.closedNeighborSet a)ᶜ := by
  intro _ ht hta; rcases (G.mem_closedNeighborSet a _).mp hta with rfl | hat
  exacts [ht.2 rfl, hS haS ht.1 (G.ne_of_adj hat) hat]

private theorem insert_sdiff_singleton_eq {α : Type*} {s : Set α} {a : α} (ha : a ∈ s) :
    insert a (s \ {a}) = s := by
  ext x; by_cases h : x = a <;> simp [h, ha]

private def cMinorStepEquiv {G : SimpleGraph V} (a : V) {S : Set V}
    (hS : G.IsIndepSet S) (haS : a ∈ S) :
    ↥((G.induce (G.closedNeighborSet a)ᶜ).setClosedNeighborSet
      ((Subtype.val : ↥(G.closedNeighborSet a)ᶜ → V) ⁻¹' (S \ {a})))ᶜ ≃
      ↥(G.setClosedNeighborSet S)ᶜ :=
  have hSins : S = insert a (S \ {a}) := (insert_sdiff_singleton_eq haS).symm
  have hTsub := sdiff_subset_compl_closedNeighborSet hS haS
  have hmem_S : ∀ u : V, u ∈ G.setClosedNeighborSet S ↔
      u ∈ G.closedNeighborSet a ∨ u ∈ G.setClosedNeighborSet (S \ {a}) := fun u ↦ by
    conv_lhs => rw [hSins]
    rw [setClosedNeighborSet_insert, Set.mem_union]
  have hiff : ∀ v : ↥(G.closedNeighborSet a)ᶜ,
      v ∈ ((G.induce (G.closedNeighborSet a)ᶜ).setClosedNeighborSet
        (Subtype.val ⁻¹' (S \ {a})))ᶜ ↔ v.1 ∈ (G.setClosedNeighborSet S)ᶜ := fun v ↦ by
    simp only [Set.mem_compl_iff, hmem_S, SimpleGraph.mem_setClosedNeighborSet, Set.mem_preimage,
      SimpleGraph.induce_adj, Subtype.exists]
    refine ⟨fun h hmem ↦ ?_, fun h hmem ↦ ?_⟩
    · rcases hmem with hav | (ht | ⟨x, hxT, hxv⟩)
      · exact v.2 hav
      · exact h (.inl ht)
      · exact h (.inr ⟨x, hTsub hxT, hxT, hxv⟩)
    · rcases hmem with ht | ⟨x, _, hxT, hxv⟩
      exacts [h (.inr (.inl ht)), h (.inr (.inr ⟨x, hxT, hxv⟩))]
  { toFun := fun v ↦ ⟨v.1.1, (hiff v.1).mp v.2⟩
    invFun := fun v ↦
      have hvU : v.1 ∈ (G.closedNeighborSet a)ᶜ := fun h ↦ v.2 ((hmem_S v.1).mpr (.inl h))
      ⟨⟨v.1, hvU⟩, (hiff ⟨v.1, hvU⟩).mpr v.2⟩
    left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }

private theorem cMinorStep_indep_ncard [Finite V] {G : SimpleGraph V} {S : Set V}
    (hS : G.IsIndepSet S) {a : V} (haS : a ∈ S) {n : ℕ} (hcard : S.ncard = n + 1) :
    (G.induce (G.closedNeighborSet a)ᶜ).IsIndepSet
        ((Subtype.val : ↥(G.closedNeighborSet a)ᶜ → V) ⁻¹' (S \ {a})) ∧
      ((Subtype.val : ↥(G.closedNeighborSet a)ᶜ → V) ⁻¹' (S \ {a})).ncard = n := by
  have hTcard : (S \ {a}).ncard = n := by
    rw [(insert_sdiff_singleton_eq haS).symm,
      Set.ncard_insert_of_notMem (fun (h : a ∈ S \ {a}) ↦ h.2 rfl) (Set.toFinite _)] at hcard
    exact Nat.succ.inj hcard
  refine ⟨fun _ hu _ hv huv h ↦
      hS (Set.sdiff_subset hu) (Set.sdiff_subset hv) (Subtype.coe_ne_coe.mpr huv) h, ?_⟩
  have himg : Subtype.val '' ((Subtype.val : ↥(G.closedNeighborSet a)ᶜ → V) ⁻¹' (S \ {a})) =
      S \ {a} := Set.image_preimage_eq_iff.mpr <| by
    rw [Subtype.range_coe]
    exact sdiff_subset_compl_closedNeighborSet hS haS
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himg, hTcard]

private theorem hasMinimalStrongProperty_cMinorDigraph_aux :
    ∀ (n : ℕ) {V : Type u} [Finite V] {D : Digraph V} (_ : D.IsLoopless) {w : V → ℕ}
      (_ : HasMinimalStrongProperty D w) {S : Set V}
      (_ : D.toSimpleGraphInclusive.IsIndepSet S) (_ : S.ncard = n),
      HasMinimalStrongProperty (cMinorDigraph D S) (fun v ↦ w v.1)
  | 0, _, _, D, _, _, hMS, S, _, hcard => by
    obtain rfl : S = ∅ := (Set.ncard_eq_zero (Set.toFinite S)).mp hcard
    let φ : D.Iso (cMinorDigraph D ∅) :=
      { toFun := fun v ↦ ⟨v, by simp [SimpleGraph.setClosedNeighborSet_empty]⟩
        invFun := Subtype.val, left_inv := fun _ ↦ rfl,
        right_inv := fun ⟨_, _⟩ ↦ rfl, map_rel_iff' := by intro _ _; rw [cMinorDigraph_adj]; rfl }
    exact hMS.of_iso φ fun _ ↦ rfl
  | n + 1, _, _, D, hD, w, hMS, S, hSind, hcard => by
    obtain ⟨a, haS⟩ : S.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
    let U := (D.toSimpleGraphInclusive.closedNeighborSet a)ᶜ
    obtain ⟨hT'ind, hT'card⟩ := cMinorStep_indep_ncard hSind haS hcard
    rw [← toSimpleGraphInclusive_induce] at hT'ind
    have hIH := hasMinimalStrongProperty_cMinorDigraph_aux n (hD.induce U)
      (hMS.induce_compl_closedNeighborSet hD a) hT'ind hT'card
    have hGeq := toSimpleGraphInclusive_induce D U
    let e' : ↥((D.induce U).toSimpleGraphInclusive.setClosedNeighborSet
        (Subtype.val ⁻¹' (S \ {a})))ᶜ ≃
      ↥((D.toSimpleGraphInclusive.induce U).setClosedNeighborSet (Subtype.val ⁻¹' (S \ {a})))ᶜ :=
      { toFun := fun v ↦ ⟨v.1, by simpa [hGeq] using v.2⟩
        invFun := fun v ↦ ⟨v.1, by simpa [hGeq] using v.2⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
    let φ : (cMinorDigraph (D.induce U) (Subtype.val ⁻¹' (S \ {a}))).Iso (cMinorDigraph D S) :=
      { toEquiv := e'.trans (cMinorStepEquiv a hSind haS)
        map_rel_iff' := by
          intro _ _; rw [cMinorDigraph_adj, cMinorDigraph_adj, Digraph.induce_adj]; rfl }
    exact hIH.of_iso φ fun _ ↦ rfl

/-- Deleting the closed neighborhood of an independent set preserves the minimal-strong property
on a finite loopless digraph. -/
theorem HasMinimalStrongProperty.cMinorDigraph [Finite V] {D : Digraph V} (hD : D.IsLoopless)
    {w : V → ℕ} (hMS : HasMinimalStrongProperty D w) {S : Set V}
    (hS : D.toSimpleGraphInclusive.IsIndepSet S) :
    HasMinimalStrongProperty (cMinorDigraph D S) (fun v ↦ w v.1) :=
  hasMinimalStrongProperty_cMinorDigraph_aux S.ncard hD hMS hS rfl

/-- Every c-minor of a finite loopless weighted digraph with the minimal-strong property again
has the minimal-strong property. -/
theorem HasMinimalStrongProperty.of_isCMinor [Finite V] {D : Digraph V} (hD : D.IsLoopless)
    {w : V → ℕ} (hMS : HasMinimalStrongProperty D w) {D' : Digraph W} {w' : W → ℕ}
    (hcm : IsCMinor D w D' w') : HasMinimalStrongProperty D' w' :=
  let ⟨_, hS, φ, hw⟩ := hcm; (HasMinimalStrongProperty.iso_iff φ hw).mpr (hMS.cMinorDigraph hD hS)

/-- If the underlying simple graph of a finite weighted digraph is well-covered, then so is the
underlying simple graph of every c-minor. -/
theorem isWellCovered_of_isCMinor_digraph [Finite V] {D : Digraph V} {w : V → ℕ}
    (hG : D.toSimpleGraphInclusive.IsWellCovered) {D' : Digraph W} {w' : W → ℕ}
    (hcm : IsCMinor D w D' w') : D'.toSimpleGraphInclusive.IsWellCovered := by
  obtain ⟨S, hS, φ, _⟩ := hcm
  have hwc : (cMinorDigraph D S).toSimpleGraphInclusive.IsWellCovered := by
    rw [cMinorDigraph_def, toSimpleGraphInclusive_induce]
    exact hG.induce_compl_setClosedNeighborSet hS
  exact (isoToSimpleGraphInclusive φ).isWellCovered_iff.mpr hwc

end CMinors

/-! ### Section 3: Connected Components -/

section ConnectedComponents
variable {V : Type*}

private theorem mem_supp_of_adj {D : Digraph V} {c : D.toSimpleGraphInclusive.ConnectedComponent}
    {x y : V} (hx : x ∈ c.supp) (hxy : D.Adj x y ∨ D.Adj y x) : y ∈ c.supp := by
  by_cases h : x = y
  · exact h ▸ hx
  · exact (c.mem_supp_congr_adj ⟨h, hxy⟩).mp hx

/-- Restricting `coverL1` to a connected component equals `coverL1` of the induced component. -/
theorem coverL1_connectedComponent_eq (D : Digraph V) (C : Set V)
    (c : D.toSimpleGraphInclusive.ConnectedComponent) :
    coverL1 (D.induce c.supp) {x : c.supp | x.1 ∈ C} = {x : c.supp | x.1 ∈ coverL1 D C} := by
  ext x; simp only [mem_coverL1_iff, Set.mem_ofPred_eq, Digraph.induce_adj]
  exact and_congr_right fun _ ↦ ⟨fun ⟨y, hxy, hy⟩ ↦ ⟨y.1, hxy, hy⟩,
    fun ⟨y, hxy, hy⟩ ↦ ⟨⟨y, mem_supp_of_adj x.2 (.inl hxy)⟩, hxy, hy⟩⟩

/-- `coverL1 D C` is the union of the `coverL1` sets of the connected components of `D`. -/
theorem coverL1_eq_iUnion_connectedComponent (D : Digraph V) (C : Set V) :
    coverL1 D C = ⋃ c : D.toSimpleGraphInclusive.ConnectedComponent,
        Subtype.val '' coverL1 (D.induce c.supp) {x : c.supp | x.1 ∈ C} := by
  ext x; simp only [Set.mem_iUnion, Set.mem_image, coverL1_connectedComponent_eq, Set.mem_ofPred_eq,
    Subtype.exists]
  exact ⟨fun hx ↦ ⟨D.toSimpleGraphInclusive.connectedComponentMk x, x, rfl, hx, rfl⟩,
    fun ⟨_, _, _, hx, h⟩ ↦ h ▸ hx⟩

private theorem coverL2_connectedComponent_eq (D : Digraph V) (C : Set V)
    (c : D.toSimpleGraphInclusive.ConnectedComponent) :
    coverL2 (D.induce c.supp) {x : c.supp | x.1 ∈ C} = {x : c.supp | x.1 ∈ coverL2 D C} := by
  ext x; simp only [mem_coverL2_iff, Set.mem_ofPred_eq, Digraph.induce_adj]
  exact and_congr_right fun _ ↦ and_congr
    ⟨fun h y hxy ↦ h ⟨y, mem_supp_of_adj x.2 (.inl hxy)⟩ hxy, fun h y hxy ↦ h y.1 hxy⟩
    ⟨fun ⟨y, hyx, hy⟩ ↦ ⟨y.1, hyx, hy⟩,
      fun ⟨y, hyx, hy⟩ ↦ ⟨⟨y, mem_supp_of_adj x.2 (.inr hyx)⟩, hyx, hy⟩⟩

/-- Restricting `coverL3` to a connected component equals `coverL3` of the induced component. -/
theorem coverL3_connectedComponent_eq (D : Digraph V) (C : Set V)
    (c : D.toSimpleGraphInclusive.ConnectedComponent) :
    coverL3 (D.induce c.supp) {x : c.supp | x.1 ∈ C} = {x : c.supp | x.1 ∈ coverL3 D C} := by
  ext x; simp only [mem_coverL3_iff, Set.mem_ofPred_eq, Digraph.induce_adj]
  exact and_congr_right fun _ ↦ and_congr
    ⟨fun h y hxy ↦ h ⟨y, mem_supp_of_adj x.2 (.inl hxy)⟩ hxy, fun h y hxy ↦ h y.1 hxy⟩
    ⟨fun h y hyx ↦ h ⟨y, mem_supp_of_adj x.2 (.inr hyx)⟩ hyx, fun h y hyx ↦ h y.1 hyx⟩

/-- `coverL3 D C` is the union of the `coverL3` sets of the connected components of `D`. -/
theorem coverL3_eq_iUnion_connectedComponent (D : Digraph V) (C : Set V) :
    coverL3 D C = ⋃ c : D.toSimpleGraphInclusive.ConnectedComponent,
        Subtype.val '' coverL3 (D.induce c.supp) {x : c.supp | x.1 ∈ C} := by
  ext x; simp only [Set.mem_iUnion, Set.mem_image, coverL3_connectedComponent_eq, Set.mem_ofPred_eq,
    Subtype.exists]
  exact ⟨fun hx ↦ ⟨D.toSimpleGraphInclusive.connectedComponentMk x, x, rfl, hx, rfl⟩,
    fun ⟨_, _, _, hx, h⟩ ↦ h ▸ hx⟩

/-- A subset `C` is a strong vertex cover of `D` iff its restriction to every connected component
is a strong vertex cover of the induced component digraph. -/
theorem isStrongVertexCover_iff_forall_connectedComponent (D : Digraph V) (w : V → ℕ) (C : Set V) :
    IsStrongVertexCover D w C ↔
      ∀ c : D.toSimpleGraphInclusive.ConnectedComponent,
        IsStrongVertexCover (D.induce c.supp) (fun x ↦ w x.1) {x : c.supp | x.1 ∈ C} := by
  refine ⟨fun hC c ↦ isStrongVertexCover_iff.mpr ⟨hC.isVertexCover.induce c.supp, fun x hx ↦ ?_⟩,
    fun h ↦ isStrongVertexCover_iff.mpr ⟨isVertexCover_iff.mpr fun u v huv ↦
      (isVertexCover_iff.mp (h (D.toSimpleGraphInclusive.connectedComponentMk u)).isVertexCover)
        (x := ⟨u, rfl⟩) (y := ⟨v, mem_supp_of_adj rfl (.inl huv)⟩) (Digraph.induce_adj.mpr huv),
      fun x hx ↦ ?_⟩⟩
  · rw [coverL3_connectedComponent_eq] at hx
    obtain ⟨z, hzx, hz23, hzw⟩ := (isStrongVertexCover_iff.mp hC).2 x.1 hx
    refine ⟨⟨z, mem_supp_of_adj x.2 (.inr hzx)⟩, Digraph.induce_adj.mpr hzx, ?_,
      mem_heavyVertices_iff.mpr (mem_heavyVertices_iff.mp hzw)⟩
    rw [coverL2_connectedComponent_eq, coverL3_connectedComponent_eq]; exact hz23
  · let c := D.toSimpleGraphInclusive.connectedComponentMk x
    obtain ⟨z', hz'x, hz'23, hz'w⟩ := (isStrongVertexCover_iff.mp (h c)).2 ⟨x, rfl⟩
      (by rw [coverL3_connectedComponent_eq]; exact hx)
    rw [coverL2_connectedComponent_eq, coverL3_connectedComponent_eq] at hz'23
    exact ⟨z'.1, Digraph.induce_adj.mp hz'x, hz'23,
      mem_heavyVertices_iff.mpr ((mem_heavyVertices_iff (w := fun y : c.supp ↦ w y.1)).mp hz'w)⟩

/-- A loopless weighted digraph has the minimal-strong property iff every induced connected
component has the minimal-strong property. -/
theorem hasMinimalStrongProperty_iff_forall_connectedComponent {D : Digraph V} (hD : D.IsLoopless)
    (w : V → ℕ) :
    HasMinimalStrongProperty D w ↔
      ∀ c : D.toSimpleGraphInclusive.ConnectedComponent,
        HasMinimalStrongProperty (D.induce c.supp) (fun x ↦ w x.1) := by
  let G := D.toSimpleGraphInclusive
  refine ⟨fun hMS c₀ ↦ (hasMinimalStrongProperty_iff_coverL3_empty (hD.induce c₀.supp)).mpr
      fun C₀ hC₀ ↦ ?_,
    fun h ↦ (hasMinimalStrongProperty_iff_coverL3_empty hD).mpr fun C hC ↦ by
      rw [coverL3_eq_iUnion_connectedComponent]
      exact Set.iUnion_eq_empty.mpr fun c ↦ by
        simp [(hasMinimalStrongProperty_iff_coverL3_empty (hD.induce c.supp)).mp (h c) _
          ((isStrongVertexCover_iff_forall_connectedComponent D w C).mp hC c)]⟩
  have hex : ∀ c : G.ConnectedComponent, ∃ B : Set c.supp,
      IsMinimalVertexCover (D.induce c.supp) B := fun c ↦ by
    obtain ⟨I, _, hImax⟩ := zorn_subset_nonempty
      {I : Set c.supp | (D.induce c.supp).toSimpleGraphInclusive.IsIndepSet I} (fun s hs hch _ ↦
        ⟨⋃₀ s, fun u ⟨a, ha, hu⟩ v ⟨b, hb, hv⟩ huv h ↦ (hch.total ha hb).elim
          (fun hab ↦ hs hb (hab hu) hv huv h) (fun hba ↦ hs ha hu (hba hv) huv h),
          fun _ h ↦ Set.subset_sUnion_of_mem h⟩) ∅ (by simp)
    exact ⟨Iᶜ, (isMinimalVertexCover_iff_toSimpleGraphInclusive (hD.induce c.supp)).mpr
      (isMinimalVertexCover_compl_iff_maximal_isIndepSet.mpr hImax)⟩
  let B : ∀ c : G.ConnectedComponent, Set c.supp := fun c ↦ (hex c).choose
  let C : Set V := (Subtype.val '' C₀) ∪
    ⋃ (c : G.ConnectedComponent) (_ : c ≠ c₀), Subtype.val '' (B c)
  have hres₀ : {x : c₀.supp | x.1 ∈ C} = C₀ := by
    ext ⟨v, hv⟩; simp only [C, Set.mem_ofPred_eq, Set.mem_union, Set.mem_image, Set.mem_iUnion,
      Subtype.exists]
    exact ⟨by rintro (⟨_, _, hw, rfl⟩ | ⟨c, hne, _, hw, _, rfl⟩); exacts
        [hw, (hne (hw.symm.trans hv)).elim], fun h ↦ .inl ⟨v, hv, h, rfl⟩⟩
  have hres_ne : ∀ c : G.ConnectedComponent, c ≠ c₀ → {x : c.supp | x.1 ∈ C} = B c := fun c hc ↦ by
    ext ⟨v, hv⟩; simp only [C, Set.mem_ofPred_eq, Set.mem_union, Set.mem_image, Set.mem_iUnion,
      Subtype.exists]
    constructor
    · rintro (⟨_, hw, _, rfl⟩ | ⟨c', _, _, hw, hB', rfl⟩)
      · exact (hc (hv.symm.trans hw)).elim
      · obtain rfl : c' = c := hw.symm.trans hv; exact hB'
    · exact fun h ↦ .inr ⟨c, hc, v, hv, h, rfl⟩
  have hCstr : IsStrongVertexCover D w C :=
    (isStrongVertexCover_iff_forall_connectedComponent D w C).mpr fun c ↦ by
      by_cases hc : c = c₀
      · subst hc; rwa [hres₀]
      · rw [hres_ne c hc]; exact (hex c).choose_spec.isStrongVertexCover (hD.induce c.supp)
  have hCempty := (hasMinimalStrongProperty_iff_coverL3_empty hD).mp hMS C hCstr
  rw [coverL3_eq_iUnion_connectedComponent] at hCempty
  have h0 := Set.eq_empty_of_subset (Set.subset_iUnion (fun c : G.ConnectedComponent ↦
    Subtype.val '' coverL3 (D.induce c.supp) {x : c.supp | x.1 ∈ C}) c₀) hCempty
  rw [hres₀] at h0; exact Set.image_eq_empty.mp h0

end ConnectedComponents

/-! ### Section 4: Whisker Graphs and Weighted Oriented Whiskers -/

section Whiskers
variable {V W : Type*}

/-- A simple graph `H` is a *whisker graph* of `G` if `H ≃g G.coronaK1`. -/
def IsWhiskerGraph (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  Nonempty (H ≃g G.coronaK1)

/-- Definitional unfolding of `IsWhiskerGraph`. -/
lemma isWhiskerGraph_def (G : SimpleGraph V) (H : SimpleGraph W) :
    IsWhiskerGraph G H = Nonempty (H ≃g G.coronaK1) := by rfl

/-- Characterization of `IsWhiskerGraph`. -/
@[grind =] theorem isWhiskerGraph_iff {G : SimpleGraph V} {H : SimpleGraph W} :
    IsWhiskerGraph G H ↔ Nonempty (H ≃g G.coronaK1) := by rfl

/-- Every graph isomorphic to a whisker graph is well-covered. -/
theorem isWellCovered_of_isWhiskerGraph {G : SimpleGraph V} {H : SimpleGraph W}
    (h : IsWhiskerGraph G H) : H.IsWellCovered :=
  let ⟨φ⟩ := h; φ.isWellCovered_iff.mpr (SimpleGraph.isWellCovered_coronaK1 G)

/-- `H` with weights `wH` is a weighted oriented whisker of `(D, wD)` witnessed by `e`. -/
def IsWeightedOrientedWhiskerWith (D : Digraph V) (wD : V → ℕ) (H : Digraph W) (wH : W → ℕ)
    (e : V ⊕ V ≃ W) : Prop :=
  (∀ u v : V, H.Adj (e (.inl u)) (e (.inl v)) ↔ D.Adj u v) ∧ (∀ u : V, wH (e (.inl u)) = wD u) ∧
  (∀ x y : V ⊕ V, H.toSimpleGraphInclusive.Adj (e x) (e y) ↔
    D.toSimpleGraphInclusive.coronaK1.Adj x y)

/-- Definitional unfolding of `IsWeightedOrientedWhiskerWith`. -/
lemma isWeightedOrientedWhiskerWith_def (D : Digraph V) (wD : V → ℕ) (H : Digraph W)
    (wH : W → ℕ) (e : V ⊕ V ≃ W) :
    IsWeightedOrientedWhiskerWith D wD H wH e =
      ((∀ u v : V, H.Adj (e (.inl u)) (e (.inl v)) ↔ D.Adj u v) ∧
        (∀ u : V, wH (e (.inl u)) = wD u) ∧ (∀ x y : V ⊕ V,
          H.toSimpleGraphInclusive.Adj (e x) (e y) ↔
            D.toSimpleGraphInclusive.coronaK1.Adj x y)) := by rfl

/-- Characterization of `IsWeightedOrientedWhiskerWith`. -/
@[grind =] theorem isWeightedOrientedWhiskerWith_iff {D : Digraph V} {wD : V → ℕ}
    {H : Digraph W} {wH : W → ℕ} {e : V ⊕ V ≃ W} :
    IsWeightedOrientedWhiskerWith D wD H wH e ↔
      (∀ u v : V, H.Adj (e (.inl u)) (e (.inl v)) ↔ D.Adj u v) ∧
      (∀ u : V, wH (e (.inl u)) = wD u) ∧ (∀ x y : V ⊕ V,
        H.toSimpleGraphInclusive.Adj (e x) (e y) ↔
          D.toSimpleGraphInclusive.coronaK1.Adj x y) := by rfl

/-- `(H, wH)` is a *weighted oriented whisker* of `(D, wD)` if some `e : V ⊕ V ≃ W` witnesses
`IsWeightedOrientedWhiskerWith`. -/
def IsWeightedOrientedWhisker (D : Digraph V) (wD : V → ℕ) (H : Digraph W) (wH : W → ℕ) : Prop :=
  ∃ e : V ⊕ V ≃ W, IsWeightedOrientedWhiskerWith D wD H wH e

/-- Definitional unfolding of `IsWeightedOrientedWhisker`. -/
lemma isWeightedOrientedWhisker_def (D : Digraph V) (wD : V → ℕ) (H : Digraph W) (wH : W → ℕ) :
    IsWeightedOrientedWhisker D wD H wH =
      ∃ e : V ⊕ V ≃ W, IsWeightedOrientedWhiskerWith D wD H wH e := by rfl

/-- Characterization of `IsWeightedOrientedWhisker`. -/
@[grind =] theorem isWeightedOrientedWhisker_iff {D : Digraph V} {wD : V → ℕ}
    {H : Digraph W} {wH : W → ℕ} :
    IsWeightedOrientedWhisker D wD H wH ↔
      ∃ e : V ⊕ V ≃ W, IsWeightedOrientedWhiskerWith D wD H wH e := by rfl

/-- The underlying simple graph of a weighted oriented whisker is a whisker graph. -/
theorem IsWeightedOrientedWhiskerWith.isWhiskerGraph {D : Digraph V} {wD : V → ℕ}
    {H : Digraph W} {wH : W → ℕ} {e : V ⊕ V ≃ W}
    (hwh : IsWeightedOrientedWhiskerWith D wD H wH e) :
    IsWhiskerGraph D.toSimpleGraphInclusive H.toSimpleGraphInclusive :=
  ⟨{ toEquiv := e.symm
     map_rel_iff' := fun {p q} ↦ by simpa using (hwh.2.2 (e.symm p) (e.symm q)).symm }⟩

/-- The underlying simple graph of any weighted oriented whisker is well-covered. -/
theorem IsWeightedOrientedWhisker.isWellCovered {D : Digraph V} {wD : V → ℕ}
    {H : Digraph W} {wH : W → ℕ} (hwh : IsWeightedOrientedWhisker D wD H wH) :
    H.toSimpleGraphInclusive.IsWellCovered :=
  let ⟨_, h⟩ := hwh; isWellCovered_of_isWhiskerGraph h.isWhiskerGraph

/-- A source-normalized oriented weighted whisker `(H, wH)` has the minimal-strong property iff
every base vertex sending a whisker arc to its pendant leaf has weight `1`. -/
theorem hasMinimalStrongProperty_whisker_iff {D : Digraph V} {wD : V → ℕ}
    {H : Digraph W} {wH : W → ℕ} {e : V ⊕ V ≃ W}
    (hH : H.IsOriented) (hnorm : IsSourceNormalized H wH)
    (hwh : IsWeightedOrientedWhiskerWith D wD H wH e) :
    HasMinimalStrongProperty H wH ↔
      ∀ x : V, H.Adj (e (.inl x)) (e (.inr x)) → wH (e (.inl x)) = 1 := by
  have hL : H.IsLoopless := hH.isLoopless
  have hN_inr : ∀ x : V, neighborhood H (e (.inr x)) = {e (.inl x)} := fun x ↦ by
    ext z; rw [neighborhood_eq_neighborSet hL, SimpleGraph.mem_neighborSet, Set.mem_singleton_iff]
    obtain ⟨t, rfl⟩ := e.surjective z; rw [hwh.2.2 (.inr x) t]
    cases t with
    | inl y => simp [SimpleGraph.coronaK1_adj_inr_inl, eq_comm]
    | inr y => simp [SimpleGraph.not_coronaK1_adj_inr_inr]
  have hAdj_pair : ∀ x : V, e (.inl x) ∈ neighborhood H (e (.inr x)) ∧
      e (.inr x) ∈ neighborhood H (e (.inl x)) := fun x ↦ by
    have h1 := (hwh.2.2 (.inl x) (.inr x)).mpr ((SimpleGraph.coronaK1_adj_inl_inr _ x x).mpr rfl)
    exact ⟨neighborhood_eq_neighborSet hL _ ▸ h1.symm, neighborhood_eq_neighborSet hL _ ▸ h1⟩
  constructor
  · intro hMS x hxy; by_contra hwx
    obtain ⟨z, hzx⟩ := hnorm.exists_adj_of_mem_heavyVertices (mem_heavyVertices_iff.mpr hwx)
    obtain ⟨t, rfl⟩ := e.surjective z
    have htadj := (hwh.2.2 t (.inl x)).mp ⟨hL.ne_of_adj hzx, .inl hzx⟩
    obtain ⟨u, rfl, hux_adj⟩ : ∃ u : V, t = .inl u ∧ D.toSimpleGraphInclusive.Adj u x := by
      cases t with
      | inl u => exact ⟨u, rfl, (SimpleGraph.coronaK1_adj_inl_inl _ u x).mp htadj⟩
      | inr u =>
        exact (hH hxy (((SimpleGraph.coronaK1_adj_inr_inl _ u x).mp htadj) ▸ hzx)).elim
    have hux : u ≠ x := D.toSimpleGraphInclusive.ne_of_adj hux_adj
    let C : Set W := (e '' (Set.range Sum.inl \ {Sum.inl u})) ∪ {e (.inr u), e (.inr x)}
    have hmem_inl : ∀ a : V, e (.inl a) ∈ C ↔ a ≠ u := fun a ↦ by simp [C, e.injective.eq_iff]
    have hmem_inr : ∀ a : V, e (.inr a) ∈ C ↔ a = u ∨ a = x :=
      fun a ↦ by simp [C, e.injective.eq_iff]
    have hCcov : IsVertexCover H C := isVertexCover_iff.mpr fun p q hpq ↦ by
      by_cases hp : p ∈ C; · exact .inl hp
      refine .inr ?_; obtain ⟨s, rfl⟩ := e.surjective p; obtain ⟨r, rfl⟩ := e.surjective q
      have hsr := (hwh.2.2 s r).mp ⟨hL.ne_of_adj hpq, .inl hpq⟩
      cases s with
      | inl a =>
        have ha : a = u := by by_contra hne; exact hp ((hmem_inl a).mpr hne)
        subst ha
        cases r with
        | inl b =>
          exact (hmem_inl b).mpr
            (D.toSimpleGraphInclusive.ne_of_adj
              ((SimpleGraph.coronaK1_adj_inl_inl _ a b).mp hsr)).symm
        | inr b =>
          exact (hmem_inr b).mpr (.inl ((SimpleGraph.coronaK1_adj_inl_inr _ a b).mp hsr).symm)
      | inr a => cases r with
        | inl b =>
          obtain rfl : a = b := (SimpleGraph.coronaK1_adj_inr_inl _ a b).mp hsr
          exact (hmem_inl a).mpr fun h ↦ hp ((hmem_inr a).mpr (.inl h))
        | inr b => exact (SimpleGraph.not_coronaK1_adj_inr_inr _ a b hsr).elim
    have hL3 : coverL3 H C = {e (.inr x)} := by
      ext p; rw [mem_coverL3_iff_nbhd, Set.mem_singleton_iff]
      obtain ⟨s, rfl⟩ := e.surjective p; rw [e.injective.eq_iff]
      refine ⟨fun ⟨hsC, hNsub⟩ ↦ ?_, by rintro rfl; exact ⟨(hmem_inr x).mpr (.inr rfl), by
        rw [hN_inr x, Set.singleton_subset_iff]; exact (hmem_inl x).mpr hux.symm⟩⟩
      cases s with
      | inl a =>
        obtain rfl : a = x :=
          ((hmem_inr a).mp (hNsub (hAdj_pair a).2)).resolve_left ((hmem_inl a).mp hsC)
        exact ((hmem_inl u).mp (hNsub (mem_neighborhood_iff.mpr (.inr hzx))) rfl).elim
      | inr a =>
        rcases (hmem_inr a).mp hsC with rfl | rfl
        · exact ((hmem_inl a).mp (hNsub (hAdj_pair a).1) rfl).elim
        · rfl
    have hCstr : IsStrongVertexCover H wH C := isStrongVertexCover_iff.mpr ⟨hCcov, fun p hp ↦ by
      rw [hL3, Set.mem_singleton_iff] at hp; subst hp
      refine ⟨e (.inl x), hxy, mem_coverL2_union_coverL3_of_out ((hmem_inl x).mpr hux.symm)
        fun q hq ↦ ?_, mem_heavyVertices_iff.mpr hwx⟩
      have hxq : H.Adj (e (.inl x)) q := by simpa [Digraph.outNeighborSet_def] using hq
      obtain ⟨r, rfl⟩ := e.surjective q
      have hxr := (hwh.2.2 (.inl x) r).mp ⟨hL.ne_of_adj hxq, .inl hxq⟩
      cases r with
      | inl a => exact (hmem_inl a).mpr fun h ↦ hH hzx (h ▸ hxq)
      | inr a =>
        exact (hmem_inr a).mpr (.inr ((SimpleGraph.coronaK1_adj_inl_inr _ x a).mp hxr).symm)⟩
    exact Set.singleton_ne_empty (e (.inr x))
      (hL3 ▸ (hasMinimalStrongProperty_iff_coverL3_empty hL).mp hMS C hCstr)
  · intro hcond; rw [hasMinimalStrongProperty_iff_coverL3_empty hL]; intro C hC
    have hnotboth : ∀ x : V, ¬ (e (.inl x) ∈ C ∧ e (.inr x) ∈ C) := fun x ⟨hLmem, hRmem⟩ ↦ by
      have hRx : e (.inr x) ∈ coverL3 H C := mem_coverL3_iff_nbhd.mpr
        ⟨hRmem, by rw [hN_inr x, Set.singleton_subset_iff]; exact hLmem⟩
      obtain ⟨z, hzx, _, hzw⟩ := (isStrongVertexCover_iff.mp hC).2 (e (.inr x)) hRx
      have hzmem : z ∈ neighborhood H (e (.inr x)) := mem_neighborhood_iff.mpr (.inr hzx)
      rw [hN_inr x, Set.mem_singleton_iff] at hzmem; subst hzmem
      exact (mem_heavyVertices_iff.mp hzw) (hcond x hzx)
    refine Set.eq_empty_iff_forall_notMem.mpr fun p hp ↦ ?_
    obtain ⟨hpC, hpN⟩ := mem_coverL3_iff_nbhd.mp hp; obtain ⟨t, rfl⟩ := e.surjective p
    cases t with
    | inl x => exact hnotboth x ⟨hpC, hpN (hAdj_pair x).2⟩
    | inr x => exact hnotboth x ⟨hpN (hAdj_pair x).1, hpC⟩

end Whiskers

/-! ### Section 5: Bipartite Weighted Oriented Graphs -/

section BipartiteMinimalStrong
variable {V : Type*}

/-- A fixed bijection `e : Fin s ⊕ Fin s ≃ V` witnessing the bipartite matching and transitivity
condition for a simple graph `G`. -/
def IsUnmixedBipartiteMatching (G : SimpleGraph V) {s : ℕ} (e : Fin s ⊕ Fin s ≃ V) : Prop :=
  G.IsIndepSet (Set.range (e ∘ Sum.inl)) ∧ G.IsIndepSet (Set.range (e ∘ Sum.inr)) ∧
  (∀ i : Fin s, G.Adj (e (Sum.inl i)) (e (Sum.inr i))) ∧
  (∀ j i k : Fin s, G.Adj (e (Sum.inl j)) (e (Sum.inr i)) →
    G.Adj (e (Sum.inl i)) (e (Sum.inr k)) → G.Adj (e (Sum.inl j)) (e (Sum.inr k)))

/-- Definitional unfolding of `IsUnmixedBipartiteMatching`. -/
lemma isUnmixedBipartiteMatching_def (G : SimpleGraph V) {s : ℕ} (e : Fin s ⊕ Fin s ≃ V) :
    IsUnmixedBipartiteMatching G e =
      (G.IsIndepSet (Set.range (e ∘ Sum.inl)) ∧ G.IsIndepSet (Set.range (e ∘ Sum.inr)) ∧
        (∀ i : Fin s, G.Adj (e (Sum.inl i)) (e (Sum.inr i))) ∧
        (∀ j i k : Fin s, G.Adj (e (Sum.inl j)) (e (Sum.inr i)) →
          G.Adj (e (Sum.inl i)) (e (Sum.inr k)) → G.Adj (e (Sum.inl j)) (e (Sum.inr k)))) := by
  rfl

/-- Characterization of `IsUnmixedBipartiteMatching`. -/
@[grind =] theorem isUnmixedBipartiteMatching_iff {G : SimpleGraph V} {s : ℕ}
    {e : Fin s ⊕ Fin s ≃ V} :
    IsUnmixedBipartiteMatching G e ↔
      G.IsIndepSet (Set.range (e ∘ Sum.inl)) ∧ G.IsIndepSet (Set.range (e ∘ Sum.inr)) ∧
      (∀ i : Fin s, G.Adj (e (Sum.inl i)) (e (Sum.inr i))) ∧
      (∀ j i k : Fin s, G.Adj (e (Sum.inl j)) (e (Sum.inr i)) →
        G.Adj (e (Sum.inl i)) (e (Sum.inr k)) → G.Adj (e (Sum.inl j)) (e (Sum.inr k))) := by rfl

/-- `HasUnmixedBipartiteMatching G` is the existence of some `IsUnmixedBipartiteMatching G e`. -/
theorem hasUnmixedBipartiteMatching_iff_exists {G : SimpleGraph V} :
    HasUnmixedBipartiteMatching G ↔
      ∃ (s : ℕ) (e : Fin s ⊕ Fin s ≃ V), IsUnmixedBipartiteMatching G e := by
  simp only [hasUnmixedBipartiteMatching_iff, isUnmixedBipartiteMatching_iff]

/-- The matching-partner involution swapping matched vertices across the bipartition. -/
def bipartiteMate {s : ℕ} (e : Fin s ⊕ Fin s ≃ V) (v : V) : V := e (Sum.swap (e.symm v))

/-- Definitional unfolding of `bipartiteMate`. -/
lemma bipartiteMate_def {s : ℕ} (e : Fin s ⊕ Fin s ≃ V) :
    bipartiteMate e = fun v ↦ e (Sum.swap (e.symm v)) := by rfl

/-- `bipartiteMate` maps `e (.inl i)` to `e (.inr i)`. -/
@[simp, grind =] theorem bipartiteMate_inl {s : ℕ} (e : Fin s ⊕ Fin s ≃ V) (i : Fin s) :
    bipartiteMate e (e (.inl i)) = e (.inr i) := by simp [bipartiteMate_def]

/-- `bipartiteMate` maps `e (.inr i)` to `e (.inl i)`. -/
@[simp, grind =] theorem bipartiteMate_inr {s : ℕ} (e : Fin s ⊕ Fin s ≃ V) (i : Fin s) :
    bipartiteMate e (e (.inr i)) = e (.inl i) := by simp [bipartiteMate_def]

/-- `bipartiteMate e` is an involution. -/
@[simp] theorem bipartiteMate_bipartiteMate {s : ℕ} (e : Fin s ⊕ Fin s ≃ V) (v : V) :
    bipartiteMate e (bipartiteMate e v) = v := by simp [bipartiteMate_def]

private theorem adj_bipartiteMate {G : SimpleGraph V} {s : ℕ} {e : Fin s ⊕ Fin s ≃ V}
    (hM : IsUnmixedBipartiteMatching G e) (v : V) : G.Adj v (bipartiteMate e v) := by
  obtain ⟨t, rfl⟩ := e.surjective v; cases t with
  | inl i => rw [bipartiteMate_inl]; exact (isUnmixedBipartiteMatching_iff.mp hM).2.2.1 i
  | inr i => rw [bipartiteMate_inr]; exact ((isUnmixedBipartiteMatching_iff.mp hM).2.2.1 i).symm

private theorem isLeft_ne_of_adj {G : SimpleGraph V} {s : ℕ} {e : Fin s ⊕ Fin s ≃ V}
    (hM : IsUnmixedBipartiteMatching G e) {u v : V} (huv : G.Adj u v) :
    (e.symm u).isLeft ≠ (e.symm v).isLeft := by
  rw [isUnmixedBipartiteMatching_iff] at hM
  obtain ⟨a, rfl⟩ := e.surjective u; obtain ⟨b, rfl⟩ := e.surjective v
  cases a with
  | inl i => cases b with
    | inl j => exact (hM.1 ⟨i, rfl⟩ ⟨j, rfl⟩ (G.ne_of_adj huv) huv).elim
    | inr _ => simp
  | inr i => cases b with
    | inl _ => simp
    | inr j => exact (hM.2.1 ⟨i, rfl⟩ ⟨j, rfl⟩ (G.ne_of_adj huv) huv).elim

private theorem not_mem_and_mate_mem_of_isMinimalVertexCover {G : SimpleGraph V} {s : ℕ}
    {e : Fin s ⊕ Fin s ≃ V} (hM : IsUnmixedBipartiteMatching G e) {C : Set V}
    (hC : G.IsMinimalVertexCover C) (v : V) : ¬ (v ∈ C ∧ bipartiteMate e v ∈ C) := by
  obtain ⟨hL, hR, _, htrans⟩ := isUnmixedBipartiteMatching_iff.mp hM
  rw [isMinimalVertexCover_iff_exists_notMem] at hC
  have hpair : ∀ i : Fin s, ¬ (e (.inl i) ∈ C ∧ e (.inr i) ∈ C) := fun i ⟨hiL, hiR⟩ ↦ by
    obtain ⟨y, hiy, hyC⟩ := hC.2 (e (.inl i)) hiL; obtain ⟨x, hix, hxC⟩ := hC.2 (e (.inr i)) hiR
    obtain ⟨ty, rfl⟩ := e.surjective y; obtain ⟨tx, rfl⟩ := e.surjective x
    cases ty with
    | inl k => exact hL ⟨i, rfl⟩ ⟨k, rfl⟩ (G.ne_of_adj hiy) hiy
    | inr k => cases tx with
      | inl j => exact (hC.1 (htrans j i k hix.symm hiy)).elim hxC hyC
      | inr j => exact hR ⟨i, rfl⟩ ⟨j, rfl⟩ (G.ne_of_adj hix) hix
  obtain ⟨t, rfl⟩ := e.surjective v; cases t with
  | inl i => simpa using hpair i
  | inr i => rintro ⟨h1, h2⟩; exact hpair i ⟨by simpa using h2, h1⟩

/-- Combinatorial characterization of the minimal-strong property for a source-normalized oriented
digraph whose underlying simple graph admits an unmixed bipartite matching `e`. -/
theorem hasMinimalStrongProperty_bipartite_iff {D : Digraph V} {w : V → ℕ} {s : ℕ}
    {e : Fin s ⊕ Fin s ≃ V} (hD : D.IsOriented) (hnorm : IsSourceNormalized D w)
    (hM : IsUnmixedBipartiteMatching D.toSimpleGraphInclusive e) :
    HasMinimalStrongProperty D w ↔
      ∀ x : V, w x ≠ 1 → ∀ y ∈ D.outNeighborSet x,
        neighborhood D (bipartiteMate e y) ⊆ D.outNeighborSet x ∧
          D.inNeighborSet (bipartiteMate e y) ∩ heavyVertices w = ∅ := by
  let G := D.toSimpleGraphInclusive; have hL : D.IsLoopless := hD.isLoopless
  have hmem_out : ∀ {a b : V}, b ∈ D.outNeighborSet a ↔ D.Adj a b := fun {a b} ↦ by
    rw [Digraph.outNeighborSet_def]; rfl
  have hmem_in : ∀ {a b : V}, b ∈ D.inNeighborSet a ↔ D.Adj b a := fun {a b} ↦ by
    rw [Digraph.inNeighborSet_def]; rfl
  have hmate_nbhd : ∀ v : V, bipartiteMate e v ∈ neighborhood D v := fun v ↦
    neighborhood_eq_neighborSet hL v ▸ (SimpleGraph.mem_neighborSet G v _).mpr
      (adj_bipartiteMate hM v)
  constructor
  · intro hMS x hxw
    let Sx : Set V := {v : V | (e.symm v).isLeft = (e.symm x).isLeft}
    have hside_opp : ∀ {u v : V}, v ∈ neighborhood D u → (u ∈ Sx ↔ v ∉ Sx) := fun {u v} huv ↦ by
      have hne := isLeft_ne_of_adj hM
        ((SimpleGraph.mem_neighborSet G u v).mp (neighborhood_eq_neighborSet hL u ▸ huv))
      simp only [Sx, Set.mem_ofPred_eq]
      cases h1 : (e.symm u).isLeft <;> cases h2 : (e.symm v).isLeft <;> simp_all
    have hcov_of : ∀ {K : Set V},
        (∀ {a b : V}, a ∈ Sx → b ∈ neighborhood D a → a ∈ K ∨ b ∈ K) → IsVertexCover D K :=
      fun hstep ↦ isVertexCover_iff.mpr fun u v huv ↦ by
        by_cases hu : u ∈ Sx
        · exact hstep hu (mem_neighborhood_iff.mpr (.inl huv))
        · exact (hstep (not_not.mp ((hside_opp (mem_neighborhood_iff.mpr (.inl huv))).not.mp hu))
            (mem_neighborhood_iff.mpr (.inr huv))).symm
    have hout_notSx : ∀ u ∈ D.outNeighborSet x, u ∉ Sx := fun u hu ↦
      (hside_opp (mem_neighborhood_iff.mpr (.inl (hmem_out.mp hu)))).mp rfl
    have hx_not_sub : ¬ neighborhood D x ⊆ D.outNeighborSet x := fun hsub ↦ by
      obtain ⟨u, hux⟩ := hnorm.exists_adj_of_mem_heavyVertices (mem_heavyVertices_iff.mpr hxw)
      exact hD hux (hmem_out.mp (hsub (mem_neighborhood_iff.mpr (.inr hux))))
    have hpartA : ∀ y ∈ D.outNeighborSet x,
        neighborhood D (bipartiteMate e y) ⊆ D.outNeighborSet x := by
      let C : Set V := D.outNeighborSet x ∪ {v ∈ Sx | ¬ neighborhood D v ⊆ D.outNeighborSet x}
      have hCcov : IsVertexCover D C := hcov_of fun {a b} ha hab ↦ by
        by_cases hsub : neighborhood D a ⊆ D.outNeighborSet x
        · exact .inr (.inl (hsub hab))
        · exact .inl (.inr ⟨ha, hsub⟩)
      have hL3sub : coverL3 D C ⊆ D.outNeighborSet x := fun v hv ↦ by
        obtain ⟨hvC, hvN⟩ := mem_coverL3_iff_nbhd.mp hv
        rcases hvC with h | ⟨hvSx, hnot⟩
        · exact h
        · exact (hnot fun z hz ↦ (hvN hz).resolve_right fun h ↦ (hside_opp hz).mp hvSx h.1).elim
      have hCstr : IsStrongVertexCover D w C := isStrongVertexCover_iff.mpr ⟨hCcov, fun v hv ↦
        ⟨x, hmem_out.mp (hL3sub hv), mem_coverL2_union_coverL3_of_out
          (.inr ⟨rfl, hx_not_sub⟩) Set.subset_union_left, mem_heavyVertices_iff.mpr hxw⟩⟩
      have hCmin := (isMinimalVertexCover_iff_toSimpleGraphInclusive hL).mp (hMS C hCstr)
      intro y hy; by_contra hnot
      have h0 := hside_opp (hmate_nbhd (bipartiteMate e y)); rw [bipartiteMate_bipartiteMate] at h0
      exact not_mem_and_mate_mem_of_isMinimalVertexCover hM hCmin y
        ⟨.inl hy, .inr ⟨h0.mpr (hout_notSx y hy), hnot⟩⟩
    intro y hy; refine ⟨hpartA y hy, Set.eq_empty_iff_forall_notMem.mpr ?_⟩
    rintro z ⟨hzm, hzw⟩
    have hxz : z ∈ D.outNeighborSet x :=
      hpartA y hy (mem_neighborhood_iff.mpr (.inr (hmem_in.mp hzm)))
    let C' : Set V := D.outNeighborSet x ∪
      {v ∈ Sx | bipartiteMate e v ∉ D.outNeighborSet x} ∪ D.outNeighborSet z
    have hC'cov : IsVertexCover D C' := hcov_of fun {a b} ha hab ↦ by
      by_cases hm : bipartiteMate e a ∈ D.outNeighborSet x
      · have hab' := hpartA (bipartiteMate e a) hm; rw [bipartiteMate_bipartiteMate] at hab'
        exact .inr (.inl (.inl (hab' hab)))
      · exact .inl (.inl (.inr ⟨ha, hm⟩))
    have hmatex : bipartiteMate e x ∉ D.outNeighborSet x := fun hm ↦ by
      have hsub := hpartA (bipartiteMate e x) hm; rw [bipartiteMate_bipartiteMate] at hsub
      exact hx_not_sub hsub
    have hzout_Sx : ∀ u ∈ D.outNeighborSet z, u ∈ Sx := fun u hu ↦ not_not.mp
      ((hside_opp (mem_neighborhood_iff.mpr (.inl (hmem_out.mp hu)))).not.mp
        (hout_notSx z hxz))
    have hC'str : IsStrongVertexCover D w C' := isStrongVertexCover_iff.mpr ⟨hC'cov, fun v hv ↦ by
      obtain ⟨hvC', hvN⟩ := mem_coverL3_iff_nbhd.mp hv
      by_cases hvSx : v ∈ Sx
      · have hmvNotSx := (hside_opp (hmate_nbhd v)).mp hvSx
        have hmvOut : bipartiteMate e v ∈ D.outNeighborSet x := by
          rcases hvN (hmate_nbhd v) with (h1 | ⟨h2, _⟩) | h3
          exacts [h1, (hmvNotSx h2).elim, (hmvNotSx (hzout_Sx _ h3)).elim]
        have hvOutZ : v ∈ D.outNeighborSet z := by
          rcases hvC' with (h1 | ⟨_, h2⟩) | h3
          exacts [(hout_notSx v h1 hvSx).elim, (h2 hmvOut).elim, h3]
        exact ⟨z, hmem_out.mp hvOutZ, mem_coverL2_union_coverL3_of_out
          (.inl (.inl hxz)) Set.subset_union_right, hzw⟩
      · have hvOutX : v ∈ D.outNeighborSet x := by
          rcases hvC' with (h1 | ⟨h2, _⟩) | h3
          exacts [h1, (hvSx h2).elim, (hvSx (hzout_Sx v h3)).elim]
        exact ⟨x, hmem_out.mp hvOutX, mem_coverL2_union_coverL3_of_out
          (.inl (.inr ⟨rfl, hmatex⟩)) (Set.subset_union_left.trans Set.subset_union_left),
          mem_heavyVertices_iff.mpr hxw⟩⟩
    exact not_mem_and_mate_mem_of_isMinimalVertexCover hM
      ((isMinimalVertexCover_iff_toSimpleGraphInclusive hL).mp (hMS C' hC'str)) y
      ⟨.inl (.inl hy), .inr (hmem_out.mpr (hmem_in.mp hzm))⟩
  · intro hcond; rw [hasMinimalStrongProperty_iff_coverL3_empty hL]; intro C hC
    refine Set.eq_empty_iff_forall_notMem.mpr fun y hy ↦ ?_
    obtain ⟨x, hxy, hx23, hxw⟩ := (isStrongVertexCover_iff.mp hC).2 y hy
    obtain ⟨hsub, hempty⟩ :=
      hcond x (mem_heavyVertices_iff.mp hxw) y (hmem_out.mpr hxy)
    have hxC1 : x ∈ C ∧ x ∉ coverL1 D C := by
      rw [← Set.mem_sdiff, diff_coverL1_eq_coverL2_union_coverL3]; exact hx23
    have houtC : D.outNeighborSet x ⊆ C := fun u hxu ↦ by
      by_contra huC
      exact hxC1.2 (mem_coverL1_iff.mpr ⟨hxC1.1, u, hmem_out.mp hxu, huC⟩)
    have hmateL3 : bipartiteMate e y ∈ coverL3 D C :=
      mem_coverL3_iff_nbhd.mpr ⟨(mem_coverL3_iff_nbhd.mp hy).2 (hmate_nbhd y), hsub.trans houtC⟩
    obtain ⟨z, hzm, _, hzw⟩ := (isStrongVertexCover_iff.mp hC).2 (bipartiteMate e y) hmateL3
    exact Set.eq_empty_iff_forall_notMem.mp hempty z ⟨hmem_in.mpr hzm, hzw⟩

/-- Combined combinatorial characterization of well-coveredness and the minimal-strong property
for a finite bipartite source-normalized oriented digraph without isolated vertices. -/
theorem isWellCovered_and_hasMinimalStrongProperty_bipartite_iff [Finite V]
    {D : Digraph V} {w : V → ℕ} (hD : D.IsOriented) (hnorm : IsSourceNormalized D w)
    (hbip : D.toSimpleGraphInclusive.IsBipartite)
    (hnoiso : ∀ v : V, ∃ u : V, D.toSimpleGraphInclusive.Adj v u) :
    (D.toSimpleGraphInclusive.IsWellCovered ∧ HasMinimalStrongProperty D w) ↔
      ∃ (s : ℕ) (e : Fin s ⊕ Fin s ≃ V),
        IsUnmixedBipartiteMatching D.toSimpleGraphInclusive e ∧
        ∀ x : V, w x ≠ 1 → ∀ y ∈ D.outNeighborSet x,
          neighborhood D (bipartiteMate e y) ⊆ D.outNeighborSet x ∧
            D.inNeighborSet (bipartiteMate e y) ∩ heavyVertices w = ∅ := by
  constructor
  · rintro ⟨hwc, hMS⟩
    obtain ⟨s, e, hM⟩ := hasUnmixedBipartiteMatching_iff_exists.mp
      ((isWellCovered_bipartite_iff hbip hnoiso).mp hwc)
    exact ⟨s, e, hM, (hasMinimalStrongProperty_bipartite_iff hD hnorm hM).mp hMS⟩
  · rintro ⟨s, e, hM, hcond⟩
    exact ⟨isWellCovered_of_hasUnmixedBipartiteMatching
        (hasUnmixedBipartiteMatching_iff_exists.mpr ⟨s, e, hM⟩),
      (hasMinimalStrongProperty_bipartite_iff hD hnorm hM).mpr hcond⟩

end BipartiteMinimalStrong

end Papers.arxiv_1710_03785
