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

public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.RingTheory.StanleyReisner.EdgeIdeal

import Mathlib.Data.Set.Card
import Mathlib.Order.Preorder.Finite

/-!
# Vertex Covers, Cover Partition, and Strong Vertex Covers

This module formalizes Sections 2.1–2.2 of Pitones, Reyes, and Toledo,
*Monomial ideals of weighted oriented graphs* (`arXiv:1710.03785v1`):

1. **Weights, neighborhoods, and vertex covers**:
   the heavy-vertex set `heavyVertices` ($V^+$), positive-weight and source-normalization predicates
   (`IsPosWeight`, `IsSourceNormalized`), vertex covers and minimal vertex covers (`IsVertexCover`,
   `IsMinimalVertexCover`) with bridges to `D.toSimpleGraphInclusive`, and the total neighborhood
   `neighborhood` (built from canonical `Digraph.outNeighborSet` and `Digraph.inNeighborSet`).
2. **Cover partition and strong vertex covers**:
   the partition `coverL1`, `coverL2`, `coverL3` of a vertex cover $C$, characterizations of
   $L_3(C)$ and minimality, strong vertex covers (`IsStrongVertexCover`), and specializations to
   minimal covers and the full vertex set $V$.

## Main declarations

- `Papers.arxiv_1710_03785.heavyVertices`, `Papers.arxiv_1710_03785.IsPosWeight`,
  `Papers.arxiv_1710_03785.IsSourceNormalized`
- `Papers.arxiv_1710_03785.IsVertexCover`, `Papers.arxiv_1710_03785.IsMinimalVertexCover`,
  `Papers.arxiv_1710_03785.neighborhood`
- `Papers.arxiv_1710_03785.coverL1`, `Papers.arxiv_1710_03785.coverL2`,
  `Papers.arxiv_1710_03785.coverL3`, `Papers.arxiv_1710_03785.IsStrongVertexCover`,
  `Papers.arxiv_1710_03785.coverL3_eq`, `Papers.arxiv_1710_03785.coverL3_eq_ssubset`,
  `Papers.arxiv_1710_03785.coverL3_eq_empty_iff`,
  `Papers.arxiv_1710_03785.isStrongVertexCover_iff_neighborhood`,
  `Papers.arxiv_1710_03785.IsMinimalVertexCover.isStrongVertexCover`,
  `Papers.arxiv_1710_03785.not_isMinimalVertexCover_univ`,
  `Papers.arxiv_1710_03785.isStrongVertexCover_univ_iff`

## Source correspondence

- `main.tex` (Section 2, lines 106–174; Remark 3.3, lines 233–236):
  - `heavyVertices` ($V^+$), `IsPosWeight`, `IsSourceNormalized`
  - `IsVertexCover`, `IsMinimalVertexCover` (Definition 2.1)
  - `Digraph.outNeighborSet`, `Digraph.inNeighborSet`, `neighborhood` (Definition 2.2)
  - `coverL1`, `coverL2`, `coverL3` (Definition 2.3, `\label{L-sets}`)
  - `coverL3_eq`, `coverL3_eq_ssubset` (Proposition 2.4, `\label{remark-L3}`)
  - `coverL3_eq_empty_iff` (Proposition 2.5, `\label{minimalcover-L3}`)
  - `IsStrongVertexCover` (Definition 2.6, `\label{strong-cover-defn}`)
  - `isStrongVertexCover_iff_neighborhood` (Remark 2.7, `\label{strong-cover}`)
  - `IsMinimalVertexCover.isStrongVertexCover` (Corollary 2.8, `\label{C-minimal-strong}`)
  - `not_isMinimalVertexCover_univ`, `isStrongVertexCover_univ_iff` (Remark 2.9, `\label{V-strong}`)
-/

public section

namespace Papers.arxiv_1710_03785

open Finset Function Relation

/-! ### Section 2.1: Heavy Vertices, Neighborhoods, and Vertex Covers -/

section WeightsAndNeighborhoods
variable {V : Type*}

/-- The set $V^+ = \{x \in V \mid w(x) \neq 1\}$ of vertices with non-unit weight. -/
def heavyVertices (w : V → ℕ) : Set V := {x : V | w x ≠ 1}

/-- Definitional unfolding of `heavyVertices`. -/
lemma heavyVertices_def (w : V → ℕ) : heavyVertices w = {x : V | w x ≠ 1} := by rfl

/-- Membership in `heavyVertices w` holds if and only if `w x ≠ 1`. -/
@[simp, grind =] theorem mem_heavyVertices_iff {w : V → ℕ} {x : V} :
    x ∈ heavyVertices w ↔ w x ≠ 1 := by rfl

/-- A vertex weight function is positive if `1 ≤ w x` for every vertex `x`. -/
def IsPosWeight (w : V → ℕ) : Prop := ∀ x : V, 1 ≤ w x

/-- Definitional unfolding of `IsPosWeight`. -/
lemma isPosWeight_def (w : V → ℕ) : IsPosWeight w = ∀ x : V, 1 ≤ w x := by rfl

/-- Characterization of `IsPosWeight`. -/
@[simp, grind =] theorem isPosWeight_iff {w : V → ℕ} : IsPosWeight w ↔ ∀ x : V, 1 ≤ w x := by rfl

/-- Weight positivity restricts to induced subdigraphs. -/
theorem IsPosWeight.restrict {w : V → ℕ} (hw : IsPosWeight w) (S : Set V) :
    IsPosWeight (fun x : S ↦ w x.1) := fun x ↦ hw x.1

/-- Source-normalization convention: every source vertex of `D` has weight `1`. -/
def IsSourceNormalized (D : Digraph V) (w : V → ℕ) : Prop := ∀ x : V, D.IsSource x → w x = 1

/-- Definitional unfolding of `IsSourceNormalized`. -/
lemma isSourceNormalized_def (D : Digraph V) (w : V → ℕ) :
    IsSourceNormalized D w = ∀ x : V, D.IsSource x → w x = 1 := by rfl

/-- Characterization of `IsSourceNormalized`. -/
@[simp, grind =] theorem isSourceNormalized_iff {D : Digraph V} {w : V → ℕ} :
    IsSourceNormalized D w ↔ ∀ x : V, D.IsSource x → w x = 1 := by rfl

/-- Under `IsSourceNormalized`, every vertex in `heavyVertices w` has at least one in-neighbor. -/
theorem IsSourceNormalized.exists_adj_of_mem_heavyVertices {D : Digraph V} {w : V → ℕ}
    (hnorm : IsSourceNormalized D w) {x : V} (hx : x ∈ heavyVertices w) : ∃ y : V, D.Adj y x := by
  by_contra h
  push Not at h
  exact hx (hnorm x h)

/-- A subset `C ⊆ V` is a vertex cover of `D` if every arc `(x, y)` has `x ∈ C` or `y ∈ C`. -/
def IsVertexCover (D : Digraph V) (C : Set V) : Prop :=
  ∀ ⦃x y : V⦄, D.Adj x y → x ∈ C ∨ y ∈ C

/-- Definitional unfolding of `IsVertexCover`. -/
lemma isVertexCover_def (D : Digraph V) (C : Set V) :
    IsVertexCover D C = ∀ ⦃x y : V⦄, D.Adj x y → x ∈ C ∨ y ∈ C := by rfl

/-- Characterization of `IsVertexCover`. -/
@[simp, grind =] theorem isVertexCover_iff {D : Digraph V} {C : Set V} :
    IsVertexCover D C ↔ ∀ ⦃x y : V⦄, D.Adj x y → x ∈ C ∨ y ∈ C := by rfl

/-- On a loopless digraph, vertex covers coincide with vertex covers of the inclusive underlying
simple graph. -/
theorem isVertexCover_iff_toSimpleGraphInclusive {D : Digraph V} (hD : D.IsLoopless)
    {C : Set V} : IsVertexCover D C ↔ D.toSimpleGraphInclusive.IsVertexCover C := by
  refine ⟨fun hC x y hxy ↦ ?_, fun hC x y hxy ↦ ?_⟩
  · rcases hxy.2 with hxy' | hyx'
    · exact hC hxy'
    · exact (hC hyx').symm
  · exact hC ⟨hD.ne_of_adj hxy, .inl hxy⟩

/-- The full vertex set `Set.univ` is always a vertex cover. -/
theorem isVertexCover_univ (D : Digraph V) : IsVertexCover D Set.univ :=
  fun _ _ _ ↦ .inl (Set.mem_univ _)

/-- A vertex cover `C` is upward closed under superset inclusion. -/
theorem IsVertexCover.mono_set {D : Digraph V} {C C' : Set V} (hsub : C ⊆ C')
    (hC : IsVertexCover D C) : IsVertexCover D C' :=
  fun _ _ hxy ↦ (hC hxy).imp (fun h ↦ hsub h) (fun h ↦ hsub h)

/-- Restricting a vertex cover to a subset `S` yields a vertex cover of `D.induce S`. -/
theorem IsVertexCover.induce {D : Digraph V} {C : Set V} (hC : IsVertexCover D C) (S : Set V) :
    IsVertexCover (D.induce S) {x : S | x.1 ∈ C} :=
  fun _ _ hxy ↦ hC (Digraph.induce_adj.mp hxy)

/-- A vertex cover `C` of `D` is minimal if no proper subset of `C` is a vertex cover of `D`. -/
def IsMinimalVertexCover (D : Digraph V) (C : Set V) : Prop :=
  IsVertexCover D C ∧ ∀ ⦃C' : Set V⦄, C' ⊂ C → ¬ IsVertexCover D C'

/-- Definitional unfolding of `IsMinimalVertexCover`. -/
lemma isMinimalVertexCover_def (D : Digraph V) (C : Set V) :
    IsMinimalVertexCover D C =
      (IsVertexCover D C ∧ ∀ ⦃C' : Set V⦄, C' ⊂ C → ¬ IsVertexCover D C') := by rfl

/-- Characterization of `IsMinimalVertexCover` via `D.Adj`. -/
theorem isMinimalVertexCover_iff {D : Digraph V} {C : Set V} :
    IsMinimalVertexCover D C ↔
      IsVertexCover D C ∧ ∀ ⦃C' : Set V⦄, IsVertexCover D C' → C' ⊆ C → C ⊆ C' := by
  refine and_congr_right fun _ ↦ ⟨fun hmin C' hC' hsub ↦ ?_, fun hmin C' hssub hC' ↦ ?_⟩
  · by_contra hnot
    exact hmin (ssubset_of_subset_not_subset hsub hnot) hC'
  · exact hssub.not_subset (hmin hC' hssub.subset)

/-- Every minimal vertex cover is a vertex cover. -/
theorem IsMinimalVertexCover.isVertexCover {D : Digraph V} {C : Set V}
    (hC : IsMinimalVertexCover D C) : IsVertexCover D C := hC.1

/-- On a loopless digraph, minimal vertex covers coincide with
`SimpleGraph.IsMinimalVertexCover` of the inclusive underlying simple graph. -/
@[simp] theorem isMinimalVertexCover_iff_toSimpleGraphInclusive {D : Digraph V}
    (hD : D.IsLoopless) {C : Set V} :
    IsMinimalVertexCover D C ↔ D.toSimpleGraphInclusive.IsMinimalVertexCover C := by
  rw [isMinimalVertexCover_iff, SimpleGraph.isMinimalVertexCover_iff,
    isVertexCover_iff_toSimpleGraphInclusive hD]
  simp only [isVertexCover_iff_toSimpleGraphInclusive hD]

/-- Every vertex cover of a digraph on a finite vertex type contains a minimal vertex cover. -/
theorem IsVertexCover.exists_isMinimalVertexCover [Finite V] {D : Digraph V} {C : Set V}
    (hC : IsVertexCover D C) : ∃ C' ⊆ C, IsMinimalVertexCover D C' := by
  let S : Set (Set V) := {A : Set V | A ⊆ C ∧ IsVertexCover D A}
  have hSfin : S.Finite := (Set.Finite.powerset (Set.toFinite C)).subset fun _ h ↦ h.1
  obtain ⟨C', ⟨hC'sub, hC'cov⟩, hC'min⟩ := hSfin.exists_minimal ⟨C, Set.Subset.rfl, hC⟩
  refine ⟨C', hC'sub, hC'cov, fun A hAssub hAcov ↦ ?_⟩
  have hle : C' ⊆ A := hC'min ⟨hAssub.subset.trans hC'sub, hAcov⟩ hAssub.subset
  exact hAssub.not_subset hle

/-- The neighborhood $N_D(x) = N_D^+(x) \cup N_D^-(x)$. -/
def neighborhood (D : Digraph V) (x : V) : Set V :=
  D.outNeighborSet x ∪ D.inNeighborSet x

/-- Definitional unfolding of `neighborhood`. -/
lemma neighborhood_def (D : Digraph V) (x : V) :
    neighborhood D x = D.outNeighborSet x ∪ D.inNeighborSet x := by rfl

/-- Membership in `neighborhood D x` means `D.Adj x y ∨ D.Adj y x`. -/
@[simp, grind =] theorem mem_neighborhood_iff {D : Digraph V} {x y : V} :
    y ∈ neighborhood D x ↔ D.Adj x y ∨ D.Adj y x := by rfl

/-- On a loopless digraph, `neighborhood D x` equals the neighbor set of
`D.toSimpleGraphInclusive`. -/
@[simp] theorem neighborhood_eq_neighborSet {D : Digraph V} (hD : D.IsLoopless) (x : V) :
    neighborhood D x = D.toSimpleGraphInclusive.neighborSet x := by
  ext y
  simp only [mem_neighborhood_iff, SimpleGraph.mem_neighborSet, Digraph.toSimpleGraphInclusive,
    SimpleGraph.fromRel_adj]
  exact ⟨fun h ↦ ⟨h.elim (fun hxy ↦ hD.ne_of_adj hxy) (fun hyx ↦ (hD.ne_of_adj hyx).symm), h⟩,
    fun h ↦ h.2⟩

/-- In a loopless digraph, no vertex belongs to its own neighborhood. -/
theorem notMem_neighborhood_self {D : Digraph V} (hD : D.IsLoopless) (x : V) :
    x ∉ neighborhood D x := fun h ↦ h.elim (hD x) (hD x)

end WeightsAndNeighborhoods

/-! ### Section 2.2: Cover Partition $L_1, L_2, L_3$ and Strong Vertex Covers -/

section CoverPartitionAndStrongCovers
variable {V : Type*}

/-- $L_1(C) = \{x \in C \mid N_D^+(x) \cap C^c \neq \emptyset\}$. -/
def coverL1 (D : Digraph V) (C : Set V) : Set V :=
  {x ∈ C | (D.outNeighborSet x ∩ Cᶜ).Nonempty}

/-- Definitional unfolding of `coverL1`. -/
lemma coverL1_def (D : Digraph V) (C : Set V) :
    coverL1 D C = {x ∈ C | (D.outNeighborSet x ∩ Cᶜ).Nonempty} := by rfl

/-- Membership characterization for `coverL1 D C`. -/
@[simp, grind =] theorem mem_coverL1_iff {D : Digraph V} {C : Set V} {x : V} :
    x ∈ coverL1 D C ↔ x ∈ C ∧ ∃ y : V, D.Adj x y ∧ y ∉ C := by
  simp [coverL1_def, Set.Nonempty]

/-- $L_2(C) = \{x \in C \mid x \notin L_1(C) \text{ and } N_D^-(x) \cap C^c \neq \emptyset\}$. -/
def coverL2 (D : Digraph V) (C : Set V) : Set V :=
  {x ∈ C | x ∉ coverL1 D C ∧ (D.inNeighborSet x ∩ Cᶜ).Nonempty}

/-- Definitional unfolding of `coverL2`. -/
lemma coverL2_def (D : Digraph V) (C : Set V) :
    coverL2 D C = {x ∈ C | x ∉ coverL1 D C ∧ (D.inNeighborSet x ∩ Cᶜ).Nonempty} := by rfl

/-- Membership characterization for `coverL2 D C`. -/
@[simp, grind =] theorem mem_coverL2_iff {D : Digraph V} {C : Set V} {x : V} :
    x ∈ coverL2 D C ↔
      x ∈ C ∧ (∀ y : V, D.Adj x y → y ∈ C) ∧ ∃ y : V, D.Adj y x ∧ y ∉ C := by
  simp only [coverL2_def, Set.mem_sep_iff, mem_coverL1_iff, Set.Nonempty, Set.mem_inter_iff,
    Set.mem_compl_iff]
  simp only [Digraph.inNeighborSet_def, Set.mem_ofPred_eq]
  push Not
  constructor
  · rintro ⟨hx, h1, ⟨y, hyx, hyC⟩⟩
    exact ⟨hx, h1 hx, y, hyx, hyC⟩
  · rintro ⟨hx, hout, y, hyx, hyC⟩
    exact ⟨hx, fun _ ↦ hout, ⟨y, hyx, hyC⟩⟩

/-- $L_3(C) = C \setminus (L_1(C) \cup L_2(C))$. -/
def coverL3 (D : Digraph V) (C : Set V) : Set V :=
  C \ (coverL1 D C ∪ coverL2 D C)

/-- Definitional unfolding of `coverL3`. -/
lemma coverL3_def (D : Digraph V) (C : Set V) :
    coverL3 D C = C \ (coverL1 D C ∪ coverL2 D C) := by rfl

/-- Membership characterization for `coverL3 D C`. -/
@[simp, grind =] theorem mem_coverL3_iff {D : Digraph V} {C : Set V} {x : V} :
    x ∈ coverL3 D C ↔
      x ∈ C ∧ (∀ y : V, D.Adj x y → y ∈ C) ∧ (∀ y : V, D.Adj y x → y ∈ C) := by
  rw [coverL3_def, Set.mem_sdiff, Set.mem_union, mem_coverL1_iff, mem_coverL2_iff]
  push Not
  constructor
  · rintro ⟨hx, h1, h2⟩
    exact ⟨hx, h1 hx, fun y hyx ↦ h2 hx (h1 hx) y hyx⟩
  · rintro ⟨hx, hout, hin⟩
    exact ⟨hx, fun _ y hxy ↦ hout y hxy, fun _ _ y hyx ↦ hin y hyx⟩

/-- `coverL1 D C` is contained in `C`. -/
theorem coverL1_subset (D : Digraph V) (C : Set V) : coverL1 D C ⊆ C := fun _ hx ↦ hx.1

/-- `coverL2 D C` is contained in `C`. -/
theorem coverL2_subset (D : Digraph V) (C : Set V) : coverL2 D C ⊆ C := fun _ hx ↦ hx.1

/-- `coverL3 D C` is contained in `C`. -/
theorem coverL3_subset (D : Digraph V) (C : Set V) : coverL3 D C ⊆ C := Set.sdiff_subset

/-- `coverL1 D C` and `coverL2 D C` are disjoint. -/
theorem disjoint_coverL1_coverL2 (D : Digraph V) (C : Set V) :
    Disjoint (coverL1 D C) (coverL2 D C) :=
  Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₂.2.1 hx₁

/-- `coverL1 D C` and `coverL3 D C` are disjoint. -/
theorem disjoint_coverL1_coverL3 (D : Digraph V) (C : Set V) :
    Disjoint (coverL1 D C) (coverL3 D C) :=
  Set.disjoint_left.mpr fun _ hx₁ hx₃ ↦ hx₃.2 (.inl hx₁)

/-- `coverL2 D C` and `coverL3 D C` are disjoint. -/
theorem disjoint_coverL2_coverL3 (D : Digraph V) (C : Set V) :
    Disjoint (coverL2 D C) (coverL3 D C) :=
  Set.disjoint_left.mpr fun _ hx₂ hx₃ ↦ hx₃.2 (.inr hx₂)

/-- The sets `coverL1 D C`, `coverL2 D C`, and `coverL3 D C` partition `C`. -/
theorem coverL1_union_coverL2_union_coverL3 (D : Digraph V) (C : Set V) :
    coverL1 D C ∪ coverL2 D C ∪ coverL3 D C = C := by
  ext x
  by_cases hx : x ∈ C
  · by_cases h1 : x ∈ coverL1 D C
    · simp [hx, h1]
    · by_cases h2 : x ∈ coverL2 D C
      · simp [hx, h2]
      · simp [coverL3_def, hx, h1, h2]
  · simp [coverL1_def, coverL2_def, coverL3_def, hx]

/-- `C \ coverL1 D C` equals `coverL2 D C ∪ coverL3 D C`. -/
theorem diff_coverL1_eq_coverL2_union_coverL3 (D : Digraph V) (C : Set V) :
    C \ coverL1 D C = coverL2 D C ∪ coverL3 D C := by
  ext x
  rw [Set.mem_sdiff, Set.mem_union, mem_coverL1_iff, mem_coverL2_iff, mem_coverL3_iff]
  push Not
  constructor
  · rintro ⟨hx, h1⟩
    by_cases h2 : ∃ y, D.Adj y x ∧ y ∉ C
    · exact .inl ⟨hx, h1 hx, h2⟩
    · push Not at h2
      exact .inr ⟨hx, h1 hx, h2⟩
  · rintro (⟨hx, hout, _⟩ | ⟨hx, hout, _⟩)
    · exact ⟨hx, fun _ ↦ hout⟩
    · exact ⟨hx, fun _ ↦ hout⟩

/-- **Proposition 2.4** (`\label{remark-L3}`, subset form):
$L_3(C) = \{x \in C \mid N_D(x) \subseteq C\}$. -/
theorem coverL3_eq (D : Digraph V) (C : Set V) :
    coverL3 D C = {x ∈ C | neighborhood D x ⊆ C} := by
  ext x
  rw [mem_coverL3_iff, Set.mem_sep_iff]
  simp only [Set.subset_def, mem_neighborhood_iff]
  exact ⟨fun ⟨hx, hout, hin⟩ ↦ ⟨hx, fun y h ↦ h.elim (hout y) (hin y)⟩,
    fun ⟨hx, hsub⟩ ↦ ⟨hx, fun y hxy ↦ hsub y (.inl hxy), fun y hyx ↦ hsub y (.inr hyx)⟩⟩

/-- **Proposition 2.4** (`\label{remark-L3}`, strict-subset form under looplessness):
$L_3(C) = \{x \in C \mid N_D(x) \subset C\}$. -/
theorem coverL3_eq_ssubset {D : Digraph V} (hD : D.IsLoopless) (C : Set V) :
    coverL3 D C = {x ∈ C | neighborhood D x ⊂ C} := by
  ext x
  rw [coverL3_eq, Set.mem_sep_iff, Set.mem_sep_iff]
  refine and_congr_right fun hx ↦ ⟨fun hsub ↦ ?_, fun hssub ↦ hssub.subset⟩
  exact ssubset_of_subset_not_subset hsub fun hCsub ↦ notMem_neighborhood_self hD x (hCsub hx)

/-- **Proposition 2.5** (`\label{minimalcover-L3}`):
for a vertex cover `C` of a loopless digraph `D`, $L_3(C) = \emptyset$ if and only if `C` is a
minimal vertex cover of `D`. -/
theorem coverL3_eq_empty_iff {D : Digraph V} (hD : D.IsLoopless) {C : Set V}
    (hC : IsVertexCover D C) : coverL3 D C = ∅ ↔ IsMinimalVertexCover D C := by
  rw [Set.eq_empty_iff_forall_notMem]
  constructor
  · intro hEmpty
    refine ⟨hC, fun C' hC'ssub hC'cov ↦ ?_⟩
    obtain ⟨x, hxC, hxC'⟩ := Set.exists_of_ssubset hC'ssub
    have hxL3 : x ∈ coverL3 D C := by
      rw [mem_coverL3_iff]
      refine ⟨hxC, fun y hxy ↦ ?_, fun y hyx ↦ ?_⟩
      · exact hC'ssub.subset ((hC'cov hxy).resolve_left hxC')
      · exact hC'ssub.subset ((hC'cov hyx).resolve_right hxC')
    exact hEmpty x hxL3
  · rintro hmin x hxL3
    have hsub : neighborhood D x ⊆ C \ {x} := fun y hy ↦ by
      have hyC : y ∈ C := ((coverL3_eq D C ▸ hxL3).2 hy)
      have hyx : y ≠ x := fun heq ↦ notMem_neighborhood_self hD x (heq ▸ hy)
      exact ⟨hyC, hyx⟩
    have hcov' : IsVertexCover D (C \ {x}) := by
      intro a b hab
      by_cases ha : a = x
      · subst ha; exact .inr (hsub (.inl hab))
      · by_cases hb : b = x
        · subst hb; exact .inl (hsub (.inr hab))
        · exact (hC hab).imp (fun haC ↦ ⟨haC, ha⟩) (fun hbC ↦ ⟨hbC, hb⟩)
    exact hmin.2 (Set.sdiff_singleton_ssubset.mpr hxL3.1) hcov'

/-- **Definition 2.6** (`\label{strong-cover-defn}`):
a vertex cover `C` of `D` is *strong* if for every $x \in L_3(C)$ there is an arc $(y, x)$ of `D`
with $y \in L_2(C) \cup L_3(C)$ and $y \in V^+$ (i.e., $w(y) \neq 1$). -/
def IsStrongVertexCover (D : Digraph V) (w : V → ℕ) (C : Set V) : Prop :=
  IsVertexCover D C ∧
    ∀ x ∈ coverL3 D C, ∃ y : V, D.Adj y x ∧ y ∈ coverL2 D C ∪ coverL3 D C ∧ y ∈ heavyVertices w

/-- Definitional unfolding of `IsStrongVertexCover`. -/
lemma isStrongVertexCover_def (D : Digraph V) (w : V → ℕ) (C : Set V) :
    IsStrongVertexCover D w C =
      (IsVertexCover D C ∧
        ∀ x ∈ coverL3 D C,
          ∃ y : V, D.Adj y x ∧ y ∈ coverL2 D C ∪ coverL3 D C ∧ y ∈ heavyVertices w) := by rfl

/-- Characterization of `IsStrongVertexCover`. -/
@[grind =] theorem isStrongVertexCover_iff {D : Digraph V} {w : V → ℕ} {C : Set V} :
    IsStrongVertexCover D w C ↔
      IsVertexCover D C ∧
        ∀ x ∈ coverL3 D C,
          ∃ y : V, D.Adj y x ∧ y ∈ coverL2 D C ∪ coverL3 D C ∧ y ∈ heavyVertices w := by rfl

/-- Every strong vertex cover is a vertex cover. -/
theorem IsStrongVertexCover.isVertexCover {D : Digraph V} {w : V → ℕ} {C : Set V}
    (hC : IsStrongVertexCover D w C) : IsVertexCover D C := hC.1

/-- **Remark 2.7** (`\label{strong-cover}`):
for a vertex cover `C`, `IsStrongVertexCover D w C` holds iff every $x \in C$ with
$N_D(x) \subseteq C$ has an in-neighbor $y \in N_D^-(x) \cap (C \setminus L_1(C))$ with
$w(y) \neq 1$. -/
theorem isStrongVertexCover_iff_neighborhood {D : Digraph V} {w : V → ℕ} {C : Set V}
    (hC : IsVertexCover D C) :
    IsStrongVertexCover D w C ↔
      ∀ x ∈ C, neighborhood D x ⊆ C →
        ∃ y ∈ D.inNeighborSet x ∩ (C \ coverL1 D C), y ∈ heavyVertices w := by
  rw [isStrongVertexCover_iff, and_iff_right hC, diff_coverL1_eq_coverL2_union_coverL3]
  constructor
  · intro h x hx hsub
    have hx3 : x ∈ coverL3 D C := coverL3_eq D C ▸ ⟨hx, hsub⟩
    obtain ⟨y, hyx, hy23, hyw⟩ := h x hx3
    exact ⟨y, ⟨hyx, hy23⟩, hyw⟩
  · intro h x hx3
    rw [coverL3_eq] at hx3
    obtain ⟨y, ⟨hyx, hy23⟩, hyw⟩ := h x hx3.1 hx3.2
    exact ⟨y, hyx, hy23, hyw⟩

/-- Strict-subset variant of Remark 2.7 on loopless digraphs. -/
theorem isStrongVertexCover_iff_neighborhood_ssubset {D : Digraph V} (hD : D.IsLoopless)
    {w : V → ℕ} {C : Set V} (hC : IsVertexCover D C) :
    IsStrongVertexCover D w C ↔
      ∀ x ∈ C, neighborhood D x ⊂ C →
        ∃ y ∈ D.inNeighborSet x ∩ (C \ coverL1 D C), y ∈ heavyVertices w := by
  rw [isStrongVertexCover_iff, and_iff_right hC, diff_coverL1_eq_coverL2_union_coverL3]
  constructor
  · intro h x hx hsub
    have hx3 : x ∈ coverL3 D C := coverL3_eq_ssubset hD C ▸ ⟨hx, hsub⟩
    obtain ⟨y, hyx, hy23, hyw⟩ := h x hx3
    exact ⟨y, ⟨hyx, hy23⟩, hyw⟩
  · intro h x hx3
    rw [coverL3_eq_ssubset hD] at hx3
    obtain ⟨y, ⟨hyx, hy23⟩, hyw⟩ := h x hx3.1 hx3.2
    exact ⟨y, hyx, hy23, hyw⟩

/-- **Corollary 2.8** (`\label{C-minimal-strong}`):
every minimal vertex cover of a loopless digraph `D` is a strong vertex cover. -/
theorem IsMinimalVertexCover.isStrongVertexCover {D : Digraph V} (hD : D.IsLoopless)
    {w : V → ℕ} {C : Set V} (hC : IsMinimalVertexCover D C) : IsStrongVertexCover D w C := by
  refine ⟨hC.isVertexCover, fun x hx ↦ ?_⟩
  rw [(coverL3_eq_empty_iff hD hC.isVertexCover).mpr hC] at hx
  exact hx.elim

/-- On the full vertex set `Set.univ`, $L_1(V) = \emptyset$. -/
@[simp] theorem coverL1_univ (D : Digraph V) : coverL1 D Set.univ = ∅ := by
  ext x; simp

/-- On the full vertex set `Set.univ`, $L_2(V) = \emptyset$. -/
@[simp] theorem coverL2_univ (D : Digraph V) : coverL2 D Set.univ = ∅ := by
  ext x; simp

/-- On the full vertex set `Set.univ`, $L_3(V) = V$. -/
@[simp] theorem coverL3_univ (D : Digraph V) : coverL3 D Set.univ = Set.univ := by
  ext x; simp

/-- **Remark 2.9** (`\label{V-strong}`, non-minimality):
on a nonempty vertex type, `Set.univ` is not a minimal vertex cover of a loopless digraph. -/
theorem not_isMinimalVertexCover_univ [Nonempty V] {D : Digraph V} (hD : D.IsLoopless) :
    ¬ IsMinimalVertexCover D Set.univ := by
  rw [← coverL3_eq_empty_iff hD (isVertexCover_univ D), coverL3_univ]
  exact Set.univ_nonempty.ne_empty

/-- **Remark 2.9** (`\label{V-strong}`, strongness):
`Set.univ` is a strong vertex cover of `D` if and only if $N_D^-(x) \cap V^+ \neq \emptyset$ for
every $x \in V$. -/
theorem isStrongVertexCover_univ_iff (D : Digraph V) (w : V → ℕ) :
    IsStrongVertexCover D w Set.univ ↔
      ∀ x : V, (D.inNeighborSet x ∩ heavyVertices w).Nonempty := by
  rw [isStrongVertexCover_iff, and_iff_right (isVertexCover_univ D), coverL3_univ, coverL2_univ,
    Set.empty_union]
  simp [Set.Nonempty]

end CoverPartitionAndStrongCovers

end Papers.arxiv_1710_03785
