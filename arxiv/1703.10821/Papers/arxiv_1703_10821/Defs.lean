module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gergely Kovács, Zsolt Tuza, Béla Vizvári,
   Hajie K. Jabbari, "A Note on the Polytope of Bipartite TSP", arXiv:1703.10821 (v1),
   https://arxiv.org/abs/1703.10821. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Combinatorial.TspPolytope
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Bipartite TSP Comb Definitions and Master Cut-Weight Decomposition

Foundational definitions and cut-weight bounds for Chvátal comb inequalities on bipartite graphs,
formalizing the bipartite partition framework, handle-tooth intersection decomposition, master
comb cut-weight upper bound, and literal comb structure from Gergely Kovács, Zsolt Tuza, Béla
Vizvári, and Hajie K. Jabbari (*Hajieh K. Jabbari* in `main.tex`), *"A Note on the Polytope of
Bipartite TSP"* (`arXiv:1703.10821v1`).

## Main declarations

- `Papers.arxiv_1703_10821.BipartitePartition`: explicit two-class vertex partition
  $V = \mathcal{C}\ell_1 \sqcup \mathcal{C}\ell_2$ of a finite simple graph $G$, with symmetry
  involution `BipartitePartition.symm`, disjoint-union and cardinality splitting lemmas, and the
  canonical constructor `BipartitePartition.completeBipartite` on `completeBipartiteGraph V₁ V₂`.
- `Papers.arxiv_1703_10821.handClass₁`, `Papers.arxiv_1703_10821.handClass₂`,
  `Papers.arxiv_1703_10821.toothUnion`, `Papers.arxiv_1703_10821.toothlessHand₁`,
  `Papers.arxiv_1703_10821.toothlessHand₂`, `Papers.arxiv_1703_10821.teethMeeting₁`, and
  `Papers.arxiv_1703_10821.teethDisjoint₁`: bipartition classes of the handle, union of teeth,
  toothless handle subsets, and the partition of tooth indices according to whether a tooth meets
  `handClass₁`.
- `Papers.arxiv_1703_10821.card_hand_eq_bipartite_decomp`: exact decomposition of `|H|` across
  teeth meeting `handClass₁`, teeth disjoint from `handClass₁`, and toothless handle vertices.
- `Papers.arxiv_1703_10821.combLhs_le_master` and
  `Papers.arxiv_1703_10821.satisfiesComb_of_bipartite_margin`: master upper bound on `combLhs`
  for any Dantzig--Fulkerson--Johnson (DFJ) TSP LP feasible vector on a bipartite graph, and the
  resulting sufficient margin condition for `SatisfiesComb`.
- `Papers.arxiv_1703_10821.LiteralComb`, `Papers.arxiv_1703_10821.literalCombLhs`,
  `Papers.arxiv_1703_10821.literalCombRhs`, `Papers.arxiv_1703_10821.SatisfiesLiteralComb`,
  and `Papers.arxiv_1703_10821.Comb.toLiteralComb`: literal comb definition omitting the
  condition that each tooth contains a vertex outside the handle.

## Source correspondence

- `main.tex` (`arXiv:1703.10821v1`):
  - Section 2 (Eq. (5)): literal comb constraints and comb inequality (`LiteralComb`,
    `literalCombLhs`, `literalCombRhs`, `SatisfiesLiteralComb`).
  - Section 3 (Lemmas 1–3 and Theorems 1–2): vertex bipartition
    $\mathcal{C}\ell_1, \mathcal{C}\ell_2$ (`BipartitePartition`), handle classes
    $\mathcal{H}^1, \mathcal{H}^2$ (`handClass₁`, `handClass₂`), toothless handle vertices
    (`toothlessHand₁`, `toothlessHand₂`), tooth-index partition (`teethMeeting₁`,
    `teethDisjoint₁`), handle cardinality decomposition (`card_hand_eq_bipartite_decomp`), and
    the master cut-weight upper bound (`combLhs_le_master`, `satisfiesComb_of_bipartite_margin`).

## Formalization notes

- Section 2 (`main.tex`, lines 221–226, Eq. (5)): the displayed definition of a comb states
  $\mathcal{H} \cap \mathcal{T}_i \neq \emptyset$, pairwise disjointness of teeth, and $t \ge 3$
  odd, omitting the standard Chvátal comb condition $\mathcal{T}_i \setminus \mathcal{H} \neq
  \emptyset$ (used in Section 3 when applying subtour elimination constraints to
  $\mathcal{T}_i \setminus \{a_i\}$ and $\mathcal{T}_i \setminus \mathcal{H}$). `LiteralComb`
  captures the literal Section 2 constraints, while `PaperLib.Optimization.TspPolytope.Comb`
  includes `tooth_sdiff_hand_nonempty`.
-/

public section

namespace Papers.arxiv_1703_10821

open Optimization.TspPolytope

/-! ### Bipartite graph partitions -/

section BipartitePartition

/-- An explicit two-class vertex bipartition $V = \mathcal{C}\ell_1 \sqcup \mathcal{C}\ell_2$ of a
finite simple graph `G`, given by two disjoint finsets covering `Finset.univ` such that every edge
of `G` has one endpoint in each class. -/
@[ext]
structure BipartitePartition {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) where
  /-- First vertex bipartition class $\mathcal{C}\ell_1$. -/
  class₁ : Finset V
  /-- Second vertex bipartition class $\mathcal{C}\ell_2$. -/
  class₂ : Finset V
  /-- The two bipartition classes are disjoint. -/
  disjoint : Disjoint class₁ class₂
  /-- The two bipartition classes cover all vertices of `V`. -/
  union_eq_univ : class₁ ∪ class₂ = Finset.univ
  /-- Every edge of `G` has one endpoint in `class₁` and one endpoint in `class₂`. -/
  isBipartiteWith : G.IsBipartiteWith (class₁ : Set V) (class₂ : Set V)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- Swap the two classes `class₁` and `class₂` of a `BipartitePartition`. -/
def BipartitePartition.symm (B : BipartitePartition G) : BipartitePartition G where
  class₁ := B.class₂
  class₂ := B.class₁
  disjoint := B.disjoint.symm
  union_eq_univ := by rw [Finset.union_comm, B.union_eq_univ]
  isBipartiteWith := B.isBipartiteWith.symm

/-- First class of `B.symm` equals `B.class₂`. -/
@[simp]
theorem BipartitePartition.symm_class₁ (B : BipartitePartition G) :
    B.symm.class₁ = B.class₂ := by rfl

/-- Second class of `B.symm` equals `B.class₁`. -/
@[simp]
theorem BipartitePartition.symm_class₂ (B : BipartitePartition G) :
    B.symm.class₂ = B.class₁ := by rfl

/-- Swapping classes twice returns the original `BipartitePartition`. -/
@[simp]
theorem BipartitePartition.symm_symm (B : BipartitePartition G) :
    B.symm.symm = B := by
  ext <;> rfl

/-- Every vertex belongs to either `B.class₁` or `B.class₂`. -/
theorem BipartitePartition.mem_class₁_or_class₂ (B : BipartitePartition G) (v : V) :
    v ∈ B.class₁ ∨ v ∈ B.class₂ := by
  have hv : v ∈ B.class₁ ∪ B.class₂ := B.union_eq_univ ▸ Finset.mem_univ v
  exact Finset.mem_union.mp hv

/-- A vertex in `B.class₁` does not belong to `B.class₂`. -/
theorem BipartitePartition.notMem_class₂_of_mem_class₁ (B : BipartitePartition G)
    {v : V} (hv : v ∈ B.class₁) : v ∉ B.class₂ :=
  Finset.disjoint_left.mp B.disjoint hv

/-- A vertex in `B.class₂` does not belong to `B.class₁`. -/
theorem BipartitePartition.notMem_class₁_of_mem_class₂ (B : BipartitePartition G)
    {v : V} (hv : v ∈ B.class₂) : v ∉ B.class₁ :=
  Finset.disjoint_right.mp B.disjoint hv

/-- The intersections `S ∩ B.class₁` and `S ∩ B.class₂` are disjoint for any `S : Finset V`. -/
theorem BipartitePartition.disjoint_inter_class₁_inter_class₂
    (B : BipartitePartition G) (S : Finset V) :
    Disjoint (S ∩ B.class₁) (S ∩ B.class₂) :=
  B.disjoint.mono Finset.inter_subset_right Finset.inter_subset_right

/-- Any vertex subset `S` is the disjoint union of `S ∩ B.class₁` and `S ∩ B.class₂`. -/
theorem BipartitePartition.inter_class₁_disjUnion_inter_class₂
    (B : BipartitePartition G) (S : Finset V) :
    (S ∩ B.class₁).disjUnion (S ∩ B.class₂)
      (B.disjoint_inter_class₁_inter_class₂ S) = S := by
  rw [Finset.disjUnion_eq_union, ← Finset.inter_union_distrib_left,
    B.union_eq_univ, Finset.inter_univ]

/-- The cardinality of `S` splits as `|S ∩ B.class₁| + |S ∩ B.class₂|`. -/
theorem BipartitePartition.card_eq_card_inter_add_card_inter
    (B : BipartitePartition G) (S : Finset V) :
    S.card = (S ∩ B.class₁).card + (S ∩ B.class₂).card := by
  conv_lhs => rw [← B.inter_class₁_disjUnion_inter_class₂ S]
  rw [Finset.card_disjUnion]

/-- Canonical bipartition of `completeBipartiteGraph V₁ V₂` into `Sum.inl` and `Sum.inr`. -/
def BipartitePartition.completeBipartite (V₁ V₂ : Type*) [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] :
    BipartitePartition (completeBipartiteGraph V₁ V₂) where
  class₁ := Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
  class₂ := Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩
  disjoint := Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hx₁
    obtain ⟨b, _, h⟩ := Finset.mem_map.mp hx₂
    exact Sum.inr_ne_inl h
  union_eq_univ := by
    ext x
    rcases x with a | b <;> simp
  isBipartiteWith :=
    { disjoint := Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
        simp only [Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_image,
          Finset.coe_univ, Set.mem_univ, true_and] at hx₁ hx₂
        obtain ⟨a, rfl⟩ := hx₁
        obtain ⟨b, h⟩ := hx₂
        exact Sum.inr_ne_inl h
      mem_of_adj := fun {u v} huv ↦ by
        rcases u with a | b <;> rcases v with c | d <;> simp at huv ⊢ }

/-- First class of `BipartitePartition.completeBipartite V₁ V₂`. -/
@[simp]
theorem BipartitePartition.completeBipartite_class₁ (V₁ V₂ : Type*) [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] :
    (BipartitePartition.completeBipartite V₁ V₂).class₁ =
      Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by rfl

/-- Second class of `BipartitePartition.completeBipartite V₁ V₂`. -/
@[simp]
theorem BipartitePartition.completeBipartite_class₂ (V₁ V₂ : Type*) [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] :
    (BipartitePartition.completeBipartite V₁ V₂).class₂ =
      Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by rfl

end BipartitePartition

/-! ### Hand classes, tooth union, toothless hand vertices, and intersection index sets -/

section HandAndTeeth

/-- Handle vertices in the first bipartition class: `C.hand ∩ B.class₁`. -/
def handClass₁ {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (C : Comb V) (B : BipartitePartition G) : Finset V :=
  C.hand ∩ B.class₁

/-- Definitional equality for `handClass₁`. -/
lemma handClass₁_def {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (C : Comb V) (B : BipartitePartition G) :
    handClass₁ C B = C.hand ∩ B.class₁ := by rfl

/-- Membership characterization for `handClass₁`. -/
@[simp, grind =]
lemma mem_handClass₁ {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {C : Comb V} {B : BipartitePartition G} {v : V} :
    v ∈ handClass₁ C B ↔ v ∈ C.hand ∧ v ∈ B.class₁ := Finset.mem_inter

/-- Handle vertices in the second bipartition class: `C.hand ∩ B.class₂`. -/
def handClass₂ {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (C : Comb V) (B : BipartitePartition G) : Finset V :=
  C.hand ∩ B.class₂

/-- Definitional equality for `handClass₂`. -/
lemma handClass₂_def {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (C : Comb V) (B : BipartitePartition G) :
    handClass₂ C B = C.hand ∩ B.class₂ := by rfl

/-- Membership characterization for `handClass₂`. -/
@[simp, grind =]
lemma mem_handClass₂ {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {C : Comb V} {B : BipartitePartition G} {v : V} :
    v ∈ handClass₂ C B ↔ v ∈ C.hand ∧ v ∈ B.class₂ := Finset.mem_inter

/-- Union of all teeth of `C`: `Finset.univ.biUnion C.tooth`. -/
def toothUnion {V : Type*} [DecidableEq V] (C : Comb V) : Finset V :=
  Finset.univ.biUnion C.tooth

/-- Definitional equality for `toothUnion`. -/
lemma toothUnion_def {V : Type*} [DecidableEq V] (C : Comb V) :
    toothUnion C = Finset.univ.biUnion C.tooth := by rfl

/-- Membership characterization for `toothUnion`. -/
@[simp, grind =]
lemma mem_toothUnion {V : Type*} [DecidableEq V] {C : Comb V} {v : V} :
    v ∈ toothUnion C ↔ ∃ i : Fin C.numTeeth, v ∈ C.tooth i := by
  rw [toothUnion_def, Finset.mem_biUnion]
  simp only [Finset.mem_univ, true_and]

/-- Handle vertices in `B.class₁` not belonging to any tooth of `C`. -/
def toothlessHand₁ {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (C : Comb V) (B : BipartitePartition G) : Finset V :=
  handClass₁ C B \ toothUnion C

/-- Definitional equality for `toothlessHand₁`. -/
lemma toothlessHand₁_def {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (C : Comb V) (B : BipartitePartition G) :
    toothlessHand₁ C B = handClass₁ C B \ toothUnion C := by rfl

/-- Membership characterization for `toothlessHand₁`. -/
@[simp, grind =]
lemma mem_toothlessHand₁ {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {C : Comb V} {B : BipartitePartition G} {v : V} :
    v ∈ toothlessHand₁ C B ↔ v ∈ handClass₁ C B ∧ v ∉ toothUnion C := Finset.mem_sdiff

/-- Handle vertices in `B.class₂` not belonging to any tooth of `C`. -/
def toothlessHand₂ {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (C : Comb V) (B : BipartitePartition G) : Finset V :=
  handClass₂ C B \ toothUnion C

/-- Definitional equality for `toothlessHand₂`. -/
lemma toothlessHand₂_def {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (C : Comb V) (B : BipartitePartition G) :
    toothlessHand₂ C B = handClass₂ C B \ toothUnion C := by rfl

/-- Membership characterization for `toothlessHand₂`. -/
@[simp, grind =]
lemma mem_toothlessHand₂ {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {C : Comb V} {B : BipartitePartition G} {v : V} :
    v ∈ toothlessHand₂ C B ↔ v ∈ handClass₂ C B ∧ v ∉ toothUnion C := Finset.mem_sdiff

/-- Indices of teeth that intersect `handClass₁ C B` nontrivially. -/
def teethMeeting₁ {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (C : Comb V) (B : BipartitePartition G) : Finset (Fin C.numTeeth) :=
  Finset.univ.filter fun i ↦ (handClass₁ C B ∩ C.tooth i).Nonempty

/-- Definitional equality for `teethMeeting₁`. -/
lemma teethMeeting₁_def {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (C : Comb V) (B : BipartitePartition G) :
    teethMeeting₁ C B =
      Finset.univ.filter fun i ↦ (handClass₁ C B ∩ C.tooth i).Nonempty := by rfl

/-- Membership characterization for `teethMeeting₁`. -/
@[simp, grind =]
lemma mem_teethMeeting₁ {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {C : Comb V} {B : BipartitePartition G} {i : Fin C.numTeeth} :
    i ∈ teethMeeting₁ C B ↔ (handClass₁ C B ∩ C.tooth i).Nonempty := by
  rw [teethMeeting₁_def, Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ i)

/-- Indices of teeth disjoint from `handClass₁ C B`. -/
def teethDisjoint₁ {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (C : Comb V) (B : BipartitePartition G) : Finset (Fin C.numTeeth) :=
  Finset.univ.filter fun i ↦ Disjoint (handClass₁ C B) (C.tooth i)

/-- Definitional equality for `teethDisjoint₁`. -/
lemma teethDisjoint₁_def {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (C : Comb V) (B : BipartitePartition G) :
    teethDisjoint₁ C B =
      Finset.univ.filter fun i ↦ Disjoint (handClass₁ C B) (C.tooth i) := by rfl

/-- Membership characterization for `teethDisjoint₁`. -/
@[simp, grind =]
lemma mem_teethDisjoint₁ {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {C : Comb V} {B : BipartitePartition G} {i : Fin C.numTeeth} :
    i ∈ teethDisjoint₁ C B ↔ Disjoint (handClass₁ C B) (C.tooth i) := by
  rw [teethDisjoint₁_def, Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ i)

/-- Swapping bipartition classes turns `handClass₁` into `handClass₂`. -/
@[simp]
theorem handClass₁_symm {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (C : Comb V) (B : BipartitePartition G) :
    handClass₁ C B.symm = handClass₂ C B := by rfl

/-- Swapping bipartition classes turns `handClass₂` into `handClass₁`. -/
@[simp]
theorem handClass₂_symm {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (C : Comb V) (B : BipartitePartition G) :
    handClass₂ C B.symm = handClass₁ C B := by rfl

/-- Swapping bipartition classes turns `toothlessHand₁` into `toothlessHand₂`. -/
@[simp]
theorem toothlessHand₁_symm {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (C : Comb V) (B : BipartitePartition G) :
    toothlessHand₁ C B.symm = toothlessHand₂ C B := by rfl

/-- Swapping bipartition classes turns `toothlessHand₂` into `toothlessHand₁`. -/
@[simp]
theorem toothlessHand₂_symm {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (C : Comb V) (B : BipartitePartition G) :
    toothlessHand₂ C B.symm = toothlessHand₁ C B := by rfl

/-- `teethMeeting₁ C B` and `teethDisjoint₁ C B` are disjoint. -/
theorem teethMeeting₁_disjoint_teethDisjoint₁ {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (C : Comb V) (B : BipartitePartition G) :
    Disjoint (teethMeeting₁ C B) (teethDisjoint₁ C B) := by
  rw [Finset.disjoint_left]
  intro i hi₁ hi₂
  rw [mem_teethMeeting₁] at hi₁
  rw [mem_teethDisjoint₁] at hi₂
  exact Finset.not_disjoint_iff_nonempty_inter.mpr hi₁ hi₂

/-- `teethMeeting₁ C B` and `teethDisjoint₁ C B` partition `Finset.univ`. -/
theorem teethMeeting₁_union_teethDisjoint₁ {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (C : Comb V) (B : BipartitePartition G) :
    teethMeeting₁ C B ∪ teethDisjoint₁ C B = Finset.univ := by
  ext i
  simp only [Finset.mem_union, mem_teethMeeting₁, mem_teethDisjoint₁, Finset.mem_univ,
    iff_true, Finset.disjoint_iff_inter_eq_empty, ← Finset.not_nonempty_iff_eq_empty]
  exact em _

/-- Total tooth count equals `|teethMeeting₁ C B| + |teethDisjoint₁ C B|`. -/
theorem card_teethMeeting₁_add_card_teethDisjoint₁ {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (C : Comb V) (B : BipartitePartition G) :
    (teethMeeting₁ C B).card + (teethDisjoint₁ C B).card = C.numTeeth := by
  rw [← Finset.card_union_of_disjoint (teethMeeting₁_disjoint_teethDisjoint₁ C B),
    teethMeeting₁_union_teethDisjoint₁, Finset.card_univ, Fintype.card_fin]

/-- Every tooth disjoint from `handClass₁ C B` intersects `handClass₂ C B` nontrivially. -/
theorem handClass₂_inter_tooth_nonempty_of_mem_teethDisjoint₁
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (C : Comb V) (B : BipartitePartition G) {i : Fin C.numTeeth}
    (hi : i ∈ teethDisjoint₁ C B) :
    (handClass₂ C B ∩ C.tooth i).Nonempty := by
  rw [mem_teethDisjoint₁] at hi
  obtain ⟨v, hv⟩ := C.hand_inter_tooth_nonempty i
  obtain ⟨hvH, hvT⟩ := Finset.mem_inter.mp hv
  rcases B.mem_class₁_or_class₂ v with hv₁ | hv₂
  · exact absurd hvT (Finset.disjoint_left.mp hi (Finset.mem_inter.mpr ⟨hvH, hv₁⟩))
  · exact ⟨v, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hvH, hv₂⟩, hvT⟩⟩

/-- When each tooth meets at most one handle class, `teethMeeting₁ C B.symm` equals
`teethDisjoint₁ C B`. -/
@[simp]
theorem teethMeeting₁_symm_of_single_class {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (C : Comb V) (B : BipartitePartition G)
    (hsingle : ∀ i : Fin C.numTeeth,
      Disjoint (handClass₁ C B) (C.tooth i) ∨ Disjoint (handClass₂ C B) (C.tooth i)) :
    teethMeeting₁ C B.symm = teethDisjoint₁ C B := by
  ext i
  rw [mem_teethMeeting₁, handClass₁_symm, mem_teethDisjoint₁]
  constructor
  · intro hne
    rcases hsingle i with hdisj₁ | hdisj₂
    · exact hdisj₁
    · exact absurd hne (Finset.not_disjoint_iff_nonempty_inter.mpr.mt (not_not.mpr hdisj₂))
  · intro hdisj₁
    exact handClass₂_inter_tooth_nonempty_of_mem_teethDisjoint₁ C B
      (mem_teethDisjoint₁.mpr hdisj₁)

/-- When each tooth meets at most one handle class, `teethDisjoint₁ C B.symm` equals
`teethMeeting₁ C B`. -/
@[simp]
theorem teethDisjoint₁_symm_of_single_class {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (C : Comb V) (B : BipartitePartition G)
    (hsingle : ∀ i : Fin C.numTeeth,
      Disjoint (handClass₁ C B) (C.tooth i) ∨ Disjoint (handClass₂ C B) (C.tooth i)) :
    teethDisjoint₁ C B.symm = teethMeeting₁ C B := by
  ext i
  rw [mem_teethDisjoint₁, handClass₁_symm, mem_teethMeeting₁]
  constructor
  · intro hdisj₂
    by_contra hnot
    have hdisj₁ : Disjoint (handClass₁ C B) (C.tooth i) :=
      Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hnot)
    have hne₂ := handClass₂_inter_tooth_nonempty_of_mem_teethDisjoint₁ C B
      (mem_teethDisjoint₁.mpr hdisj₁)
    exact Finset.not_disjoint_iff_nonempty_inter.mpr hne₂ hdisj₂
  · intro hne₁
    rcases hsingle i with hdisj₁ | hdisj₂
    · exact absurd hne₁ (fun h ↦ Finset.not_disjoint_iff_nonempty_inter.mpr h hdisj₁)
    · exact hdisj₂

end HandAndTeeth

/-! ### Master hand cardinality decomposition and master comb cut-weight bound -/

section MasterInequality

private lemma card_inter_toothUnion_add_card_sdiff {V : Type*} [DecidableEq V]
    (C : Comb V) (A : Finset V) :
    A.card = (∑ i : Fin C.numTeeth, (A ∩ C.tooth i).card) + (A \ toothUnion C).card := by
  rw [← Finset.card_inter_add_card_sdiff A (toothUnion C), toothUnion_def,
    Finset.inter_biUnion, Finset.card_biUnion]
  intro i _ j _ hij
  exact (C.tooth_pairwise_disjoint hij).mono
    Finset.inter_subset_right Finset.inter_subset_right

private lemma sum_fin_eq_sum_meeting₁_add_disjoint₁ {M : Type*} [AddCommMonoid M]
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (C : Comb V) (B : BipartitePartition G) (f : Fin C.numTeeth → M) :
    (∑ i : Fin C.numTeeth, f i) =
      (∑ i ∈ teethMeeting₁ C B, f i) + (∑ i ∈ teethDisjoint₁ C B, f i) := by
  rw [← Finset.sum_union (teethMeeting₁_disjoint_teethDisjoint₁ C B),
    teethMeeting₁_union_teethDisjoint₁]

private lemma sum_card_add_card_sub_one {ι : Type*} (s : Finset ι) (g : ι → ℕ)
    (hg : ∀ i ∈ s, 1 ≤ g i) :
    (∑ i ∈ s, g i) = s.card + ∑ i ∈ s, (g i - 1) := by
  have hcongr : ∀ i ∈ s, g i = 1 + (g i - 1) := fun i hi ↦ (Nat.add_sub_cancel' (hg i hi)).symm
  rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
    mul_one]

private lemma card_hand_eq_bipartite_decomp_nat {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (C : Comb V) (B : BipartitePartition G) :
    C.hand.card =
      (teethMeeting₁ C B).card +
      (∑ i ∈ teethMeeting₁ C B, ((handClass₁ C B ∩ C.tooth i).card - 1)) +
      (∑ i ∈ teethMeeting₁ C B, (handClass₂ C B ∩ C.tooth i).card) +
      (teethDisjoint₁ C B).card +
      (∑ i ∈ teethDisjoint₁ C B, ((handClass₂ C B ∩ C.tooth i).card - 1)) +
      (toothlessHand₁ C B).card +
      (toothlessHand₂ C B).card := by
  have hhand : C.hand.card = (handClass₁ C B).card + (handClass₂ C B).card :=
    B.card_eq_card_inter_add_card_inter C.hand
  have h1 : (handClass₁ C B).card =
      (teethMeeting₁ C B).card +
      (∑ i ∈ teethMeeting₁ C B, ((handClass₁ C B ∩ C.tooth i).card - 1)) +
      (toothlessHand₁ C B).card := by
    rw [card_inter_toothUnion_add_card_sdiff C (handClass₁ C B),
      sum_fin_eq_sum_meeting₁_add_disjoint₁ C B (fun i ↦ (handClass₁ C B ∩ C.tooth i).card),
      toothlessHand₁_def]
    have hzero : (∑ i ∈ teethDisjoint₁ C B, (handClass₁ C B ∩ C.tooth i).card) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [Finset.disjoint_iff_inter_eq_empty.mp (mem_teethDisjoint₁.mp hi), Finset.card_empty]
    have hpos : ∀ i ∈ teethMeeting₁ C B, 1 ≤ (handClass₁ C B ∩ C.tooth i).card := fun i hi ↦
      (mem_teethMeeting₁.mp hi).card_pos
    rw [hzero, add_zero, sum_card_add_card_sub_one (teethMeeting₁ C B) _ hpos]
  have h2 : (handClass₂ C B).card =
      (∑ i ∈ teethMeeting₁ C B, (handClass₂ C B ∩ C.tooth i).card) +
      (teethDisjoint₁ C B).card +
      (∑ i ∈ teethDisjoint₁ C B, ((handClass₂ C B ∩ C.tooth i).card - 1)) +
      (toothlessHand₂ C B).card := by
    rw [card_inter_toothUnion_add_card_sdiff C (handClass₂ C B),
      sum_fin_eq_sum_meeting₁_add_disjoint₁ C B (fun i ↦ (handClass₂ C B ∩ C.tooth i).card),
      toothlessHand₂_def]
    have hpos : ∀ i ∈ teethDisjoint₁ C B, 1 ≤ (handClass₂ C B ∩ C.tooth i).card := fun i hi ↦
      (handClass₂_inter_tooth_nonempty_of_mem_teethDisjoint₁ C B hi).card_pos
    rw [sum_card_add_card_sub_one (teethDisjoint₁ C B) _ hpos]
    omega
  omega

/-- Exact decomposition of the handle cardinality `|C.hand|` across teeth meeting `handClass₁`,
teeth disjoint from `handClass₁`, and toothless handle vertices in both bipartition classes. -/
theorem card_hand_eq_bipartite_decomp {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (C : Comb V) (B : BipartitePartition G) :
    (C.hand.card : ℝ) =
      ((teethMeeting₁ C B).card : ℝ) +
      (∑ i ∈ teethMeeting₁ C B, (((handClass₁ C B ∩ C.tooth i).card - 1 : ℕ) : ℝ)) +
      (∑ i ∈ teethMeeting₁ C B, ((handClass₂ C B ∩ C.tooth i).card : ℝ)) +
      ((teethDisjoint₁ C B).card : ℝ) +
      (∑ i ∈ teethDisjoint₁ C B, (((handClass₂ C B ∩ C.tooth i).card - 1 : ℕ) : ℝ)) +
      ((toothlessHand₁ C B).card : ℝ) +
      ((toothlessHand₂ C B).card : ℝ) := by
  have hnat : (C.hand.card : ℝ) =
      ((teethMeeting₁ C B).card +
      (∑ i ∈ teethMeeting₁ C B, ((handClass₁ C B ∩ C.tooth i).card - 1)) +
      (∑ i ∈ teethMeeting₁ C B, (handClass₂ C B ∩ C.tooth i).card) +
      (teethDisjoint₁ C B).card +
      (∑ i ∈ teethDisjoint₁ C B, ((handClass₂ C B ∩ C.tooth i).card - 1)) +
      (toothlessHand₁ C B).card +
      (toothlessHand₂ C B).card : ℕ) := by
    exact_mod_cast card_hand_eq_bipartite_decomp_nat C B
  rw [hnat]
  push_cast
  ring

private lemma bipartiteCutWeight_le_two_mul_card_left {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (B : BipartitePartition G)
    {x : Sym2 V → ℝ} (hx : IsTspLpFeasible G x) {A : Finset V}
    (hA : (A : Set V) ⊆ (B.class₁ : Set V)) (B' : Finset V) :
    bipartiteCutWeight G x A B' ≤ 2 * (A.card : ℝ) := by
  rw [bipartiteCutWeight_eq_sum_singleton_left G x B.isBipartiteWith hA B']
  have hle : ∀ u ∈ A, bipartiteCutWeight G x {u} B' ≤ (2 : ℝ) := fun u _ ↦
    (bipartiteCutWeight_singleton_left_le_weightedDeg G x u B' hx.nonneg).trans
      (hx.isDegreeConstrained.weightedDeg_le u)
  calc ∑ u ∈ A, bipartiteCutWeight G x {u} B'
      ≤ ∑ _u ∈ A, (2 : ℝ) := Finset.sum_le_sum hle
    _ = 2 * (A.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

private lemma bipartiteCutWeight_le_two_mul_card_right {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (B : BipartitePartition G)
    {x : Sym2 V → ℝ} (hx : IsTspLpFeasible G x) (A : Finset V) {B' : Finset V}
    (hB' : (B' : Set V) ⊆ (B.class₂ : Set V)) :
    bipartiteCutWeight G x A B' ≤ 2 * (B'.card : ℝ) := by
  rw [bipartiteCutWeight_symm]
  exact bipartiteCutWeight_le_two_mul_card_left B.symm hx hB' A

private lemma edgeWeightSum_eq_bipartiteCutWeight_classes {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (B : BipartitePartition G)
    (x : Sym2 V → ℝ) (S : Finset V) :
    edgeWeightSum G x S = bipartiteCutWeight G x (S ∩ B.class₁) (S ∩ B.class₂) := by
  have h := edgeWeightSum_eq_bipartiteCutWeight_inter G x B.isBipartiteWith S
  rwa [Finset.toFinset_coe, Finset.toFinset_coe] at h

private lemma bipartiteCutWeight_handClass₁_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (C : Comb V) (B : BipartitePartition G)
    (x : Sym2 V → ℝ) :
    bipartiteCutWeight G x (handClass₁ C B) (handClass₂ C B) =
      bipartiteCutWeight G x (toothlessHand₁ C B) (handClass₂ C B) +
      ∑ i ∈ teethMeeting₁ C B,
        bipartiteCutWeight G x (handClass₁ C B ∩ C.tooth i) (handClass₂ C B) := by
  let U : Finset V := (teethMeeting₁ C B).biUnion fun i ↦ handClass₁ C B ∩ C.tooth i
  have hU_sub : U ⊆ handClass₁ C B :=
    Finset.biUnion_subset.mpr fun _ _ ↦ Finset.inter_subset_left
  have hsdiff : handClass₁ C B \ U = toothlessHand₁ C B := by
    ext v
    simp only [U, toothlessHand₁_def, Finset.mem_sdiff, Finset.mem_biUnion, mem_teethMeeting₁,
      Finset.mem_inter, toothUnion_def, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hv₁, hvU⟩
      exact ⟨hv₁, fun ⟨i, hvi⟩ ↦ hvU ⟨i, ⟨v, Finset.mem_inter.mpr ⟨hv₁, hvi⟩⟩, hv₁, hvi⟩⟩
    · rintro ⟨hv₁, hvT⟩
      exact ⟨hv₁, fun ⟨i, _, _, hvi⟩ ↦ hvT ⟨i, hvi⟩⟩
  have hdecomp : handClass₁ C B = (handClass₁ C B \ U).disjUnion U Finset.sdiff_disjoint := by
    rw [Finset.disjUnion_eq_union, Finset.sdiff_union_of_subset hU_sub]
  have hsub₁ : ((handClass₁ C B \ U : Finset V) : Set V) ⊆ (B.class₁ : Set V) := by
    intro v hv
    exact (Finset.mem_inter.mp (Finset.mem_sdiff.mp hv).1).2
  have hsub₂ : (U : Set V) ⊆ (B.class₁ : Set V) := by
    intro v hv
    exact (Finset.mem_inter.mp (hU_sub hv)).2
  have hbi : ∀ i ∈ teethMeeting₁ C B,
      ((handClass₁ C B ∩ C.tooth i : Finset V) : Set V) ⊆ (B.class₁ : Set V) := by
    intro i _ v hv
    exact (Finset.mem_inter.mp (Finset.mem_inter.mp hv).1).2
  have hdisj :
      ((teethMeeting₁ C B : Finset (Fin C.numTeeth)) : Set (Fin C.numTeeth)).PairwiseDisjoint
        fun i ↦ handClass₁ C B ∩ C.tooth i :=
    fun i _ j _ hij ↦ (C.tooth_pairwise_disjoint hij).mono
      Finset.inter_subset_right Finset.inter_subset_right
  conv_lhs => rw [hdecomp]
  rw [bipartiteCutWeight_disjUnion_left G x B.isBipartiteWith hsub₁ hsub₂
    Finset.sdiff_disjoint (handClass₂ C B), hsdiff,
    bipartiteCutWeight_biUnion_left G x B.isBipartiteWith (teethMeeting₁ C B) _ hbi hdisj]

private lemma cut_plus_tooth_le_of_mem_teethMeeting₁ {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (C : Comb V) (B : BipartitePartition G)
    {x : Sym2 V → ℝ} (hx : IsTspLpFeasible G x) {i : Fin C.numTeeth}
    (hi : i ∈ teethMeeting₁ C B) :
    bipartiteCutWeight G x (handClass₁ C B ∩ C.tooth i) (handClass₂ C B) +
      edgeWeightSum G x (C.tooth i) ≤
      ((C.tooth i).card : ℝ) +
      (((handClass₁ C B ∩ C.tooth i).card - 1 : ℕ) : ℝ) +
      ((handClass₂ C B ∩ C.tooth i).card : ℝ) := by
  let H₁T := handClass₁ C B ∩ C.tooth i
  let H₂T := handClass₂ C B ∩ C.tooth i
  let U₁ := (C.tooth i \ C.hand) ∩ B.class₁
  let U₂ := (C.tooth i \ C.hand) ∩ B.class₂
  have hd₁ : Disjoint H₁T U₁ := Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦
    (Finset.mem_sdiff.mp (Finset.mem_inter.mp hv₂).1).2
      (Finset.mem_inter.mp (Finset.mem_inter.mp hv₁).1).1
  have hd₂ : Disjoint H₂T U₂ := Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦
    (Finset.mem_sdiff.mp (Finset.mem_inter.mp hv₂).1).2
      (Finset.mem_inter.mp (Finset.mem_inter.mp hv₁).1).1
  have hdH₂ : Disjoint (handClass₂ C B) U₂ := Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦
    (Finset.mem_sdiff.mp (Finset.mem_inter.mp hv₂).1).2 (Finset.mem_inter.mp hv₁).1
  have heq₁ : C.tooth i ∩ B.class₁ = H₁T.disjUnion U₁ hd₁ := by
    ext v
    simp only [H₁T, U₁, handClass₁_def, Finset.mem_disjUnion, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have heq₂ : C.tooth i ∩ B.class₂ = H₂T.disjUnion U₂ hd₂ := by
    ext v
    simp only [H₂T, U₂, handClass₂_def, Finset.mem_disjUnion, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hH₁T_sub : (H₁T : Set V) ⊆ (B.class₁ : Set V) := fun v hv ↦
    (Finset.mem_inter.mp (Finset.mem_inter.mp hv).1).2
  have hU₁_sub : (U₁ : Set V) ⊆ (B.class₁ : Set V) := fun v hv ↦ (Finset.mem_inter.mp hv).2
  have hH₂T_sub : (H₂T : Set V) ⊆ (B.class₂ : Set V) := fun v hv ↦
    (Finset.mem_inter.mp (Finset.mem_inter.mp hv).1).2
  have hU₂_sub : (U₂ : Set V) ⊆ (B.class₂ : Set V) := fun v hv ↦ (Finset.mem_inter.mp hv).2
  have hH₂_sub : ((handClass₂ C B : Finset V) : Set V) ⊆ (B.class₂ : Set V) := fun v hv ↦
    (Finset.mem_inter.mp hv).2
  have htooth : edgeWeightSum G x (C.tooth i) =
      bipartiteCutWeight G x H₁T H₂T + bipartiteCutWeight G x H₁T U₂ +
      bipartiteCutWeight G x U₁ H₂T + edgeWeightSum G x (C.tooth i \ C.hand) := by
    rw [edgeWeightSum_eq_bipartiteCutWeight_classes B x (C.tooth i), heq₁, heq₂,
      bipartiteCutWeight_disjUnion_left G x B.isBipartiteWith hH₁T_sub hU₁_sub hd₁,
      bipartiteCutWeight_disjUnion_right G x B.isBipartiteWith H₁T hH₂T_sub hU₂_sub hd₂,
      bipartiteCutWeight_disjUnion_right G x B.isBipartiteWith U₁ hH₂T_sub hU₂_sub hd₂,
      edgeWeightSum_eq_bipartiteCutWeight_classes B x (C.tooth i \ C.hand)]
    ring
  have hcombine1 : bipartiteCutWeight G x H₁T (handClass₂ C B) + bipartiteCutWeight G x H₁T U₂ =
      bipartiteCutWeight G x H₁T ((handClass₂ C B).disjUnion U₂ hdH₂) :=
    (bipartiteCutWeight_disjUnion_right G x B.isBipartiteWith H₁T hH₂_sub hU₂_sub hdH₂).symm
  have hcombine2 : bipartiteCutWeight G x H₁T H₂T + bipartiteCutWeight G x U₁ H₂T =
      bipartiteCutWeight G x (H₁T.disjUnion U₁ hd₁) H₂T :=
    (bipartiteCutWeight_disjUnion_left G x B.isBipartiteWith hH₁T_sub hU₁_sub hd₁ H₂T).symm
  have hb1 : bipartiteCutWeight G x H₁T ((handClass₂ C B).disjUnion U₂ hdH₂) ≤ 2 * (H₁T.card : ℝ) :=
    bipartiteCutWeight_le_two_mul_card_left B hx hH₁T_sub _
  have hb2 : bipartiteCutWeight G x (H₁T.disjUnion U₁ hd₁) H₂T ≤ 2 * (H₂T.card : ℝ) :=
    bipartiteCutWeight_le_two_mul_card_right B hx _ hH₂T_sub
  have hb3 : edgeWeightSum G x (C.tooth i \ C.hand) ≤ ((C.tooth i \ C.hand).card : ℝ) - 1 :=
    hx.edgeWeightSum_le_card_sub_one (C.tooth_sdiff_hand_nonempty i)
      (C.card_tooth_sdiff_hand_le_card_sub_one i)
  have hpos : 1 ≤ H₁T.card := (mem_teethMeeting₁.mp hi).card_pos
  have hH₁T_real : (H₁T.card : ℝ) = 1 + ((H₁T.card - 1 : ℕ) : ℝ) := by
    have hn : H₁T.card = 1 + (H₁T.card - 1) := (Nat.add_sub_cancel' hpos).symm
    have hc : (H₁T.card : ℝ) = ((1 + (H₁T.card - 1) : ℕ) : ℝ) := by exact_mod_cast hn
    rw [hc]
    push_cast
    ring
  have hcard_nat : (C.tooth i).card =
      1 + (H₁T.card - 1) + H₂T.card + (C.tooth i \ C.hand).card := by
    have hsplit : (C.tooth i).card = (C.hand ∩ C.tooth i).card + (C.tooth i \ C.hand).card := by
      rw [Finset.inter_comm, Finset.card_inter_add_card_sdiff]
    have hpart : (C.hand ∩ C.tooth i).card = H₁T.card + H₂T.card := by
      rw [B.card_eq_card_inter_add_card_inter (C.hand ∩ C.tooth i)]
      congr 2 <;> ext v <;> simp only [H₁T, H₂T, handClass₁_def, handClass₂_def,
        Finset.mem_inter] <;> tauto
    omega
  have hcard_real : ((C.tooth i).card : ℝ) =
      1 + ((H₁T.card - 1 : ℕ) : ℝ) + (H₂T.card : ℝ) + ((C.tooth i \ C.hand).card : ℝ) := by
    have hcast : ((C.tooth i).card : ℝ) =
        ((1 + (H₁T.card - 1) + H₂T.card + (C.tooth i \ C.hand).card : ℕ) : ℝ) := by
      exact_mod_cast hcard_nat
    rw [hcast]
    push_cast
    ring
  change bipartiteCutWeight G x H₁T (handClass₂ C B) + edgeWeightSum G x (C.tooth i) ≤
    ((C.tooth i).card : ℝ) + ((H₁T.card - 1 : ℕ) : ℝ) + (H₂T.card : ℝ)
  linarith

/-- Master cut-weight upper bound on `combLhs G C x` for any DFJ TSP LP feasible vector `x` on a
bipartite graph `G` with partition `B`. -/
theorem combLhs_le_master {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (C : Comb V) (B : BipartitePartition G)
    {x : Sym2 V → ℝ} (hx : IsTspLpFeasible G x) :
    combLhs G C x ≤
      (C.hand.card : ℝ) + (∑ i : Fin C.numTeeth, ((C.tooth i).card : ℝ)) -
      ((teethMeeting₁ C B).card : ℝ) -
      2 * ((teethDisjoint₁ C B).card : ℝ) +
      ((toothlessHand₁ C B).card : ℝ) -
      ((toothlessHand₂ C B).card : ℝ) -
      (∑ i ∈ teethDisjoint₁ C B, (((handClass₂ C B ∩ C.tooth i).card - 1 : ℕ) : ℝ)) := by
  have hhand_eq : edgeWeightSum G x C.hand =
      bipartiteCutWeight G x (toothlessHand₁ C B) (handClass₂ C B) +
      ∑ i ∈ teethMeeting₁ C B,
        bipartiteCutWeight G x (handClass₁ C B ∩ C.tooth i) (handClass₂ C B) := by
    rw [edgeWeightSum_eq_bipartiteCutWeight_classes B x C.hand]
    exact bipartiteCutWeight_handClass₁_eq C B x
  have hteeth_eq : (∑ i : Fin C.numTeeth, edgeWeightSum G x (C.tooth i)) =
      (∑ i ∈ teethMeeting₁ C B, edgeWeightSum G x (C.tooth i)) +
      (∑ i ∈ teethDisjoint₁ C B, edgeWeightSum G x (C.tooth i)) :=
    sum_fin_eq_sum_meeting₁_add_disjoint₁ C B fun i ↦ edgeWeightSum G x (C.tooth i)
  have hless : bipartiteCutWeight G x (toothlessHand₁ C B) (handClass₂ C B) ≤
      2 * ((toothlessHand₁ C B).card : ℝ) := by
    refine bipartiteCutWeight_le_two_mul_card_left B hx ?_ (handClass₂ C B)
    intro v hv
    exact (Finset.mem_inter.mp (Finset.mem_sdiff.mp hv).1).2
  have hmeet : (∑ i ∈ teethMeeting₁ C B,
      bipartiteCutWeight G x (handClass₁ C B ∩ C.tooth i) (handClass₂ C B)) +
      (∑ i ∈ teethMeeting₁ C B, edgeWeightSum G x (C.tooth i)) ≤
      (∑ i ∈ teethMeeting₁ C B, ((C.tooth i).card : ℝ)) +
      (∑ i ∈ teethMeeting₁ C B, (((handClass₁ C B ∩ C.tooth i).card - 1 : ℕ) : ℝ)) +
      (∑ i ∈ teethMeeting₁ C B, ((handClass₂ C B ∩ C.tooth i).card : ℝ)) := by
    have hsum := Finset.sum_le_sum fun i hi ↦ cut_plus_tooth_le_of_mem_teethMeeting₁ C B hx hi
    simp only [Finset.sum_add_distrib] at hsum
    exact hsum
  have hdisj : (∑ i ∈ teethDisjoint₁ C B, edgeWeightSum G x (C.tooth i)) ≤
      (∑ i ∈ teethDisjoint₁ C B, ((C.tooth i).card : ℝ)) - ((teethDisjoint₁ C B).card : ℝ) := by
    have hle : ∀ i ∈ teethDisjoint₁ C B,
        edgeWeightSum G x (C.tooth i) ≤ ((C.tooth i).card : ℝ) - 1 := fun i _ ↦
      hx.edgeWeightSum_le_card_sub_one (C.tooth_nonempty i) (C.card_tooth_le_card_sub_one i)
    calc (∑ i ∈ teethDisjoint₁ C B, edgeWeightSum G x (C.tooth i))
        ≤ ∑ i ∈ teethDisjoint₁ C B, (((C.tooth i).card : ℝ) - 1) := Finset.sum_le_sum hle
      _ = (∑ i ∈ teethDisjoint₁ C B, ((C.tooth i).card : ℝ)) -
            ((teethDisjoint₁ C B).card : ℝ) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcard_teeth : (∑ i : Fin C.numTeeth, ((C.tooth i).card : ℝ)) =
      (∑ i ∈ teethMeeting₁ C B, ((C.tooth i).card : ℝ)) +
      (∑ i ∈ teethDisjoint₁ C B, ((C.tooth i).card : ℝ)) :=
    sum_fin_eq_sum_meeting₁_add_disjoint₁ C B fun i ↦ ((C.tooth i).card : ℝ)
  have hcard_hand := card_hand_eq_bipartite_decomp C B
  rw [combLhs_def, hhand_eq, hteeth_eq]
  linarith

/-- Sufficient margin condition for a DFJ TSP LP feasible vector `x` to satisfy the Chvátal comb
inequality on a bipartite graph `G` with partition `B`. -/
theorem satisfiesComb_of_bipartite_margin {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (C : Comb V) (B : BipartitePartition G)
    {x : Sym2 V → ℝ} (hx : IsTspLpFeasible G x)
    (hmargin : ((3 * C.numTeeth + 1 : ℕ) : ℝ) / 2 ≤
      ((teethMeeting₁ C B).card : ℝ) + 2 * ((teethDisjoint₁ C B).card : ℝ) -
      ((toothlessHand₁ C B).card : ℝ) + ((toothlessHand₂ C B).card : ℝ) +
      ∑ i ∈ teethDisjoint₁ C B, (((handClass₂ C B ∩ C.tooth i).card - 1 : ℕ) : ℝ)) :
    SatisfiesComb G C x := by
  rw [satisfiesComb_iff, combRhs_def]
  have hmaster := combLhs_le_master C B hx
  linarith

end MasterInequality

/-! ### Literal comb definition for the Section 2 erratum -/

section LiteralComb

open Function in
/-- Literal comb structure requiring nonempty handle-tooth intersections, pairwise disjoint teeth,
and an odd number `numTeeth ≥ 3` of teeth, while omitting the condition that each tooth contains
a vertex outside the handle. -/
@[ext]
structure LiteralComb (V : Type*) [DecidableEq V] where
  /-- The handle vertex subset $H \subseteq V$. -/
  hand : Finset V
  /-- The number $t$ of teeth of the literal comb. -/
  numTeeth : ℕ
  /-- The indexed family of teeth $T_0, \dots, T_{t-1} \subseteq V$. -/
  tooth : Fin numTeeth → Finset V
  /-- Each tooth intersects the handle nontrivially: $H \cap T_i \ne \emptyset$. -/
  hand_inter_tooth_nonempty : ∀ i, (hand ∩ tooth i).Nonempty
  /-- Distinct teeth are pairwise disjoint. -/
  tooth_pairwise_disjoint : Pairwise (Disjoint on tooth)
  /-- A literal comb has at least three teeth. -/
  three_le_numTeeth : 3 ≤ numTeeth
  /-- A literal comb has an odd number of teeth. -/
  odd_numTeeth : Odd numTeeth

/-- Left-hand side `x(E(H)) + ∑ i, x(E(T_i))` of the comb inequality for a `LiteralComb`. -/
noncomputable def literalCombLhs {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (C : LiteralComb V) (x : Sym2 V → ℝ) : ℝ :=
  edgeWeightSum G x C.hand + ∑ i : Fin C.numTeeth, edgeWeightSum G x (C.tooth i)

/-- Definitional formula for `literalCombLhs`. -/
lemma literalCombLhs_def {V : Type*} [DecidableEq V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (C : LiteralComb V) (x : Sym2 V → ℝ) :
    literalCombLhs G C x =
      edgeWeightSum G x C.hand + ∑ i : Fin C.numTeeth, edgeWeightSum G x (C.tooth i) := by rfl

/-- Right-hand side `|H| + ∑ i, |T_i| - (3t + 1) / 2` of the comb inequality for a
`LiteralComb`. -/
noncomputable def literalCombRhs {V : Type*} [DecidableEq V] (C : LiteralComb V) : ℝ :=
  (C.hand.card : ℝ) + (∑ i : Fin C.numTeeth, ((C.tooth i).card : ℝ)) -
    ((3 * C.numTeeth + 1 : ℕ) : ℝ) / 2

/-- Definitional formula for `literalCombRhs`. -/
lemma literalCombRhs_def {V : Type*} [DecidableEq V] (C : LiteralComb V) :
    literalCombRhs C =
      (C.hand.card : ℝ) + (∑ i : Fin C.numTeeth, ((C.tooth i).card : ℝ)) -
        ((3 * C.numTeeth + 1 : ℕ) : ℝ) / 2 := by rfl

/-- Predicate stating that edge-weight vector `x` satisfies the comb inequality
`literalCombLhs G C x ≤ literalCombRhs C` for a `LiteralComb`. -/
def SatisfiesLiteralComb {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (C : LiteralComb V) (x : Sym2 V → ℝ) : Prop :=
  literalCombLhs G C x ≤ literalCombRhs C

/-- Definitional equality for `SatisfiesLiteralComb`. -/
lemma satisfiesLiteralComb_def {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (C : LiteralComb V) (x : Sym2 V → ℝ) :
    SatisfiesLiteralComb G C x = (literalCombLhs G C x ≤ literalCombRhs C) := by rfl

/-- Characterization of `SatisfiesLiteralComb`. -/
@[simp, grind =]
lemma satisfiesLiteralComb_iff {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {C : LiteralComb V} {x : Sym2 V → ℝ} :
    SatisfiesLiteralComb G C x ↔ literalCombLhs G C x ≤ literalCombRhs C := Iff.rfl

/-- Forgetful embedding of a Chvátal `Comb` into a `LiteralComb`. -/
@[expose] def Comb.toLiteralComb {V : Type*} [DecidableEq V] (C : Comb V) : LiteralComb V where
  hand := C.hand
  numTeeth := C.numTeeth
  tooth := C.tooth
  hand_inter_tooth_nonempty := C.hand_inter_tooth_nonempty
  tooth_pairwise_disjoint := C.tooth_pairwise_disjoint
  three_le_numTeeth := C.three_le_numTeeth
  odd_numTeeth := C.odd_numTeeth

/-- Handle of `Comb.toLiteralComb C`. -/
@[simp]
theorem Comb.toLiteralComb_hand {V : Type*} [DecidableEq V] (C : Comb V) :
    (Comb.toLiteralComb C).hand = C.hand := by rfl

/-- Number of teeth of `Comb.toLiteralComb C`. -/
@[simp]
theorem Comb.toLiteralComb_numTeeth {V : Type*} [DecidableEq V] (C : Comb V) :
    (Comb.toLiteralComb C).numTeeth = C.numTeeth := by rfl

/-- Tooth family of `Comb.toLiteralComb C`. -/
@[simp]
theorem Comb.toLiteralComb_tooth {V : Type*} [DecidableEq V] (C : Comb V) :
    (Comb.toLiteralComb C).tooth = C.tooth := by rfl

/-- Left-hand side of `Comb.toLiteralComb C` equals `combLhs G C x`. -/
@[simp]
theorem literalCombLhs_toLiteralComb {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] (C : Comb V) (x : Sym2 V → ℝ) :
    literalCombLhs G (Comb.toLiteralComb C) x = combLhs G C x := by
  rw [literalCombLhs_def, combLhs_def]
  rfl

/-- Right-hand side of `Comb.toLiteralComb C` equals `combRhs C`. -/
@[simp]
theorem literalCombRhs_toLiteralComb {V : Type*} [DecidableEq V] (C : Comb V) :
    literalCombRhs (Comb.toLiteralComb C) = combRhs C := by
  rw [literalCombRhs_def, combRhs_def]
  rfl

/-- For any Chvátal `Comb`, `SatisfiesLiteralComb G (Comb.toLiteralComb C) x` is equivalent to
`SatisfiesComb G C x`. -/
theorem satisfiesLiteralComb_toLiteralComb {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] (C : Comb V) (x : Sym2 V → ℝ) :
    SatisfiesLiteralComb G (Comb.toLiteralComb C) x ↔ SatisfiesComb G C x := by
  rw [satisfiesLiteralComb_iff, satisfiesComb_iff, literalCombLhs_toLiteralComb,
    literalCombRhs_toLiteralComb]

end LiteralComb

end Papers.arxiv_1703_10821
