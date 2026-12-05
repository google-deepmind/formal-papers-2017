module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. A. Makowsky, R. X. Zhang, "On P-unique
   hypergraphs", arXiv:1712.07357, https://arxiv.org/abs/1712.07357. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1712_07357.Defs

import PaperLib.Combinatorics.Enumerative.Twelvefold
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.CardEmbedding

/-!
# Three Canonical Hypergraph Polynomials and Two-Section Non-Invariance

This module defines the three canonical hypergraph polynomials studied in J. A. Makowsky and
R. X. Zhang, *On $P$-unique hypergraphs* (`arXiv:1712.07357v1`, Section 1.2) — the chromatic
polynomial $\chi(H; X)$, the independence polynomial $\mathrm{Ind}(H; X)$, and the matching
polynomial $\mathrm{M}(H; X)$ — proves Proposition 1 and exact
coefficient/degree formulas, and exhibits a $3$-uniform $2$-section counterexample on `Fin 6`
showing why hypergraph isomorphism (`Hypergraph.Iso`) rather than $2$-section adjacency
isomorphism (`IsTwoSectionIso`) is required in Section 1.1.

## Main declarations

- `Papers.arxiv_1712_07357.IsIndepPartition`, `indepPartitionCount`, `chromaticPoly`,
  `chromaticCount_eq_sum_indepPartitionCount_mul_descFactorial`, `eval_chromaticPoly_natCast`,
  `eq_chromaticPoly_of_forall_eval_natCast`, `chromaticPoly_eq_sum_Icc`, `natDegree_chromaticPoly`,
  `monic_chromaticPoly`: strong independent partitions, falling-factorial expansion of $\chi(H; X)$,
  proper $k$-coloring evaluation and uniqueness (Proposition 1), and monicity/degree when edges
  have size $\ge 2$.
- `Papers.arxiv_1712_07357.indepSetCount`, `independencePoly`, `coeff_independencePoly`:
  strong independent set counts $\mathrm{ind}_i(H)$ and the independence polynomial
  $\mathrm{Ind}(H; X)$.
- `Papers.arxiv_1712_07357.matchingCount`, `minEdgeCard`, `matchingPoly`, `coeff_matchingPoly`,
  `matchingPoly_eq_sum_Icc_div_minEdgeCard`: $k$-matching counts $\mu_k(H)$, minimum edge
  cardinality $k_H$, and the matching polynomial $\mathrm{M}(H; X)$.
- `Papers.arxiv_1712_07357.IsTwoSectionIso`,
  `exists_uniform_three_fin_six_twoSectionIso_not_iso_and_polys_ne`: literal $2$-section adjacency
  isomorphism from Section 1.1 and a $3$-uniform counterexample on `Fin 6` separating $2$-section
  adjacency isomorphism from hypergraph isomorphism and all three canonical polynomials.

## Source correspondence

- `Zhang-paper.tex` (`arXiv:1712.07357v1`):
  - Section 1.1 (`Background`, lines 93–98): `IsTwoSectionIso`,
    `exists_uniform_three_fin_six_twoSectionIso_not_iso_and_polys_ne`.
  - Section 1.2 (`Three hypergraph polynomials`, lines 168–294) and Proposition 1
    (lines 186–194): `indepPartitionCount`, `chromaticPoly`,
    `eval_chromaticPoly_natCast`, `eq_chromaticPoly_of_forall_eval_natCast`,
    `chromaticPoly_eq_sum_Icc`, `monic_chromaticPoly`, `natDegree_chromaticPoly`, `indepSetCount`,
    `independencePoly`, `matchingCount`, `minEdgeCard`, `matchingPoly`,
    `matchingPoly_eq_sum_Icc_div_minEdgeCard`.

## Formalization notes

- **Section 1.1, lines 93–98 (`arXiv:1712.07357v1`)**: The text defines $H_1 \simeq H_2$ via a
  vertex bijection preserving pairwise adjacency ($2$-section isomorphism `IsTwoSectionIso`),
  rather than hyperedge-preserving isomorphism (`Hypergraph.Iso`). For rank $r \ge 3$, $2$-section
  adjacency does not determine the hyperedges or any of the three polynomials studied in the paper;
  `exists_uniform_three_fin_six_twoSectionIso_not_iso_and_polys_ne` exhibits two $3$-uniform
  hypergraphs on $6$ vertices with identical pairwise adjacency whose chromatic, independence, and
  matching polynomials all differ.
-/

public section

open scoped Finset Hypergraph Polynomial
open Polynomial

namespace Papers.arxiv_1712_07357

universe u

private lemma mapSet_isStrongIndep_iff {W₁ W₂ : Type u} {G₁ : Hypergraph W₁} {G₂ : Hypergraph W₂}
    (ψ : G₁.Iso G₂) {B : Set W₁} :
    G₂.IsStrongIndep (Hypergraph.mapSet ψ.toEquiv B) ↔ G₁.IsStrongIndep B := by
  simp only [Hypergraph.isStrongIndep_iff]
  refine ⟨fun h e he heB ↦ h (Hypergraph.mapSet ψ.toEquiv e)
    (ψ.map_edgeSet ▸ Set.mem_image_of_mem _ he) fun y hy ↦ ?_, fun h f hf hfB ↦ ?_⟩
  · rw [Hypergraph.mem_mapSet_iff] at hy ⊢
    obtain ⟨x, hxe, rfl⟩ := hy
    exact ⟨x, heB hxe, rfl⟩
  · rw [← ψ.map_edgeSet] at hf
    obtain ⟨e, he, rfl⟩ := hf
    refine h e he fun x hxe ↦ ?_
    let u : V(G₁) := ⟨x, G₁.mem_vertexSet_of_mem_edgeSet he hxe⟩
    exact (Hypergraph.val_mem_mapSet_iff ψ.toEquiv u).mp
      (hfB ((Hypergraph.val_mem_mapSet_iff ψ.toEquiv u).mpr hxe))

/-! ### 1. Independent Partitions and the Chromatic Polynomial $\chi(H; X)$ -/

section ChromaticPolynomial

/-- A family `P : Set (Set V)` is an **independent partition** of `H` if `∅ ∉ P`, the blocks in `P`
are pairwise disjoint strong independent subsets of `H`, and `⋃₀ P = V(H)`. -/
def IsIndepPartition {V : Type u} (H : Hypergraph V) (P : Set (Set V)) : Prop :=
  ∅ ∉ P ∧ P.PairwiseDisjoint id ∧ ⋃₀ P = V(H) ∧ ∀ B ∈ P, H.IsStrongIndep B

/-- Definitional unfolding of `IsIndepPartition`. -/
lemma isIndepPartition_def {V : Type u} (H : Hypergraph V) (P : Set (Set V)) :
    IsIndepPartition H P ↔
      ∅ ∉ P ∧ P.PairwiseDisjoint id ∧ ⋃₀ P = V(H) ∧ ∀ B ∈ P, H.IsStrongIndep B := Iff.rfl

/-- Every block of an independent partition of `H` is contained in `V(H)`. -/
lemma IsIndepPartition.subset_vertexSet {V : Type u} {H : Hypergraph V} {P : Set (Set V)}
    (hP : IsIndepPartition H P) {B : Set V} (hB : B ∈ P) : B ⊆ V(H) :=
  hP.2.2.1 ▸ Set.subset_sUnion_of_mem hB

/-- Every independent partition of a finite-vertex hypergraph is finite (contained in `𝒫 V(H)`). -/
lemma IsIndepPartition.finite {V : Type u} {H : Hypergraph V} (hV : V(H).Finite) {P : Set (Set V)}
    (hP : IsIndepPartition H P) : P.Finite :=
  hV.powerset.subset fun _ hB ↦ hP.subset_vertexSet hB

/-- Number $b_i(H)$ of partitions of $V(H)$ into $i$ nonempty strong independent subsets when
$V(H)$ is finite and `H` has nonempty hyperedges (`0` when $V(H)$ is infinite or `∅ ∈ E(H)`). -/
noncomputable def indepPartitionCount {V : Type u} (H : Hypergraph V) (i : ℕ) : ℕ :=
  @ite _ (V(H).Finite ∧ H.HasNonemptyEdges) (Classical.propDecidable _)
    (Nat.card {P : Set (Set V) // IsIndepPartition H P ∧ P.ncard = i}) 0

/-- Definitional unfolding of `indepPartitionCount`. -/
lemma indepPartitionCount_def {V : Type u} (H : Hypergraph V) (i : ℕ) :
    indepPartitionCount H i =
      (@ite _ (V(H).Finite ∧ H.HasNonemptyEdges) (Classical.propDecidable _)
        (Nat.card {P : Set (Set V) // IsIndepPartition H P ∧ P.ncard = i}) 0) := by rfl

/-- Whenever `V(H)` is finite and nonempty, `indepPartitionCount H i` agrees unconditionally with
`Nat.card {P : Set (Set V) // IsIndepPartition H P ∧ P.ncard = i}`. -/
theorem indepPartitionCount_eq_card_of_nonempty {V : Type u} {H : Hypergraph V}
    (hV : V(H).Finite) (hne : V(H).Nonempty) (i : ℕ) :
    indepPartitionCount H i =
      Nat.card {P : Set (Set V) // IsIndepPartition H P ∧ P.ncard = i} := by
  classical
  rw [indepPartitionCount_def]
  split_ifs with h
  · rfl
  · symm
    refine @Nat.card_of_isEmpty _ ⟨fun ⟨P, hP, _⟩ ↦ h ⟨hV, ?_⟩⟩
    rw [Hypergraph.hasNonemptyEdges_iff_empty_notMem]
    intro hemp
    obtain ⟨v, hv⟩ := hne
    obtain ⟨B, hBP, _⟩ := Set.mem_sUnion.mp (hP.2.2.1.symm ▸ hv)
    exact hP.2.2.2 B hBP ∅ hemp (Set.empty_subset B)

/-- On the empty hypergraph `⊥`, $b_0(\bot) = 1$. -/
@[simp]
theorem indepPartitionCount_bot_zero {V : Type u} :
    indepPartitionCount (⊥ : Hypergraph V) 0 = 1 := by
  classical
  have hcond : V((⊥ : Hypergraph V)).Finite ∧ (⊥ : Hypergraph V).HasNonemptyEdges :=
    ⟨Set.finite_empty, by simp⟩
  rw [indepPartitionCount_def, ite_eq_left hcond]
  have : Unique {P : Set (Set V) // IsIndepPartition (⊥ : Hypergraph V) P ∧ P.ncard = 0} :=
    { default := ⟨∅, ⟨Set.notMem_empty ∅, Set.pairwiseDisjoint_empty, Set.sUnion_empty,
        fun _ h ↦ False.elim h⟩, Set.ncard_empty _⟩
      uniq := fun ⟨P, hP, _⟩ ↦ Subtype.ext <| Set.eq_empty_iff_forall_notMem.mpr fun B hB ↦
        hP.1 ((Set.subset_empty_iff.mp (hP.subset_vertexSet hB)) ▸ hB) }
  exact Nat.card_unique

/-- When $V(H)$ is nonempty, $b_0(H) = 0$. -/
theorem indepPartitionCount_zero_of_nonempty {V : Type u} {H : Hypergraph V}
    (hne : V(H).Nonempty) : indepPartitionCount H 0 = 0 := by
  classical
  rw [indepPartitionCount_def]
  split_ifs with h
  · refine @Nat.card_of_isEmpty _ ⟨fun ⟨P, hP, hcard⟩ ↦ ?_⟩
    have hemp : P = ∅ := (Set.ncard_eq_zero (hP.finite h.1)).mp hcard
    rw [IsIndepPartition, hemp, Set.sUnion_empty] at hP
    exact hne.ne_empty hP.2.2.1.symm
  · rfl

private noncomputable def indepPartitionEquivFinpartitionUniv {V : Type u} [DecidableEq V]
    {H : Hypergraph V} [Fintype V(H)] (i : ℕ) :
    {P : Set (Set V) // IsIndepPartition H P ∧ P.ncard = i} ≃
      {Q : Finpartition (Finset.univ : Finset V(H)) //
        #Q.parts = i ∧ ∀ C ∈ Q.parts, H.IsStrongIndep (Subtype.val '' (C : Set V(H)))} where
  toFun P := by
    classical
    have hV : V(H).Finite := Set.finite_coe_iff.mpr (inferInstance : Finite V(H))
    let hPfin := P.2.1.finite hV
    let toSub : Set V → Finset V(H) := fun B ↦ Finset.univ.filter fun u : V(H) ↦ u.1 ∈ B
    have hval_toSub : ∀ {B : Set V}, B ⊆ V(H) → Subtype.val '' ((toSub B : Set V(H))) = B :=
      fun {B} hB ↦ Set.ext fun x ↦ by
        simp only [toSub, Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
          true_and, Subtype.exists]
        exact ⟨fun ⟨_, _, hx, rfl⟩ ↦ hx, fun hx ↦ ⟨x, hB hx, hx, rfl⟩⟩
    have hinj : Set.InjOn toSub P.1 := fun B₁ hB₁ B₂ hB₂ heq ↦ by
      rw [← hval_toSub (P.2.1.subset_vertexSet hB₁),
        ← hval_toSub (P.2.1.subset_vertexSet hB₂), heq]
    exact ⟨{ parts := hPfin.toFinset.image toSub
             supIndep := Finset.supIndep_iff_pairwiseDisjoint.mpr fun C₁ hC₁ C₂ hC₂ hne ↦ by
               obtain ⟨B₁, hB₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hC₁)
               obtain ⟨B₂, hB₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hC₂)
               refine Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦ ?_
               have hu₁' : u.1 ∈ B₁ := (Finset.mem_filter.mp hu₁).2
               have hu₂' : u.1 ∈ B₂ := (Finset.mem_filter.mp hu₂).2
               exact Set.disjoint_left.mp (P.2.1.2.1 (hPfin.mem_toFinset.mp hB₁)
                 (hPfin.mem_toFinset.mp hB₂) fun hEq ↦ hne (congrArg toSub hEq)) hu₁' hu₂'
             sup_parts := Finset.ext fun u ↦ by
               simp only [Finset.sup_image, Function.id_comp, Finset.mem_sup, hPfin.mem_toFinset,
                 toSub, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
               exact Set.mem_sUnion.mp (by rw [P.2.1.2.2.1]; exact u.2)
             bot_notMem := by
               rw [Finset.bot_eq_empty, Finset.mem_image]
               rintro ⟨B, hB, hemp⟩
               have hBP := hPfin.mem_toFinset.mp hB
               have hB0 : B = ∅ := by
                 rw [← hval_toSub (P.2.1.subset_vertexSet hBP), hemp, Finset.coe_empty,
                   Set.image_empty]
               exact P.2.1.1 (hB0 ▸ hBP) },
           by
             have hinj' : Set.InjOn toSub (hPfin.toFinset : Set (Set V)) := by
               rwa [Set.Finite.coe_toFinset]
             rw [Finset.card_image_of_injOn hinj', ← Set.ncard_eq_toFinset_card P.1 hPfin, P.2.2],
           fun C hC ↦ by
             obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hC
             have hBP := hPfin.mem_toFinset.mp hB
             rw [hval_toSub (P.2.1.subset_vertexSet hBP)]
             exact P.2.1.2.2.2 B hBP⟩
  invFun Q :=
    let fromSub : Finset V(H) → Set V := fun C ↦ Subtype.val '' (C : Set V(H))
    have hinj_from : Function.Injective fromSub := fun C₁ C₂ heq ↦ Finset.ext fun u ↦ by
      have h1 : u.1 ∈ fromSub C₁ ↔ u.1 ∈ fromSub C₂ := by rw [heq]
      simpa [fromSub, Subtype.val_injective.eq_iff] using h1
    ⟨fromSub '' (Q.1.parts : Set (Finset V(H))),
     ⟨by
        rintro ⟨C, hC, hemp⟩
        have hC0 : C = ∅ := Finset.ext fun u ↦ by
          simpa [fromSub] using (hemp ▸ Set.notMem_empty u.1 : u.1 ∉ fromSub C)
        exact Q.1.bot_notMem (by rw [Finset.bot_eq_empty, ← hC0]; exact Finset.mem_coe.mp hC),
      by
        rintro _ ⟨C₁, hC₁, rfl⟩ _ ⟨C₂, hC₂, rfl⟩ hne
        change Disjoint (fromSub C₁) (fromSub C₂)
        rw [Set.disjoint_left]
        rintro _ ⟨u₁, hu₁, rfl⟩ ⟨u₂, hu₂, hu₂eq⟩
        obtain rfl : u₁ = u₂ := Subtype.ext hu₂eq.symm
        exact Finset.disjoint_left.mp (Q.1.disjoint (Finset.mem_coe.mp hC₁) (Finset.mem_coe.mp hC₂)
          fun h ↦ hne (congrArg fromSub h)) hu₁ hu₂,
      by
        ext v
        simp only [Set.mem_sUnion, Set.mem_image, Finset.mem_coe, fromSub]
        refine ⟨?_, fun hv ↦ ?_⟩
        · rintro ⟨_, ⟨_, _, rfl⟩, u, _, rfl⟩
          exact u.2
        · obtain ⟨C, hC, hvC⟩ := Q.1.exists_mem (Finset.mem_univ ⟨v, hv⟩)
          exact ⟨Subtype.val '' (C : Set V(H)), ⟨C, hC, rfl⟩, ⟨v, hv⟩, hvC, rfl⟩,
      by rintro _ ⟨C, hC, rfl⟩; exact Q.2.2 C (Finset.mem_coe.mp hC)⟩,
     by rw [Set.ncard_image_of_injective _ hinj_from, Set.ncard_coe_finset, Q.2.1]⟩
  left_inv P := by
    classical
    refine Subtype.ext <| Set.ext fun B ↦ ?_
    simp only [Set.mem_image, Finset.mem_coe, Finset.mem_image, Set.Finite.mem_toFinset]
    have hval : ∀ {B' : Set V}, B' ⊆ V(H) →
        Subtype.val '' ((Finset.univ.filter fun u : V(H) ↦ u.1 ∈ B' : Finset V(H)) : Set V(H)) =
          B' := fun {B'} hB' ↦ Set.ext fun x ↦ by
      simp only [Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        Subtype.exists]
      exact ⟨fun ⟨_, _, hx, rfl⟩ ↦ hx, fun hx ↦ ⟨x, hB' hx, hx, rfl⟩⟩
    refine ⟨fun ⟨_, ⟨B', hB', h1⟩, h2⟩ ↦ ?_,
      fun hB ↦ ⟨_, ⟨B, hB, rfl⟩, hval (P.2.1.subset_vertexSet hB)⟩⟩
    rw [← h2, ← h1, hval (P.2.1.subset_vertexSet hB')]
    exact hB'
  right_inv Q := by
    classical
    refine Subtype.ext <| Finpartition.ext <| Finset.ext fun C ↦ ?_
    simp only [Finset.mem_image, Set.Finite.mem_toFinset, Set.mem_image, Finset.mem_coe]
    have hback : ∀ D : Finset V(H),
        (Finset.univ.filter fun u : V(H) ↦ u.1 ∈ Subtype.val '' (D : Set V(H))) = D :=
      fun D ↦ Finset.ext fun u ↦ by simp
    refine ⟨fun ⟨_, ⟨D, hD, h1⟩, h2⟩ ↦ ?_, fun hC ↦ ⟨_, ⟨C, hC, rfl⟩, hback C⟩⟩
    rw [← h2, ← h1, hback D]
    exact hD

/-- When `V(H)` is finite, $b_i(H) \le S(|V(H)|, i)$ (`V(H).ncard.stirlingSecond i`). -/
theorem indepPartitionCount_le_stirlingSecond {V : Type u} {H : Hypergraph V} (hV : V(H).Finite)
    (i : ℕ) : indepPartitionCount H i ≤ V(H).ncard.stirlingSecond i := by
  classical
  rw [indepPartitionCount_def]
  split_ifs with h
  · have : Finite V(H) := hV.to_subtype
    let _ : Fintype V(H) := Fintype.ofFinite V(H)
    have hn : #(Finset.univ : Finset V(H)) = V(H).ncard := by
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    rw [Nat.card_congr (indepPartitionEquivFinpartitionUniv (H := H) i),
      Nat.card_eq_fintype_card, Fintype.card_subtype, ← hn,
      ← Finpartition.card_filter_card_parts_eq (Finset.univ : Finset V(H)) i]
    exact Finset.card_le_card fun Q hQ ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ Q, (Finset.mem_filter.mp hQ).2.1⟩
  · exact Nat.zero_le _

/-- When $i > |V(H)|$ and $V(H)$ is finite, $b_i(H) = 0$. -/
theorem indepPartitionCount_eq_zero_of_lt {V : Type u} {H : Hypergraph V} (hV : V(H).Finite)
    {i : ℕ} (hi : V(H).ncard < i) : indepPartitionCount H i = 0 :=
  Nat.eq_zero_of_le_zero <| (indepPartitionCount_le_stirlingSecond hV i).trans
    (Nat.stirlingSecond_eq_zero_of_lt hi).le

/-- When every hyperedge of `H` has cardinality at least `2` and `V(H)` is finite, $b_n(H) = 1$ for
$n = |V(H)|$. -/
theorem indepPartitionCount_self {V : Type u} {H : Hypergraph V} (hV : V(H).Finite)
    (hcard : ∀ e ∈ E(H), 2 ≤ e.ncard) :
    indepPartitionCount H V(H).ncard = 1 := by
  classical
  have hneE : H.HasNonemptyEdges := fun e he ↦
    (Set.ncard_pos (H.finite_of_mem_edgeSet hV he)).mp (by have := hcard e he; omega)
  have : Finite V(H) := hV.to_subtype
  let _ : Fintype V(H) := Fintype.ofFinite V(H)
  have hn : #(Finset.univ : Finset V(H)) = V(H).ncard := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  rw [indepPartitionCount_def, ite_eq_left ⟨hV, hneE⟩,
    Nat.card_congr (indepPartitionEquivFinpartitionUniv (H := H) V(H).ncard),
    Nat.card_eq_fintype_card, Fintype.card_subtype]
  have heq : (Finset.univ.filter fun Q : Finpartition (Finset.univ : Finset V(H)) ↦
      #Q.parts = V(H).ncard ∧ ∀ C ∈ Q.parts, H.IsStrongIndep (Subtype.val '' (C : Set V(H)))) =
      Finset.univ.filter (fun Q : Finpartition (Finset.univ : Finset V(H)) ↦
        #Q.parts = #(Finset.univ : Finset V(H))) := by
    ext Q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hn]
    refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun C hC ↦ ?_⟩⟩
    have hsum : ∑ A ∈ Q.parts, #A = #(Finset.univ : Finset V(H)) := Q.sum_card_parts
    have hpos : ∀ A ∈ Q.parts, 1 ≤ #A := fun A hA ↦ (Q.nonempty_of_mem_parts hA).card_pos
    have hC1 : #C = 1 := by
      by_contra! hne1
      have hgt1 : 1 < #C := Nat.lt_of_le_of_ne (hpos C hC) (Ne.symm hne1)
      have hlt : #Q.parts < ∑ A ∈ Q.parts, #A := by
        calc
          #Q.parts = ∑ _ ∈ Q.parts, 1 := by simp
          _ < ∑ A ∈ Q.parts, #A :=
            Finset.sum_lt_sum (fun A hA ↦ hpos A hA) ⟨C, hC, hgt1⟩
      omega
    obtain ⟨u, hCu⟩ := Finset.card_eq_one.mp hC1
    rw [hCu, Finset.coe_singleton, Set.image_singleton, Hypergraph.isStrongIndep_iff]
    intro e he hsub
    have hle := Set.ncard_le_ncard hsub (Set.finite_singleton u.1)
    rw [Set.ncard_singleton] at hle
    have h2 := hcard e he; omega
  rw [heq, Finpartition.card_filter_card_parts_eq, Nat.stirlingSecond_self]

private lemma hasNonemptyEdges_iff_of_iso {V₁ V₂ : Type u} {H₁ : Hypergraph V₁}
    {H₂ : Hypergraph V₂} (φ : H₁.Iso H₂) : H₁.HasNonemptyEdges ↔ H₂.HasNonemptyEdges := by
  simp only [Hypergraph.hasNonemptyEdges_iff_empty_notMem]
  have hmap0 : Hypergraph.mapSet φ.toEquiv ∅ = ∅ := by ext y; simp [Hypergraph.mem_mapSet_iff]
  rw [← φ.mapSet_mem_edgeSet_iff (Set.empty_subset _), hmap0]

private lemma mapSet_isIndepPartition {W₁ W₂ : Type u} {G₁ : Hypergraph W₁} {G₂ : Hypergraph W₂}
    (ψ : G₁.Iso G₂) {P : Set (Set W₁)} (hP : IsIndepPartition G₁ P) :
    IsIndepPartition G₂ (Hypergraph.mapSet ψ.toEquiv '' P) ∧
      (Hypergraph.mapSet ψ.toEquiv '' P).ncard = P.ncard := by
  have hinj : Set.InjOn (Hypergraph.mapSet ψ.toEquiv) P := fun B₁ hB₁ B₂ hB₂ heq ↦ by
    rw [← Hypergraph.mapSet_symm_mapSet ψ.toEquiv (hP.subset_vertexSet hB₁),
      ← Hypergraph.mapSet_symm_mapSet ψ.toEquiv (hP.subset_vertexSet hB₂), heq]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, hinj.ncard_image⟩
  · rintro ⟨B, hB, hemp⟩
    have hB0 : B = ∅ := by
      rw [← Hypergraph.mapSet_symm_mapSet ψ.toEquiv (hP.subset_vertexSet hB), hemp]
      ext x; simp [Hypergraph.mem_mapSet_iff]
    exact hP.1 (hB0 ▸ hB)
  · rintro _ ⟨B₁, hB₁, rfl⟩ _ ⟨B₂, hB₂, rfl⟩ hne
    change Disjoint (Hypergraph.mapSet ψ.toEquiv B₁) (Hypergraph.mapSet ψ.toEquiv B₂)
    rw [Set.disjoint_left]
    intro y hy₁ hy₂
    rw [Hypergraph.mem_mapSet_iff] at hy₁ hy₂
    obtain ⟨x₁, hx₁, rfl⟩ := hy₁
    obtain ⟨x₂, hx₂, hx₂eq⟩ := hy₂
    obtain rfl : x₁ = x₂ := ψ.toEquiv.injective (Subtype.ext hx₂eq.symm)
    exact Set.disjoint_left.mp (hP.2.1 hB₁ hB₂ fun hEq ↦ hne (congrArg _ hEq)) hx₁ hx₂
  · ext y; simp only [Set.mem_sUnion, Set.mem_image]
    refine ⟨fun ⟨_, ⟨B, _, rfl⟩, hy⟩ ↦ Hypergraph.mapSet_subset_vertexSet ψ.toEquiv B hy,
      fun hy ↦ ?_⟩
    let x := ψ.toEquiv.symm ⟨y, hy⟩
    have hxS : (x : W₁) ∈ ⋃₀ P := by rw [hP.2.2.1]; exact x.2
    obtain ⟨B, hB, hxB⟩ := Set.mem_sUnion.mp hxS
    have hxy : (ψ.toEquiv x : W₂) = y := congrArg Subtype.val (ψ.toEquiv.apply_symm_apply _)
    exact ⟨Hypergraph.mapSet ψ.toEquiv B, ⟨B, hB, rfl⟩,
      by rw [← hxy]; exact (Hypergraph.val_mem_mapSet_iff ψ.toEquiv x).mpr hxB⟩
  · rintro _ ⟨B, hB, rfl⟩
    exact (mapSet_isStrongIndep_iff ψ).mpr (hP.2.2.2 B hB)

/-- Isomorphic hypergraphs have identical `indepPartitionCount`. -/
theorem indepPartitionCount_eq_of_iso {V₁ V₂ : Type u} {H₁ : Hypergraph V₁} {H₂ : Hypergraph V₂}
    (φ : H₁.Iso H₂) (i : ℕ) : indepPartitionCount H₁ i = indepPartitionCount H₂ i := by
  classical
  have hcond_iff : (V(H₁).Finite ∧ H₁.HasNonemptyEdges) ↔
      (V(H₂).Finite ∧ H₂.HasNonemptyEdges) :=
    and_congr (finite_vertexSet_of_iso φ) (hasNonemptyEdges_iff_of_iso φ)
  by_cases hcond₁ : V(H₁).Finite ∧ H₁.HasNonemptyEdges
  · have hcond₂ := hcond_iff.mp hcond₁
    rw [indepPartitionCount_def, indepPartitionCount_def, ite_eq_left hcond₁, ite_eq_left hcond₂]
    refine Nat.card_congr
      { toFun := fun P ↦ ⟨Hypergraph.mapSet φ.toEquiv '' P.1,
          (mapSet_isIndepPartition φ P.2.1).1, (mapSet_isIndepPartition φ P.2.1).2.trans P.2.2⟩
        invFun := fun Q ↦ ⟨Hypergraph.mapSet φ.symm.toEquiv '' Q.1,
          (mapSet_isIndepPartition φ.symm Q.2.1).1,
          (mapSet_isIndepPartition φ.symm Q.2.1).2.trans Q.2.2⟩
        left_inv := fun P ↦ Subtype.ext <| Set.ext fun B ↦ by
          simp only [Set.mem_image]
          refine ⟨fun ⟨_, ⟨B', hB', h1⟩, h2⟩ ↦ ?_, fun hB ↦ ⟨_, ⟨B, hB, rfl⟩,
            Hypergraph.mapSet_symm_mapSet φ.toEquiv (P.2.1.subset_vertexSet hB)⟩⟩
          have hsub : B' ⊆ V(H₁) := P.2.1.subset_vertexSet hB'
          have heq : Hypergraph.mapSet φ.symm.toEquiv (Hypergraph.mapSet φ.toEquiv B') = B' :=
            Hypergraph.mapSet_symm_mapSet φ.toEquiv hsub
          rw [← h2, ← h1]
          rwa [show Hypergraph.mapSet φ.symm.toEquiv (Hypergraph.mapSet φ.toEquiv B') = B' from
            heq]
        right_inv := fun Q ↦ Subtype.ext <| Set.ext fun B ↦ by
          simp only [Set.mem_image]
          refine ⟨fun ⟨_, ⟨B', hB', h1⟩, h2⟩ ↦ ?_, fun hB ↦ ⟨_, ⟨B, hB, rfl⟩,
            Hypergraph.mapSet_mapSet_symm φ.toEquiv (Q.2.1.subset_vertexSet hB)⟩⟩
          have hsub : B' ⊆ V(H₂) := Q.2.1.subset_vertexSet hB'
          have heq : Hypergraph.mapSet φ.toEquiv (Hypergraph.mapSet φ.symm.toEquiv B') = B' :=
            Hypergraph.mapSet_mapSet_symm φ.toEquiv hsub
          rw [← h2, ← h1]
          rwa [show Hypergraph.mapSet φ.toEquiv (Hypergraph.mapSet φ.symm.toEquiv B') = B' from
            heq] }
  · have hcond₂ : ¬ (V(H₂).Finite ∧ H₂.HasNonemptyEdges) := mt hcond_iff.mpr hcond₁
    rw [indepPartitionCount_def, indepPartitionCount_def, ite_eq_right hcond₁, ite_eq_right hcond₂]

/-- Underlying function of the **chromatic polynomial** $\chi(H; X) = \sum_{i=0}^{|V(H)|} b_i(H)
X^{\underline{i}} \in \mathbb{Z}[X]$ for finite-vertex hypergraphs (`0` when $V(H)$ is infinite). -/
noncomputable def chromaticPolyFun {V : Type u} (H : Hypergraph V) : ℤ[X] :=
  @ite _ V(H).Finite (Classical.propDecidable _)
    (∑ i ∈ Finset.range (V(H).ncard + 1), (indepPartitionCount H i : ℤ) • descPochhammer ℤ i)
    0

/-- Expansion of `chromaticPolyFun H` on any finite-vertex hypergraph `H`. -/
lemma chromaticPolyFun_of_finite {V : Type u} {H : Hypergraph V} (hV : V(H).Finite) :
    chromaticPolyFun H =
      ∑ i ∈ Finset.range (V(H).ncard + 1), (indepPartitionCount H i : ℤ) • descPochhammer ℤ i := by
  classical
  rw [chromaticPolyFun, ite_eq_left hV]

/-- The **chromatic polynomial** $\chi(H; X)$ bundled as a `HypergraphPolynomial`. -/
noncomputable def chromaticPoly : HypergraphPolynomial.{u} where
  evalPoly := chromaticPolyFun
  map_iso' := fun {V₁ V₂ H₁ H₂} hV₁ ⟨φ⟩ ↦ by
    have hV₂ := (finite_vertexSet_of_iso φ).mp hV₁
    have hord : V(H₁).ncard = V(H₂).ncard := φ.order_eq
    rw [chromaticPolyFun_of_finite hV₁, chromaticPolyFun_of_finite hV₂, hord]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [indepPartitionCount_eq_of_iso φ i]

/-- Expansion of `chromaticPoly.evalPoly H` on any finite-vertex hypergraph `H`. -/
theorem chromaticPoly_evalPoly_of_finite {V : Type u} {H : Hypergraph V} (hV : V(H).Finite) :
    chromaticPoly.evalPoly H =
      ∑ i ∈ Finset.range (V(H).ncard + 1), (indepPartitionCount H i : ℤ) • descPochhammer ℤ i :=
  chromaticPolyFun_of_finite hV

private noncomputable def properColoringEquivSigmaIndepFinpartition {V : Type u} [DecidableEq V]
    {H : Hypergraph V} [Fintype V(H)] (hneE : H.HasNonemptyEdges) (k : ℕ) :
    {c : V(H) → Fin k //
      ∀ e ∈ E(H), ∃ (u : V(H)) (v : V(H)), (u : V) ∈ e ∧ (v : V) ∈ e ∧ c u ≠ c v} ≃
      (Σ Q : {Q : Finpartition (Finset.univ : Finset V(H)) //
          ∀ C ∈ Q.parts, H.IsStrongIndep (Subtype.val '' (C : Set V(H)))},
        (Q.1.parts ↪ Fin k)) := by
  let kerPart (c : V(H) → Fin k) : Finpartition (Finset.univ : Finset V(H)) :=
    Finpartition.ofErase (Finset.univ.image fun b : Fin k ↦ Finset.univ.filter fun u ↦ c u = b)
      (Finset.supIndep_iff_pairwiseDisjoint.mpr fun C₁ hC₁ C₂ hC₂ hne ↦ by
        obtain ⟨b₁, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hC₁)
        obtain ⟨b₂, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hC₂)
        exact Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦ hne <| by
          rw [((Finset.mem_filter.mp hu₁).2).symm.trans (Finset.mem_filter.mp hu₂).2])
      (Finset.ext fun u ↦ by
        simp only [Finset.sup_image, Function.id_comp, Finset.mem_sup, Finset.mem_univ,
          Finset.mem_filter, true_and, iff_true]
        exact ⟨c u, rfl⟩)
  have hmem_kerPart : ∀ (c : V(H) → Fin k) (C : Finset V(H)),
      C ∈ (kerPart c).parts ↔ C.Nonempty ∧ ∃ b : Fin k, C = Finset.univ.filter (c · = b) := by
    intro c C
    simp only [kerPart, Finpartition.ofErase_parts, Finset.mem_erase, Finset.bot_eq_empty,
      ← Finset.nonempty_iff_ne_empty, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨hne, b, hb⟩ ↦ ⟨hne, b, hb.symm⟩, fun ⟨hne, b, hb⟩ ↦ ⟨hne, b, hb.symm⟩⟩
  let toFun : (Σ Q : {Q : Finpartition (Finset.univ : Finset V(H)) //
        ∀ C ∈ Q.parts, H.IsStrongIndep (Subtype.val '' (C : Set V(H)))}, (Q.1.parts ↪ Fin k)) →
      {c : V(H) → Fin k //
        ∀ e ∈ E(H), ∃ (u : V(H)) (v : V(H)), (u : V) ∈ e ∧ (v : V) ∈ e ∧ c u ≠ c v} :=
    fun p ↦ ⟨fun u ↦ p.2 ⟨p.1.1.part u, p.1.1.part_mem.mpr (Finset.mem_univ u)⟩, by
      intro e he
      obtain ⟨x₀, hx₀⟩ := hneE e he
      let u₀ : V(H) := ⟨x₀, H.mem_vertexSet_of_mem_edgeSet he hx₀⟩
      let C₀ := p.1.1.part u₀
      have hnot_sub : ¬ e ⊆ Subtype.val '' (C₀ : Set V(H)) :=
        p.1.2 C₀ (p.1.1.part_mem.mpr (Finset.mem_univ u₀)) e he
      obtain ⟨x₁, hx₁, hx₁_not⟩ := Set.not_subset.mp hnot_sub
      let u₁ : V(H) := ⟨x₁, H.mem_vertexSet_of_mem_edgeSet he hx₁⟩
      refine ⟨u₀, u₁, hx₀, hx₁, fun hcol ↦ hx₁_not ⟨u₁, ?_, rfl⟩⟩
      have hpart_eq : p.1.1.part u₁ = p.1.1.part u₀ :=
        congrArg Subtype.val (p.2.injective hcol.symm)
      have hu₁_mem : u₁ ∈ p.1.1.part u₀ := by
        rw [← hpart_eq]; exact p.1.1.mem_part (Finset.mem_univ u₁)
      exact Finset.mem_coe.mpr hu₁_mem⟩
  refine (Equiv.ofBijective toFun ⟨?_, ?_⟩).symm
  · rintro ⟨Q₁, emb₁⟩ ⟨Q₂, emb₂⟩ hEq
    have hfeq := congrFun (congrArg Subtype.val hEq)
    have hpart_eq : ∀ u : V(H), Q₁.1.part u = Q₂.1.part u := fun u ↦ Finset.ext fun v ↦ by
      rw [Q₁.1.mem_part_iff_part_eq_part (Finset.mem_univ v) (Finset.mem_univ u),
        Q₂.1.mem_part_iff_part_eq_part (Finset.mem_univ v) (Finset.mem_univ u)]
      exact ⟨fun hp ↦ congrArg Subtype.val <| emb₂.injective <|
          (hfeq v).symm.trans ((congrArg emb₁ (Subtype.ext hp)).trans (hfeq u)),
        fun hp ↦ congrArg Subtype.val <| emb₁.injective <|
          (hfeq v).trans ((congrArg emb₂ (Subtype.ext hp)).trans (hfeq u).symm)⟩
    have hQ : Q₁ = Q₂ := Subtype.ext <| Finpartition.ext <| Finset.ext fun C ↦ by
      constructor <;> intro hC
      · obtain ⟨u, hu⟩ := Q₁.1.nonempty_of_mem_parts hC
        have hC1 : Q₁.1.part u = C := Q₁.1.part_eq_of_mem hC hu
        rw [← hC1, hpart_eq u]
        exact Q₂.1.part_mem.mpr (Finset.mem_univ u)
      · obtain ⟨u, hu⟩ := Q₂.1.nonempty_of_mem_parts hC
        have hC2 : Q₂.1.part u = C := Q₂.1.part_eq_of_mem hC hu
        rw [← hC2, ← hpart_eq u]
        exact Q₁.1.part_mem.mpr (Finset.mem_univ u)
    subst hQ
    refine Sigma.ext rfl (heq_of_eq (Function.Embedding.ext fun C ↦ ?_))
    obtain ⟨u, hu⟩ := Q₁.1.nonempty_of_mem_parts C.2
    have hC : (⟨Q₁.1.part u, Q₁.1.part_mem.mpr (Finset.mem_univ u)⟩ : Q₁.1.parts) = C :=
      Subtype.ext (Q₁.1.part_eq_of_mem C.2 hu)
    simpa [toFun, hC] using hfeq u
  · rintro ⟨c, hc⟩
    let Q := kerPart c
    have hQindep : ∀ C ∈ Q.parts, H.IsStrongIndep (Subtype.val '' (C : Set V(H))) := by
      intro C hC e he hsub
      obtain ⟨_, b, rfl⟩ := (hmem_kerPart c C).mp hC
      obtain ⟨u, v, hu, hv, hne⟩ := hc e he
      obtain ⟨u', hu'C, hu'eq⟩ := hsub hu
      obtain ⟨v', hv'C, hv'eq⟩ := hsub hv
      obtain rfl : u' = u := Subtype.ext hu'eq
      obtain rfl : v' = v := Subtype.ext hv'eq
      exact hne (((Finset.mem_filter.mp (Finset.mem_coe.mp hu'C)).2).trans
        (Finset.mem_filter.mp (Finset.mem_coe.mp hv'C)).2.symm)
    let colorOf : Q.parts → Fin k := fun C ↦ c (Q.nonempty_of_mem_parts C.2).choose
    have hcolor_const : ∀ (C : Q.parts) (u : V(H)), u ∈ C.1 → c u = colorOf C := by
      intro C u hu
      obtain ⟨_, b, hCb⟩ := (hmem_kerPart c C.1).mp C.2
      have hu' : u ∈ Finset.univ.filter (c · = b) := hCb ▸ hu
      have hc' : (Q.nonempty_of_mem_parts C.2).choose ∈ Finset.univ.filter (c · = b) :=
        hCb ▸ (Q.nonempty_of_mem_parts C.2).choose_spec
      exact (Finset.mem_filter.mp hu').2.trans (Finset.mem_filter.mp hc').2.symm
    have hcolor_inj : Function.Injective colorOf := fun C₁ C₂ heq ↦ by
      obtain ⟨_, b₁, hC₁⟩ := (hmem_kerPart c C₁.1).mp C₁.2
      obtain ⟨_, b₂, hC₂⟩ := (hmem_kerPart c C₂.1).mp C₂.2
      have hch₁ : (Q.nonempty_of_mem_parts C₁.2).choose ∈ Finset.univ.filter (c · = b₁) := by
        rw [← hC₁]; exact (Q.nonempty_of_mem_parts C₁.2).choose_spec
      have hch₂ : (Q.nonempty_of_mem_parts C₂.2).choose ∈ Finset.univ.filter (c · = b₂) := by
        rw [← hC₂]; exact (Q.nonempty_of_mem_parts C₂.2).choose_spec
      have hb₁ : colorOf C₁ = b₁ := (Finset.mem_filter.mp hch₁).2
      have hb₂ : colorOf C₂ = b₂ := (Finset.mem_filter.mp hch₂).2
      exact Subtype.ext (hC₁.trans ((hb₁.symm.trans (heq.trans hb₂)) ▸ hC₂.symm))
    refine ⟨⟨⟨Q, hQindep⟩, ⟨colorOf, hcolor_inj⟩⟩, Subtype.ext (_root_.funext fun u ↦ ?_)⟩
    exact (hcolor_const ⟨Q.part u, Q.part_mem.mpr (Finset.mem_univ u)⟩ u
      (Q.mem_part (Finset.mem_univ u))).symm

/-- Combinatorial identity $\chi(H; k) = \sum_{i=0}^{|V(H)|} b_i(H) \cdot k^{\underline{i}}$ for
proper $k$-colorings of any finite-vertex hypergraph `H`. -/
theorem chromaticCount_eq_sum_indepPartitionCount_mul_descFactorial {V : Type u}
    {H : Hypergraph V} (hV : V(H).Finite) (k : ℕ) :
    H.chromaticCount k =
      ∑ i ∈ Finset.range (V(H).ncard + 1), indepPartitionCount H i * k.descFactorial i := by
  classical
  by_cases hneE : H.HasNonemptyEdges
  · have : Finite V(H) := hV.to_subtype
    let _ : Fintype V(H) := Fintype.ofFinite V(H)
    have hn : #(Finset.univ : Finset V(H)) = V(H).ncard := by
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    rw [Hypergraph.chromaticCount_def,
      Nat.card_congr (properColoringEquivSigmaIndepFinpartition hneE k),
      Nat.card_eq_fintype_card, Fintype.card_sigma]
    have hcard_emb : ∀ Q : {Q : Finpartition (Finset.univ : Finset V(H)) //
        ∀ C ∈ Q.parts, H.IsStrongIndep (Subtype.val '' (C : Set V(H)))},
        Fintype.card (Q.1.parts ↪ Fin k) = k.descFactorial #Q.1.parts := fun Q ↦ by
      rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_coe]
    simp_rw [hcard_emb]
    let GoodQ := Finset.univ.filter fun Q : Finpartition (Finset.univ : Finset V(H)) ↦
      ∀ C ∈ Q.parts, H.IsStrongIndep (Subtype.val '' (C : Set V(H)))
    rw [← Finset.sum_subtype GoodQ (fun _ ↦ by simp [GoodQ]) fun Q ↦ k.descFactorial #Q.parts]
    have hmaps : ∀ Q ∈ GoodQ, #Q.parts ∈ Finset.range (V(H).ncard + 1) := fun Q _ ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (hn ▸ Q.card_parts_le_card))
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_congr rfl (fun Q hQ ↦ congrArg k.descFactorial (Finset.mem_filter.mp hQ).2),
      Finset.sum_const, smul_eq_mul]
    congr 1
    rw [indepPartitionCount_def, ite_eq_left ⟨hV, hneE⟩,
      Nat.card_congr (indepPartitionEquivFinpartitionUniv (H := H) i),
      Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1; ext Q; simp [GoodQ, and_comm]
  · have hemp : ∅ ∈ E(H) := by
      rwa [Hypergraph.hasNonemptyEdges_iff_empty_notMem, not_not] at hneE
    have hlhs : H.chromaticCount k = 0 := by
      rw [Hypergraph.chromaticCount_def]
      refine @Nat.card_of_isEmpty _ ⟨fun ⟨c, hc⟩ ↦ ?_⟩
      obtain ⟨u, _, hu, -⟩ := hc ∅ hemp
      exact Set.notMem_empty u.1 hu
    have hbi0 : ∀ i, indepPartitionCount H i = 0 := fun i ↦ by
      classical
      rw [indepPartitionCount_def]
      exact ite_eq_right fun h ↦ hneE h.2
    rw [hlhs, Finset.sum_eq_zero fun i _ ↦ by rw [hbi0 i, zero_mul]]

/-- **Proposition 1(i), Evaluation**: For any finite-vertex hypergraph `H`
and every `k : ℕ`, evaluating $\chi(H; X)$ at $k$ equals $\chi(H; k)$. -/
@[simp]
theorem eval_chromaticPoly_natCast {V : Type u} {H : Hypergraph V} (hV : V(H).Finite) (k : ℕ) :
    (chromaticPoly.evalPoly H).eval (k : ℤ) = (H.chromaticCount k : ℤ) := by
  rw [chromaticPoly_evalPoly_of_finite hV, eval_finsetSum,
    chromaticCount_eq_sum_indepPartitionCount_mul_descFactorial hV k, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.eval_smul, smul_eq_mul, descPochhammer_eval_eq_descFactorial, Nat.cast_mul]

/-- **Proposition 1(i), Uniqueness**: `chromaticPoly.evalPoly H` is the
unique polynomial $q \in \mathbb{Z}[X]$ with $q(k) = \chi(H; k)$ for all $k \in \mathbb{N}$. -/
theorem eq_chromaticPoly_of_forall_eval_natCast {V : Type u} {H : Hypergraph V}
    (hV : V(H).Finite) {q : ℤ[X]}
    (hq : ∀ k : ℕ, q.eval (k : ℤ) = (H.chromaticCount k : ℤ)) :
    q = chromaticPoly.evalPoly H := by
  refine Polynomial.eq_of_infinite_eval_eq q (chromaticPoly.evalPoly H) ?_
  refine (Set.infinite_range_of_injective (Nat.cast_injective (R := ℤ))).mono ?_
  rintro _ ⟨k, rfl⟩
  simp [hq k, eval_chromaticPoly_natCast hV k]

/-- **Proposition 1(ii)**: For any finite nonempty hypergraph `H` of order
$n = |V(H)| \ge 1$, $\chi(H; X) = \sum_{i=1}^{n} b_i(H) \cdot X^{\underline{i}}$. -/
theorem chromaticPoly_eq_sum_Icc {V : Type u} {H : Hypergraph V} (hV : V(H).Finite)
    (hne : V(H).Nonempty) :
    chromaticPoly.evalPoly H =
      ∑ i ∈ Finset.Icc 1 V(H).ncard, (indepPartitionCount H i : ℤ) • descPochhammer ℤ i := by
  rw [chromaticPoly_evalPoly_of_finite hV, Finset.sum_range_succ',
    indepPartitionCount_zero_of_nonempty hne, Nat.cast_zero, zero_smul, add_zero]
  have hrange : (Finset.range V(H).ncard).map ⟨Nat.succ, Nat.succ_injective⟩ =
      Finset.Icc 1 V(H).ncard := by
    ext j
    simp only [Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk, Finset.mem_Icc]
    exact ⟨fun ⟨i, hi, hij⟩ ↦ ⟨by omega, by omega⟩, fun ⟨h1, hj⟩ ↦ ⟨j - 1, by omega, by omega⟩⟩
  rw [← hrange, Finset.sum_map]; rfl

/-- When `V(H)` is finite and every hyperedge of `H` has cardinality at least `2`,
`chromaticPoly.evalPoly H` has degree `V(H).ncard`. -/
theorem natDegree_chromaticPoly {V : Type u} {H : Hypergraph V} (hV : V(H).Finite)
    (hcard : ∀ e ∈ E(H), 2 ≤ e.ncard) :
    (chromaticPoly.evalPoly H).natDegree = V(H).ncard := by
  set n := V(H).ncard
  rw [chromaticPoly_evalPoly_of_finite hV, Finset.sum_range_succ,
    indepPartitionCount_self hV hcard, Nat.cast_one, one_smul]
  rcases Nat.eq_zero_or_pos n with h0 | hnpos
  · change (∑ i ∈ Finset.range n, (indepPartitionCount H i : ℤ) • descPochhammer ℤ i +
      descPochhammer ℤ n).natDegree = n
    rw [h0]; simp
  · refine (Polynomial.natDegree_add_eq_right_of_natDegree_lt ?_).trans
      (descPochhammer_natDegree ℤ n)
    rw [descPochhammer_natDegree ℤ n]
    refine (Polynomial.natDegree_sum_le _ _).trans_lt ((Finset.sup_lt_iff hnpos).mpr fun i hi ↦ ?_)
    exact (Polynomial.natDegree_smul_le _ _).trans_lt
      (by rw [descPochhammer_natDegree ℤ i]; exact Finset.mem_range.mp hi)

/-- When `V(H)` is finite and every hyperedge of `H` has cardinality at least `2`,
`chromaticPoly.evalPoly H` is monic. -/
theorem monic_chromaticPoly {V : Type u} {H : Hypergraph V} (hV : V(H).Finite)
    (hcard : ∀ e ∈ E(H), 2 ≤ e.ncard) :
    (chromaticPoly.evalPoly H).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, natDegree_chromaticPoly hV hcard,
    chromaticPoly_evalPoly_of_finite hV, Finset.sum_range_succ,
    indepPartitionCount_self hV hcard, Nat.cast_one, one_smul, Polynomial.coeff_add,
    Polynomial.finsetSum_coeff]
  have hlow : ∑ i ∈ Finset.range V(H).ncard,
      ((indepPartitionCount H i : ℤ) • descPochhammer ℤ i).coeff V(H).ncard = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [AddMonoidAlgebra.coeff_smul_apply, coeff_descPochhammer,
        Nat.signedStirlingFirst_eq_zero_of_lt (Finset.mem_range.mp hi), Int.cast_id, smul_zero]
  rw [hlow, zero_add, coeff_descPochhammer, Nat.signedStirlingFirst_self, Int.cast_id]

end ChromaticPolynomial

/-!
### 2. Independence Polynomial $\mathrm{Ind}(H; X)$ and Matching Polynomial $\mathrm{M}(H; X)$
-/

section IndependenceAndMatchingPolynomials

/-- Number $\mathrm{ind}_i(H)$ of strong independent subsets $I \subseteq V(H)$ of cardinality $i$
when $V(H)$ is finite (`0` when $V(H)$ is infinite). -/
noncomputable def indepSetCount {V : Type u} (H : Hypergraph V) (i : ℕ) : ℕ :=
  @ite _ V(H).Finite (Classical.propDecidable _)
    (Nat.card {I : Set V // I ⊆ V(H) ∧ H.IsStrongIndep I ∧ I.ncard = i}) 0

/-- Definitional unfolding of `indepSetCount`. -/
lemma indepSetCount_def {V : Type u} (H : Hypergraph V) (i : ℕ) :
    indepSetCount H i =
      (@ite _ V(H).Finite (Classical.propDecidable _)
        (Nat.card {I : Set V // I ⊆ V(H) ∧ H.IsStrongIndep I ∧ I.ncard = i}) 0) := by rfl

/-- When `V(H)` is finite, $\mathrm{ind}_i(H) \le \binom{|V(H)|}{i}$. -/
theorem indepSetCount_le_choose {V : Type u} {H : Hypergraph V} (hV : V(H).Finite) (i : ℕ) :
    indepSetCount H i ≤ V(H).ncard.choose i := by
  classical
  rw [indepSetCount_def, ite_eq_left hV, Set.ncard_eq_toFinset_card V(H) hV,
    ← Finset.card_powersetCard i hV.toFinset]
  let f : {I : Set V // I ⊆ V(H) ∧ H.IsStrongIndep I ∧ I.ncard = i} →
      (hV.toFinset.powersetCard i : Finset (Finset V)) := fun I ↦
    ⟨(hV.subset I.2.1).toFinset, Finset.mem_powersetCard.mpr
      ⟨fun v hv ↦ hV.mem_toFinset.mpr (I.2.1 ((hV.subset I.2.1).mem_toFinset.mp hv)),
       (Set.ncard_eq_toFinset_card I.1 (hV.subset I.2.1)).symm.trans I.2.2.2⟩⟩
  have hfinj : Function.Injective f := fun I₁ I₂ hEq ↦ Subtype.ext <| by
    have hfs : ((hV.subset I₁.2.1).toFinset : Set V) = (hV.subset I₂.2.1).toFinset :=
      congrArg (fun x : (hV.toFinset.powersetCard i : Finset (Finset V)) ↦ (x.1 : Set V)) hEq
    simpa [Set.Finite.coe_toFinset] using hfs
  have : Finite {I : Set V // I ⊆ V(H) ∧ H.IsStrongIndep I ∧ I.ncard = i} :=
    Finite.of_injective f hfinj
  let _ : Fintype {I : Set V // I ⊆ V(H) ∧ H.IsStrongIndep I ∧ I.ncard = i} :=
    Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
  exact Fintype.card_le_of_injective f hfinj

/-- When `V(H)` is finite and `V(H).ncard < i`, `indepSetCount H i = 0`. -/
theorem indepSetCount_eq_zero_of_lt {V : Type u} {H : Hypergraph V} (hV : V(H).Finite)
    {i : ℕ} (hi : V(H).ncard < i) : indepSetCount H i = 0 :=
  Nat.eq_zero_of_le_zero <| (indepSetCount_le_choose hV i).trans (Nat.choose_eq_zero_of_lt hi).le

/-- Isomorphic hypergraphs have equal `indepSetCount`. -/
theorem indepSetCount_eq_of_iso {V₁ V₂ : Type u} {H₁ : Hypergraph V₁} {H₂ : Hypergraph V₂}
    (φ : H₁.Iso H₂) (i : ℕ) : indepSetCount H₁ i = indepSetCount H₂ i := by
  classical
  by_cases hV₁ : V(H₁).Finite
  · have hV₂ := (finite_vertexSet_of_iso φ).mp hV₁
    rw [indepSetCount_def, indepSetCount_def, ite_eq_left hV₁, ite_eq_left hV₂]
    refine Nat.card_congr
      { toFun := fun I ↦ ⟨Hypergraph.mapSet φ.toEquiv I.1,
          Hypergraph.mapSet_subset_vertexSet φ.toEquiv I.1,
          (mapSet_isStrongIndep_iff φ).mpr I.2.2.1,
          (Hypergraph.ncard_mapSet φ.toEquiv I.2.1).trans I.2.2.2⟩
        invFun := fun J ↦ ⟨Hypergraph.mapSet φ.symm.toEquiv J.1,
          Hypergraph.mapSet_subset_vertexSet φ.symm.toEquiv J.1,
          (mapSet_isStrongIndep_iff φ.symm).mpr J.2.2.1,
          (Hypergraph.ncard_mapSet φ.symm.toEquiv J.2.1).trans J.2.2.2⟩
        left_inv := fun I ↦ Subtype.ext (Hypergraph.mapSet_symm_mapSet φ.toEquiv I.2.1)
        right_inv := fun J ↦ Subtype.ext (Hypergraph.mapSet_mapSet_symm φ.toEquiv J.2.1) }
  · have hV₂ : ¬ V(H₂).Finite := mt (finite_vertexSet_of_iso φ).mpr hV₁
    rw [indepSetCount_def, indepSetCount_def, ite_eq_right hV₁, ite_eq_right hV₂]

/-- Underlying function of the **independence polynomial**
$\mathrm{Ind}(H; X) = \sum_{i=0}^{|V(H)|} \mathrm{ind}_i(H) X^i \in \mathbb{Z}[X]$ for finite-vertex
hypergraphs (`0` when $V(H)$ is infinite). -/
noncomputable def independencePolyFun {V : Type u} (H : Hypergraph V) : ℤ[X] :=
  @ite _ V(H).Finite (Classical.propDecidable _)
    (∑ i ∈ Finset.range (V(H).ncard + 1), Polynomial.monomial i (indepSetCount H i : ℤ)) 0

lemma independencePolyFun_of_finite {V : Type u} {H : Hypergraph V} (hV : V(H).Finite) :
    independencePolyFun H =
      ∑ i ∈ Finset.range (V(H).ncard + 1), Polynomial.monomial i (indepSetCount H i : ℤ) := by
  classical
  rw [independencePolyFun, ite_eq_left hV]

/-- The **independence polynomial** $\mathrm{Ind}(H; X)$ bundled as a `HypergraphPolynomial`. -/
noncomputable def independencePoly : HypergraphPolynomial.{u} where
  evalPoly := independencePolyFun
  map_iso' := fun {V₁ V₂ H₁ H₂} hV₁ ⟨φ⟩ ↦ by
    have hV₂ := (finite_vertexSet_of_iso φ).mp hV₁
    have hord : V(H₁).ncard = V(H₂).ncard := φ.order_eq
    rw [independencePolyFun_of_finite hV₁, independencePolyFun_of_finite hV₂, hord]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [indepSetCount_eq_of_iso φ i]

/-- Expansion of `independencePoly.evalPoly H` on any finite-vertex hypergraph `H`. -/
theorem independencePoly_evalPoly_of_finite {V : Type u} {H : Hypergraph V} (hV : V(H).Finite) :
    independencePoly.evalPoly H =
      ∑ i ∈ Finset.range (V(H).ncard + 1), Polynomial.monomial i (indepSetCount H i : ℤ) :=
  independencePolyFun_of_finite hV

/-- Coefficient extraction for `independencePoly.evalPoly H` on any hypergraph `H`. -/
@[simp, grind =]
theorem coeff_independencePoly {V : Type u} (H : Hypergraph V) (i : ℕ) :
    (independencePoly.evalPoly H).coeff i = (indepSetCount H i : ℤ) := by
  classical
  by_cases hV : V(H).Finite
  · rw [independencePoly_evalPoly_of_finite hV, finsetSum_coeff]
    simp_rw [coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_range]
    split_ifs with hi
    · rfl
    · symm; simp [indepSetCount_eq_zero_of_lt hV (by omega : V(H).ncard < i)]
  · change (independencePolyFun H).coeff i = _
    rw [independencePolyFun, ite_eq_right hV, coeff_zero, indepSetCount_def, ite_eq_right hV,
      Nat.cast_zero]

/-- Number $\mu_k(H)$ of $k$-matchings $m \subseteq E(H)$ (`H.IsMatching m` and `m.ncard = k`) when
$V(H)$ is finite (`0` when $V(H)$ is infinite). -/
noncomputable def matchingCount {V : Type u} (H : Hypergraph V) (k : ℕ) : ℕ :=
  @ite _ V(H).Finite (Classical.propDecidable _)
    (Nat.card {m : Set (Set V) // H.IsMatching m ∧ m.ncard = k}) 0

/-- Definitional unfolding of `matchingCount`. -/
lemma matchingCount_def {V : Type u} (H : Hypergraph V) (k : ℕ) :
    matchingCount H k =
      (@ite _ V(H).Finite (Classical.propDecidable _)
        (Nat.card {m : Set (Set V) // H.IsMatching m ∧ m.ncard = k}) 0) := by rfl

/-- Minimum hyperedge cardinality $k_H = \inf \{ |e| \mid e \in E(H) \}$ (`0` when $E(H) =
\emptyset$ or $\emptyset \in E(H)$). -/
noncomputable def minEdgeCard {V : Type u} (H : Hypergraph V) : ℕ :=
  sInf (Set.ncard '' E(H))

/-- Definitional unfolding of `minEdgeCard`. -/
lemma minEdgeCard_def {V : Type u} (H : Hypergraph V) :
    minEdgeCard H = sInf (Set.ncard '' E(H)) := by rfl

/-- In a finite-vertex hypergraph `H`, every matching `m` has cardinality at most
`V(H).ncard + 1`. -/
theorem IsMatching.ncard_le_order_add_one {V : Type u} {H : Hypergraph V} (hV : V(H).Finite)
    {m : Set (Set V)} (hm : H.IsMatching m) : m.ncard ≤ V(H).ncard + 1 := by
  classical
  have hmfin : m.Finite := (H.finite_edgeSet_of_finite_vertexSet hV).subset hm.1
  let m' : Set (Set V) := m \ {∅}
  have hm'fin : m'.Finite := hmfin.sdiff
  have hne : ∀ e : m', e.1.Nonempty := fun e ↦
    Set.nonempty_iff_ne_empty.mpr (Set.mem_sdiff_singleton.mp e.2).2
  let pick : m' → V(H) := fun e ↦
    ⟨(hne e).choose, H.mem_vertexSet_of_mem_edgeSet (hm.1 e.2.1) (hne e).choose_spec⟩
  have hpick_inj : Function.Injective pick := fun e₁ e₂ hEq ↦ by
    by_contra hne_e
    have hdisj := hm.2 e₁.2.1 e₂.2.1 (Subtype.coe_ne_coe.mpr hne_e)
    have hx₁ : (pick e₁ : V) ∈ e₁.1 := (hne e₁).choose_spec
    have hx₂ : (pick e₂ : V) ∈ e₂.1 := (hne e₂).choose_spec
    rw [← Subtype.ext_iff.mp hEq] at hx₂
    exact Set.disjoint_left.mp hdisj hx₁ hx₂
  have hm'_le : m'.ncard ≤ V(H).ncard := by
    have : Finite V(H) := hV.to_subtype
    rw [← Nat.card_coe_set_eq m', ← Nat.card_coe_set_eq V(H)]
    exact Nat.card_le_card_of_injective pick hpick_inj
  have hsub : m ⊆ insert ∅ m' := fun e he ↦
    if he0 : e = ∅ then Or.inl he0 else Or.inr ⟨he, he0⟩
  exact (Set.ncard_le_ncard hsub (hm'fin.insert ∅)).trans
    ((Set.ncard_insert_le ∅ m').trans (Nat.add_le_add_right hm'_le 1))

/-- When `V(H)` is finite and `V(H).ncard + 1 < k`, `matchingCount H k = 0`. -/
theorem matchingCount_eq_zero_of_order_add_one_lt {V : Type u} {H : Hypergraph V}
    (hV : V(H).Finite) {k : ℕ} (hk : V(H).ncard + 1 < k) : matchingCount H k = 0 := by
  classical
  rw [matchingCount_def, ite_eq_left hV]
  refine @Nat.card_of_isEmpty _ ⟨fun ⟨m, hm, hcard⟩ ↦ ?_⟩
  have hle := IsMatching.ncard_le_order_add_one hV hm; omega

/-- When `V(H)` is finite and `H.HasNonemptyEdges`, every nonempty matching `m` of `H` satisfies
`m.ncard ≤ V(H).ncard / minEdgeCard H`. -/
theorem IsMatching.ncard_le_div_minEdgeCard {V : Type u} {H : Hypergraph V} (hV : V(H).Finite)
    (hneE : H.HasNonemptyEdges) {m : Set (Set V)} (hm : H.IsMatching m) (hmne : m.Nonempty) :
    m.ncard ≤ V(H).ncard / minEdgeCard H := by
  classical
  have hk_pos : 0 < minEdgeCard H := by
    obtain ⟨e₀, he₀m⟩ := hmne
    rw [minEdgeCard_def]
    by_contra! hle0
    have hs0 : sInf (Set.ncard '' E(H)) = 0 := Nat.eq_zero_of_le_zero hle0
    rw [Nat.sInf_eq_zero] at hs0
    rcases hs0 with ⟨e, he, he0⟩ | hemp
    · have hefin := H.finite_of_mem_edgeSet hV he
      exact (hneE e he).ne_empty ((Set.ncard_eq_zero hefin).mp he0)
    · exact (Set.ext_iff.mp hemp e₀.ncard).mp ⟨e₀, hm.1 he₀m, rfl⟩
  refine (Nat.le_div_iff_mul_le hk_pos).mpr ?_
  have hmfin : m.Finite := (H.finite_edgeSet_of_finite_vertexSet hV).subset hm.1
  let M₀ := hmfin.toFinset
  let toFs : Set V → Finset V := fun e ↦
    if he : e ∈ E(H) then (hV.subset (H.subset_vertexSet_of_mem_edgeSet he)).toFinset else ∅
  have hdisj : (M₀ : Set (Set V)).PairwiseDisjoint toFs := fun e₁ he₁ e₂ he₂ hne ↦ by
    have he₁m := hmfin.mem_toFinset.mp he₁
    have he₂m := hmfin.mem_toFinset.mp he₂
    refine Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ Set.disjoint_left.mp (hm.2 he₁m he₂m hne)
      (by simpa [toFs, dite_eq_left (hm.1 he₁m)] using hv₁)
      (by simpa [toFs, dite_eq_left (hm.1 he₂m)] using hv₂)
  have hcard_ge : ∀ e ∈ M₀, minEdgeCard H ≤ #(toFs e) := fun e he ↦ by
    have heE : e ∈ E(H) := hm.1 (hmfin.mem_toFinset.mp he)
    have h1 : minEdgeCard H ≤ e.ncard := Nat.sInf_le (Set.mem_image_of_mem Set.ncard heE)
    have h2 : e.ncard = #(toFs e) := by
      simp [toFs, dite_eq_left heE, Set.ncard_eq_toFinset_card e (H.finite_of_mem_edgeSet hV heE)]
    exact h2 ▸ h1
  have hsub_V : M₀.biUnion toFs ⊆ hV.toFinset := fun v hv ↦ by
    obtain ⟨e, he, hv_e⟩ := Finset.mem_biUnion.mp hv
    have heE : e ∈ E(H) := hm.1 (hmfin.mem_toFinset.mp he)
    exact hV.mem_toFinset.mpr (H.mem_vertexSet_of_mem_edgeSet heE
      (by simpa [toFs, dite_eq_left heE] using hv_e))
  calc
    m.ncard * minEdgeCard H = ∑ _ ∈ M₀, minEdgeCard H := by
      rw [Set.ncard_eq_toFinset_card m hmfin, Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ e ∈ M₀, #(toFs e) := Finset.sum_le_sum hcard_ge
    _ = #(M₀.biUnion toFs) := (Finset.card_biUnion hdisj).symm
    _ ≤ #hV.toFinset := Finset.card_le_card hsub_V
    _ = V(H).ncard := (Set.ncard_eq_toFinset_card V(H) hV).symm

/-- Number of $1$-matchings of a finite-vertex hypergraph equals its size $E(H).\mathrm{ncard}$. -/
@[simp]
theorem matchingCount_one {V : Type u} {H : Hypergraph V} (hV : V(H).Finite) :
    matchingCount H 1 = H.size := by
  classical
  rw [matchingCount_def, ite_eq_left hV, Hypergraph.size_def, ← Nat.card_coe_set_eq E(H)]
  refine Nat.card_congr
    { toFun := fun m ↦
        let he := Set.ncard_eq_one.mp m.2.2
        ⟨he.choose, m.2.1.1 (Eq.mp (congrArg (he.choose ∈ ·) he.choose_spec.symm)
          (Set.mem_singleton he.choose))⟩
      invFun := fun e ↦
        ⟨{e.1}, ⟨Set.singleton_subset_iff.mpr e.2, Set.pairwise_singleton _ _⟩,
          Set.ncard_singleton e.1⟩
      left_inv := fun m ↦ Subtype.ext (Set.ncard_eq_one.mp m.2.2).choose_spec.symm
      right_inv := fun e ↦ Subtype.ext <| by
        have h := (Set.ncard_eq_one.mp (Set.ncard_singleton e.1)).choose_spec
        exact (Set.singleton_eq_singleton_iff.mp h).symm }

private lemma mapSet_isMatching {W₁ W₂ : Type u} {G₁ : Hypergraph W₁} {G₂ : Hypergraph W₂}
    (ψ : G₁.Iso G₂) {m : Set (Set W₁)} (hm : G₁.IsMatching m) :
    G₂.IsMatching (Hypergraph.mapSet ψ.toEquiv '' m) ∧
      (Hypergraph.mapSet ψ.toEquiv '' m).ncard = m.ncard := by
  have hinj : Set.InjOn (Hypergraph.mapSet ψ.toEquiv) m := fun e₁ he₁ e₂ he₂ heq ↦ by
    rw [← Hypergraph.mapSet_symm_mapSet ψ.toEquiv (G₁.subset_vertexSet_of_mem_edgeSet (hm.1 he₁)),
      ← Hypergraph.mapSet_symm_mapSet ψ.toEquiv (G₁.subset_vertexSet_of_mem_edgeSet (hm.1 he₂)),
      heq]
  refine ⟨⟨ψ.map_edgeSet ▸ Set.image_mono hm.1, ?_⟩, hinj.ncard_image⟩
  rintro _ ⟨e₁, he₁, rfl⟩ _ ⟨e₂, he₂, rfl⟩ hne
  rw [Set.disjoint_left]
  intro y hy₁ hy₂
  rw [Hypergraph.mem_mapSet_iff] at hy₁ hy₂
  obtain ⟨x₁, hx₁, rfl⟩ := hy₁
  obtain ⟨x₂, hx₂, hx₂eq⟩ := hy₂
  obtain rfl : x₁ = x₂ := ψ.toEquiv.injective (Subtype.ext hx₂eq.symm)
  exact Set.disjoint_left.mp (hm.2 he₁ he₂ fun h ↦ hne (congrArg _ h)) hx₁ hx₂

/-- Isomorphic hypergraphs have equal `matchingCount`. -/
theorem matchingCount_eq_of_iso {V₁ V₂ : Type u} {H₁ : Hypergraph V₁} {H₂ : Hypergraph V₂}
    (φ : H₁.Iso H₂) (k : ℕ) : matchingCount H₁ k = matchingCount H₂ k := by
  classical
  by_cases hV₁ : V(H₁).Finite
  · have hV₂ := (finite_vertexSet_of_iso φ).mp hV₁
    rw [matchingCount_def, matchingCount_def, ite_eq_left hV₁, ite_eq_left hV₂]
    refine Nat.card_congr
      { toFun := fun m ↦ ⟨Hypergraph.mapSet φ.toEquiv '' m.1,
          (mapSet_isMatching φ m.2.1).1, (mapSet_isMatching φ m.2.1).2.trans m.2.2⟩
        invFun := fun n ↦ ⟨Hypergraph.mapSet φ.symm.toEquiv '' n.1,
          (mapSet_isMatching φ.symm n.2.1).1, (mapSet_isMatching φ.symm n.2.1).2.trans n.2.2⟩
        left_inv := fun m ↦ Subtype.ext <| Set.ext fun e ↦ by
          simp only [Set.mem_image]
          refine ⟨fun ⟨_, ⟨e', he', h1⟩, h2⟩ ↦ ?_, fun he ↦ ⟨_, ⟨e, he, rfl⟩,
            Hypergraph.mapSet_symm_mapSet φ.toEquiv
              (H₁.subset_vertexSet_of_mem_edgeSet (m.2.1.1 he))⟩⟩
          have hsub : e' ⊆ V(H₁) := H₁.subset_vertexSet_of_mem_edgeSet (m.2.1.1 he')
          have heq : Hypergraph.mapSet φ.symm.toEquiv (Hypergraph.mapSet φ.toEquiv e') = e' :=
            Hypergraph.mapSet_symm_mapSet φ.toEquiv hsub
          rw [← h2, ← h1]
          rwa [show Hypergraph.mapSet φ.symm.toEquiv (Hypergraph.mapSet φ.toEquiv e') = e' from
            heq]
        right_inv := fun n ↦ Subtype.ext <| Set.ext fun f ↦ by
          simp only [Set.mem_image]
          refine ⟨fun ⟨_, ⟨f', hf', h1⟩, h2⟩ ↦ ?_, fun hf ↦ ⟨_, ⟨f, hf, rfl⟩,
            Hypergraph.mapSet_mapSet_symm φ.toEquiv
              (H₂.subset_vertexSet_of_mem_edgeSet (n.2.1.1 hf))⟩⟩
          have hsub : f' ⊆ V(H₂) := H₂.subset_vertexSet_of_mem_edgeSet (n.2.1.1 hf')
          have heq : Hypergraph.mapSet φ.toEquiv (Hypergraph.mapSet φ.symm.toEquiv f') = f' :=
            Hypergraph.mapSet_mapSet_symm φ.toEquiv hsub
          rw [← h2, ← h1]
          rwa [show Hypergraph.mapSet φ.toEquiv (Hypergraph.mapSet φ.symm.toEquiv f') = f' from
            heq] }
  · have hV₂ : ¬ V(H₂).Finite := mt (finite_vertexSet_of_iso φ).mpr hV₁
    rw [matchingCount_def, matchingCount_def, ite_eq_right hV₁, ite_eq_right hV₂]

/-- Underlying function of the **matching polynomial**
$\mathrm{M}(H; X) = \sum_{k \ge 1} \mu_k(H) X^k \in \mathbb{Z}[X]$ for finite-vertex hypergraphs
(`0` when $V(H)$ is infinite). -/
noncomputable def matchingPolyFun {V : Type u} (H : Hypergraph V) : ℤ[X] :=
  @ite _ V(H).Finite (Classical.propDecidable _)
    (∑ k ∈ Finset.Icc 1 (V(H).ncard + 1), Polynomial.monomial k (matchingCount H k : ℤ)) 0

lemma matchingPolyFun_of_finite {V : Type u} {H : Hypergraph V} (hV : V(H).Finite) :
    matchingPolyFun H =
      ∑ k ∈ Finset.Icc 1 (V(H).ncard + 1), Polynomial.monomial k (matchingCount H k : ℤ) := by
  classical
  rw [matchingPolyFun, ite_eq_left hV]

/-- The **matching polynomial** $\mathrm{M}(H; X)$ bundled as a `HypergraphPolynomial`. -/
noncomputable def matchingPoly : HypergraphPolynomial.{u} where
  evalPoly := matchingPolyFun
  map_iso' := fun {V₁ V₂ H₁ H₂} hV₁ ⟨φ⟩ ↦ by
    have hV₂ := (finite_vertexSet_of_iso φ).mp hV₁
    have hord : V(H₁).ncard = V(H₂).ncard := φ.order_eq
    rw [matchingPolyFun_of_finite hV₁, matchingPolyFun_of_finite hV₂, hord]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [matchingCount_eq_of_iso φ k]

/-- Expansion of `matchingPoly.evalPoly H` on any finite-vertex hypergraph `H`. -/
theorem matchingPoly_evalPoly_of_finite {V : Type u} {H : Hypergraph V} (hV : V(H).Finite) :
    matchingPoly.evalPoly H =
      ∑ k ∈ Finset.Icc 1 (V(H).ncard + 1), Polynomial.monomial k (matchingCount H k : ℤ) :=
  matchingPolyFun_of_finite hV

/-- Coefficient extraction for `matchingPoly.evalPoly H` on any hypergraph `H`. -/
@[simp, grind =]
theorem coeff_matchingPoly {V : Type u} (H : Hypergraph V) (k : ℕ) :
    (matchingPoly.evalPoly H).coeff k = if k = 0 then 0 else (matchingCount H k : ℤ) := by
  classical
  by_cases hV : V(H).Finite
  · rw [matchingPoly_evalPoly_of_finite hV, finsetSum_coeff]
    simp_rw [coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_Icc]
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp
    · rw [ite_eq_right hkpos.ne']
      split_ifs with hk
      · rfl
      · symm; simp [matchingCount_eq_zero_of_order_add_one_lt hV (by omega : V(H).ncard + 1 < k)]
  · change (matchingPolyFun H).coeff k = _
    rw [matchingPolyFun, ite_eq_right hV, coeff_zero, matchingCount_def, ite_eq_right hV,
      Nat.cast_zero, ite_self]

/-- On every finite-vertex hypergraph `H` with nonempty hyperedges, the matching polynomial equals
$\sum_{k=1}^{\lfloor |V(H)| / k_H \rfloor} \mu_k(H) \cdot X^k$ verbatim. -/
theorem matchingPoly_eq_sum_Icc_div_minEdgeCard {V : Type u} {H : Hypergraph V} (hV : V(H).Finite)
    (hneE : H.HasNonemptyEdges) :
    matchingPoly.evalPoly H =
      ∑ k ∈ Finset.Icc 1 (V(H).ncard / minEdgeCard H),
        Polynomial.monomial k (matchingCount H k : ℤ) := by
  ext k
  rw [coeff_matchingPoly, finsetSum_coeff]
  simp_rw [coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_Icc]
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simp
  · rw [ite_eq_right hkpos.ne']
    split_ifs with hk
    · rfl
    · have hzero : matchingCount H k = 0 := by
        classical
        rw [matchingCount_def, ite_eq_left hV]
        refine @Nat.card_of_isEmpty _ ⟨fun ⟨m, hm, hcard⟩ ↦ ?_⟩
        have hmfin : m.Finite := (H.finite_edgeSet_of_finite_vertexSet hV).subset hm.1
        have hle := IsMatching.ncard_le_div_minEdgeCard hV hneE hm
          ((Set.ncard_pos hmfin).mp (by omega))
        omega
      simp [hzero]

end IndependenceAndMatchingPolynomials

/-! ### 3. Literal $2$-Section Adjacency Isomorphism Counterexample (Source Discrepancy, §1.1) -/

section TwoSectionCounterexample

/-- Literal $2$-section adjacency isomorphism predicate from Section 1.1, lines 93–98: existence of
a vertex bijection `h : V(H₁) ≃ V(H₂)` preserving pairwise hyperedge adjacency `Hypergraph.Adj`. -/
def IsTwoSectionIso {V₁ V₂ : Type*} (H₁ : Hypergraph V₁) (H₂ : Hypergraph V₂) : Prop :=
  ∃ h : V(H₁) ≃ V(H₂), ∀ u v : V(H₁), H₁.Adj u.1 v.1 ↔ H₂.Adj (h u).1 (h v).1

/-- Definitional unfolding of `IsTwoSectionIso`. -/
lemma isTwoSectionIso_def {V₁ V₂ : Type*} (H₁ : Hypergraph V₁) (H₂ : Hypergraph V₂) :
    IsTwoSectionIso H₁ H₂ ↔
      ∃ h : V(H₁) ≃ V(H₂), ∀ u v : V(H₁), H₁.Adj u.1 v.1 ↔ H₂.Adj (h u).1 (h v).1 := Iff.rfl

/-- Every genuine hypergraph isomorphism induces a $2$-section adjacency isomorphism. -/
theorem Iso.isTwoSectionIso {V₁ V₂ : Type*} {H₁ : Hypergraph V₁} {H₂ : Hypergraph V₂}
    (φ : H₁.Iso H₂) : IsTwoSectionIso H₁ H₂ := by
  refine ⟨φ.toEquiv, fun u v ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨e, he, hu, hv⟩
    exact ⟨Hypergraph.mapSet φ.toEquiv e, φ.map_edgeSet ▸ Set.mem_image_of_mem _ he,
      (Hypergraph.val_mem_mapSet_iff φ.toEquiv u).mpr hu,
      (Hypergraph.val_mem_mapSet_iff φ.toEquiv v).mpr hv⟩
  · rintro ⟨f, hf, hu, hv⟩
    rw [← φ.map_edgeSet] at hf
    obtain ⟨e, he, rfl⟩ := hf
    exact ⟨e, he, (Hypergraph.val_mem_mapSet_iff φ.toEquiv u).mp hu,
      (Hypergraph.val_mem_mapSet_iff φ.toEquiv v).mp hv⟩

private def edge345FinSix : Finset (Fin 6) := {3, 4, 5}

private lemma card_edge345FinSix : #edge345FinSix = 3 := by decide

private def completeThreeFinSix : TauCeti.UniformHypergraph 3 (Fin 6) :=
  TauCeti.UniformHypergraph.complete 3 (Fin 6)

private def minusOneThreeFinSix : TauCeti.UniformHypergraph 3 (Fin 6) where
  edges := (Finset.univ.powersetCard 3).erase edge345FinSix
  edge_card _ he := (Finset.mem_powersetCard.mp (Finset.mem_of_mem_erase he)).2

private lemma exists_edge_cover_fin_six (u v : Fin 6) :
    ∃ e ∈ minusOneThreeFinSix.edges, u ∈ e ∧ v ∈ e := by
  have hsub3 : 0 < #(({0, 1, 2} : Finset (Fin 6)) \ {u, v}) := by
    have h1 : #(({0, 1, 2} : Finset (Fin 6)) ∩ {u, v}) ≤ #{u, v} :=
      Finset.card_le_card Finset.inter_subset_right
    have h2 : #{u, v} ≤ 2 := Finset.card_insert_le u {v}
    have h3 : #({0, 1, 2} : Finset (Fin 6)) = 3 := by decide
    have h4 := Finset.card_sdiff_add_card_inter ({0, 1, 2} : Finset (Fin 6)) {u, v}
    omega
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hsub3
  obtain ⟨ha012, hauv⟩ := Finset.mem_sdiff.mp ha
  have ha_not345 : a ∉ edge345FinSix := by
    have hmem : ∀ x : Fin 6, x ∈ ({0, 1, 2} : Finset (Fin 6)) → x ∉ edge345FinSix := by decide
    exact hmem a ha012
  by_cases huv : u = v
  · subst huv
    have hsub2 : 0 < #(({0, 1, 2} : Finset (Fin 6)) \ {u, a}) := by
      have h1 : #(({0, 1, 2} : Finset (Fin 6)) ∩ {u, a}) ≤ #{u, a} :=
        Finset.card_le_card Finset.inter_subset_right
      have h2 : #{u, a} ≤ 2 := Finset.card_insert_le u {a}
      have h3 : #({0, 1, 2} : Finset (Fin 6)) = 3 := by decide
      have h4 := Finset.card_sdiff_add_card_inter ({0, 1, 2} : Finset (Fin 6)) {u, a}
      omega
    obtain ⟨b, hb⟩ := Finset.card_pos.mp hsub2
    obtain ⟨_, hbua⟩ := Finset.mem_sdiff.mp hb
    have hau : a ≠ u := fun h ↦ hauv (by simp [h])
    refine ⟨{b, a, u}, Finset.mem_erase.mpr ⟨fun hEq ↦ ha_not345 (hEq ▸ by simp), ?_⟩,
      by simp, by simp⟩
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_insert_of_notMem (by simpa [or_comm] using hbua),
      Finset.card_pair hau]
  · refine ⟨{a, u, v}, Finset.mem_erase.mpr ⟨fun hEq ↦ ha_not345 (hEq ▸ by simp), ?_⟩,
      by simp, by simp⟩
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_insert_of_notMem hauv, Finset.card_pair huv]

/-- **Counterexample to $2$-section isomorphism invariance (Section 1.1, lines 93–98,
`arXiv:1712.07357v1`)**: There exist two $3$-uniform hypergraphs $H_1, H_2$ on `Fin 6` that are
isomorphic in the literal $2$-section adjacency sense (`IsTwoSectionIso`), yet are not isomorphic as
hypergraphs and have distinct chromatic, independence, and matching polynomials. -/
theorem exists_uniform_three_fin_six_twoSectionIso_not_iso_and_polys_ne :
    ∃ H₁ H₂ : TauCeti.UniformHypergraph 3 (Fin 6),
      IsTwoSectionIso H₁.toHypergraph H₂.toHypergraph ∧
      ¬ H₁.IsIso H₂ ∧
      ¬ Nonempty (H₁.toHypergraph.Iso H₂.toHypergraph) ∧
      chromaticPoly.evalUniform H₁ ≠ chromaticPoly.evalUniform H₂ ∧
      independencePoly.evalUniform H₁ ≠ independencePoly.evalUniform H₂ ∧
      matchingPoly.evalUniform H₁ ≠ matchingPoly.evalUniform H₂ := by
  let H₁ := completeThreeFinSix
  let H₂ := minusOneThreeFinSix
  have hsize₁ : H₁.toHypergraph.size = 20 := by
    rw [TauCeti.UniformHypergraph.toHypergraph_size]
    change #(completeThreeFinSix).edges = 20
    rw [completeThreeFinSix, TauCeti.UniformHypergraph.card_edges_complete]
    decide
  have hsize₂ : H₂.toHypergraph.size = 19 := by
    rw [TauCeti.UniformHypergraph.toHypergraph_size]
    have hmem : edge345FinSix ∈ (Finset.univ : Finset (Fin 6)).powersetCard 3 :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, card_edge345FinSix⟩
    change #((Finset.univ : Finset (Fin 6)).powersetCard 3 |>.erase edge345FinSix) = 19
    rw [Finset.card_erase_of_mem hmem, Finset.card_powersetCard, Finset.card_univ]
    decide
  have hadj₁ : ∀ u v : Fin 6, H₁.toHypergraph.Adj u v := fun u v ↦ by
    obtain ⟨e, he, hu, hv⟩ := exists_edge_cover_fin_six u v
    have he₁ : e ∈ H₁.edges := TauCeti.UniformHypergraph.mem_edges_complete.mpr (H₂.edge_card e he)
    exact ⟨(e : Set (Fin 6)), TauCeti.UniformHypergraph.coe_mem_toHypergraph_edgeSet.mpr he₁,
      Finset.mem_coe.mpr hu, Finset.mem_coe.mpr hv⟩
  have hadj₂ : ∀ u v : Fin 6, H₂.toHypergraph.Adj u v := fun u v ↦ by
    obtain ⟨e, he, hu, hv⟩ := exists_edge_cover_fin_six u v
    exact ⟨(e : Set (Fin 6)), TauCeti.UniformHypergraph.coe_mem_toHypergraph_edgeSet.mpr he,
      Finset.mem_coe.mpr hu, Finset.mem_coe.mpr hv⟩
  have htwo : IsTwoSectionIso H₁.toHypergraph H₂.toHypergraph :=
    ⟨(univVertexSetEquiv H₁).trans (univVertexSetEquiv H₂).symm,
      fun u v ↦ iff_of_true (hadj₁ u.1 v.1) (hadj₂ _ _)⟩
  have hnot_iso : ¬ Nonempty (H₁.toHypergraph.Iso H₂.toHypergraph) := fun ⟨φ⟩ ↦ by
    have hsz := φ.size_eq; omega
  have hnot_uiso : ¬ H₁.IsIso H₂ :=
    mt (uniformIsIso_iff_nonempty_toHypergraph_iso H₁ H₂).mp hnot_iso
  have hchrom_ne : chromaticPoly.evalUniform H₁ ≠ chromaticPoly.evalUniform H₂ := by
    intro heq
    have hev := congrArg (Polynomial.eval (3 : ℤ)) heq
    rw [HypergraphPolynomial.evalUniform_def, HypergraphPolynomial.evalUniform_def] at hev
    change (chromaticPoly.evalPoly H₁.toHypergraph).eval ((3 : ℕ) : ℤ) =
      (chromaticPoly.evalPoly H₂.toHypergraph).eval ((3 : ℕ) : ℤ) at hev
    rw [eval_chromaticPoly_natCast (Set.toFinite _) 3,
      eval_chromaticPoly_natCast (Set.toFinite _) 3] at hev
    have hcnt : H₁.toHypergraph.chromaticCount 3 = H₂.toHypergraph.chromaticCount 3 :=
      Int.ofNat.inj hev
    rw [H₁.toHypergraph.chromaticCount_eq_card_isProperColoring H₁.toHypergraph_vertexSet,
      H₂.toHypergraph.chromaticCount_eq_card_isProperColoring H₂.toHypergraph_vertexSet] at hcnt
    have hsub_prop : ∀ c : Fin 6 → Fin 3,
        H₁.toHypergraph.IsProperColoring c → H₂.toHypergraph.IsProperColoring c := by
      intro c hc e he
      rw [TauCeti.UniformHypergraph.toHypergraph_edgeSet] at he
      obtain ⟨f, hf, rfl⟩ := he
      have hf₁ : f ∈ H₁.edges :=
        TauCeti.UniformHypergraph.mem_edges_complete.mpr (H₂.edge_card f hf)
      exact hc (f : Set (Fin 6)) (TauCeti.UniformHypergraph.coe_mem_toHypergraph_edgeSet.mpr hf₁)
    let c₀ : Fin 6 → Fin 3 := fun x ↦ if x ∈ edge345FinSix then 0 else if x = 2 then 2 else 1
    have hc₀_H₂ : H₂.toHypergraph.IsProperColoring c₀ := by
      rw [Hypergraph.isProperColoring_def]
      intro e he
      rw [TauCeti.UniformHypergraph.toHypergraph_edgeSet] at he
      obtain ⟨f, hf, rfl⟩ := he
      have hf_ne : f ≠ edge345FinSix := (Finset.mem_erase.mp hf).1
      have hf_card : #f = 3 := H₂.edge_card f hf
      have hex_out : ∃ u ∈ f, u ∉ edge345FinSix := by
        by_contra! hall
        exact hf_ne (Finset.eq_of_subset_of_card_le hall (by rw [card_edge345FinSix, hf_card]))
      obtain ⟨u, huf, hu_not⟩ := hex_out
      by_cases hex_in : ∃ v ∈ f, v ∈ edge345FinSix
      · obtain ⟨v, hvf, hv_in⟩ := hex_in
        refine ⟨u, Finset.mem_coe.mpr huf, v, Finset.mem_coe.mpr hvf, ?_⟩
        have hcv : c₀ v = 0 := ite_eq_left hv_in
        have hcu : c₀ u ≠ 0 := by
          dsimp [c₀]
          rw [ite_eq_right hu_not]
          split_ifs <;> decide
        exact fun hEq ↦ hcu (hEq.trans hcv)
      · push Not at hex_in
        have hf012 : f = {0, 1, 2} := by
          refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) (by rw [hf_card]; decide)
          have hdec : ∀ y : Fin 6, y ∉ edge345FinSix → y ∈ ({0, 1, 2} : Finset (Fin 6)) := by
            decide
          exact hdec x (hex_in x hx)
        subst hf012
        exact ⟨0, by simp, 2, by simp, by decide⟩
    have hc₀_not_H₁ : ¬ H₁.toHypergraph.IsProperColoring c₀ := by
      rw [Hypergraph.isProperColoring_def]
      intro hc
      have he345 : (edge345FinSix : Set (Fin 6)) ∈ E(H₁.toHypergraph) := by
        rw [TauCeti.UniformHypergraph.coe_mem_toHypergraph_edgeSet]
        exact TauCeti.UniformHypergraph.mem_edges_complete.mpr card_edge345FinSix
      obtain ⟨u, hu, v, hv, hne⟩ := hc (edge345FinSix : Set (Fin 6)) he345
      have hu0 : c₀ u = 0 := ite_eq_left (Finset.mem_coe.mp hu)
      have hv0 : c₀ v = 0 := ite_eq_left (Finset.mem_coe.mp hv)
      exact hne (hu0.trans hv0.symm)
    classical
    simp only [Nat.card_eq_fintype_card] at hcnt
    have hcard1 : Fintype.card {c : Fin 6 → Fin 3 // H₁.toHypergraph.IsProperColoring c} =
        #(Finset.univ.filter H₁.toHypergraph.IsProperColoring) := Fintype.card_subtype _
    have hcard2 : Fintype.card {c : Fin 6 → Fin 3 // H₂.toHypergraph.IsProperColoring c} =
        #(Finset.univ.filter H₂.toHypergraph.IsProperColoring) := Fintype.card_subtype _
    rw [hcard1, hcard2] at hcnt
    have hlt : #(Finset.univ.filter H₁.toHypergraph.IsProperColoring) <
        #(Finset.univ.filter H₂.toHypergraph.IsProperColoring) :=
      Finset.card_lt_card <| Finset.ssubset_iff_subset_ne.mpr
        ⟨fun c hc ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ c,
          hsub_prop c (Finset.mem_filter.mp hc).2⟩,
         fun hEq ↦ hc₀_not_H₁ <| (Finset.mem_filter.mp <| hEq ▸
          Finset.mem_filter.mpr ⟨Finset.mem_univ c₀, hc₀_H₂⟩).2⟩
    omega
  have hind_ne : independencePoly.evalUniform H₁ ≠ independencePoly.evalUniform H₂ := by
    intro heq
    have hc := congrArg (fun p : ℤ[X] ↦ p.coeff 3) heq
    simp only [HypergraphPolynomial.evalUniform_def, coeff_independencePoly] at hc
    have hcnt : indepSetCount H₁.toHypergraph 3 = indepSetCount H₂.toHypergraph 3 :=
      Int.ofNat.inj hc
    have h₁0 : indepSetCount H₁.toHypergraph 3 = 0 := by
      classical
      rw [indepSetCount_def, ite_eq_left (Set.toFinite _)]
      refine @Nat.card_of_isEmpty _ ⟨fun ⟨I, _, hI, hcard⟩ ↦ ?_⟩
      have hIfin : I.Finite := Set.toFinite I
      have heI : (hIfin.toFinset : Set (Fin 6)) ∈ E(H₁.toHypergraph) := by
        rw [TauCeti.UniformHypergraph.coe_mem_toHypergraph_edgeSet]
        exact TauCeti.UniformHypergraph.mem_edges_complete.mpr
          ((Set.ncard_eq_toFinset_card I hIfin).symm.trans hcard)
      exact hI (hIfin.toFinset : Set (Fin 6)) heI (by simp)
    have h₂pos : 0 < indepSetCount H₂.toHypergraph 3 := by
      classical
      rw [indepSetCount_def, ite_eq_left (Set.toFinite _)]
      have : Nonempty {I : Set (Fin 6) //
          I ⊆ V(H₂.toHypergraph) ∧ H₂.toHypergraph.IsStrongIndep I ∧ I.ncard = 3} := by
        refine ⟨⟨(edge345FinSix : Set (Fin 6)), fun x _ ↦
          H₂.toHypergraph_vertexSet.symm ▸ Set.mem_univ x, ?_, ?_⟩⟩
        · rw [Hypergraph.isStrongIndep_iff]
          intro e he hsub
          rw [TauCeti.UniformHypergraph.toHypergraph_edgeSet] at he
          obtain ⟨f, hf, rfl⟩ := he
          exact (Finset.mem_erase.mp hf).1 (Finset.eq_of_subset_of_card_le
            (Finset.coe_subset.mp hsub) (by rw [card_edge345FinSix, H₂.edge_card f hf]))
        · rw [Set.ncard_coe_finset, card_edge345FinSix]
      have : Finite {I : Set (Fin 6) //
          I ⊆ V(H₂.toHypergraph) ∧ H₂.toHypergraph.IsStrongIndep I ∧ I.ncard = 3} :=
        Subtype.finite
      exact Nat.card_pos
    omega
  have hmatch_ne : matchingPoly.evalUniform H₁ ≠ matchingPoly.evalUniform H₂ := by
    intro heq
    have hc := congrArg (fun p : ℤ[X] ↦ p.coeff 1) heq
    simp only [HypergraphPolynomial.evalUniform_def, coeff_matchingPoly, one_ne_zero, ↓reduceIte,
      matchingCount_one (Set.toFinite _), hsize₁, hsize₂] at hc
    omega
  exact ⟨H₁, H₂, htwo, hnot_uiso, hnot_iso, hchrom_ne, hind_ne, hmatch_ne⟩

end TwoSectionCounterexample

end Papers.arxiv_1712_07357
