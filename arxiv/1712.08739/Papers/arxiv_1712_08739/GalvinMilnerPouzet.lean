module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean Goubault-Larrecq, Maurice Pouzet, "A
   few characterizations of topological spaces with no infinite discrete subspace",
   arXiv:1712.08739v6, https://arxiv.org/abs/1712.08739. Original paper copyright (c) 2017 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Order.Closure
public import Mathlib.Topology.Irreducible
public import «Papers».arxiv_1712_08739.ClosureSystems
public import «Papers».arxiv_1712_08739.MainTheorem

import Mathlib.Data.Fintype.Card

/-!
# Galvin–Milner–Pouzet Decompositions and Topological Specialization (Sec. 3.3)

This module formalizes Section 3.3 (`\label{sec:related-result}`, *A related result on general
closure systems*) of Goubault-Larrecq and Pouzet (`arXiv:1712.08739v6`):

1. **Proper ideals of powersets & Condition `(*)` of Theorem 4 (`IsProperPowersetIdeal`,
   `IsGMPDecomposition`, `HasGMPDecomposition`)**: A closure system `(E, φ)` admits a
   Galvin–Milner–Pouzet decomposition when there are finitely many pairwise disjoint subsets `A i`
   (`i : Fin n`) and proper ideals `N i` of `Set (A i)` such that `X ⊆ ⋃ i, A i` generates
   `(E, φ)` iff `A i ∩ X ∉ N i` for all `i`. Remark 5 (`\label{rem:thgmp}`) is proved as
   `IsGMPDecomposition.isGenerating_iUnion`.
2. **Separation reduction (Remark 6, `\label{rem:theorgmp}`, eq. (1) `\label{equ:key}`)**: Every
   decomposition can be refined (`exists_isSeparatedGMPDecomposition_of_isGMPDecomposition`) to a
   separated one (`IsSeparatedGMPDecomposition`) satisfying
   `Disjoint (A i) (φ (⋃ j ∈ Finset.univ.erase i, A j))`.
3. **Proposition 7 (`\label{prop:topo}`) via Claim 8 (`\label{claim1}`) and Claim 9
   (`\label{claim2}`)**: For a topological closure operator, `E` is a finite union of irreducible
   closed subsets iff `(E, Topology.closureOperator E)` admits a Galvin–Milner–Pouzet
   decomposition (`univ_finite_union_irreducible_iff_hasGMPDecomposition`).
4. **Topological equivalence with Theorem 1**: Combining Proposition 7 across closed subspaces
   with Theorem 1 (`noInfiniteDiscrete_iff_everyClosedFiniteUnionIrreducible`) yields
   `forall_isClosed_finite_union_irreducible_iff_forall_isClosed_hasGMPDecomposition`,
   `forall_isClosed_hasGMPDecomposition_implies_no_infinite_discrete`,
   `everyClosedFiniteUnionIrreducible_iff_forall_isClosed_hasGMPDecomposition`, and
   `noInfiniteDiscrete_iff_forall_isClosed_hasGMPDecomposition`.
-/

namespace Papers.arxiv_1712_08739

public section

open Set Topology TopologicalSpace

section Definitions

/-- A subset `N` of `Set α` (ordered by inclusion) is a *proper ideal* of the powerset of `α` if
it is non-empty (`∅ ∈ N`), downward closed, closed under binary unions (up-directed), and does
not contain `Set.univ`. -/
def IsProperPowersetIdeal {α : Type*} (N : Set (Set α)) : Prop :=
  (∅ : Set α) ∈ N ∧
  (∀ {S T : Set α}, T ∈ N → S ⊆ T → S ∈ N) ∧
  (∀ {S T : Set α}, S ∈ N → T ∈ N → S ∪ T ∈ N) ∧
  (Set.univ : Set α) ∉ N

/-- Unfolding lemma for `IsProperPowersetIdeal`. -/
theorem isProperPowersetIdeal_def {α : Type*} (N : Set (Set α)) :
    IsProperPowersetIdeal N ↔
      (∅ : Set α) ∈ N ∧
      (∀ {S T : Set α}, T ∈ N → S ⊆ T → S ∈ N) ∧
      (∀ {S T : Set α}, S ∈ N → T ∈ N → S ∪ T ∈ N) ∧
      (Set.univ : Set α) ∉ N :=
  Iff.rfl

theorem IsProperPowersetIdeal.empty_mem {α : Type*} {N : Set (Set α)}
    (hN : IsProperPowersetIdeal N) : (∅ : Set α) ∈ N :=
  hN.1

theorem IsProperPowersetIdeal.subset_mem {α : Type*} {N : Set (Set α)}
    (hN : IsProperPowersetIdeal N) {S T : Set α} (hT : T ∈ N) (hST : S ⊆ T) : S ∈ N :=
  hN.2.1 hT hST

theorem IsProperPowersetIdeal.union_mem {α : Type*} {N : Set (Set α)}
    (hN : IsProperPowersetIdeal N) {S T : Set α} (hS : S ∈ N) (hT : T ∈ N) : S ∪ T ∈ N :=
  hN.2.2.1 hS hT

theorem IsProperPowersetIdeal.univ_notMem {α : Type*} {N : Set (Set α)}
    (hN : IsProperPowersetIdeal N) : (Set.univ : Set α) ∉ N :=
  hN.2.2.2

theorem IsProperPowersetIdeal.nonempty {α : Type*} {N : Set (Set α)}
    (hN : IsProperPowersetIdeal N) : Nonempty α := by
  by_contra hemp
  rw [not_nonempty_iff] at hemp
  have huniv : (Set.univ : Set α) = ∅ := Set.eq_empty_of_isEmpty _
  exact hN.univ_notMem (huniv ▸ hN.empty_mem)

/-- Condition `(*)` of Theorem 4 (`\label{thm:galvin-milner-pouzet}`): `(A, N)` is a
Galvin–Milner–Pouzet decomposition of `(E, φ)` if the sets `A i` (`i : Fin n`) are pairwise
disjoint, each `N i` is a proper ideal of `Set (A i)`, and for every `X ⊆ ⋃ i, A i`, `X` is
generating in `(E, φ)` iff `A i ∩ X ∉ N i` for every `i : Fin n`. -/
def IsGMPDecomposition {E : Type*} (φ : ClosureOperator (Set E)) {n : ℕ}
    (A : Fin n → Set E) (N : ∀ i : Fin n, Set (Set (A i))) : Prop :=
  Pairwise (Function.onFun Disjoint A) ∧
  (∀ i : Fin n, IsProperPowersetIdeal (N i)) ∧
  ∀ X : Set E, X ⊆ (⋃ i : Fin n, A i) →
    (IsGenerating φ X ↔ ∀ i : Fin n, ((Subtype.val : A i → E) ⁻¹' X) ∉ N i)

/-- Unfolding lemma for `IsGMPDecomposition`. -/
theorem isGMPDecomposition_def {E : Type*} (φ : ClosureOperator (Set E)) {n : ℕ}
    (A : Fin n → Set E) (N : ∀ i : Fin n, Set (Set (A i))) :
    IsGMPDecomposition φ A N ↔
      Pairwise (Function.onFun Disjoint A) ∧
      (∀ i : Fin n, IsProperPowersetIdeal (N i)) ∧
      ∀ X : Set E, X ⊆ (⋃ i : Fin n, A i) →
        (IsGenerating φ X ↔ ∀ i : Fin n, ((Subtype.val : A i → E) ⁻¹' X) ∉ N i) :=
  Iff.rfl

/-- Existence of a finite Galvin–Milner–Pouzet decomposition for `(E, φ)`. -/
def HasGMPDecomposition {E : Type*} (φ : ClosureOperator (Set E)) : Prop :=
  ∃ (n : ℕ) (A : Fin n → Set E) (N : ∀ i : Fin n, Set (Set (A i))), IsGMPDecomposition φ A N

/-- Unfolding lemma for `HasGMPDecomposition`. -/
theorem hasGMPDecomposition_def {E : Type*} (φ : ClosureOperator (Set E)) :
    HasGMPDecomposition φ ↔
      ∃ (n : ℕ) (A : Fin n → Set E) (N : ∀ i : Fin n, Set (Set (A i))), IsGMPDecomposition φ A N :=
  Iff.rfl

/-- Remark 5 (`\label{rem:thgmp}`): in any Galvin–Milner–Pouzet decomposition, the union
`⋃ i, A i` generates `(E, φ)`. -/
theorem IsGMPDecomposition.isGenerating_iUnion {E : Type*} {φ : ClosureOperator (Set E)} {n : ℕ}
    {A : Fin n → Set E} {N : ∀ i : Fin n, Set (Set (A i))}
    (hGMP : IsGMPDecomposition φ A N) :
    IsGenerating φ (⋃ i : Fin n, A i) := by
  refine (hGMP.2.2 (⋃ i : Fin n, A i) Subset.rfl).mpr fun i hmem ↦ ?_
  have huniv : ((Subtype.val : A i → E) ⁻¹' (⋃ j : Fin n, A j)) = Set.univ := by
    ext ⟨x, hx⟩
    exact iff_of_true (mem_iUnion.mpr ⟨i, hx⟩) trivial
  exact (hGMP.2.1 i).univ_notMem (huniv ▸ hmem)

/-- A Galvin–Milner–Pouzet decomposition is *separated* (Remark 6, `\label{rem:theorgmp}`,
eq. (1) `\label{equ:key}`) if `Disjoint (A i) (φ (⋃ j ∈ Finset.univ.erase i, A j))` for each
`i`. -/
def IsSeparatedGMPDecomposition {E : Type*} (φ : ClosureOperator (Set E)) {n : ℕ}
    (A : Fin n → Set E) (N : ∀ i : Fin n, Set (Set (A i))) : Prop :=
  IsGMPDecomposition φ A N ∧
  ∀ i : Fin n, Disjoint (A i) (φ (⋃ j ∈ Finset.univ.erase i, A j))

/-- Unfolding lemma for `IsSeparatedGMPDecomposition`. -/
theorem isSeparatedGMPDecomposition_def {E : Type*} (φ : ClosureOperator (Set E)) {n : ℕ}
    (A : Fin n → Set E) (N : ∀ i : Fin n, Set (Set (A i))) :
    IsSeparatedGMPDecomposition φ A N ↔
      IsGMPDecomposition φ A N ∧
      ∀ i : Fin n, Disjoint (A i) (φ (⋃ j ∈ Finset.univ.erase i, A j)) :=
  Iff.rfl

end Definitions

section SeparationRemark

private theorem closure_biUnion_finset_top {E : Type*} [TopologicalSpace E] {ι : Type*}
    (s : Finset ι) (f : ι → Set E) :
    closure (⋃ i ∈ s, f i) = ⋃ i ∈ s, closure (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.mem_insert, iUnion_iUnion_eq_or_left]
    rw [closure_union, ih]

/-- Remark 6 (`\label{rem:theorgmp}`): any Galvin–Milner–Pouzet decomposition `(A, N)` can be
refined to a separated decomposition `(A', N')` by setting
`A' i := A i \ φ (⋃ j ∈ Finset.univ.erase i, A j)` and
`N' i := { S : Set (A' i) | ((Subtype.val : A i → E) ⁻¹' ((Subtype.val : A' i → E) '' S)) ∈ N i }`.
-/
theorem exists_isSeparatedGMPDecomposition_of_isGMPDecomposition
    {E : Type*} {φ : ClosureOperator (Set E)} {n : ℕ}
    {A : Fin n → Set E} {N : ∀ i : Fin n, Set (Set (A i))}
    (hGMP : IsGMPDecomposition φ A N) :
    ∃ (A' : Fin n → Set E) (N' : ∀ i : Fin n, Set (Set (A' i))),
      IsSeparatedGMPDecomposition φ A' N' := by
  classical
  let A' : Fin n → Set E := fun i ↦ A i \ φ (⋃ j ∈ Finset.univ.erase i, A j)
  let N' : ∀ i : Fin n, Set (Set (A' i)) := fun i ↦
    { S : Set (A' i) | ((Subtype.val : A i → E) ⁻¹' ((Subtype.val : A' i → E) '' S)) ∈ N i }
  have hA'_sub : ∀ i : Fin n, A' i ⊆ A i := fun _ ↦ sdiff_subset
  have hdisj' : Pairwise (Function.onFun Disjoint A') := fun i j hij ↦
    (hGMP.1 hij).mono (hA'_sub i) (hA'_sub j)
  have hideal' : ∀ i : Fin n, IsProperPowersetIdeal (N' i) := by
    intro i
    refine ⟨?_, ?_, ?_, ?_⟩
    · change ((Subtype.val : A i → E) ⁻¹' ((Subtype.val : A' i → E) '' ∅)) ∈ N i
      simp only [image_empty, preimage_empty]
      exact (hGMP.2.1 i).empty_mem
    · intro S T hT hST
      exact (hGMP.2.1 i).subset_mem hT (preimage_mono (image_mono hST))
    · intro S T hS hT
      change ((Subtype.val : A i → E) ⁻¹' ((Subtype.val : A' i → E) '' (S ∪ T))) ∈ N i
      rw [image_union, preimage_union]
      exact (hGMP.2.1 i).union_mem hS hT
    · intro huniv
      have huniv' : ((Subtype.val : A i → E) ⁻¹' (A' i)) ∈ N i := by
        change ((Subtype.val : A i → E) ⁻¹' ((Subtype.val : A' i → E) '' Set.univ)) ∈ N i at huniv
        rwa [image_univ, Subtype.range_val] at huniv
      let X : Set E := A' i ∪ ⋃ j ∈ Finset.univ.erase i, A j
      have hX_sub : X ⊆ ⋃ k : Fin n, A k := by
        intro x hx
        rcases hx with hxA' | hxU
        · exact mem_iUnion.mpr ⟨i, hA'_sub i hxA'⟩
        · simp only [mem_iUnion, Finset.mem_erase, Finset.mem_univ, and_true, exists_prop] at hxU
          obtain ⟨j, _, hxAj⟩ := hxU
          exact mem_iUnion.mpr ⟨j, hxAj⟩
      have hAi_sub : A i ⊆ φ X := by
        intro x hxAi
        by_cases hxφ : x ∈ φ (⋃ j ∈ Finset.univ.erase i, A j)
        · exact φ.monotone subset_union_right hxφ
        · exact φ.le_closure X (Or.inl ⟨hxAi, hxφ⟩)
      have hU_sub : (⋃ k : Fin n, A k) ⊆ φ X := by
        intro x hx
        obtain ⟨k, hxAk⟩ := mem_iUnion.mp hx
        by_cases hki : k = i
        · subst hki
          exact hAi_sub hxAk
        · have hmem : x ∈ ⋃ j ∈ Finset.univ.erase i, A j :=
            mem_iUnion₂.mpr ⟨k, Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩, hxAk⟩
          exact φ.le_closure X (Or.inr hmem)
      have hgenX : IsGenerating φ X := by
        rw [isGenerating_def]
        apply Subset.antisymm (subset_univ _)
        have hgenU : φ (⋃ k : Fin n, A k) = Set.univ :=
          (isGenerating_def φ _).mp hGMP.isGenerating_iUnion
        rw [← hgenU]
        have hmono := φ.monotone hU_sub
        rwa [φ.idempotent] at hmono
      have hnotN : ((Subtype.val : A i → E) ⁻¹' X) ∉ N i :=
        ((hGMP.2.2 X hX_sub).mp hgenX) i
      have hpre_eq : ((Subtype.val : A i → E) ⁻¹' X) = ((Subtype.val : A i → E) ⁻¹' (A' i)) := by
        ext ⟨x, hxAi⟩
        simp only [X, mem_preimage, mem_union, mem_iUnion, Finset.mem_erase, Finset.mem_univ,
          and_true, exists_prop]
        refine ⟨fun h ↦ h.resolve_right ?_, Or.inl⟩
        rintro ⟨j, hji, hxAj⟩
        exact disjoint_left.mp (hGMP.1 hji.symm) hxAi hxAj
      rw [hpre_eq] at hnotN
      exact hnotN huniv'
  have hcond' : ∀ X : Set E, X ⊆ (⋃ i : Fin n, A' i) →
      (IsGenerating φ X ↔ ∀ i : Fin n, ((Subtype.val : A' i → E) ⁻¹' X) ∉ N' i) := by
    intro X hX'
    have hX : X ⊆ ⋃ i : Fin n, A i := hX'.trans (iUnion_mono hA'_sub)
    rw [hGMP.2.2 X hX]
    refine forall_congr' fun i ↦ not_iff_not.mpr ?_
    have hAiX_sub : A i ∩ X ⊆ A' i := by
      rintro x ⟨hxAi, hxX⟩
      obtain ⟨j, hxA'j⟩ := mem_iUnion.mp (hX' hxX)
      have hji : j = i := by
        by_contra hne
        exact disjoint_left.mp (hGMP.1 hne) (hA'_sub j hxA'j) hxAi
      subst hji
      exact hxA'j
    have hpre_eq :
        ((Subtype.val : A i → E) ⁻¹'
          ((Subtype.val : A' i → E) '' ((Subtype.val : A' i → E) ⁻¹' X))) =
          ((Subtype.val : A i → E) ⁻¹' X) := by
      ext ⟨x, hxAi⟩
      simp only [mem_preimage, mem_image, Subtype.exists, exists_and_right, exists_eq_right]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun hxX ↦ ⟨hAiX_sub ⟨hxAi, hxX⟩, hxX⟩⟩
    change ((Subtype.val : A i → E) ⁻¹' X) ∈ N i ↔
      ((Subtype.val : A i → E) ⁻¹'
        ((Subtype.val : A' i → E) '' ((Subtype.val : A' i → E) ⁻¹' X))) ∈ N i
    rw [hpre_eq]
  refine ⟨A', N', ⟨hdisj', hideal', hcond'⟩, fun i ↦ ?_⟩
  have hsub : (⋃ j ∈ Finset.univ.erase i, A' j) ⊆ ⋃ j ∈ Finset.univ.erase i, A j :=
    iUnion₂_mono fun j _ ↦ hA'_sub j
  exact disjoint_sdiff_left.mono_right (φ.monotone hsub)

end SeparationRemark

section Claims8And9

/-- Claim 8 (`\label{claim1}`, first part): in a separated Galvin–Milner–Pouzet decomposition
of a topological closure system `(E, φ)`, a subset `Y ⊆ A i` belongs to the ideal `N i` iff
`A i` is not contained in `φ Y`. -/
theorem IsSeparatedGMPDecomposition.mem_ideal_iff
    {E : Type*} {φ : ClosureOperator (Set E)} (hφ : IsTopologicalClosure φ)
    {n : ℕ} {A : Fin n → Set E} {N : ∀ i : Fin n, Set (Set (A i))}
    (hsep : IsSeparatedGMPDecomposition φ A N) (i : Fin n) {Y : Set E} (hY : Y ⊆ A i) :
    ((Subtype.val : A i → E) ⁻¹' Y) ∈ N i ↔ ¬ (A i ⊆ φ Y) := by
  rcases hsep with ⟨hGMP, hdisjφ⟩
  let X : Set E := Y ∪ ⋃ j ∈ Finset.univ.erase i, A j
  have hX_sub : X ⊆ ⋃ k : Fin n, A k := by
    intro x hx
    rcases hx with hxY | hxU
    · exact mem_iUnion.mpr ⟨i, hY hxY⟩
    · simp only [mem_iUnion, Finset.mem_erase, Finset.mem_univ, and_true, exists_prop] at hxU
      obtain ⟨j, _, hxAj⟩ := hxU
      exact mem_iUnion.mpr ⟨j, hxAj⟩
  have hpre_X : ((Subtype.val : A i → E) ⁻¹' X) = ((Subtype.val : A i → E) ⁻¹' Y) := by
    ext ⟨x, hxAi⟩
    simp only [X, mem_preimage, mem_union, mem_iUnion, Finset.mem_erase, Finset.mem_univ,
      and_true, exists_prop]
    refine ⟨fun h ↦ h.resolve_right ?_, Or.inl⟩
    rintro ⟨j, hji, hxAj⟩
    exact disjoint_left.mp (hGMP.1 hji.symm) hxAi hxAj
  constructor
  · intro hYN hAi_sub
    have hnot_gen : ¬ IsGenerating φ X := by
      intro hgen
      exact ((hGMP.2.2 X hX_sub).mp hgen i) (hpre_X ▸ hYN)
    apply hnot_gen
    rw [isGenerating_def]
    apply Subset.antisymm (subset_univ _)
    have hU_sub : (⋃ k : Fin n, A k) ⊆ φ X := by
      intro x hx
      obtain ⟨k, hxAk⟩ := mem_iUnion.mp hx
      by_cases hki : k = i
      · subst hki
        exact φ.monotone subset_union_left (hAi_sub hxAk)
      · have hmem : x ∈ ⋃ j ∈ Finset.univ.erase i, A j :=
          mem_iUnion₂.mpr ⟨k, Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩, hxAk⟩
        exact φ.le_closure X (Or.inr hmem)
    have hgenU : φ (⋃ k : Fin n, A k) = Set.univ :=
      (isGenerating_def φ _).mp hGMP.isGenerating_iUnion
    rw [← hgenU]
    have hmono := φ.monotone hU_sub
    rwa [φ.idempotent] at hmono
  · intro hnot_sub
    obtain ⟨x, hxAi, hx_not_φY⟩ := not_subset.mp hnot_sub
    have hx_not_φU : x ∉ φ (⋃ j ∈ Finset.univ.erase i, A j) :=
      disjoint_left.mp (hdisjφ i) hxAi
    have hx_not_φX : x ∉ φ X := by
      dsimp only [X]
      rw [hφ.union]
      rintro (h1 | h2)
      · exact hx_not_φY h1
      · exact hx_not_φU h2
    have hnot_gen : ¬ IsGenerating φ X := by
      intro hgen
      rw [isGenerating_def] at hgen
      exact hx_not_φX (hgen ▸ trivial)
    have hex_j : ∃ j : Fin n, ((Subtype.val : A j → E) ⁻¹' X) ∈ N j := by
      by_contra! hall
      exact hnot_gen ((hGMP.2.2 X hX_sub).mpr hall)
    obtain ⟨j, hjN⟩ := hex_j
    have hji : j = i := by
      by_contra hne
      have huniv : ((Subtype.val : A j → E) ⁻¹' X) = Set.univ := by
        ext ⟨y, hyAj⟩
        refine iff_of_true (Or.inr ?_) trivial
        exact mem_iUnion₂.mpr ⟨j, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩, hyAj⟩
      rw [huniv] at hjN
      exact (hGMP.2.1 j).univ_notMem hjN
    subst hji
    rwa [← hpre_X]

/-- Claim 8 (`\label{claim1}`, second part): in a separated Galvin–Milner–Pouzet decomposition
of a topological space `E`, each closure `closure (A i)` is irreducible. -/
theorem IsSeparatedGMPDecomposition.isIrreducible_closure
    {E : Type*} [TopologicalSpace E] {n : ℕ}
    {A : Fin n → Set E} {N : ∀ i : Fin n, Set (Set (A i))}
    (hsep : IsSeparatedGMPDecomposition (Topology.closureOperator E) A N) (i : Fin n) :
    IsIrreducible (closure (A i)) := by
  have hφtop : IsTopologicalClosure (Topology.closureOperator E) :=
    isTopologicalClosure_topology_closureOperator
  have hne_Ai : (A i).Nonempty := nonempty_subtype.mp (hsep.1.2.1 i).nonempty
  refine ⟨hne_Ai.closure, ?_⟩
  rw [isPreirreducible_iff_isClosed_union_isClosed]
  intro C₁ C₂ hC₁ hC₂ hsub
  by_contra! hnot
  rcases hnot with ⟨hnot₁, hnot₂⟩
  have hY₁_mem : ((Subtype.val : A i → E) ⁻¹' (C₁ ∩ A i)) ∈ N i := by
    refine (hsep.mem_ideal_iff hφtop i inter_subset_right).mpr fun hAi_sub ↦ hnot₁ ?_
    have hcl : closure (C₁ ∩ A i) ⊆ C₁ := hC₁.closure_subset_iff.mpr inter_subset_left
    exact hC₁.closure_subset_iff.mpr (hAi_sub.trans hcl)
  have hY₂_mem : ((Subtype.val : A i → E) ⁻¹' (C₂ ∩ A i)) ∈ N i := by
    refine (hsep.mem_ideal_iff hφtop i inter_subset_right).mpr fun hAi_sub ↦ hnot₂ ?_
    have hcl : closure (C₂ ∩ A i) ⊆ C₂ := hC₂.closure_subset_iff.mpr inter_subset_left
    exact hC₂.closure_subset_iff.mpr (hAi_sub.trans hcl)
  have hunion_mem :
      ((Subtype.val : A i → E) ⁻¹' (C₁ ∩ A i)) ∪ ((Subtype.val : A i → E) ⁻¹' (C₂ ∩ A i)) ∈ N i :=
    (hsep.1.2.1 i).union_mem hY₁_mem hY₂_mem
  have huniv_eq :
      ((Subtype.val : A i → E) ⁻¹' (C₁ ∩ A i)) ∪ ((Subtype.val : A i → E) ⁻¹' (C₂ ∩ A i)) =
        Set.univ := by
    ext ⟨x, hxAi⟩
    simp only [mem_union, mem_preimage, mem_inter_iff, mem_univ, iff_true]
    rcases hsub (subset_closure hxAi) with hx₁ | hx₂
    · exact Or.inl ⟨hx₁, hxAi⟩
    · exact Or.inr ⟨hx₂, hxAi⟩
  rw [huniv_eq] at hunion_mem
  exact (hsep.1.2.1 i).univ_notMem hunion_mem

private theorem isIrreducible_subset_iUnion_fin {E : Type*} [TopologicalSpace E] {n : ℕ}
    {I : Set E} (hI : IsIrreducible I) {F : Fin n → Set E} (hF : ∀ j, IsClosed (F j))
    (hsub : I ⊆ ⋃ j : Fin n, F j) :
    ∃ j : Fin n, I ⊆ F j := by
  classical
  rw [isIrreducible_iff_sUnion_isClosed] at hI
  let t : Finset (Set E) := Finset.univ.image F
  have ht_cl : ∀ z ∈ t, IsClosed z := by
    intro z hz
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz
    exact hF j
  have hI_t : I ⊆ ⋃₀ (↑t : Set (Set E)) := by
    intro x hxI
    obtain ⟨j, hxFj⟩ := mem_iUnion.mp (hsub hxI)
    exact mem_sUnion.mpr ⟨F j, Finset.mem_coe.mpr (Finset.mem_image_of_mem F (Finset.mem_univ j)),
      hxFj⟩
  obtain ⟨z, hzt, hIz⟩ := hI t ht_cl hI_t
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hzt
  exact ⟨j, hIz⟩

private theorem exists_smaller_cover_of_subset_erase {E : Type*} [TopologicalSpace E]
    (n : ℕ) (X : Fin n → Set E) (hX_ir : ∀ i, IsClosed (X i) ∧ IsIrreducible (X i))
    (hX_univ : (Set.univ : Set E) = ⋃ i, X i) (i : Fin n)
    (hsub : X i ⊆ ⋃ j ∈ Finset.univ.erase i, X j) :
    ∃ (k : ℕ) (_ : k < n) (X' : Fin k → Set E),
      (∀ r, IsClosed (X' r) ∧ IsIrreducible (X' r)) ∧ (Set.univ : Set E) = ⋃ r, X' r := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ k =>
    refine ⟨k, Nat.lt_succ_self k, fun r ↦ X (i.succAbove r),
      fun r ↦ hX_ir (i.succAbove r), ?_⟩
    apply Subset.antisymm _ (subset_univ _)
    intro x _
    have hxU : x ∈ ⋃ j : Fin (k + 1), X j := hX_univ ▸ trivial
    obtain ⟨j, hxXj⟩ := mem_iUnion.mp hxU
    by_cases hji : j = i
    · subst hji
      have hx_erase := hsub hxXj
      simp only [mem_iUnion, Finset.mem_erase, Finset.mem_univ, and_true, exists_prop] at hx_erase
      obtain ⟨j', hj'i, hxXj'⟩ := hx_erase
      obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hj'i
      exact mem_iUnion.mpr ⟨r, hxXj'⟩
    · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hji
      exact mem_iUnion.mpr ⟨r, hxXj⟩

/-- Claim 9 (`\label{claim2}`): if `E` is a finite union of irreducible closed subsets, taking a
cover `(X i)_{i : Fin n}` of minimum cardinality `n` and setting
`A i := X i \ ⋃ j ∈ Finset.univ.erase i, X j` and
`N i := { S : Set (A i) | closure ((Subtype.val : A i → E) '' S) ≠ X i }` produces a
Galvin–Milner–Pouzet decomposition of `(E, Topology.closureOperator E)`. -/
theorem exists_gmpDecomposition_of_univ_finite_union_irreducible
    {E : Type*} [TopologicalSpace E]
    (hcov : ∃ (m : ℕ) (X : Fin m → Set E),
      (∀ i, IsClosed (X i) ∧ IsIrreducible (X i)) ∧ (Set.univ : Set E) = ⋃ i, X i) :
    HasGMPDecomposition (Topology.closureOperator E) := by
  classical
  obtain ⟨m, X, hX_ir, hX_univ⟩ := hcov
  induction m using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hmin : ∀ i : Fin n, ¬ (X i ⊆ ⋃ j ∈ Finset.univ.erase i, X j)
    · have hnot_sub_pair : ∀ {i j : Fin n}, j ≠ i → ¬ (X i ⊆ X j) := by
        intro i j hji hsub
        apply hmin i
        intro x hxXi
        exact mem_iUnion₂.mpr ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩, hsub hxXi⟩
      let A : Fin n → Set E := fun i ↦ X i \ ⋃ j ∈ Finset.univ.erase i, X j
      let N : ∀ i : Fin n, Set (Set (A i)) := fun i ↦
        { S : Set (A i) | closure ((Subtype.val : A i → E) '' S) ≠ X i }
      have hA_sub : ∀ i : Fin n, A i ⊆ X i := fun _ ↦ sdiff_subset
      have hcl_sub : ∀ (i : Fin n) (S : Set (A i)),
          closure ((Subtype.val : A i → E) '' S) ⊆ X i := by
        intro i S
        refine (hX_ir i).1.closure_subset_iff.mpr ?_
        exact (Subtype.coe_image_subset (A i) S).trans (hA_sub i)
      have hdisj : Pairwise (Function.onFun Disjoint A) := by
        intro i j hij
        change Disjoint (A i) (A j)
        rw [disjoint_left]
        intro x hxAi hxAj
        apply hxAi.2
        exact mem_iUnion₂.mpr ⟨j, Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩, hA_sub j hxAj⟩
      have hideal : ∀ i : Fin n, IsProperPowersetIdeal (N i) := by
        intro i
        refine ⟨?_, ?_, ?_, ?_⟩
        · change closure ((Subtype.val : A i → E) '' ∅) ≠ X i
          simp only [image_empty, closure_empty]
          exact fun heq ↦ (hX_ir i).2.nonempty.ne_empty heq.symm
        · intro S T hT hST hclS
          apply hT
          apply Subset.antisymm (hcl_sub i T)
          rw [← hclS]
          exact closure_mono (image_mono hST)
        · intro S T hS hT hclST
          have hunion :
              X i ⊆ closure ((Subtype.val : A i → E) '' S) ∪
                closure ((Subtype.val : A i → E) '' T) := by
            rw [← closure_union, ← image_union, hclST]
          have hpre :=
            (isPreirreducible_iff_isClosed_union_isClosed.mp (hX_ir i).2.isPreirreducible)
              (closure ((Subtype.val : A i → E) '' S)) (closure ((Subtype.val : A i → E) '' T))
              isClosed_closure isClosed_closure hunion
          rcases hpre with h1 | h2
          · exact hS (Subset.antisymm (hcl_sub i S) h1)
          · exact hT (Subset.antisymm (hcl_sub i T) h2)
        · intro huniv
          have hclA : closure (A i) ≠ X i := by
            change closure ((Subtype.val : A i → E) '' Set.univ) ≠ X i at huniv
            rwa [image_univ, Subtype.range_val] at huniv
          apply hclA
          apply Subset.antisymm ((hX_ir i).1.closure_subset_iff.mpr (hA_sub i))
          have hXi_sub : X i ⊆ closure (A i) ∪ (⋃ j ∈ Finset.univ.erase i, X j) := by
            intro x hxXi
            by_cases hxU : x ∈ ⋃ j ∈ Finset.univ.erase i, X j
            · exact Or.inr hxU
            · exact Or.inl (subset_closure ⟨hxXi, hxU⟩)
          have hU_closed : IsClosed (⋃ j ∈ Finset.univ.erase i, X j) :=
            (Finset.univ.erase i).finite_toSet.isClosed_biUnion fun j _ ↦ (hX_ir j).1
          rcases (isPreirreducible_iff_isClosed_union_isClosed.mp (hX_ir i).2.isPreirreducible)
            (closure (A i)) (⋃ j ∈ Finset.univ.erase i, X j)
            isClosed_closure hU_closed hXi_sub with h1 | h2
          · exact h1
          · exact False.elim (hmin i h2)
      refine ⟨n, A, N, hdisj, hideal, fun Y hY ↦ ?_⟩
      have hY_eq : Y = ⋃ i : Fin n, (A i ∩ Y) := by
        ext x
        simp only [mem_iUnion, mem_inter_iff]
        refine ⟨fun hxY ↦ ?_, fun ⟨_, _, hxY⟩ ↦ hxY⟩
        obtain ⟨i, hxAi⟩ := mem_iUnion.mp (hY hxY)
        exact ⟨i, hxAi, hxY⟩
      have hclY : closure Y = ⋃ i : Fin n, closure (A i ∩ Y) := by
        have h1 : closure Y = closure (⋃ i ∈ (Finset.univ : Finset (Fin n)), (A i ∩ Y)) := by
          congr 1
          simpa only [Finset.mem_univ, iUnion_true] using hY_eq
        rw [h1, closure_biUnion_finset_top]
        simp only [Finset.mem_univ, iUnion_true]
      have hmemN_iff : ∀ i : Fin n,
          (((Subtype.val : A i → E) ⁻¹' Y) ∉ N i) ↔ closure (A i ∩ Y) = X i := by
        intro i
        simp only [N, mem_ofPred_eq, Classical.not_not]
        have himg : (Subtype.val : A i → E) '' ((Subtype.val : A i → E) ⁻¹' Y) = A i ∩ Y := by
          rw [Subtype.image_preimage_coe]
        rw [himg]
      constructor
      · intro hgen i
        rw [isGenerating_def, Topology.closureOperator_apply, hclY] at hgen
        rw [hmemN_iff i]
        have hXi_sub : X i ⊆ ⋃ j : Fin n, closure (A j ∩ Y) := by
          rw [hgen]
          exact subset_univ _
        obtain ⟨j, hXi_cl⟩ := isIrreducible_subset_iUnion_fin (hX_ir i).2
          (fun _ ↦ isClosed_closure) hXi_sub
        have hcl_j : closure (A j ∩ Y) ⊆ X j :=
          (hX_ir j).1.closure_subset_iff.mpr (inter_subset_left.trans (hA_sub j))
        have hji : j = i := by
          by_contra hne
          exact hnot_sub_pair hne (hXi_cl.trans hcl_j)
        subst hji
        exact Subset.antisymm hcl_j hXi_cl
      · intro hall
        rw [isGenerating_def, Topology.closureOperator_apply, hclY, hX_univ]
        refine iUnion_congr fun i ↦ (hmemN_iff i).mp (hall i)
    · push Not at hmin
      obtain ⟨i, hsub⟩ := hmin
      obtain ⟨k, hkn, X', hX'ir, hX'univ⟩ :=
        exists_smaller_cover_of_subset_erase n X hX_ir hX_univ i hsub
      exact ih k hkn X' hX'ir hX'univ

end Claims8And9

section Proposition7AndMainConsequences

/-- Proposition 7 (`\label{prop:topo}`, Section 3.3): a topological space `E` is a finite union
of irreducible closed subsets if and only if `(E, Topology.closureOperator E)` admits a
Galvin–Milner–Pouzet decomposition. -/
theorem univ_finite_union_irreducible_iff_hasGMPDecomposition
    (E : Type*) [TopologicalSpace E] :
    (∃ (m : ℕ) (X : Fin m → Set E),
      (∀ i, IsClosed (X i) ∧ IsIrreducible (X i)) ∧ (Set.univ : Set E) = ⋃ i, X i) ↔
      HasGMPDecomposition (Topology.closureOperator E) := by
  constructor
  · exact exists_gmpDecomposition_of_univ_finite_union_irreducible
  · rintro ⟨n, A, N, hGMP⟩
    obtain ⟨A', N', hsep⟩ := exists_isSeparatedGMPDecomposition_of_isGMPDecomposition hGMP
    refine ⟨n, fun i ↦ closure (A' i),
      fun i ↦ ⟨isClosed_closure, hsep.isIrreducible_closure i⟩, ?_⟩
    have hgen : closure (⋃ i : Fin n, A' i) = Set.univ := by
      simpa [isGenerating_def, Topology.closureOperator_apply] using hsep.1.isGenerating_iUnion
    have hfin : (⋃ i : Fin n, A' i) = ⋃ i ∈ (Finset.univ : Finset (Fin n)), A' i := by
      simp only [Finset.mem_univ, iUnion_true]
    rw [← hgen, hfin, closure_biUnion_finset_top]
    simp only [Finset.mem_univ, iUnion_true]

private theorem finset_cover_iff_univ_fin_union_irreducible
    (E : Type*) [TopologicalSpace E] :
    (∀ C : Set E, IsClosed C →
      ∃ s : Finset (Set E), (∀ I ∈ s, IsClosed I ∧ IsIrreducible I) ∧ C = ⋃ I ∈ s, I) ↔
      ∀ C : Set E, IsClosed C →
        ∃ (m : ℕ) (X : Fin m → Set C),
          (∀ i, IsClosed (X i) ∧ IsIrreducible (X i)) ∧ (Set.univ : Set C) = ⋃ i, X i := by
  classical
  constructor
  · intro h C hC
    obtain ⟨s, hs_ir, hs_eq⟩ := h C hC
    let e := s.equivFin
    let f : Fin s.card → Set E := fun i ↦ (e.symm i).1
    have hf_mem : ∀ i : Fin s.card, f i ∈ s := fun i ↦ (e.symm i).2
    have hf_sub : ∀ i : Fin s.card, f i ⊆ C := by
      intro i
      rw [hs_eq]
      exact subset_iUnion₂ (s := fun I _ ↦ I) (f i) (hf_mem i)
    refine ⟨s.card, fun i ↦ (Subtype.val : C → E) ⁻¹' f i, fun i ↦ ?_, ?_⟩
    · refine ⟨(hs_ir (f i) (hf_mem i)).1.preimage continuous_subtype_val, ?_⟩
      refine ⟨?_, ?_⟩
      · obtain ⟨x, hxf⟩ := (hs_ir (f i) (hf_mem i)).2.nonempty
        exact ⟨⟨x, hf_sub i hxf⟩, hxf⟩
      · rw [isPreirreducible_iff_isClosed_union_isClosed]
        intro Z₁ Z₂ hZ₁ hZ₂ hsubZ
        have hD₁ : IsClosed ((Subtype.val : C → E) '' Z₁) :=
          (IsClosedEmbedding.subtypeVal hC).isClosed_iff_image_isClosed.mp hZ₁
        have hD₂ : IsClosed ((Subtype.val : C → E) '' Z₂) :=
          (IsClosedEmbedding.subtypeVal hC).isClosed_iff_image_isClosed.mp hZ₂
        have hf_sub_D : f i ⊆ ((Subtype.val : C → E) '' Z₁) ∪ ((Subtype.val : C → E) '' Z₂) := by
          intro x hxf
          have hmem : (⟨x, hf_sub i hxf⟩ : C) ∈ (Subtype.val : C → E) ⁻¹' f i := hxf
          rcases hsubZ hmem with hx₁ | hx₂
          · exact Or.inl ⟨⟨x, hf_sub i hxf⟩, hx₁, rfl⟩
          · exact Or.inr ⟨⟨x, hf_sub i hxf⟩, hx₂, rfl⟩
        rcases (isPreirreducible_iff_isClosed_union_isClosed.mp
          (hs_ir (f i) (hf_mem i)).2.isPreirreducible)
          ((Subtype.val : C → E) '' Z₁) ((Subtype.val : C → E) '' Z₂)
          hD₁ hD₂ hf_sub_D with h1 | h2
        · left
          rintro ⟨x, hxC⟩ hxf
          obtain ⟨y, hy₁, hyx⟩ := h1 hxf
          have : y = ⟨x, hxC⟩ := Subtype.ext hyx
          exact this ▸ hy₁
        · right
          rintro ⟨x, hxC⟩ hxf
          obtain ⟨y, hy₂, hyx⟩ := h2 hxf
          have : y = ⟨x, hxC⟩ := Subtype.ext hyx
          exact this ▸ hy₂
    · ext ⟨x, hxC⟩
      simp only [mem_univ, mem_iUnion, mem_preimage, true_iff]
      rw [hs_eq] at hxC
      obtain ⟨I, hIs, hxI⟩ := mem_iUnion₂.mp hxC
      refine ⟨e ⟨I, hIs⟩, ?_⟩
      dsimp only [f]
      rw [e.symm_apply_apply]
      exact hxI
  · intro h C hC
    obtain ⟨m, X, hX_ir, hX_univ⟩ := h C hC
    let s : Finset (Set E) := Finset.univ.image (fun i : Fin m ↦ (Subtype.val : C → E) '' X i)
    refine ⟨s, ?_, ?_⟩
    · intro I hIs
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hIs
      refine ⟨(IsClosedEmbedding.subtypeVal hC).isClosed_iff_image_isClosed.mp (hX_ir i).1, ?_⟩
      exact (hX_ir i).2.image Subtype.val continuous_subtype_val.continuousOn
    · apply Subset.antisymm
      · intro x hxC
        have hxU : (⟨x, hxC⟩ : C) ∈ ⋃ i : Fin m, X i := hX_univ ▸ trivial
        obtain ⟨i, hxi⟩ := mem_iUnion.mp hxU
        exact mem_iUnion₂.mpr ⟨(Subtype.val : C → E) '' X i,
          Finset.mem_image_of_mem _ (Finset.mem_univ i), mem_image_of_mem Subtype.val hxi⟩
      · intro x hx
        obtain ⟨I, hIs, hxI⟩ := mem_iUnion₂.mp hx
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hIs
        obtain ⟨y, _, rfl⟩ := hxI
        exact y.2

/-- Every closed subset of `E` is a finite union of irreducible closed subsets if and only if
every closed subspace `C` of `E` admits a Galvin–Milner–Pouzet decomposition
(Proposition 7, `\label{prop:topo}`). -/
theorem forall_isClosed_finite_union_irreducible_iff_forall_isClosed_hasGMPDecomposition
    (E : Type*) [TopologicalSpace E] :
    (∀ C : Set E, IsClosed C →
      ∃ s : Finset (Set E), (∀ I ∈ s, IsClosed I ∧ IsIrreducible I) ∧ C = ⋃ I ∈ s, I) ↔
      ∀ C : Set E, IsClosed C → HasGMPDecomposition (Topology.closureOperator C) := by
  rw [finset_cover_iff_univ_fin_union_irreducible]
  refine forall₂_congr fun C _ ↦ ?_
  exact univ_finite_union_irreducible_iff_hasGMPDecomposition C

/-- Deduction of `(i)` (`∀ X, IsDiscrete X → X.Finite`) from Galvin–Milner–Pouzet decompositions
on closed subspaces via Proposition 7 (`\label{prop:topo}`) and Theorem 1 (`(ii) → (i)`). -/
theorem forall_isClosed_hasGMPDecomposition_implies_no_infinite_discrete
    {E : Type*} [TopologicalSpace E]
    (hgmp : ∀ C : Set E, IsClosed C → HasGMPDecomposition (Topology.closureOperator C))
    (X : Set E) (hX : IsDiscrete X) :
    X.Finite := by
  classical
  have hXind : IsIndependent (Topology.closureOperator E) X :=
    isIndependent_topology_closureOperator_iff.mpr hX
  rw [isIndependent_def] at hXind
  obtain ⟨s, hs_ir, hclX⟩ :=
    (forall_isClosed_finite_union_irreducible_iff_forall_isClosed_hasGMPDecomposition E).mpr
      hgmp (closure X) isClosed_closure
  have hI_eq_cl : ∀ x ∈ X, ∀ I ∈ s, x ∈ I → I = closure ({x} : Set E) := by
    intro x hxX I hIs hxI
    have hI_closed : IsClosed I := (hs_ir I hIs).1
    have hI_irred : IsIrreducible I := (hs_ir I hIs).2
    have hx_not_cl : x ∉ closure (X \ {x}) := hXind x hxX
    have hX_split : X = {x} ∪ (X \ {x}) := by
      ext y
      simp only [mem_union, mem_singleton_iff, mem_sdiff]
      by_cases hyx : y = x
      · subst hyx
        simp [hxX]
      · simp [hyx]
    have hI_sub : I ⊆ closure ({x} : Set E) ∪ closure (X \ {x}) := by
      calc
        I ⊆ closure X := by
          rw [hclX]
          exact subset_iUnion₂ (s := fun J _ ↦ J) I hIs
        _ = closure ({x} ∪ (X \ {x})) := by rw [← hX_split]
        _ = closure ({x} : Set E) ∪ closure (X \ {x}) := @closure_union E _ _ _
    have hI_sub_clx : I ⊆ closure ({x} : Set E) := by
      by_contra hnot_sub
      have hprop1 : closure ({x} : Set E) ∩ I ⊂ I := by
        refine ssubset_of_subset_of_ne inter_subset_right fun heq ↦ hnot_sub fun y hyI ↦ ?_
        have : y ∈ closure ({x} : Set E) ∩ I := heq.symm ▸ hyI
        exact this.1
      have hprop2 : closure (X \ {x}) ∩ I ⊂ I := by
        refine ssubset_of_subset_of_ne inter_subset_right fun heq ↦ hx_not_cl ?_
        have : x ∈ closure (X \ {x}) ∩ I := heq.symm ▸ hxI
        exact this.1
      have hI_sub_union : I ⊆ (closure ({x} : Set E) ∩ I) ∪ (closure (X \ {x}) ∩ I) := by
        intro y hyI
        rcases hI_sub hyI with hy1 | hy2
        · exact Or.inl ⟨hy1, hyI⟩
        · exact Or.inr ⟨hy2, hyI⟩
      rcases (isPreirreducible_iff_isClosed_union_isClosed.mp hI_irred.isPreirreducible)
        (closure ({x} : Set E) ∩ I) (closure (X \ {x}) ∩ I)
        (isClosed_closure.inter hI_closed) (isClosed_closure.inter hI_closed)
        hI_sub_union with h1 | h2
      · exact not_ssubset_of_subset h1 hprop1
      · exact not_ssubset_of_subset h2 hprop2
    exact Subset.antisymm hI_sub_clx
      (hI_closed.closure_subset_iff.mpr (singleton_subset_iff.mpr hxI))
  have hex_I : ∀ x : X, ∃ I : s, x.1 ∈ (I : Set E) := by
    rintro ⟨x, hxX⟩
    have hxcl : x ∈ closure X := subset_closure hxX
    rw [hclX, mem_iUnion₂] at hxcl
    obtain ⟨I, hIs, hxI⟩ := hxcl
    exact ⟨⟨I, hIs⟩, hxI⟩
  choose f hf using hex_I
  have hf_inj : Function.Injective f := by
    intro x y hxy
    have hcl_eq : closure ({x.1} : Set E) = closure ({y.1} : Set E) := by
      have h1 := hI_eq_cl x.1 x.2 (f x).1 (f x).2 (hf x)
      have h2 := hI_eq_cl y.1 y.2 (f y).1 (f y).2 (hf y)
      rw [← h1, hxy, h2]
    apply Subtype.ext
    by_contra hne
    have hx_in : x.1 ∈ closure ({y.1} : Set E) := by
      rw [← hcl_eq]
      exact subset_closure (mem_singleton x.1)
    have hsub : ({y.1} : Set E) ⊆ X \ {x.1} := by
      rw [singleton_subset_iff]
      exact ⟨y.2, Ne.symm hne⟩
    exact hXind x.1 x.2 (closure_mono hsub hx_in)
  let _ : Finite X := Finite.of_injective f hf_inj
  exact Set.toFinite X

/-- Topological equivalence of Condition `(ii)` (`EveryClosedFiniteUnionIrreducible E`) with
Galvin–Milner–Pouzet decompositions on closed subspaces via Proposition 7 (`\label{prop:topo}`).
-/
theorem everyClosedFiniteUnionIrreducible_iff_forall_isClosed_hasGMPDecomposition
    (E : Type*) [TopologicalSpace E] :
    EveryClosedFiniteUnionIrreducible E ↔
      ∀ C : Set E, IsClosed C → HasGMPDecomposition (Topology.closureOperator C) :=
  (everyClosedFiniteUnionIrreducible_def E).trans
    (forall_isClosed_finite_union_irreducible_iff_forall_isClosed_hasGMPDecomposition E)

/-- Topological specialization of Theorem 4 (`\label{thm:galvin-milner-pouzet}`) combined with
Theorem 1 (`\label{theorem-main}`, `(i) ↔ (ii)`): `E` has no infinite discrete subspace if and
only if every closed subspace `C` of `E` admits a Galvin–Milner–Pouzet decomposition. -/
theorem noInfiniteDiscrete_iff_forall_isClosed_hasGMPDecomposition
    (E : Type*) [TopologicalSpace E] :
    NoInfiniteDiscrete E ↔
      ∀ C : Set E, IsClosed C → HasGMPDecomposition (Topology.closureOperator C) :=
  (noInfiniteDiscrete_iff_everyClosedFiniteUnionIrreducible E).trans
    (everyClosedFiniteUnionIrreducible_iff_forall_isClosed_hasGMPDecomposition E)

end Proposition7AndMainConsequences

end
end Papers.arxiv_1712_08739
