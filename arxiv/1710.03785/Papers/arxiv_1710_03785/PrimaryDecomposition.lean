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

public import PaperLib.RingTheory.MvPolynomial.WeightedEdgeIdeal
public import PaperLib.RingTheory.MvPolynomial.PurePowerIrred
public import PaperLib.RingTheory.Ideal.PrimaryDecomposition
public import Papers.arxiv_1710_03785.VertexCovers
public import Papers.arxiv_1710_03785.Unicycles

import Mathlib.Data.Fintype.Powerset

/-!
# Edge Ideals of Weighted Oriented Graphs and Their Primary Decomposition

Formalizes Section 3 of Pitones, Reyes, and Toledo, *Monomial ideals of weighted oriented graphs*
(`arXiv:1710.03785v1`): sources/sinks and source-weight normalization; irreducible cover ideals
$I_C$; characterization of minimal irreducible monomial ideals containing $I(D)$ via strong vertex
covers; unique irredundant irreducible and minimal primary decomposition of $I(D)$; associated
primes and the unicycle-partition criterion for $(V) \in \mathrm{Ass}(I(D))$; and worked examples.

## Source correspondence (`main.tex`, Section 3, lines 221–406)

- Def. 3.1 (`\label{I(D)}`): `MvPolynomial.weightedEdgeIdeal`.
- Def. 3.2 & Rem. 3.3 (`\label{rem3.3}`): `isSource_iff_neighborhood_eq_outNeighborhood`,
  `isSink_iff_neighborhood_eq_inNeighborhood`, `sourceNormalizedWeight`,
  `isSourceNormalized_sourceNormalizedWeight`, `isPosWeight_sourceNormalizedWeight`,
  `weightedEdgeIdeal_sourceNormalizedWeight`.
- Def. 3.4 & Lem. 3.5 (`\label{rem01}`): `coverIdealExponent`, `coverIrredIdeal`,
  `coverIrredIdeal_eq_span`, `radical_coverIrredIdeal`, `isPPrimary_coverIrredIdeal`,
  `coverIrredIdeal_injective`, `weightedEdgeIdeal_le_coverIrredIdeal`.
- Def. 3.6 & Lems. 3.7–3.9 (`\label{lemma1}`–`\label{lemma3}`): `IsMinimalIrredMonomialIdeal`,
  `isVertexCover_of_weightedEdgeIdeal_le_purePowerIdeal`,
  `exists_inNeighbor_exp_ne_one_of_isMinimalIrred`, `exp_eq_weight_of_isMinimalIrred`.
- Thms. 3.10–3.11 (`\label{thm-irredDecom}`, `\label{decomposition}`):
  `isMinimalIrredMonomialIdeal_weightedEdgeIdeal_iff`, `strongCoverIdeals`,
  `weightedEdgeIdeal_irredundant_irred_decomp`.
- Rem. 3.12 (`\label{ass-primes}`) & line-404 remark:
  `isMinimalPrimaryDecomposition_weightedEdgeIdeal`, `associatedPrimes_weightedEdgeIdeal_eq`,
  `coordVarIdeal_mem_associatedPrimes_weightedEdgeIdeal_iff`,
  `idealOfVars_mem_associatedPrimes_weightedEdgeIdeal_iff`,
  `idealOfVars_mem_associatedPrimes_weightedEdgeIdeal_iff_exists_partition`.
- Exs. 3.13–3.14 (`\label{example1}`, `\label{example2}`): `example1Digraph`, `example1Weights`,
  `example1_weightedEdgeIdeal`, `example1_strongVertexCovers`, `example1_strongCoverIdeals_decomp`,
  `example1_idealOfVars_mem_associatedPrimes`, `example2Digraph`, `example2Weights`,
  `example2_weightedEdgeIdeal`, `example2_strongVertexCovers`, `example2_strongCoverIdeals_decomp`,
  `example2_embedded_prime`.
-/

public section

namespace Papers.arxiv_1710_03785

open Finset MvPolynomial

/-! ### Sources, Sinks, and Source-Weight Normalization -/

section SourcesAndNormalization
variable {V : Type*}

/-- On an oriented digraph, `x` is a source iff its neighborhood equals its out-neighborhood. -/
theorem isSource_iff_neighborhood_eq_outNeighborhood {D : Digraph V} (hD : D.IsOriented) (x : V) :
    D.IsSource x ↔ neighborhood D x = D.outNeighborSet x := by
  rw [Digraph.isSource_iff, Set.ext_iff]
  refine ⟨fun h y ↦ ?_, fun h y hyx ↦ hD hyx ?_⟩
  · simp only [mem_neighborhood_iff, Digraph.outNeighborSet_def, Set.mem_ofPred_eq]
    exact ⟨fun hy ↦ hy.resolve_right (h y), Or.inl⟩
  · have hmem : y ∈ D.outNeighborSet x := (h y).mp (mem_neighborhood_iff.mpr (.inr hyx))
    simpa [Digraph.outNeighborSet_def] using hmem

/-- On an oriented digraph, `y` is a sink iff its neighborhood equals its in-neighborhood. -/
theorem isSink_iff_neighborhood_eq_inNeighborhood {D : Digraph V} (hD : D.IsOriented) (y : V) :
    D.IsSink y ↔ neighborhood D y = D.inNeighborSet y := by
  rw [Digraph.isSink_iff, Set.ext_iff]
  refine ⟨fun h x ↦ ?_, fun h x hyx ↦ hD hyx ?_⟩
  · simp only [mem_neighborhood_iff, Digraph.inNeighborSet_def, Set.mem_ofPred_eq]
    exact ⟨fun hx ↦ hx.resolve_left (h x), Or.inr⟩
  · have hmem : x ∈ D.inNeighborSet y := (h x).mp (mem_neighborhood_iff.mpr (.inl hyx))
    simpa [Digraph.inNeighborSet_def] using hmem

/-- Weight function obtained from `w` by resetting the weight of every source of `D` to `1`. -/
noncomputable def sourceNormalizedWeight (D : Digraph V) (w : V → ℕ) (x : V) : ℕ :=
  @ite _ (D.IsSource x) (Classical.propDecidable _) 1 (w x)

/-- Definitional unfolding of `sourceNormalizedWeight`. -/
lemma sourceNormalizedWeight_def (D : Digraph V) (w : V → ℕ) : sourceNormalizedWeight D w =
    fun x ↦ @ite _ (D.IsSource x) (Classical.propDecidable _) 1 (w x) := by rfl

/-- At a source vertex `x`, `sourceNormalizedWeight D w x = 1`. -/
@[simp] theorem sourceNormalizedWeight_of_isSource {D : Digraph V} {w : V → ℕ} {x : V}
    (hx : D.IsSource x) : sourceNormalizedWeight D w x = 1 := by
  rw [sourceNormalizedWeight_def]; simp [hx]

/-- At a non-source vertex `x`, `sourceNormalizedWeight D w x = w x`. -/
@[simp] theorem sourceNormalizedWeight_of_not_isSource {D : Digraph V} {w : V → ℕ} {x : V}
    (hx : ¬ D.IsSource x) : sourceNormalizedWeight D w x = w x := by
  rw [sourceNormalizedWeight_def]; simp [hx]

/-- `sourceNormalizedWeight D w` is source-normalized on `D`. -/
theorem isSourceNormalized_sourceNormalizedWeight (D : Digraph V) (w : V → ℕ) :
    IsSourceNormalized D (sourceNormalizedWeight D w) :=
  isSourceNormalized_iff.mpr fun _ hx ↦ sourceNormalizedWeight_of_isSource hx

/-- Source normalization preserves positivity of vertex weights. -/
theorem isPosWeight_sourceNormalizedWeight (D : Digraph V) {w : V → ℕ} (hw : IsPosWeight w) :
    IsPosWeight (sourceNormalizedWeight D w) := by
  rw [isPosWeight_iff]; intro x; by_cases hx : D.IsSource x
  · rw [sourceNormalizedWeight_of_isSource hx]
  · rw [sourceNormalizedWeight_of_not_isSource hx]; exact isPosWeight_iff.mp hw x

/-- Resetting source weights to `1` does not change the weighted edge ideal of `D`. -/
theorem weightedEdgeIdeal_sourceNormalizedWeight (R : Type*) [CommSemiring R]
    (D : Digraph V) (w : V → ℕ) :
    weightedEdgeIdeal R D (sourceNormalizedWeight D w) = weightedEdgeIdeal R D w :=
  weightedEdgeIdeal_congr_weight R D fun _ hv ↦ sourceNormalizedWeight_of_not_isSource hv

end SourcesAndNormalization

/-! ### Irreducible Ideals Associated to Vertex Covers -/

section CoverIrredIdeals
variable {V : Type*}

/-- Exponent vector of $I_C$: `1` on $L_1(C)$, `w x` on $L_2(C) \cup L_3(C)$, `0` outside $C$. -/
noncomputable def coverIdealExponent [Finite V] (D : Digraph V) (w : V → ℕ)
    (C : Set V) : V →₀ ℕ :=
  Finsupp.ofSupportFinite (fun x ↦ @ite _ (x ∈ coverL1 D C) (Classical.propDecidable _) 1
    (@ite _ (x ∈ C) (Classical.propDecidable _) (w x) 0)) (Set.toFinite _)

/-- Definitional unfolding of `coverIdealExponent`. -/
lemma coverIdealExponent_def [Finite V] (D : Digraph V) (w : V → ℕ) (C : Set V) :
    coverIdealExponent D w C = Finsupp.ofSupportFinite
      (fun x ↦ @ite _ (x ∈ coverL1 D C) (Classical.propDecidable _) 1
        (@ite _ (x ∈ C) (Classical.propDecidable _) (w x) 0)) (Set.toFinite _) := by rfl

/-- Pointwise evaluation formula for `coverIdealExponent`. -/
theorem coverIdealExponent_apply [Finite V] (D : Digraph V) (w : V → ℕ) (C : Set V) (x : V) :
    coverIdealExponent D w C x = @ite _ (x ∈ coverL1 D C) (Classical.propDecidable _) 1
      (@ite _ (x ∈ C) (Classical.propDecidable _) (w x) 0) := by rfl

/-- On $L_1(C)$, `coverIdealExponent D w C` takes the value `1`. -/
@[simp] theorem coverIdealExponent_apply_of_mem_coverL1 [Finite V] {D : Digraph V} {w : V → ℕ}
    {C : Set V} {x : V} (hx : x ∈ coverL1 D C) : coverIdealExponent D w C x = 1 := by
  rw [coverIdealExponent_apply]; simp [hx]

/-- On $L_2(C) \cup L_3(C)$, `coverIdealExponent D w C` takes the value `w x`. -/
@[simp] theorem coverIdealExponent_apply_of_mem_coverL2_union_coverL3 [Finite V] {D : Digraph V}
    {w : V → ℕ} {C : Set V} {x : V} (hx : x ∈ coverL2 D C ∪ coverL3 D C) :
    coverIdealExponent D w C x = w x := by
  have hx' : x ∈ C \ coverL1 D C := by rwa [diff_coverL1_eq_coverL2_union_coverL3]
  rw [coverIdealExponent_apply]; simp [hx'.1, hx'.2]

/-- Outside `C`, `coverIdealExponent D w C` vanishes. -/
@[simp] theorem coverIdealExponent_apply_of_notMem [Finite V] {D : Digraph V} {w : V → ℕ}
    {C : Set V} {x : V} (hx : x ∉ C) : coverIdealExponent D w C x = 0 := by
  have h1 : x ∉ coverL1 D C := fun h ↦ hx (coverL1_subset D C h)
  rw [coverIdealExponent_apply]; simp [hx, h1]

/-- Under positive weights, the support of `coverIdealExponent D w C` is exactly `C`. -/
theorem mem_support_coverIdealExponent_iff [Finite V] {D : Digraph V} {w : V → ℕ}
    (hw : IsPosWeight w) {C : Set V} {x : V} :
    x ∈ (coverIdealExponent D w C).support ↔ x ∈ C := by
  rw [Finsupp.mem_support_iff]
  by_cases h1 : x ∈ coverL1 D C
  · simp [coverIdealExponent_apply_of_mem_coverL1 h1, coverL1_subset D C h1]
  · by_cases hx : x ∈ C
    · have h23 : x ∈ coverL2 D C ∪ coverL3 D C :=
        diff_coverL1_eq_coverL2_union_coverL3 D C ▸ ⟨hx, h1⟩
      have hpos : w x ≠ 0 := Nat.one_le_iff_ne_zero.mp (isPosWeight_iff.mp hw x)
      simp [coverIdealExponent_apply_of_mem_coverL2_union_coverL3 h23, hx, hpos]
    · simp [coverIdealExponent_apply_of_notMem hx, hx]

/-- Under positive weights, the support of `coverIdealExponent D w C` coerces to `C`. -/
theorem coe_support_coverIdealExponent [Finite V] {D : Digraph V} {w : V → ℕ}
    (hw : IsPosWeight w) (C : Set V) : ((coverIdealExponent D w C).support : Set V) = C :=
  Set.ext fun _ ↦ mem_support_coverIdealExponent_iff hw

/-- Under positive weights, `coverIdealExponent D w C x ≤ w x` for every vertex `x`. -/
theorem coverIdealExponent_le_weight [Finite V] {D : Digraph V} {w : V → ℕ}
    (hw : IsPosWeight w) (C : Set V) (x : V) : coverIdealExponent D w C x ≤ w x := by
  by_cases h1 : x ∈ coverL1 D C
  · rw [coverIdealExponent_apply_of_mem_coverL1 h1]; exact isPosWeight_iff.mp hw x
  · by_cases hx : x ∈ C
    · rw [coverIdealExponent_apply_of_mem_coverL2_union_coverL3
        (diff_coverL1_eq_coverL2_union_coverL3 D C ▸ ⟨hx, h1⟩)]
    · rw [coverIdealExponent_apply_of_notMem hx]; exact Nat.zero_le _

/-- The irreducible monomial ideal $I_C$ associated to a vertex subset $C \subseteq V$. -/
noncomputable def coverIrredIdeal (R : Type*) [CommSemiring R] [Finite V]
    (D : Digraph V) (w : V → ℕ) (C : Set V) : Ideal (MvPolynomial V R) :=
  purePowerIdeal R (coverIdealExponent D w C)

/-- Definitional unfolding of `coverIrredIdeal`. -/
lemma coverIrredIdeal_def (R : Type*) [CommSemiring R] [Finite V] (D : Digraph V) (w : V → ℕ)
    (C : Set V) : coverIrredIdeal R D w C = purePowerIdeal R (coverIdealExponent D w C) := by rfl

/-- Generator characterization $I_C = (L_1(C) \cup \{x^{w(x)} \mid x \in L_2(C) \cup L_3(C)\})$. -/
theorem coverIrredIdeal_eq_span (R : Type*) [CommSemiring R] [Finite V]
    {D : Digraph V} {w : V → ℕ} (hw : IsPosWeight w) (C : Set V) :
    coverIrredIdeal R D w C =
      Ideal.span (X '' coverL1 D C ∪ (fun x ↦ X x ^ w x) '' (coverL2 D C ∪ coverL3 D C)) := by
  rw [coverIrredIdeal_def, purePowerIdeal_def, coe_support_coverIdealExponent hw C]
  congr 1; ext p; simp only [Set.mem_image, Set.mem_union]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hxC, rfl⟩; by_cases h1 : x ∈ coverL1 D C
    · exact .inl ⟨x, h1, by rw [coverIdealExponent_apply_of_mem_coverL1 h1, pow_one]⟩
    · have h23 : x ∈ coverL2 D C ∪ coverL3 D C :=
        diff_coverL1_eq_coverL2_union_coverL3 D C ▸ ⟨hxC, h1⟩
      exact .inr ⟨x, h23, by rw [coverIdealExponent_apply_of_mem_coverL2_union_coverL3 h23]⟩
  · rintro (⟨x, h1, rfl⟩ | ⟨x, h23, rfl⟩)
    · exact ⟨x, coverL1_subset D C h1, by rw [coverIdealExponent_apply_of_mem_coverL1 h1, pow_one]⟩
    · exact ⟨x, h23.elim (fun h ↦ coverL2_subset D C h) (fun h ↦ coverL3_subset D C h),
        by rw [coverIdealExponent_apply_of_mem_coverL2_union_coverL3 h23]⟩

/-- Every `coverIrredIdeal R D w C` is a monomial ideal. -/
theorem isMonomialIdeal_coverIrredIdeal (R : Type*) [CommSemiring R] [Finite V]
    (D : Digraph V) (w : V → ℕ) (C : Set V) : IsMonomialIdeal (coverIrredIdeal R D w C) :=
  isMonomialIdeal_purePowerIdeal R (coverIdealExponent D w C)

/-- Over an integral domain `R`, every `coverIrredIdeal R D w C` is meet-irreducible. -/
theorem infIrred_coverIrredIdeal (R : Type*) [CommRing R] [IsDomain R] [Finite V]
    (D : Digraph V) (w : V → ℕ) (C : Set V) : InfIrred (coverIrredIdeal R D w C) :=
  infIrred_purePowerIdeal (coverIdealExponent D w C)

/-- Over a reduced ring `R` and positive weights, the radical of `coverIrredIdeal` is
`coordVarIdeal R C`. -/
theorem radical_coverIrredIdeal (R : Type*) [CommRing R] [IsReduced R] [Finite V]
    {D : Digraph V} {w : V → ℕ} (hw : IsPosWeight w) (C : Set V) :
    (coverIrredIdeal R D w C).radical = coordVarIdeal R C := by
  rw [coverIrredIdeal_def, radical_purePowerIdeal, coe_support_coverIdealExponent hw C]

/-- Over an integral domain `R` and positive weights, `coverIrredIdeal R D w C` is
`(coordVarIdeal R C)`-primary. -/
theorem isPPrimary_coverIrredIdeal (R : Type*) [CommRing R] [IsDomain R] [Finite V]
    {D : Digraph V} {w : V → ℕ} (hw : IsPosWeight w) (C : Set V) :
    (coverIrredIdeal R D w C).IsPPrimary (coordVarIdeal R C) := by
  have hp := isPPrimary_purePowerIdeal R (coverIdealExponent D w C)
  rwa [coe_support_coverIdealExponent hw C, ← coverIrredIdeal_def] at hp

/-- Over an integral domain `R`, every `coverIrredIdeal R D w C` is primary. -/
theorem isPrimary_coverIrredIdeal (R : Type*) [CommRing R] [IsDomain R] [Finite V]
    (D : Digraph V) (w : V → ℕ) (C : Set V) : (coverIrredIdeal R D w C).IsPrimary :=
  isPrimary_purePowerIdeal R (coverIdealExponent D w C)

/-- Over a nontrivial semiring `R` and positive weights, `coverIrredIdeal R D w` is injective. -/
theorem coverIrredIdeal_injective (R : Type*) [CommSemiring R] [Nontrivial R] [Finite V]
    {D : Digraph V} {w : V → ℕ} (hw : IsPosWeight w) :
    Function.Injective (coverIrredIdeal R D w) := fun C₁ C₂ hEq ↦ by
  rw [← coe_support_coverIdealExponent hw C₁, ← coe_support_coverIdealExponent hw C₂,
    purePowerIdeal_injective (R := R) hEq]

/-- Every vertex cover `C` of `D` yields an irreducible cover ideal containing the weighted edge
ideal of `(D, w)`. -/
theorem weightedEdgeIdeal_le_coverIrredIdeal (R : Type*) [CommSemiring R] [Finite V]
    {D : Digraph V} {w : V → ℕ} (hw : IsPosWeight w) {C : Set V} (hC : IsVertexCover D C) :
    weightedEdgeIdeal R D w ≤ coverIrredIdeal R D w C := by
  rw [weightedEdgeIdeal_def, Ideal.span_le]; rintro _ ⟨x, y, hxy, rfl⟩
  rw [weightedEdgeMonomial_def, coverIrredIdeal_eq_span R hw C]
  by_cases hy : y ∈ C
  · by_cases hy1 : y ∈ coverL1 D C
    · have hpow : (X x : MvPolynomial V R) * X y ^ w y = (X x * X y ^ (w y - 1)) * X y := by
        rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel (isPosWeight_iff.mp hw y)]
      rw [hpow]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span (.inl ⟨y, hy1, rfl⟩))
    · exact Ideal.mul_mem_left _ _ (Ideal.subset_span
        (.inr ⟨y, diff_coverL1_eq_coverL2_union_coverL3 D C ▸ ⟨hy, hy1⟩, rfl⟩))
  · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (.inl ⟨x,
      mem_coverL1_iff.mpr ⟨(isVertexCover_iff.mp hC hxy).resolve_right hy, y, hxy, hy⟩, rfl⟩))

end CoverIrredIdeals

/-! ### Minimal Irreducible Monomial Ideals and Characterization via Strong Covers -/

section MinimalIrredMonomialIdeals
variable {R V : Type*}

private lemma mem_support_erase_iff {a : V →₀ ℕ} {i j : V} :
    i ∈ (a.erase j).support ↔ i ≠ j ∧ i ∈ a.support := by
  classical simp [Finsupp.support_erase, Finset.mem_erase]

private lemma purePowerIdeal_le_iff [CommSemiring R] [Nontrivial R] {a b : V →₀ ℕ} :
    purePowerIdeal R b ≤ purePowerIdeal R a ↔ ∀ i ∈ b.support, i ∈ a.support ∧ a i ≤ b i := by
  refine ⟨fun hle i hi ↦ ?_, fun h f hf ↦ ?_⟩
  · obtain ⟨k, hk, hkle⟩ := monomial_one_mem_purePowerIdeal_iff.mp
      (hle (monomial_one_mem_purePowerIdeal_iff.mpr ⟨i, hi, by rw [Finsupp.single_eq_same]⟩))
    have hkpos : 0 < a k := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hk)
    have hki : k = i := by by_contra hne; rw [Finsupp.single_eq_of_ne hne] at hkle; omega
    subst hki; rw [Finsupp.single_eq_same] at hkle; exact ⟨hk, hkle⟩
  · rw [mem_purePowerIdeal_iff] at hf ⊢
    intro m hm; obtain ⟨i, hi, him⟩ := hf m hm; obtain ⟨hia, hai⟩ := h i hi
    exact ⟨i, hia, hai.trans him⟩

private lemma purePowerIdeal_erase_le [CommSemiring R] [Nontrivial R] (a : V →₀ ℕ) (j : V) :
    purePowerIdeal R (a.erase j) ≤ purePowerIdeal R a := by
  rw [purePowerIdeal_le_iff]; intro i hi
  obtain ⟨hne, hia⟩ := mem_support_erase_iff.mp hi
  exact ⟨hia, by rw [Finsupp.erase_ne hne]⟩

private lemma weightedEdgeIdeal_le_purePowerIdeal_iff [CommSemiring R] [Nontrivial R]
    {D : Digraph V} {w : V → ℕ} {a : V →₀ ℕ} :
    weightedEdgeIdeal R D w ≤ purePowerIdeal R a ↔
      ∀ ⦃u v : V⦄, D.Adj u v → ∃ k ∈ a.support, a k ≤ weightedEdgeExponent w u v k := by
  rw [weightedEdgeIdeal_eq_span_monomial, Ideal.span_le]
  refine ⟨fun h u v huv ↦ monomial_one_mem_purePowerIdeal_iff.mp
    (h ⟨weightedEdgeExponent w u v, ⟨u, v, huv, rfl⟩, rfl⟩), ?_⟩
  rintro h _ ⟨_, ⟨u, v, huv, rfl⟩, rfl⟩
  exact monomial_one_mem_purePowerIdeal_iff.mpr (h huv)

private lemma weightedEdge_mem_cases {D : Digraph V} (hD : D.IsLoopless) {w : V → ℕ}
    {a : V →₀ ℕ} {u v k : V} (huv : D.Adj u v) (hk : k ∈ a.support)
    (hkle : a k ≤ weightedEdgeExponent w u v k) :
    (k = u ∧ a u = 1) ∨ (k = v ∧ a v ≤ w v) := by
  have hkpos : 0 < a k := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hk)
  have hne : u ≠ v := hD.ne_of_adj huv
  by_cases hku : k = u
  · subst hku; rw [weightedEdgeExponent_apply_left hne] at hkle; exact .inl ⟨rfl, by omega⟩
  · by_cases hkv : k = v
    · subst hkv; rw [weightedEdgeExponent_apply_right hne] at hkle; exact .inr ⟨rfl, hkle⟩
    · rw [weightedEdgeExponent_apply_of_ne w hku hkv] at hkle; omega

private lemma coordVarIdeal_injective [CommSemiring R] [Nontrivial R] :
    Function.Injective (coordVarIdeal R (ι := V)) := fun S T hST ↦ by
  ext x
  have hmem (U : Set V) : (X x : MvPolynomial V R) ∈ coordVarIdeal R U ↔ x ∈ U := by
    classical
    have hsupp : (X x : MvPolynomial V R).support = {Finsupp.single x 1} := by
      rw [X, support_monomial, ite_eq_right_iff.mpr fun h ↦ (one_ne_zero h).elim]
    rw [mem_coordVarIdeal_iff, hsupp]; simp only [Finset.mem_singleton, forall_eq]
    refine ⟨fun ⟨i, hiU, hi⟩ ↦ ?_, fun hx ↦ ⟨x, hx, by simp⟩⟩
    have hix : i = x := by by_contra hne; exact hi (Finsupp.single_eq_of_ne hne)
    exact hix ▸ hiU
  rw [← hmem S, hST, hmem T]

/-- `J` is a minimal irreducible monomial ideal containing `I` if `J` is meet-irreducible,
monomial, contains `I`, and admits no strictly smaller such ideal above `I`. -/
def IsMinimalIrredMonomialIdeal [CommSemiring R] (I J : Ideal (MvPolynomial V R)) : Prop :=
  IsMonomialIdeal J ∧ InfIrred J ∧ I ≤ J ∧
    ∀ ⦃P : Ideal (MvPolynomial V R)⦄, IsMonomialIdeal P → InfIrred P → I ≤ P → P ≤ J → P = J

/-- Definitional unfolding of `IsMinimalIrredMonomialIdeal`. -/
lemma isMinimalIrredMonomialIdeal_def [CommSemiring R] (I J : Ideal (MvPolynomial V R)) :
    IsMinimalIrredMonomialIdeal I J = (IsMonomialIdeal J ∧ InfIrred J ∧ I ≤ J ∧
      ∀ ⦃P : Ideal (MvPolynomial V R)⦄,
        IsMonomialIdeal P → InfIrred P → I ≤ P → P ≤ J → P = J) := by rfl

/-- Characterization of `IsMinimalIrredMonomialIdeal`. -/
@[grind =] theorem isMinimalIrredMonomialIdeal_iff [CommSemiring R]
    {I J : Ideal (MvPolynomial V R)} :
    IsMinimalIrredMonomialIdeal I J ↔ IsMonomialIdeal J ∧ InfIrred J ∧ I ≤ J ∧
      ∀ ⦃P : Ideal (MvPolynomial V R)⦄,
        IsMonomialIdeal P → InfIrred P → I ≤ P → P ≤ J → P = J := by
  rw [isMinimalIrredMonomialIdeal_def]

/-- If a pure variable-power ideal contains the weighted edge ideal of `(D, w)`, then the support
of its exponent vector is a vertex cover of `D`. -/
theorem isVertexCover_of_weightedEdgeIdeal_le_purePowerIdeal [CommSemiring R] [Nontrivial R]
    {D : Digraph V} {w : V → ℕ} {a : V →₀ ℕ}
    (hle : weightedEdgeIdeal R D w ≤ purePowerIdeal R a) :
    IsVertexCover D (a.support : Set V) := by
  rw [isVertexCover_iff]; intro u v huv
  obtain ⟨k, hk, hkle⟩ := weightedEdgeIdeal_le_purePowerIdeal_iff.mp hle huv
  have hkpos : 0 < a k := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hk)
  by_cases hku : k = u
  · exact .inl (hku ▸ hk)
  · by_cases hkv : k = v
    · exact .inr (hkv ▸ hk)
    · rw [weightedEdgeExponent_apply_of_ne w hku hkv] at hkle; omega

/-- In a minimal irreducible monomial ideal `purePowerIdeal R a` over a loopless digraph `D`, every
variable `j` with `a j ≠ 1` has an in-neighbor `x` with `a x ≠ 1`. -/
theorem exists_inNeighbor_exp_ne_one_of_isMinimalIrred [CommRing R] [IsDomain R]
    {D : Digraph V} (hD : D.IsLoopless) {w : V → ℕ} {a : V →₀ ℕ}
    (hmin : IsMinimalIrredMonomialIdeal (weightedEdgeIdeal R D w) (purePowerIdeal R a))
    {j : V} (hj : j ∈ a.support) (hja : a j ≠ 1) : ∃ x : V, D.Adj x j ∧ a x ≠ 1 := by
  classical
  rw [isMinimalIrredMonomialIdeal_iff] at hmin; by_contra h; push Not at h
  have hle_I : weightedEdgeIdeal R D w ≤ purePowerIdeal R (a.erase j) := by
    rw [weightedEdgeIdeal_le_purePowerIdeal_iff]; intro u v huv
    obtain ⟨k, hk, hkle⟩ := weightedEdgeIdeal_le_purePowerIdeal_iff.mp hmin.2.2.1 huv
    by_cases hkj : k = j
    · subst hkj
      rcases weightedEdge_mem_cases hD huv hk hkle with ⟨rfl, h1⟩ | ⟨rfl, -⟩
      · exact (hja h1).elim
      · have hne := hD.ne_of_adj huv; have hau := h u huv
        refine ⟨u, mem_support_erase_iff.mpr ⟨hne, Finsupp.mem_support_iff.mpr (by omega)⟩, ?_⟩
        rw [Finsupp.erase_ne hne, hau, weightedEdgeExponent_apply_left hne]
    · exact ⟨k, mem_support_erase_iff.mpr ⟨hkj, hk⟩, by rwa [Finsupp.erase_ne hkj]⟩
  have ha_eq : a.erase j = a := purePowerIdeal_injective (R := R)
    (hmin.2.2.2 (isMonomialIdeal_purePowerIdeal R _) (infIrred_purePowerIdeal _) hle_I
      (purePowerIdeal_erase_le a j))
  exact Finsupp.mem_support_iff.mp hj (by simpa using (congrArg (fun f : V →₀ ℕ ↦ f j) ha_eq).symm)

/-- In a minimal irreducible monomial ideal `purePowerIdeal R a` over a loopless digraph `D`, every
variable `j` with `a j ≠ 1` has exponent equal to its weight `w j`. -/
theorem exp_eq_weight_of_isMinimalIrred [CommRing R] [IsDomain R]
    {D : Digraph V} (hD : D.IsLoopless) {w : V → ℕ} {a : V →₀ ℕ}
    (hmin : IsMinimalIrredMonomialIdeal (weightedEdgeIdeal R D w) (purePowerIdeal R a))
    {j : V} (hj : j ∈ a.support) (hja : a j ≠ 1) : a j = w j := by
  classical
  have hmin' := isMinimalIrredMonomialIdeal_iff.mp hmin
  obtain ⟨x, hxj, hxa⟩ := exists_inNeighbor_exp_ne_one_of_isMinimalIrred hD hmin hj hja
  obtain ⟨k, hk, hkle⟩ := weightedEdgeIdeal_le_purePowerIdeal_iff.mp hmin'.2.2.1 hxj
  have hle : a j ≤ w j :=
    (weightedEdge_mem_cases hD hxj hk hkle).elim (fun ⟨h1, h2⟩ ↦ (hxa (h1 ▸ h2)).elim) fun h ↦ h.2
  by_contra hne
  have hjpos : 0 < a j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
  let a' : V →₀ ℕ := a.erase j + Finsupp.single j (w j)
  have ha'_apply (i : V) : a' i = if i = j then w j else a i := by
    by_cases hij : i = j
    · subst hij; simp [a']
    · simp [a', Finsupp.erase_ne hij, hij]
  have ha'_supp (i : V) : i ∈ a'.support ↔ i ∈ a.support := by
    rw [Finsupp.mem_support_iff, Finsupp.mem_support_iff, ha'_apply]
    split_ifs with hij <;> [subst hij; rfl]; omega
  have hle_a : purePowerIdeal R a' ≤ purePowerIdeal R a := by
    rw [purePowerIdeal_le_iff]; intro i hi; refine ⟨(ha'_supp i).mp hi, ?_⟩
    rw [ha'_apply]; split_ifs with hij <;> [exact hij ▸ hle; exact le_rfl]
  have hle_I : weightedEdgeIdeal R D w ≤ purePowerIdeal R a' := by
    rw [weightedEdgeIdeal_le_purePowerIdeal_iff]; intro u v huv
    obtain ⟨r, hr, hrle⟩ := weightedEdgeIdeal_le_purePowerIdeal_iff.mp hmin'.2.2.1 huv
    by_cases hrj : r = j
    · subst hrj
      rcases weightedEdge_mem_cases hD huv hr hrle with ⟨rfl, h1⟩ | ⟨rfl, -⟩
      · exact (hja h1).elim
      · refine ⟨r, (ha'_supp r).mpr hr, ?_⟩
        rw [ha'_apply, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim,
          weightedEdgeExponent_apply_right (hD.ne_of_adj huv)]
    · exact ⟨r, (ha'_supp r).mpr hr, by rwa [ha'_apply, ite_eq_right_iff.mpr fun h ↦ (hrj h).elim]⟩
  have ha_eq : a' = a := purePowerIdeal_injective (R := R)
    (hmin'.2.2.2 (isMonomialIdeal_purePowerIdeal R a') (infIrred_purePowerIdeal a') hle_I hle_a)
  have hwk : w j = a j := by simpa [ha'_apply] using congrArg (fun f : V →₀ ℕ ↦ f j) ha_eq
  omega

/-- Over an integral domain `R` and finite vertex set `V`, the minimal irreducible monomial ideals
containing the weighted edge ideal of `(D, w)` are precisely `coverIrredIdeal R D w C` for strong
vertex covers `C`. -/
theorem isMinimalIrredMonomialIdeal_weightedEdgeIdeal_iff [CommRing R] [IsDomain R] [Finite V]
    {D : Digraph V} (hD : D.IsLoopless) {w : V → ℕ} (hw : IsPosWeight w)
    {J : Ideal (MvPolynomial V R)} :
    IsMinimalIrredMonomialIdeal (weightedEdgeIdeal R D w) J ↔
      ∃ C : Set V, IsStrongVertexCover D w C ∧ J = coverIrredIdeal R D w C := by
  classical
  constructor
  · intro hmin; have hmin' := isMinimalIrredMonomialIdeal_iff.mp hmin
    obtain ⟨a, rfl, -⟩ :=
      ((hmin'.1.infIrred_tfae fun h ↦ hmin'.2.1.1 (h ▸ isMax_top)).out 1 3).mp hmin'.2.1
    let C : Set V := (a.support : Set V)
    have hC_cov := isVertexCover_of_weightedEdgeIdeal_le_purePowerIdeal hmin'.2.2.1
    have hIC_le : coverIrredIdeal R D w C ≤ purePowerIdeal R a := by
      rw [coverIrredIdeal_def, purePowerIdeal_le_iff]; intro k hk
      have hkC : k ∈ C := (mem_support_coverIdealExponent_iff hw).mp hk
      refine ⟨hkC, ?_⟩; by_cases hk1 : k ∈ coverL1 D C
      · rw [coverIdealExponent_apply_of_mem_coverL1 hk1]
        obtain ⟨_, y, hky, hyC⟩ := mem_coverL1_iff.mp hk1
        obtain ⟨r, hr, hrle⟩ := weightedEdgeIdeal_le_purePowerIdeal_iff.mp hmin'.2.2.1 hky
        rcases weightedEdge_mem_cases hD hky hr hrle with ⟨rfl, h1⟩ | ⟨rfl, -⟩
        · exact h1.le
        · exact (hyC hr).elim
      · rw [coverIdealExponent_apply_of_mem_coverL2_union_coverL3
          (diff_coverL1_eq_coverL2_union_coverL3 D C ▸ ⟨hkC, hk1⟩)]
        by_cases hak1 : a k = 1
        · rw [hak1]; exact isPosWeight_iff.mp hw k
        · rw [exp_eq_weight_of_isMinimalIrred hD hmin hkC hak1]
    have hIC_eq : coverIrredIdeal R D w C = purePowerIdeal R a :=
      hmin'.2.2.2 (isMonomialIdeal_coverIrredIdeal R D w C) (infIrred_coverIrredIdeal R D w C)
        (weightedEdgeIdeal_le_coverIrredIdeal R hw hC_cov) hIC_le
    have ha_eq : coverIdealExponent D w C = a := purePowerIdeal_injective (R := R) hIC_eq
    refine ⟨C, isStrongVertexCover_iff.mpr ⟨hC_cov, fun x hx3 ↦ ?_⟩, hIC_eq.symm⟩
    by_contra hnot; push Not at hnot
    have hle_I : weightedEdgeIdeal R D w ≤ purePowerIdeal R (a.erase x) := by
      rw [weightedEdgeIdeal_le_purePowerIdeal_iff]; intro z₁ z₂ hz
      obtain ⟨k, hk, hkle⟩ := weightedEdgeIdeal_le_purePowerIdeal_iff.mp hmin'.2.2.1 hz
      by_cases hkx : k = x
      · subst hkx; have hne12 := hD.ne_of_adj hz
        rcases weightedEdge_mem_cases hD hz hk hkle with ⟨rfl, -⟩ | ⟨rfl, -⟩
        · have hz₂C : z₂ ∈ C := (mem_coverL3_iff.mp hx3).2.1 z₂ hz
          refine ⟨z₂, mem_support_erase_iff.mpr ⟨hne12.symm, hz₂C⟩, ?_⟩
          rw [Finsupp.erase_ne hne12.symm, ← ha_eq, weightedEdgeExponent_apply_right hne12]
          exact coverIdealExponent_le_weight hw C z₂
        · have hz₁C : z₁ ∈ C := (mem_coverL3_iff.mp hx3).2.2 z₁ hz
          have haz₁ : a z₁ = 1 := by
            rw [← ha_eq]; by_cases hz₁1 : z₁ ∈ coverL1 D C
            · exact coverIdealExponent_apply_of_mem_coverL1 hz₁1
            · have hz₁23 : z₁ ∈ coverL2 D C ∪ coverL3 D C :=
                diff_coverL1_eq_coverL2_union_coverL3 D C ▸ ⟨hz₁C, hz₁1⟩
              rw [coverIdealExponent_apply_of_mem_coverL2_union_coverL3 hz₁23]
              by_contra hw1; exact hnot z₁ hz hz₁23 (mem_heavyVertices_iff.mpr hw1)
          refine ⟨z₁, mem_support_erase_iff.mpr ⟨hne12, hz₁C⟩, ?_⟩
          rw [Finsupp.erase_ne hne12, haz₁, weightedEdgeExponent_apply_left hne12]
      · exact ⟨k, mem_support_erase_iff.mpr ⟨hkx, hk⟩, by rwa [Finsupp.erase_ne hkx]⟩
    have ha'_eq : a.erase x = a := purePowerIdeal_injective (R := R)
      (hmin'.2.2.2 (isMonomialIdeal_purePowerIdeal R _) (infIrred_purePowerIdeal _) hle_I
        (purePowerIdeal_erase_le a x))
    exact Finsupp.mem_support_iff.mp (coverL3_subset D C hx3)
      (by simpa using (congrArg (fun f : V →₀ ℕ ↦ f x) ha'_eq).symm)
  · rintro ⟨C, hC, rfl⟩; rw [isMinimalIrredMonomialIdeal_iff]
    refine ⟨isMonomialIdeal_coverIrredIdeal R D w C, infIrred_coverIrredIdeal R D w C,
      weightedEdgeIdeal_le_coverIrredIdeal R hw hC.isVertexCover, fun P hP_mon hP_irr hIP hPJ ↦ ?_⟩
    obtain ⟨b, rfl, -⟩ :=
      ((hP_mon.infIrred_tfae fun h ↦ hP_irr.1 (h ▸ isMax_top)).out 1 3).mp hP_irr
    have hb_le : ∀ z ∈ b.support, z ∈ C ∧ coverIdealExponent D w C z ≤ b z := fun z hz ↦ by
      obtain ⟨hzs, hle⟩ := (purePowerIdeal_le_iff.mp hPJ) z hz
      exact ⟨(mem_support_coverIdealExponent_iff hw).mp hzs, hle⟩
    refine le_antisymm hPJ ?_; rw [coverIrredIdeal_def, purePowerIdeal_le_iff]; intro x hx
    have hxC : x ∈ C := (mem_support_coverIdealExponent_iff hw).mp hx
    by_cases hx1 : x ∈ coverL1 D C
    · obtain ⟨_, y, hxy, hyC⟩ := mem_coverL1_iff.mp hx1
      obtain ⟨k, hk, hkle⟩ := weightedEdgeIdeal_le_purePowerIdeal_iff.mp hIP hxy
      rcases weightedEdge_mem_cases hD hxy hk hkle with ⟨rfl, h1⟩ | ⟨rfl, -⟩
      · rw [coverIdealExponent_apply_of_mem_coverL1 hx1]; exact ⟨hk, h1.le⟩
      · exact (hyC (hb_le k hk).1).elim
    · by_cases hx2 : x ∈ coverL2 D C
      · obtain ⟨_, _, y, hyx, hyC⟩ := mem_coverL2_iff.mp hx2
        obtain ⟨k, hk, hkle⟩ := weightedEdgeIdeal_le_purePowerIdeal_iff.mp hIP hyx
        rcases weightedEdge_mem_cases hD hyx hk hkle with ⟨rfl, -⟩ | ⟨rfl, hle⟩
        · exact (hyC (hb_le k hk).1).elim
        · rw [coverIdealExponent_apply_of_mem_coverL2_union_coverL3 (.inl hx2)]; exact ⟨hk, hle⟩
      · have hx3 : x ∈ coverL3 D C := by rw [coverL3_def]; exact ⟨hxC, fun h ↦ h.elim hx1 hx2⟩
        obtain ⟨y, hyx, hy23, hyw⟩ := (isStrongVertexCover_iff.mp hC).2 x hx3
        obtain ⟨k, hk, hkle⟩ := weightedEdgeIdeal_le_purePowerIdeal_iff.mp hIP hyx
        rcases weightedEdge_mem_cases hD hyx hk hkle with ⟨rfl, h1⟩ | ⟨rfl, hle⟩
        · have hby := (hb_le k hk).2
          rw [coverIdealExponent_apply_of_mem_coverL2_union_coverL3 hy23] at hby
          have := isPosWeight_iff.mp hw k; have := mem_heavyVertices_iff.mp hyw; omega
        · rw [coverIdealExponent_apply_of_mem_coverL2_union_coverL3 (.inr hx3)]; exact ⟨hk, hle⟩

end MinimalIrredMonomialIdeals

/-! ### Irredundant Irreducible Decomposition and Associated Primes -/

section DecompositionAndAssociatedPrimes
variable {R V : Type*}

private lemma exists_le_purePowerIdeal_of_finset_inf_le [CommSemiring R] [Nontrivial R]
    {t : Finset (Ideal (MvPolynomial V R))} (ht : ∀ Q ∈ t, IsMonomialIdeal Q)
    {β : V →₀ ℕ} (hinf : t.inf id ≤ purePowerIdeal R β) : ∃ Q ∈ t, Q ≤ purePowerIdeal R β := by
  classical
  by_contra hnot; push Not at hnot
  have hex : ∀ Q : t, ∃ m : V →₀ ℕ,
      monomial m (1 : R) ∈ Q.1 ∧ ∀ v ∈ β.support, m v < β v := fun Q ↦ by
    have hnot_mon : ¬ ∀ m : V →₀ ℕ, monomial m (1 : R) ∈ Q.1 →
        monomial m (1 : R) ∈ purePowerIdeal R β := fun hall ↦ hnot Q.1 Q.2 fun f hf ↦ by
      rw [f.as_sum]; refine Ideal.sum_mem _ fun m hm ↦ ?_
      rw [← mul_one (f.coeff m), ← C_mul_monomial]
      exact Ideal.mul_mem_left _ _ (hall m ((ht Q.1 Q.2).mem_iff.mp hf m hm))
    push Not at hnot_mon; obtain ⟨m, hmQ, hm_not⟩ := hnot_mon
    rw [monomial_one_mem_purePowerIdeal_iff] at hm_not; push Not at hm_not; exact ⟨m, hmQ, hm_not⟩
  choose g hgQ hglt using hex
  let γ : V →₀ ℕ := t.attach.sup g
  have hγ_mem : monomial γ (1 : R) ∈ t.inf id := Submodule.mem_finsetInf.mpr fun Q hQt ↦
    monomial_one_mem_of_le (Finset.le_sup (f := g) (Finset.mem_attach t ⟨Q, hQt⟩)) (hgQ ⟨Q, hQt⟩)
  obtain ⟨v, hvS, hv_ge⟩ := monomial_one_mem_purePowerIdeal_iff.mp (hinf hγ_mem)
  have hsup_lt : γ v < β v := by
    have happ : (t.attach.sup g) v = t.attach.sup fun Q ↦ g Q v := by
      induction t.attach using Finset.induction_on with
      | empty => simp [bot_eq_zero]
      | insert a u ha ih => rw [Finset.sup_insert, Finset.sup_insert, Finsupp.sup_apply, ih]
    rw [show γ v = (t.attach.sup g) v from rfl, happ,
      Finset.sup_lt_iff (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hvS))]
    exact fun Q _ ↦ hglt Q v hvS
  omega

/-- Finite set of irreducible cover ideals `coverIrredIdeal R D w C` over strong covers `C`. -/
noncomputable def strongCoverIdeals (R : Type*) [CommSemiring R] [Finite V]
    (D : Digraph V) (w : V → ℕ) : Finset (Ideal (MvPolynomial V R)) :=
  @Finset.image (Set V) (Ideal (MvPolynomial V R)) (fun _ _ ↦ Classical.propDecidable _)
    (coverIrredIdeal R D w) (Set.toFinite {C : Set V | IsStrongVertexCover D w C}).toFinset

/-- Definitional unfolding of `strongCoverIdeals`. -/
lemma strongCoverIdeals_def (R : Type*) [CommSemiring R] [Finite V] (D : Digraph V) (w : V → ℕ) :
    strongCoverIdeals R D w =
      @Finset.image (Set V) (Ideal (MvPolynomial V R)) (fun _ _ ↦ Classical.propDecidable _)
        (coverIrredIdeal R D w)
        (Set.toFinite {C : Set V | IsStrongVertexCover D w C}).toFinset := by rfl

/-- Membership characterization for `strongCoverIdeals R D w`. -/
@[simp, grind =] theorem mem_strongCoverIdeals_iff [CommSemiring R] [Finite V]
    {D : Digraph V} {w : V → ℕ} {Q : Ideal (MvPolynomial V R)} :
    Q ∈ strongCoverIdeals R D w ↔
      ∃ C : Set V, IsStrongVertexCover D w C ∧ coverIrredIdeal R D w C = Q := by
  rw [strongCoverIdeals_def]
  simp only [Finset.mem_image, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]

/-- Over an integral domain `R` and finite `V`, `strongCoverIdeals R D w` is the unique
irredundant irreducible monomial decomposition of `weightedEdgeIdeal R D w`. -/
theorem weightedEdgeIdeal_irredundant_irred_decomp (R : Type*) [CommRing R] [IsDomain R]
    [Finite V] {D : Digraph V} (hD : D.IsLoopless) {w : V → ℕ} (hw : IsPosWeight w) :
    weightedEdgeIdeal R D w = (strongCoverIdeals R D w).inf id ∧
    (∀ Q ∈ strongCoverIdeals R D w, IsMonomialIdeal Q ∧ InfIrred Q) ∧
    (∀ Q ∈ strongCoverIdeals R D w,
      ((strongCoverIdeals R D w).erase Q).inf id ≠ weightedEdgeIdeal R D w) ∧
    (∀ t : Finset (Ideal (MvPolynomial V R)),
      (∀ Q ∈ t, IsMonomialIdeal Q ∧ InfIrred Q) → t.inf id = weightedEdgeIdeal R D w →
      (∀ Q ∈ t, (t.erase Q).inf id ≠ weightedEdgeIdeal R D w) → t = strongCoverIdeals R D w) := by
  classical
  set I : Ideal (MvPolynomial V R) := weightedEdgeIdeal R D w
  have hI_mon : IsMonomialIdeal I := isMonomialIdeal_weightedEdgeIdeal R D w
  have hI_ne : I ≠ ⊤ := weightedEdgeIdeal_ne_top R D w
  obtain ⟨t, ⟨ht_pure, ht_inf, ht_irr⟩, ht_uniq⟩ :=
    hI_mon.exists_unique_finset_inf_purePowerIdeal hI_ne
  have ht_mon : ∀ Q ∈ t, IsMonomialIdeal Q := fun Q hQ ↦ by
    obtain ⟨α, rfl⟩ := ht_pure Q hQ; exact isMonomialIdeal_purePowerIdeal R α
  have ht_eq : t = strongCoverIdeals R D w := by
    ext Q; rw [mem_strongCoverIdeals_iff]; refine ⟨fun hQt ↦ ?_, ?_⟩
    · have hmin : IsMinimalIrredMonomialIdeal I Q := by
        obtain ⟨α, rfl⟩ := ht_pure Q hQt; rw [isMinimalIrredMonomialIdeal_iff]
        refine ⟨isMonomialIdeal_purePowerIdeal R α, infIrred_purePowerIdeal α,
          ht_inf ▸ Finset.inf_le hQt, fun P hP_mon hP_irr hIP hPQ ↦ ?_⟩
        obtain ⟨β, rfl, -⟩ :=
          ((hP_mon.infIrred_tfae fun h ↦ hP_irr.1 (h ▸ isMax_top)).out 1 3).mp hP_irr
        obtain ⟨Q', hQ't, hQ'P⟩ :=
          exists_le_purePowerIdeal_of_finset_inf_le ht_mon (ht_inf.symm ▸ hIP)
        have hQ'_eq : Q' = purePowerIdeal R α := by
          by_contra hne
          have hle_er :=
            (Finset.inf_le (f := id) (Finset.mem_erase.mpr ⟨hne, hQ't⟩)).trans (hQ'P.trans hPQ)
          have h1 : id (purePowerIdeal R α) ⊓ (t.erase (purePowerIdeal R α)).inf id = I := by
            rw [← Finset.inf_insert, Finset.insert_erase hQt, ht_inf]
          exact ht_irr (purePowerIdeal R α) hQt (by rw [← h1, id_eq, inf_eq_right.mpr hle_er])
        exact le_antisymm hPQ (hQ'_eq ▸ hQ'P)
      obtain ⟨C, hC, hQeq⟩ := (isMinimalIrredMonomialIdeal_weightedEdgeIdeal_iff hD hw).mp hmin
      exact ⟨C, hC, hQeq.symm⟩
    · rintro ⟨C, hC, rfl⟩
      have hmin' := isMinimalIrredMonomialIdeal_iff.mp
        ((isMinimalIrredMonomialIdeal_weightedEdgeIdeal_iff (R := R) hD hw).mpr ⟨C, hC, rfl⟩)
      obtain ⟨Q', hQ't, hQ'le⟩ :=
        exists_le_purePowerIdeal_of_finset_inf_le ht_mon (by rw [ht_inf]; exact hmin'.2.2.1)
      obtain ⟨α, rfl⟩ := ht_pure Q' hQ't
      exact (hmin'.2.2.2 (isMonomialIdeal_purePowerIdeal R α) (infIrred_purePowerIdeal α)
        (by change I ≤ _; rw [← ht_inf]; exact Finset.inf_le (f := id) hQ't) hQ'le) ▸ hQ't
  subst ht_eq
  refine ⟨ht_inf.symm, fun Q hQ ↦ ?_, ht_irr, fun s hs_irr hs_inf hs_irred ↦
    ht_uniq s ⟨fun Q hQ ↦ ?_, hs_inf, hs_irred⟩⟩
  · obtain ⟨α, rfl⟩ := ht_pure Q hQ
    exact ⟨isMonomialIdeal_purePowerIdeal R α, infIrred_purePowerIdeal α⟩
  · obtain ⟨α, hQα, -⟩ :=
      (((hs_irr Q hQ).1.infIrred_tfae fun h ↦ (hs_irr Q hQ).2.1 (h ▸ isMax_top)).out 1 3).mp
        (hs_irr Q hQ).2
    exact ⟨α, hQα⟩

/-- Over an integral domain `R` and finite `V`, `strongCoverIdeals R D w` is a minimal primary
decomposition of `weightedEdgeIdeal R D w`. -/
theorem isMinimalPrimaryDecomposition_weightedEdgeIdeal (R : Type*) [CommRing R] [IsDomain R]
    [Finite V] {D : Digraph V} (hD : D.IsLoopless) {w : V → ℕ} (hw : IsPosWeight w) :
    (weightedEdgeIdeal R D w).IsMinimalPrimaryDecomposition (strongCoverIdeals R D w) := by
  classical
  obtain ⟨hinf, _, hirred, _⟩ := weightedEdgeIdeal_irredundant_irred_decomp R hD hw
  rw [Ideal.isMinimalPrimaryDecomposition_iff_ideal]
  refine ⟨hinf.symm, fun Q hQ ↦ ?_, fun Q₁ hQ₁ Q₂ hQ₂ hne hrad ↦ ?_, fun Q hQ hle ↦ ?_⟩
  · obtain ⟨C, _, rfl⟩ := mem_strongCoverIdeals_iff.mp hQ; exact isPrimary_coverIrredIdeal R D w C
  · obtain ⟨C₁, _, rfl⟩ := mem_strongCoverIdeals_iff.mp hQ₁
    obtain ⟨C₂, _, rfl⟩ := mem_strongCoverIdeals_iff.mp hQ₂
    rw [radical_coverIrredIdeal R hw C₁, radical_coverIrredIdeal R hw C₂] at hrad
    exact hne (congrArg (coverIrredIdeal R D w) (coordVarIdeal_injective hrad))
  · have h1 : id Q ⊓ ((strongCoverIdeals R D w).erase Q).inf id = weightedEdgeIdeal R D w := by
      rw [← Finset.inf_insert, Finset.insert_erase hQ, ← hinf]
    exact hirred Q hQ (by rw [← h1, id_eq, inf_eq_right.mpr hle])

/-- The associated primes of `MvPolynomial V R ⧸ weightedEdgeIdeal R D w` are precisely the
coordinate variable ideals `coordVarIdeal R C` for strong vertex covers `C`. -/
theorem associatedPrimes_weightedEdgeIdeal_eq (R : Type*) [CommRing R] [IsDomain R] [Finite V]
    {D : Digraph V} (hD : D.IsLoopless) {w : V → ℕ} (hw : IsPosWeight w) :
    associatedPrimes (MvPolynomial V R) (MvPolynomial V R ⧸ weightedEdgeIdeal R D w) =
      coordVarIdeal R '' {C : Set V | IsStrongVertexCover D w C} := by
  rw [← Ideal.ideal_associatedPrimes_eq_quotient, ← Ideal.image_radical_eq_associatedPrimes_ideal
    (isMinimalPrimaryDecomposition_weightedEdgeIdeal R hD hw)]
  ext P; simp only [Set.mem_image, Finset.mem_coe, mem_strongCoverIdeals_iff, Set.mem_ofPred_eq]
  exact ⟨fun ⟨_, ⟨C, hC, hQ⟩, hP⟩ ↦ ⟨C, hC, hP ▸ hQ ▸ (radical_coverIrredIdeal R hw C).symm⟩,
    fun ⟨C, hC, hP⟩ ↦ ⟨coverIrredIdeal R D w C, ⟨C, hC, rfl⟩,
      hP ▸ radical_coverIrredIdeal R hw C⟩⟩

/-- `coordVarIdeal R C` is an associated prime of `MvPolynomial V R ⧸ weightedEdgeIdeal R D w`
iff `C` is a strong vertex cover of `(D, w)`. -/
theorem coordVarIdeal_mem_associatedPrimes_weightedEdgeIdeal_iff (R : Type*) [CommRing R]
    [IsDomain R] [Finite V] {D : Digraph V} (hD : D.IsLoopless) {w : V → ℕ}
    (hw : IsPosWeight w) (C : Set V) :
    coordVarIdeal R C ∈
        associatedPrimes (MvPolynomial V R) (MvPolynomial V R ⧸ weightedEdgeIdeal R D w) ↔
      IsStrongVertexCover D w C := by
  rw [associatedPrimes_weightedEdgeIdeal_eq R hD hw]
  exact ⟨fun ⟨_, hC', hEq⟩ ↦ coordVarIdeal_injective hEq ▸ hC', fun hC ↦ ⟨C, hC, rfl⟩⟩

/-- If `C₁ ⊂ C₂` are strong vertex covers of `(D, w)`, then `coverIrredIdeal R D w C₂` is an
embedded primary component of `weightedEdgeIdeal R D w`. -/
theorem isEmbeddedComponent_coverIrredIdeal_of_ssubset (R : Type*) [CommRing R] [IsDomain R]
    [Finite V] {D : Digraph V} (hD : D.IsLoopless) {w : V → ℕ} (hw : IsPosWeight w)
    {C₁ C₂ : Set V} (hC₁ : IsStrongVertexCover D w C₁) (hC₂ : IsStrongVertexCover D w C₂)
    (hsub : C₁ ⊂ C₂) :
    (weightedEdgeIdeal R D w).IsEmbeddedComponent (coverIrredIdeal R D w C₂) := by
  rw [Ideal.isEmbeddedComponent_iff]
  refine ⟨isPrimary_coverIrredIdeal R D w C₂, ?_, fun hmin ↦ ?_⟩
  · rw [Ideal.ideal_associatedPrimes_eq_quotient, radical_coverIrredIdeal R hw C₂]
    exact (coordVarIdeal_mem_associatedPrimes_weightedEdgeIdeal_iff R hD hw C₂).mpr hC₂
  · rw [radical_coverIrredIdeal R hw C₂] at hmin
    have hI_le : weightedEdgeIdeal R D w ≤ coordVarIdeal R C₁ :=
      (weightedEdgeIdeal_le_coverIrredIdeal R hw hC₁.isVertexCover).trans
        (isPPrimary_coverIrredIdeal R hw C₁).le
    have hle := coordVarIdeal_mono R hsub.subset
    exact hsub.ne (coordVarIdeal_injective
      (le_antisymm hle (hmin.2 ⟨isPrime_coordVarIdeal R C₁, hI_le⟩ hle)))

/-- `idealOfVars V R` is an associated prime of `MvPolynomial V R ⧸ weightedEdgeIdeal R D w` iff
`Set.univ` is a strong vertex cover of `(D, w)`. -/
theorem idealOfVars_mem_associatedPrimes_weightedEdgeIdeal_iff (R : Type*) [CommRing R]
    [IsDomain R] [Finite V] {D : Digraph V} (hD : D.IsLoopless) {w : V → ℕ} (hw : IsPosWeight w) :
    idealOfVars V R ∈
        associatedPrimes (MvPolynomial V R) (MvPolynomial V R ⧸ weightedEdgeIdeal R D w) ↔
      IsStrongVertexCover D w Set.univ := by
  rw [← coordVarIdeal_univ R]
  exact coordVarIdeal_mem_associatedPrimes_weightedEdgeIdeal_iff R hD hw Set.univ

/-- Combinatorial unicycle-partition criterion: `idealOfVars V R` is an associated prime of
`MvPolynomial V R ⧸ weightedEdgeIdeal R D w` iff `V` partitions into pairwise vertex-disjoint
unicycle oriented subgraphs of `(D, w)`. -/
theorem idealOfVars_mem_associatedPrimes_weightedEdgeIdeal_iff_exists_partition
    (R : Type*) [CommRing R] [IsDomain R] [Finite V] {D : Digraph V} (hD : D.IsOriented)
    {w : V → ℕ} (hw : IsPosWeight w) :
    idealOfVars V R ∈
        associatedPrimes (MvPolynomial V R) (MvPolynomial V R ⧸ weightedEdgeIdeal R D w) ↔
      ∃ s : Finset D.Subgraph, (∀ H ∈ s, IsUnicycleOrientedSubgraph D w H) ∧
        (s : Set D.Subgraph).Pairwise (fun H₁ H₂ ↦ Disjoint H₁.verts H₂.verts) ∧
        (⋃ H ∈ s, H.verts) = Set.univ := by
  rw [idealOfVars_mem_associatedPrimes_weightedEdgeIdeal_iff R hD.isLoopless hw,
    isStrongVertexCover_univ_iff_exists_partition hD w]

end DecompositionAndAssociatedPrimes

/-! ### Worked Examples -/

section Examples

private def strongCoverFinsets {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] (w : V → ℕ) : Finset (Finset V) :=
  Finset.univ.filter fun S : Finset V ↦ (∀ x y : V, D.Adj x y → x ∈ S ∨ y ∈ S) ∧
    ∀ x ∈ S, (∀ y : V, D.Adj x y → y ∈ S) → (∀ y : V, D.Adj y x → y ∈ S) →
      ∃ y ∈ S, D.Adj y x ∧ (∀ z : V, D.Adj y z → z ∈ S) ∧ w y ≠ 1

private lemma mem_strongCoverFinsets_iff {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] (w : V → ℕ) (S : Finset V) :
    S ∈ strongCoverFinsets D w ↔ IsStrongVertexCover D w (S : Set V) := by
  rw [strongCoverFinsets, Finset.mem_filter, and_iff_right (Finset.mem_univ _),
    isStrongVertexCover_iff, isVertexCover_iff]
  refine ⟨fun ⟨hcov, hstr⟩ ↦ ⟨fun x y hxy ↦ hcov x y hxy, fun x hx3 ↦ ?_⟩,
    fun ⟨hcov, hstr⟩ ↦ ⟨fun x y hxy ↦ hcov hxy, fun x hx hout hin ↦ ?_⟩⟩
  · obtain ⟨hx, hout, hin⟩ := mem_coverL3_iff.mp hx3
    obtain ⟨y, hyS, hyx, hyout, hyw⟩ := hstr x hx hout hin
    refine ⟨y, hyx, diff_coverL1_eq_coverL2_union_coverL3 D _ ▸ ⟨hyS, fun hy1 ↦ ?_⟩,
      mem_heavyVertices_iff.mpr hyw⟩
    obtain ⟨_, z, hyz, hzS⟩ := mem_coverL1_iff.mp hy1; exact hzS (hyout z hyz)
  · obtain ⟨y, hyx, hy23, hyw⟩ := hstr x (mem_coverL3_iff.mpr ⟨hx, hout, hin⟩)
    rw [← diff_coverL1_eq_coverL2_union_coverL3, Set.mem_sdiff, Finset.mem_coe,
      mem_coverL1_iff] at hy23
    push Not at hy23; exact ⟨y, hy23.1, hyx, hy23.2 hy23.1, mem_heavyVertices_iff.mp hyw⟩

private lemma strongCoverIdeals_eq_image_strongCoverFinsets (R : Type*) [CommSemiring R]
    {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj] (w : V → ℕ) :
    strongCoverIdeals R D w =
      (strongCoverFinsets D w).image (fun S : Finset V ↦ coverIrredIdeal R D w (S : Set V)) := by
  classical
  ext Q; simp only [mem_strongCoverIdeals_iff, Finset.mem_image, mem_strongCoverFinsets_iff]
  exact ⟨fun ⟨C, hC, hQ⟩ ↦ ⟨C.toFinset, by simpa using hC, by simpa using hQ⟩,
    fun ⟨S, hS, hQ⟩ ↦ ⟨(S : Set V), hS, hQ⟩⟩

private lemma coverIrredIdeal_eq_span_of_eval (R : Type*) [CommSemiring R]
    {V : Type*} [Finite V] {D : Digraph V} {w : V → ℕ} (hw : IsPosWeight w) (S : Finset V)
    [∀ x : V, Decidable (∃ y : V, D.Adj x y ∧ y ∉ S)] (v : V → ℕ)
    (hv : ∀ x : V, (if ∃ y : V, D.Adj x y ∧ y ∉ S then 1 else w x) = v x) :
    coverIrredIdeal R D w (S : Set V) =
      Ideal.span ((fun x : V ↦ (X x : MvPolynomial V R) ^ v x) '' (S : Set V)) := by
  rw [coverIrredIdeal_def, purePowerIdeal_def, coe_support_coverIdealExponent hw (S : Set V)]
  congr 1; refine Set.image_congr fun x hx ↦ ?_; rw [← hv x]
  by_cases h1 : ∃ y : V, D.Adj x y ∧ y ∉ S
  · rw [coverIdealExponent_apply_of_mem_coverL1 (mem_coverL1_iff.mpr ⟨hx, h1⟩),
      ite_eq_left_iff.mpr fun h ↦ (h h1).elim]
  · have hxL1 : x ∉ coverL1 D (S : Set V) := fun h ↦ h1 (mem_coverL1_iff.mp h).2
    rw [coverIdealExponent_apply_of_mem_coverL2_union_coverL3
        (diff_coverL1_eq_coverL2_union_coverL3 D _ ▸ ⟨hx, hxL1⟩),
      ite_eq_right_iff.mpr fun h ↦ (h1 h).elim]

/-! #### Five-vertex weighted oriented graph with $(V) \in \mathrm{Ass}(I(D))$ -/

/-- The 5-vertex oriented digraph with arcs `1 → 0`, `2 → 1`, `2 → 4`, `3 → 2`, and `4 → 3`. -/
def example1Digraph : Digraph (Fin 5) where
  Adj u v := (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 1) ∨ (u = 2 ∧ v = 4) ∨ (u = 3 ∧ v = 2) ∨ (u = 4 ∧ v = 3)

/-- Definitional unfolding of `example1Digraph`. -/
lemma example1Digraph_def : example1Digraph =
    ⟨fun u v ↦ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 1) ∨ (u = 2 ∧ v = 4) ∨
      (u = 3 ∧ v = 2) ∨ (u = 4 ∧ v = 3)⟩ := by rfl

/-- Adjacency characterization of `example1Digraph`. -/
@[simp, grind =] theorem example1Digraph_adj (u v : Fin 5) : example1Digraph.Adj u v ↔
    (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 1) ∨ (u = 2 ∧ v = 4) ∨
      (u = 3 ∧ v = 2) ∨ (u = 4 ∧ v = 3) := by rfl

private instance instDecidableExample1Adj : DecidableRel example1Digraph.Adj :=
  fun u v ↦ decidable_of_iff _ (example1Digraph_adj u v).symm

/-- Vertex weights `![3, 4, 5, 2, 2]` for `example1Digraph`. -/
def example1Weights : Fin 5 → ℕ := ![3, 4, 5, 2, 2]

/-- Definitional unfolding of `example1Weights`. -/
lemma example1Weights_def : example1Weights = ![3, 4, 5, 2, 2] := by rfl

/-- Evaluation of `example1Weights`. -/
@[simp, grind =] theorem example1Weights_apply (x : Fin 5) :
    example1Weights x = ![3, 4, 5, 2, 2] x := by rfl

/-- `example1Digraph` is oriented. -/
theorem example1_isOriented : example1Digraph.IsOriented := by
  intro u v; fin_cases u <;> fin_cases v <;> simp

/-- `example1Weights` is positive. -/
theorem example1_isPosWeight : IsPosWeight example1Weights := by
  rw [isPosWeight_iff]; intro x; fin_cases x <;> decide

/-- Explicit generators of the weighted edge ideal of `(example1Digraph, example1Weights)`. -/
theorem example1_weightedEdgeIdeal (R : Type*) [CommSemiring R] :
    weightedEdgeIdeal R example1Digraph example1Weights =
      Ideal.span ({X (0 : Fin 5) ^ 3 * X 1, X 1 ^ 4 * X 2, X 2 ^ 5 * X 3,
        X 2 * X 4 ^ 2, X 3 ^ 2 * X 4} : Set (MvPolynomial (Fin 5) R)) := by
  rw [weightedEdgeIdeal_def]; congr 1; ext m
  simp only [Set.mem_ofPred_eq, example1Digraph_adj, Set.mem_insert_iff, Set.mem_singleton_iff,
    weightedEdgeMonomial_def]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, rfl⟩ <;>
      simp [mul_comm]
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨1, 0, by simp, by simp [mul_comm]⟩
    · exact ⟨2, 1, by simp, by simp [mul_comm]⟩
    · exact ⟨3, 2, by simp, by simp [mul_comm]⟩
    · exact ⟨2, 4, by simp, by simp⟩
    · exact ⟨4, 3, by simp, by simp [mul_comm]⟩

private lemma example1_strongCoverFinsets :
    strongCoverFinsets example1Digraph example1Weights =
      {{0, 2, 3}, {0, 2, 4}, {1, 2, 3}, {1, 2, 4}, {1, 3, 4},
       {0, 1, 2, 4}, {0, 1, 3, 4}, {1, 2, 3, 4}, {0, 1, 2, 3, 4}} := by decide

/-- Exact classification of the 9 strong vertex covers of `(example1Digraph, example1Weights)`. -/
theorem example1_strongVertexCovers :
    {C : Set (Fin 5) | IsStrongVertexCover example1Digraph example1Weights C} =
      (fun S : Finset (Fin 5) ↦ (S : Set (Fin 5))) ''
        (({{0, 2, 3}, {0, 2, 4}, {1, 2, 3}, {1, 2, 4}, {1, 3, 4}, {0, 1, 2, 4}, {0, 1, 3, 4},
          {1, 2, 3, 4}, {0, 1, 2, 3, 4}} : Finset (Finset (Fin 5))) : Set (Finset (Fin 5))) := by
  classical
  ext C; simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe,
    ← example1_strongCoverFinsets, mem_strongCoverFinsets_iff]
  exact ⟨fun h ↦ ⟨C.toFinset, by simpa using h, by simp⟩, fun ⟨_, hS, hC⟩ ↦ hC ▸ hS⟩

/-- Explicit 9-component irredundant irreducible decomposition of `example1Digraph`. -/
theorem example1_strongCoverIdeals_decomp (R : Type*) [CommRing R] [IsDomain R] :
    weightedEdgeIdeal R example1Digraph example1Weights =
      Ideal.span ({X (0 : Fin 5) ^ 3, X 2, X 3 ^ 2} : Set (MvPolynomial (Fin 5) R)) ⊓
      Ideal.span ({X (0 : Fin 5) ^ 3, X 2, X 4} : Set (MvPolynomial (Fin 5) R)) ⊓
      Ideal.span ({X (1 : Fin 5), X 2, X 3 ^ 2} : Set (MvPolynomial (Fin 5) R)) ⊓
      Ideal.span ({X (1 : Fin 5), X 2 ^ 5, X 4} : Set (MvPolynomial (Fin 5) R)) ⊓
      Ideal.span ({X (1 : Fin 5), X 3, X 4 ^ 2} : Set (MvPolynomial (Fin 5) R)) ⊓
      Ideal.span ({X (0 : Fin 5) ^ 3, X 1 ^ 4, X 2 ^ 5, X 4} : Set (MvPolynomial (Fin 5) R)) ⊓
      Ideal.span ({X (0 : Fin 5) ^ 3, X 1 ^ 4, X 3, X 4 ^ 2} : Set (MvPolynomial (Fin 5) R)) ⊓
      Ideal.span ({X (1 : Fin 5), X 2 ^ 5, X 3 ^ 2, X 4 ^ 2} : Set (MvPolynomial (Fin 5) R)) ⊓
      Ideal.span ({X (0 : Fin 5) ^ 3, X 1 ^ 4, X 2 ^ 5, X 3 ^ 2, X 4 ^ 2} :
        Set (MvPolynomial (Fin 5) R)) := by
  rw [(weightedEdgeIdeal_irredundant_irred_decomp R example1_isOriented.isLoopless
      example1_isPosWeight).1,
    strongCoverIdeals_eq_image_strongCoverFinsets, example1_strongCoverFinsets]
  simp only [Finset.inf_image, Function.comp_def, id_eq, Finset.inf_insert, Finset.inf_singleton]
  have h (S : Finset (Fin 5)) (v : Fin 5 → ℕ) :=
    coverIrredIdeal_eq_span_of_eval R (D := example1Digraph) example1_isPosWeight S v
  rw [h {0, 2, 3} ![3, 4, 1, 2, 2] (by decide), h {0, 2, 4} ![3, 4, 1, 2, 1] (by decide),
    h {1, 2, 3} ![3, 1, 1, 2, 2] (by decide), h {1, 2, 4} ![3, 1, 5, 2, 1] (by decide),
    h {1, 3, 4} ![3, 1, 5, 1, 2] (by decide), h {0, 1, 2, 4} ![3, 4, 5, 2, 1] (by decide),
    h {0, 1, 3, 4} ![3, 4, 5, 1, 2] (by decide), h {1, 2, 3, 4} ![3, 1, 5, 2, 2] (by decide),
    h {0, 1, 2, 3, 4} ![3, 4, 5, 2, 2] (by decide)]
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, pow_one, inf_assoc]

/-- `idealOfVars (Fin 5) R` is an embedded associated prime for `example1Digraph`. -/
theorem example1_idealOfVars_mem_associatedPrimes (R : Type*) [CommRing R] [IsDomain R] :
    idealOfVars (Fin 5) R ∈ associatedPrimes (MvPolynomial (Fin 5) R)
        (MvPolynomial (Fin 5) R ⧸ weightedEdgeIdeal R example1Digraph example1Weights) ∧
    (weightedEdgeIdeal R example1Digraph example1Weights).IsEmbeddedComponent
      (coverIrredIdeal R example1Digraph example1Weights Set.univ) := by
  have huniv : IsStrongVertexCover example1Digraph example1Weights Set.univ := by
    have h := (mem_strongCoverFinsets_iff example1Digraph example1Weights
      {0, 1, 2, 3, 4}).mp (by decide)
    rwa [show (({0, 1, 2, 3, 4} : Finset (Fin 5)) : Set (Fin 5)) = Set.univ by
      ext x; fin_cases x <;> simp] at h
  have hsub : IsStrongVertexCover example1Digraph example1Weights
      (({0, 2, 3} : Finset (Fin 5)) : Set (Fin 5)) :=
    (mem_strongCoverFinsets_iff example1Digraph example1Weights _).mp (by decide)
  have hssub : (({0, 2, 3} : Finset (Fin 5)) : Set (Fin 5)) ⊂ Set.univ :=
    ssubset_of_subset_not_subset (Set.subset_univ _) fun h ↦
      absurd (h (Set.mem_univ (1 : Fin 5))) (by decide)
  exact ⟨(idealOfVars_mem_associatedPrimes_weightedEdgeIdeal_iff R
      example1_isOriented.isLoopless example1_isPosWeight).mpr huniv,
    isEmbeddedComponent_coverIrredIdeal_of_ssubset R example1_isOriented.isLoopless
      example1_isPosWeight hsub huniv hssub⟩

/-! #### Four-vertex oriented path with embedded prime -/

/-- The 4-vertex oriented path with arcs `0 → 1`, `1 → 2`, and `2 → 3`. -/
def example2Digraph : Digraph (Fin 4) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3)

/-- Definitional unfolding of `example2Digraph`. -/
lemma example2Digraph_def :
    example2Digraph = ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3)⟩ := by rfl

/-- Adjacency characterization of `example2Digraph`. -/
@[simp, grind =] theorem example2Digraph_adj (u v : Fin 4) :
    example2Digraph.Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) := by rfl

private instance instDecidableExample2Adj : DecidableRel example2Digraph.Adj :=
  fun u v ↦ decidable_of_iff _ (example2Digraph_adj u v).symm

/-- Vertex weights `![1, 2, 5, 7]` for `example2Digraph`. -/
def example2Weights : Fin 4 → ℕ := ![1, 2, 5, 7]

/-- Definitional unfolding of `example2Weights`. -/
lemma example2Weights_def : example2Weights = ![1, 2, 5, 7] := by rfl

/-- Evaluation of `example2Weights`. -/
@[simp, grind =] theorem example2Weights_apply (x : Fin 4) :
    example2Weights x = ![1, 2, 5, 7] x := by rfl

/-- `example2Digraph` is oriented. -/
theorem example2_isOriented : example2Digraph.IsOriented := by
  intro u v; fin_cases u <;> fin_cases v <;> simp

/-- `example2Weights` is positive. -/
theorem example2_isPosWeight : IsPosWeight example2Weights := by
  rw [isPosWeight_iff]; intro x; fin_cases x <;> decide

/-- Explicit generators of the weighted edge ideal of `(example2Digraph, example2Weights)`. -/
theorem example2_weightedEdgeIdeal (R : Type*) [CommSemiring R] :
    weightedEdgeIdeal R example2Digraph example2Weights =
      Ideal.span ({X (0 : Fin 4) * X 1 ^ 2, X 1 * X 2 ^ 5, X 2 * X 3 ^ 7} :
        Set (MvPolynomial (Fin 4) R)) := by
  rw [weightedEdgeIdeal_def]; congr 1; ext m
  simp only [Set.mem_ofPred_eq, example2Digraph_adj, Set.mem_insert_iff, Set.mem_singleton_iff,
    weightedEdgeMonomial_def]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, rfl⟩ <;> simp
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, 1, by simp, by simp⟩
    · exact ⟨1, 2, by simp, by simp⟩
    · exact ⟨2, 3, by simp, by simp⟩

private lemma example2_strongCoverFinsets :
    strongCoverFinsets example2Digraph example2Weights =
      {{0, 2}, {1, 2}, {1, 3}, {0, 2, 3}, {1, 2, 3}} := by decide

/-- Exact classification of the 5 strong vertex covers of `(example2Digraph, example2Weights)`. -/
theorem example2_strongVertexCovers :
    {C : Set (Fin 4) | IsStrongVertexCover example2Digraph example2Weights C} =
      (fun S : Finset (Fin 4) ↦ (S : Set (Fin 4))) ''
        (({{0, 2}, {1, 2}, {1, 3}, {0, 2, 3}, {1, 2, 3}} :
            Finset (Finset (Fin 4))) : Set (Finset (Fin 4))) := by
  classical
  ext C; simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe,
    ← example2_strongCoverFinsets, mem_strongCoverFinsets_iff]
  exact ⟨fun h ↦ ⟨C.toFinset, by simpa using h, by simp⟩, fun ⟨_, hS, hC⟩ ↦ hC ▸ hS⟩

/-- Explicit 5-component irredundant irreducible decomposition of `example2Digraph`. -/
theorem example2_strongCoverIdeals_decomp (R : Type*) [CommRing R] [IsDomain R] :
    weightedEdgeIdeal R example2Digraph example2Weights =
      Ideal.span ({X (0 : Fin 4), X 2} : Set (MvPolynomial (Fin 4) R)) ⊓
      Ideal.span ({X (1 : Fin 4) ^ 2, X 2} : Set (MvPolynomial (Fin 4) R)) ⊓
      Ideal.span ({X (1 : Fin 4), X 3 ^ 7} : Set (MvPolynomial (Fin 4) R)) ⊓
      Ideal.span ({X (0 : Fin 4), X 2 ^ 5, X 3 ^ 7} : Set (MvPolynomial (Fin 4) R)) ⊓
      Ideal.span ({X (1 : Fin 4) ^ 2, X 2 ^ 5, X 3 ^ 7} : Set (MvPolynomial (Fin 4) R)) := by
  rw [(weightedEdgeIdeal_irredundant_irred_decomp R example2_isOriented.isLoopless
      example2_isPosWeight).1,
    strongCoverIdeals_eq_image_strongCoverFinsets, example2_strongCoverFinsets]
  simp only [Finset.inf_image, Function.comp_def, id_eq, Finset.inf_insert, Finset.inf_singleton]
  have h (S : Finset (Fin 4)) (v : Fin 4 → ℕ) :=
    coverIrredIdeal_eq_span_of_eval R (D := example2Digraph) example2_isPosWeight S v
  rw [h {0, 2} ![1, 2, 1, 7] (by decide), h {1, 2} ![1, 2, 1, 7] (by decide),
    h {1, 3} ![1, 1, 5, 7] (by decide), h {0, 2, 3} ![1, 2, 5, 7] (by decide),
    h {1, 2, 3} ![1, 2, 5, 7] (by decide)]
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, pow_one, inf_assoc]

/-- `coordVarIdeal R {0, 2, 3}` is an embedded associated prime of `example2Digraph`, strictly
containing the associated prime `coordVarIdeal R {0, 2}`. -/
theorem example2_embedded_prime (R : Type*) [CommRing R] [IsDomain R] :
    coordVarIdeal R ({0, 2, 3} : Set (Fin 4)) ∈ associatedPrimes (MvPolynomial (Fin 4) R)
        (MvPolynomial (Fin 4) R ⧸ weightedEdgeIdeal R example2Digraph example2Weights) ∧
    coordVarIdeal R ({0, 2} : Set (Fin 4)) ∈ associatedPrimes (MvPolynomial (Fin 4) R)
        (MvPolynomial (Fin 4) R ⧸ weightedEdgeIdeal R example2Digraph example2Weights) ∧
    ({0, 2} : Set (Fin 4)) ⊂ ({0, 2, 3} : Set (Fin 4)) ∧
    (weightedEdgeIdeal R example2Digraph example2Weights).IsEmbeddedComponent
      (coverIrredIdeal R example2Digraph example2Weights ({0, 2, 3} : Set (Fin 4))) := by
  have h02 : IsStrongVertexCover example2Digraph example2Weights ({0, 2} : Set (Fin 4)) := by
    simpa [Finset.coe_insert, Finset.coe_singleton] using
      (mem_strongCoverFinsets_iff example2Digraph example2Weights {0, 2}).mp (by decide)
  have h023 : IsStrongVertexCover example2Digraph example2Weights ({0, 2, 3} : Set (Fin 4)) := by
    simpa [Finset.coe_insert, Finset.coe_singleton] using
      (mem_strongCoverFinsets_iff example2Digraph example2Weights {0, 2, 3}).mp (by decide)
  have hssub : ({0, 2} : Set (Fin 4)) ⊂ ({0, 2, 3} : Set (Fin 4)) :=
    ssubset_of_subset_not_subset (by rintro _ (rfl | rfl) <;> simp) fun h ↦ by
      have h3 : (3 : Fin 4) ∈ ({0, 2} : Set (Fin 4)) := h (by simp); simp at h3
  exact ⟨(coordVarIdeal_mem_associatedPrimes_weightedEdgeIdeal_iff R
      example2_isOriented.isLoopless example2_isPosWeight _).mpr h023,
    (coordVarIdeal_mem_associatedPrimes_weightedEdgeIdeal_iff R
      example2_isOriented.isLoopless example2_isPosWeight _).mpr h02,
    hssub, isEmbeddedComponent_coverIrredIdeal_of_ssubset R example2_isOriented.isLoopless
      example2_isPosWeight h02 h023 hssub⟩

end Examples

end Papers.arxiv_1710_03785
