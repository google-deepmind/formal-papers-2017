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

public import PaperLib.RingTheory.CohenMacaulay.Unmixed.Defs
public import PaperLib.RingTheory.MvPolynomial.GradedCohenMacaulay
public import Papers.arxiv_1710_03785.MinimalStrong
public import Papers.arxiv_1710_03785.PrimaryDecomposition

import Mathlib.Data.Fintype.Sum
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

/-!
# Unmixed Weighted Oriented Graphs

This module formalizes the ideal-theoretic results of Section 4 of Pitones, Reyes, and Toledo,
*Monomial ideals of weighted oriented graphs* (`arXiv:1710.03785v1`), completely under standard
Lean axioms:

1. **Unmixed ideals (`IsUnmixedIdeal`)**: Definition 4.1 (all associated primes have the same
   height), together with the bridge to `Ideal.IsHeightUnmixed` over Noetherian rings and the
   Cohen–Macaulay unmixedness implication for homogeneous quotients of polynomial rings.
2. **Simple-graph edge ideals**: characterization of associated and minimal primes of
   `G.edgeIdeal R` via minimal vertex covers, yielding
   `IsUnmixedIdeal (G.edgeIdeal K) ↔ IsWellCovered G`.
3. **Characterization of unmixed weighted edge ideals** (Theorem 4.2): three-way `List.TFAE`
   equivalence between unmixedness of `weightedEdgeIdeal K D w`, equicardinality of strong
   vertex covers, and unmixedness of `D.toSimpleGraphInclusive.edgeIdeal K` together with
   `coverL3 D C = ∅` for all strong covers `C`.
4. **Permanence and obstructions** (Proposition 4.7, Theorem 4.8, Proposition 4.9, Remark 4.10,
   Corollary 4.13): preservation of unmixedness under closed-neighborhood deletion and c-minors,
   mixedness when `Set.univ` is a strong cover or all vertices are heavy, and decomposition over
   connected components.
5. **Whiskers and bipartite graphs** (Theorems 4.16 and 4.17): combinatorial characterizations
   of unmixed weighted oriented whiskers and bipartite weighted oriented graphs without isolated
   vertices, together with an explicit counterexample on `Fin 3` showing that the isolated-vertex
   hypothesis is necessary in Theorem 4.17.

## Source correspondence

- `main.tex` (Section 4, lines 407–581):
  - Definition 4.1: `IsUnmixedIdeal`, `isUnmixedIdeal_iff_exists_isHeightUnmixed`.
  - Theorem 4.2 (`\label{unmixed}`): `isUnmixedIdeal_weightedEdgeIdeal_tfae`,
    `isUnmixedIdeal_weightedEdgeIdeal_iff`.
  - Proposition 4.7 (`\label{N-unmixed}`):
    `isUnmixedIdeal_weightedEdgeIdeal_induce_compl_closedNeighborSet`.
  - Theorem 4.8 (`\label{c-minor-umixed}`): `isUnmixedIdeal_weightedEdgeIdeal_of_isCMinor`.
  - Proposition 4.9 (`\label{prop-mixed}`):
    `not_isUnmixedIdeal_weightedEdgeIdeal_of_isStrongVertexCover_univ`.
  - Remark 4.10 (`\label{remark-mixed}`):
    `not_isUnmixedIdeal_weightedEdgeIdeal_of_heavyVertices_eq_univ`.
  - Corollary 4.13: `isUnmixedIdeal_weightedEdgeIdeal_iff_forall_connectedComponent`.
  - Theorem 4.16 (`\label{unmixed-whiskers}`): `isUnmixedIdeal_weightedEdgeIdeal_whisker_iff`.
  - Theorem 4.17 (`\label{unmixed-bipartite}`): `isUnmixedIdeal_weightedEdgeIdeal_bipartite_iff`,
    `erratum_bipartite_counterexample`.
-/

public section

namespace Papers.arxiv_1710_03785

open MvPolynomial

/-! ### Section 1: Unmixed Ideals and Bridges to Canonical `Ideal.IsHeightUnmixed` -/

section UnmixedIdeal

/-- An ideal `I` of a commutative ring `R` is *unmixed* (in the height sense) if all associated
primes of `R ⧸ I` have the same height. -/
def IsUnmixedIdeal {R : Type*} [CommRing R] (I : Ideal R) : Prop :=
  ∀ p ∈ associatedPrimes R (R ⧸ I), ∀ q ∈ associatedPrimes R (R ⧸ I), p.height = q.height

/-- Definitional unfolding of `IsUnmixedIdeal`. -/
lemma isUnmixedIdeal_def {R : Type*} [CommRing R] (I : Ideal R) :
    IsUnmixedIdeal I =
      (∀ p ∈ associatedPrimes R (R ⧸ I), ∀ q ∈ associatedPrimes R (R ⧸ I),
        p.height = q.height) := by rfl

/-- Characterization of `IsUnmixedIdeal`. -/
@[simp, grind =] theorem isUnmixedIdeal_iff {R : Type*} [CommRing R] {I : Ideal R} :
    IsUnmixedIdeal I ↔
      ∀ p ∈ associatedPrimes R (R ⧸ I), ∀ q ∈ associatedPrimes R (R ⧸ I),
        p.height = q.height := by rfl

/-- Over a Noetherian ring `R`, an ideal `I` is unmixed in the sense of `IsUnmixedIdeal` if and
only if it is height-unmixed of some finite height `k : ℕ` (`Ideal.IsHeightUnmixed`). -/
theorem isUnmixedIdeal_iff_exists_isHeightUnmixed {R : Type*} [CommRing R] [IsNoetherianRing R]
    {I : Ideal R} : IsUnmixedIdeal I ↔ ∃ k : ℕ, I.IsHeightUnmixed k := by
  constructor
  · intro h
    have hmin_sub : I.minimalPrimes ⊆ associatedPrimes R (R ⧸ I) := by
      simpa [Ideal.annihilator_quotient] using
        Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes R (R ⧸ I)
    have hnoemb : I.IsUnmixed := by
      rw [Ideal.isUnmixed_iff_subset]
      intro q hq
      have hq_prime : q.IsPrime := hq.isPrime
      have hIq : I ≤ q := by
        have hle : Module.annihilator R (R ⧸ I) ≤ q := by
          rw [← Submodule.annihilator_top]
          exact hq.annihilator_le
        rwa [Ideal.annihilator_quotient] at hle
      obtain ⟨p, hp_min, hpq⟩ := Ideal.exists_minimalPrimes_le hIq
      have hp_prime : p.IsPrime := hp_min.isPrime
      have hht : p.height = q.height := h p (hmin_sub hp_min) q hq
      have hpq_eq : p = q := by
        by_contra hne
        exact (ne_of_lt (Ideal.height_strict_mono_of_isPrime (lt_of_le_of_ne hpq hne))) hht
      exact hpq_eq ▸ hp_min
    by_cases hne : (associatedPrimes R (R ⧸ I)).Nonempty
    · obtain ⟨p₀, hp₀⟩ := hne
      have hp₀_prime : p₀.IsPrime := hp₀.isPrime
      obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp (Ideal.height_ne_top_of_isPrime (I := p₀))
      refine ⟨k, Ideal.isHeightUnmixed_iff.mpr ⟨hnoemb, fun q hq ↦ ?_⟩⟩
      rw [h q hq p₀ hp₀, ← hk]
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      refine ⟨0, Ideal.isHeightUnmixed_iff.mpr ⟨hnoemb, fun q hq ↦ ?_⟩⟩
      rw [hne] at hq
      exact hq.elim
  · rintro ⟨k, hk⟩ p hp q hq
    rw [hk.height_eq_of_mem_associatedPrimes hp, hk.height_eq_of_mem_associatedPrimes hq]

/-- Every ideal satisfying `IsUnmixedIdeal` in a Noetherian ring has no embedded primes. -/
theorem IsUnmixedIdeal.isUnmixed {R : Type*} [CommRing R] [IsNoetherianRing R] {I : Ideal R}
    (h : IsUnmixedIdeal I) : I.IsUnmixed :=
  let ⟨_, hk⟩ := isUnmixedIdeal_iff_exists_isHeightUnmixed.mp h
  hk.isUnmixed

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- If `I` is a homogeneous ideal in `MvPolynomial V K` over a field `K` and finite `V` whose
quotient is Cohen–Macaulay, then `I` is unmixed. -/
theorem isUnmixedIdeal_of_isCohenMacaulay_quotient {K V : Type*} [Field K] [Finite V]
    {I : Ideal (MvPolynomial V K)} (hI : I.IsHomogeneous (homogeneousSubmodule V K))
    [TauCeti.Ring.IsCohenMacaulay (MvPolynomial V K ⧸ I)] : IsUnmixedIdeal I := by
  have hht := (MvPolynomial.IsHomogeneous.isHeightUnmixed_of_isCohenMacaulay_quotient hI).2
  intro p hp q hq
  rw [hht p hp, hht q hq]

end UnmixedIdeal

/-! ### Section 2: Associated Primes and Unmixedness of Simple-Graph Edge Ideals -/

section SimpleGraphEdgeIdeal
variable {V : Type*}

private lemma toSimpleGraphInclusive_symmDigraph (G : SimpleGraph V) :
    (⟨G.Adj⟩ : Digraph V).toSimpleGraphInclusive = G := by
  ext u v
  simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
  exact ⟨fun ⟨_, h⟩ ↦ h.elim id (fun h' ↦ G.adj_symm h'), fun h ↦ ⟨G.ne_of_adj h, .inl h⟩⟩

private lemma isLoopless_symmDigraph (G : SimpleGraph V) :
    (⟨G.Adj⟩ : Digraph V).IsLoopless :=
  Digraph.isLoopless_iff.mpr G.loopless.irrefl

/-- Every loopless digraph with all vertex weights equal to `1` has the minimal-strong property. -/
theorem hasMinimalStrongProperty_of_weight_one {D : Digraph V} (hD : D.IsLoopless) :
    HasMinimalStrongProperty D (fun _ ↦ 1) := by
  rw [hasMinimalStrongProperty_iff_coverL3_empty hD]
  intro C hC
  refine Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
  obtain ⟨_, _, _, hzw⟩ := (isStrongVertexCover_iff.mp hC).2 x hx
  exact (mem_heavyVertices_iff.mp hzw) rfl

/-- Over an integral domain `R` and finite `V`, the associated primes of `G.edgeIdeal R` are
precisely the coordinate variable ideals `coordVarIdeal R C` for minimal vertex covers `C`. -/
theorem associatedPrimes_edgeIdeal_eq (R : Type*) [CommRing R] [IsDomain R] [Finite V]
    (G : SimpleGraph V) :
    associatedPrimes (MvPolynomial V R) (MvPolynomial V R ⧸ G.edgeIdeal R) =
      coordVarIdeal R '' {C : Set V | G.IsMinimalVertexCover C} := by
  let D : Digraph V := ⟨G.Adj⟩
  have hD : D.IsLoopless := isLoopless_symmDigraph G
  have hG : D.toSimpleGraphInclusive = G := toSimpleGraphInclusive_symmDigraph G
  have hI : weightedEdgeIdeal R D (fun _ ↦ 1) = G.edgeIdeal R := by
    rw [weightedEdgeIdeal_eq_edgeIdeal_of_weight_one R hD (fun _ _ ↦ rfl), hG]
  have hw : IsPosWeight (fun _ : V ↦ 1) := isPosWeight_iff.mpr fun _ ↦ le_rfl
  rw [← hI, associatedPrimes_weightedEdgeIdeal_eq R hD hw]
  congr 1; ext C
  simp only [Set.mem_ofPred_eq]
  rw [(hasMinimalStrongProperty_of_weight_one hD).isStrongVertexCover_iff_isMinimalVertexCover hD,
    isMinimalVertexCover_iff_toSimpleGraphInclusive hD, hG]

/-- Over an integral domain `R` and finite `V`, the minimal primes of `G.edgeIdeal R` are
precisely the coordinate variable ideals `coordVarIdeal R C` for minimal vertex covers `C`. -/
theorem minimalPrimes_edgeIdeal_eq (R : Type*) [CommRing R] [IsDomain R] [Finite V]
    (G : SimpleGraph V) :
    (G.edgeIdeal R).minimalPrimes =
      coordVarIdeal R '' {C : Set V | G.IsMinimalVertexCover C} := by
  have hle_of_cov : ∀ {C : Set V}, G.IsVertexCover C → G.edgeIdeal R ≤ coordVarIdeal R C := by
    intro C hC
    rw [SimpleGraph.edgeIdeal_eq_iInf_span_X_isVertexCover, coordVarIdeal_def]
    exact iInf₂_le C hC
  have hcov_of_prime : ∀ {P : Ideal (MvPolynomial V R)},
      P.IsPrime → G.edgeIdeal R ≤ P → G.IsVertexCover {v : V | X v ∈ P} := by
    intro P hP hle u v huv
    exact hP.mem_or_mem (hle (SimpleGraph.mul_X_mem_edgeIdeal_of_adj R huv))
  ext P; simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · intro hP
    have hPprime : P.IsPrime := hP.isPrime
    obtain ⟨C, hCsub, hCmin⟩ :=
      exists_isMinimalVertexCover_subset (hcov_of_prime hPprime hP.le)
    have hCP : coordVarIdeal R C ≤ P := by
      rw [coordVarIdeal_def, Ideal.span_le]
      rintro _ ⟨v, hvC, rfl⟩
      exact hCsub hvC
    have hCmin_iff := SimpleGraph.isMinimalVertexCover_iff.mp hCmin
    exact ⟨C, hCmin,
      le_antisymm hCP (hP.2 ⟨isPrime_coordVarIdeal R C, hle_of_cov hCmin_iff.1⟩ hCP)⟩
  · rintro ⟨C, hCmin, rfl⟩
    have hCmin_iff := SimpleGraph.isMinimalVertexCover_iff.mp hCmin
    refine ⟨⟨isPrime_coordVarIdeal R C, hle_of_cov hCmin_iff.1⟩, fun P ⟨hPprime, hIP⟩ hPC ↦ ?_⟩
    have hsub : {v : V | X v ∈ P} ⊆ C := fun v hv ↦ by
      classical
      let φ : MvPolynomial V R →+* R := MvPolynomial.eval (fun i ↦ if i ∈ C then (0 : R) else 1)
      have hker : coordVarIdeal R C ≤ RingHom.ker φ := by
        rw [coordVarIdeal_def, Ideal.span_le]
        rintro _ ⟨i, hiC, rfl⟩
        simp [φ, hiC]
      have h0 : φ (X v) = 0 := hker (hPC hv)
      by_contra hvC
      have h1 : φ (X v) = 1 := by simp [φ, hvC]
      exact one_ne_zero (h1.symm.trans h0)
    have hCsub : C ⊆ {v : V | X v ∈ P} :=
      hCmin_iff.2 (hcov_of_prime hPprime hIP) hsub
    rw [coordVarIdeal_def, Ideal.span_le]
    rintro _ ⟨v, hvC, rfl⟩
    exact hCsub hvC

/-- Over a field `K` and finite `V`, the simple-graph edge ideal `G.edgeIdeal K` is unmixed if
and only if `G` is well-covered. -/
theorem isUnmixedIdeal_edgeIdeal_iff_isWellCovered (K : Type*) [Field K] [Finite V]
    (G : SimpleGraph V) : IsUnmixedIdeal (G.edgeIdeal K) ↔ G.IsWellCovered := by
  rw [isUnmixedIdeal_iff, associatedPrimes_edgeIdeal_eq K G, isWellCovered_iff_minimalVertexCover]
  constructor
  · intro h C₁ C₂ hC₁ hC₂
    have hht := h (coordVarIdeal K C₁) ⟨C₁, hC₁, rfl⟩ (coordVarIdeal K C₂) ⟨C₂, hC₂, rfl⟩
    rw [height_coordVarIdeal_field, height_coordVarIdeal_field] at hht
    exact Nat.cast_injective hht
  · rintro h _ ⟨C₁, hC₁, rfl⟩ _ ⟨C₂, hC₂, rfl⟩
    rw [height_coordVarIdeal_field, height_coordVarIdeal_field, h hC₁ hC₂]

end SimpleGraphEdgeIdeal

/-! ### Section 3: Theorem 4.2 — Characterization of Unmixed Weighted Edge Ideals -/

section WeightedEdgeIdealCharacterization
variable {V : Type*}

/-- **Theorem 4.2**: For a loopless weighted digraph `(D, w)` on a finite vertex type `V` with
positive weights over a field `K`, the following are equivalent:
1. `weightedEdgeIdeal K D w` is unmixed.
2. Every strong vertex cover of `(D, w)` has the same cardinality.
3. The underlying simple-graph edge ideal `D.toSimpleGraphInclusive.edgeIdeal K` is unmixed and
   `coverL3 D C = ∅` for every strong vertex cover `C` of `(D, w)`. -/
theorem isUnmixedIdeal_weightedEdgeIdeal_tfae (K : Type*) [Field K] [Finite V] {D : Digraph V}
    (hD : D.IsLoopless) {w : V → ℕ} (hw : IsPosWeight w) :
    List.TFAE [
      IsUnmixedIdeal (weightedEdgeIdeal K D w),
      ∀ C₁ C₂ : Set V, IsStrongVertexCover D w C₁ → IsStrongVertexCover D w C₂ →
        C₁.ncard = C₂.ncard,
      IsUnmixedIdeal (D.toSimpleGraphInclusive.edgeIdeal K) ∧
        ∀ C : Set V, IsStrongVertexCover D w C → coverL3 D C = ∅
    ] := by
  tfae_have 1 → 2 := by
    intro hunm C₁ C₂ hC₁ hC₂
    have hht := hunm (coordVarIdeal K C₁)
      ((coordVarIdeal_mem_associatedPrimes_weightedEdgeIdeal_iff K hD hw C₁).mpr hC₁)
      (coordVarIdeal K C₂)
      ((coordVarIdeal_mem_associatedPrimes_weightedEdgeIdeal_iff K hD hw C₂).mpr hC₂)
    rw [height_coordVarIdeal_field, height_coordVarIdeal_field] at hht
    exact Nat.cast_injective hht
  tfae_have 2 → 3 := by
    intro hcard
    refine ⟨(isUnmixedIdeal_edgeIdeal_iff_isWellCovered K D.toSimpleGraphInclusive).mpr
        (isWellCovered_iff_minimalVertexCover.mpr fun C₁ C₂ hC₁ hC₂ ↦
          hcard C₁ C₂
            (((isMinimalVertexCover_iff_toSimpleGraphInclusive hD).mpr hC₁).isStrongVertexCover hD)
            (((isMinimalVertexCover_iff_toSimpleGraphInclusive hD).mpr hC₂).isStrongVertexCover
              hD)),
      fun C hC ↦ ?_⟩
    obtain ⟨C', hC'sub, hC'min⟩ := hC.isVertexCover.exists_isMinimalVertexCover
    have hC'eq : C' = C := Set.eq_of_subset_of_ncard_le hC'sub
      (le_of_eq (hcard C C' hC (hC'min.isStrongVertexCover hD))) (Set.toFinite C)
    exact (coverL3_eq_empty_iff hD hC.isVertexCover).mpr (hC'eq ▸ hC'min)
  tfae_have 3 → 1 := by
    rintro ⟨hG, hL3⟩
    have hwc := (isUnmixedIdeal_edgeIdeal_iff_isWellCovered K D.toSimpleGraphInclusive).mp hG
    rw [isUnmixedIdeal_iff, associatedPrimes_weightedEdgeIdeal_eq K hD hw]
    rintro _ ⟨C₁, hC₁, rfl⟩ _ ⟨C₂, hC₂, rfl⟩
    have hmin₁ := (isMinimalVertexCover_iff_toSimpleGraphInclusive hD).mp
      ((coverL3_eq_empty_iff hD hC₁.isVertexCover).mp (hL3 C₁ hC₁))
    have hmin₂ := (isMinimalVertexCover_iff_toSimpleGraphInclusive hD).mp
      ((coverL3_eq_empty_iff hD hC₂.isVertexCover).mp (hL3 C₂ hC₂))
    rw [height_coordVarIdeal_field, height_coordVarIdeal_field,
      (isWellCovered_iff_minimalVertexCover.mp hwc) hmin₁ hmin₂]
  tfae_finish

/-- Combinatorial characterization of unmixedness: `weightedEdgeIdeal K D w` is unmixed if and
only if the underlying simple graph `D.toSimpleGraphInclusive` is well-covered and `(D, w)` has
the minimal-strong property. -/
theorem isUnmixedIdeal_weightedEdgeIdeal_iff (K : Type*) [Field K] [Finite V] {D : Digraph V}
    (hD : D.IsLoopless) {w : V → ℕ} (hw : IsPosWeight w) :
    IsUnmixedIdeal (weightedEdgeIdeal K D w) ↔
      D.toSimpleGraphInclusive.IsWellCovered ∧ HasMinimalStrongProperty D w := by
  have h02 := (isUnmixedIdeal_weightedEdgeIdeal_tfae K hD hw).out 1 3 (by rfl) (by rfl)
  rw [h02, isUnmixedIdeal_edgeIdeal_iff_isWellCovered,
    hasMinimalStrongProperty_iff_coverL3_empty hD]

end WeightedEdgeIdealCharacterization

/-! ### Section 4: Permanence under c-Minors, Obstructions, and Connected Components -/

section PermanenceAndObstructions
variable {V W : Type*}

private lemma toSimpleGraphInclusive_induce_eq (D : Digraph V) (U : Set V) :
    (D.induce U).toSimpleGraphInclusive = D.toSimpleGraphInclusive.induce U := by
  ext u v
  simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, SimpleGraph.induce_adj,
    Digraph.induce_adj, ne_eq, Subtype.ext_iff]

/-- **Proposition 4.7**: If `weightedEdgeIdeal K D w` is unmixed and `x : V`, then the weighted
edge ideal of the induced subdigraph obtained by deleting the closed neighborhood of `x` is
unmixed. -/
theorem isUnmixedIdeal_weightedEdgeIdeal_induce_compl_closedNeighborSet (K : Type*) [Field K]
    [Finite V] {D : Digraph V} (hD : D.IsLoopless) {w : V → ℕ} (hw : IsPosWeight w)
    (h : IsUnmixedIdeal (weightedEdgeIdeal K D w)) (x : V) :
    IsUnmixedIdeal (weightedEdgeIdeal K
      (D.induce (D.toSimpleGraphInclusive.closedNeighborSet x)ᶜ) (fun v ↦ w v.1)) := by
  obtain ⟨hwc, hMS⟩ := (isUnmixedIdeal_weightedEdgeIdeal_iff K hD hw).mp h
  rw [isUnmixedIdeal_weightedEdgeIdeal_iff K (hD.induce _) (hw.restrict _),
    toSimpleGraphInclusive_induce_eq]
  exact ⟨hwc.induce_compl_closedNeighborSet x, hMS.induce_compl_closedNeighborSet hD x⟩

/-- Deleting the closed neighborhood of an independent set `S` preserves unmixedness of the
weighted edge ideal. -/
theorem isUnmixedIdeal_weightedEdgeIdeal_cMinorDigraph (K : Type*) [Field K] [Finite V]
    {D : Digraph V} (hD : D.IsLoopless) {w : V → ℕ} (hw : IsPosWeight w)
    (h : IsUnmixedIdeal (weightedEdgeIdeal K D w)) {S : Set V}
    (hS : D.toSimpleGraphInclusive.IsIndepSet S) :
    IsUnmixedIdeal (weightedEdgeIdeal K (cMinorDigraph D S) (fun v ↦ w v.1)) := by
  obtain ⟨hwc, hMS⟩ := (isUnmixedIdeal_weightedEdgeIdeal_iff K hD hw).mp h
  rw [cMinorDigraph_def, isUnmixedIdeal_weightedEdgeIdeal_iff K (hD.induce _) (hw.restrict _),
    toSimpleGraphInclusive_induce_eq]
  exact ⟨hwc.induce_compl_setClosedNeighborSet hS,
    by simpa [cMinorDigraph_def] using hMS.cMinorDigraph hD hS⟩

/-- **Theorem 4.8**: Every c-minor of an unmixed weighted digraph is unmixed. -/
theorem isUnmixedIdeal_weightedEdgeIdeal_of_isCMinor (K : Type*) [Field K] [Finite V]
    {D : Digraph V} (hD : D.IsLoopless) {w : V → ℕ} (hw : IsPosWeight w)
    {D' : Digraph W} {w' : W → ℕ}
    (h : IsUnmixedIdeal (weightedEdgeIdeal K D w)) (hcm : IsCMinor D w D' w') :
    IsUnmixedIdeal (weightedEdgeIdeal K D' w') := by
  obtain ⟨hwc, hMS⟩ := (isUnmixedIdeal_weightedEdgeIdeal_iff K hD hw).mp h
  obtain ⟨S, _, φ, hw'⟩ := isCMinor_iff.mp hcm
  have : Finite W := Finite.of_equiv _ φ.toEquiv.symm
  have hD' : D'.IsLoopless := Digraph.isLoopless_iff.mpr fun x hxx ↦
    hD.not_adj_self (φ x).1 (cMinorDigraph_adj.mp (φ.map_rel_iff.mpr hxx))
  have hw'_pos : IsPosWeight w' := isPosWeight_iff.mpr fun x ↦ by
    rw [hw' x]; exact isPosWeight_iff.mp hw (φ x).1
  rw [isUnmixedIdeal_weightedEdgeIdeal_iff K hD' hw'_pos]
  exact ⟨isWellCovered_of_isCMinor_digraph hwc hcm, hMS.of_isCMinor hD hcm⟩

/-- **Proposition 4.9**: If the full vertex set `Set.univ` of a nonempty loopless weighted digraph
is a strong vertex cover, then its weighted edge ideal is mixed (not unmixed). -/
theorem not_isUnmixedIdeal_weightedEdgeIdeal_of_isStrongVertexCover_univ (K : Type*) [Field K]
    [Finite V] [Nonempty V] {D : Digraph V} (hD : D.IsLoopless) {w : V → ℕ} (hw : IsPosWeight w)
    (hV : IsStrongVertexCover D w Set.univ) : ¬ IsUnmixedIdeal (weightedEdgeIdeal K D w) :=
  fun h ↦ not_hasMinimalStrongProperty_of_isStrongVertexCover_univ hD hV
    ((isUnmixedIdeal_weightedEdgeIdeal_iff K hD hw).mp h).2

/-- **Remark 4.10**: If every vertex of a nonempty source-normalized loopless weighted digraph has
weight different from `1` (`heavyVertices w = Set.univ`), then its weighted edge ideal is mixed. -/
theorem not_isUnmixedIdeal_weightedEdgeIdeal_of_heavyVertices_eq_univ (K : Type*) [Field K]
    [Finite V] [Nonempty V] {D : Digraph V} (hD : D.IsLoopless) {w : V → ℕ} (hw : IsPosWeight w)
    (hnorm : IsSourceNormalized D w) (hheavy : heavyVertices w = Set.univ) :
    ¬ IsUnmixedIdeal (weightedEdgeIdeal K D w) :=
  fun h ↦ not_hasMinimalStrongProperty_of_heavyVertices_eq_univ hD hnorm hheavy
    ((isUnmixedIdeal_weightedEdgeIdeal_iff K hD hw).mp h).2

/-- **Corollary 4.13**: A finite loopless weighted digraph has an unmixed weighted edge ideal if
and only if each of its connected components has an unmixed weighted edge ideal. -/
theorem isUnmixedIdeal_weightedEdgeIdeal_iff_forall_connectedComponent (K : Type*) [Field K]
    [Finite V] {D : Digraph V} (hD : D.IsLoopless) {w : V → ℕ} (hw : IsPosWeight w) :
    IsUnmixedIdeal (weightedEdgeIdeal K D w) ↔
      ∀ c : D.toSimpleGraphInclusive.ConnectedComponent,
        IsUnmixedIdeal (weightedEdgeIdeal K (D.induce c.supp) (fun x ↦ w x.1)) := by
  rw [isUnmixedIdeal_weightedEdgeIdeal_iff K hD hw,
    SimpleGraph.isWellCovered_iff_forall_connectedComponent,
    hasMinimalStrongProperty_iff_forall_connectedComponent hD w, ← forall_and]
  refine forall_congr' fun c ↦ ?_
  rw [isUnmixedIdeal_weightedEdgeIdeal_iff K (hD.induce c.supp) (hw.restrict c.supp),
    toSimpleGraphInclusive_induce_eq]

end PermanenceAndObstructions

/-! ### Section 5: Theorem 4.16 — Unmixed Weighted Oriented Whiskers -/

section WhiskerUnmixed
variable {V W : Type*}

/-- **Theorem 4.16**: Let `(H, wH)` be a source-normalized weighted oriented whisker of `(D, wD)`
witnessed by `e : V ⊕ V ≃ W`. Then `weightedEdgeIdeal K H wH` is unmixed if and only if every base
vertex sending an arc to its pendant leaf has weight `1`. -/
theorem isUnmixedIdeal_weightedEdgeIdeal_whisker_iff (K : Type*) [Field K] [Finite W]
    {D : Digraph V} {wD : V → ℕ} {H : Digraph W} {wH : W → ℕ} {e : V ⊕ V ≃ W}
    (hH : H.IsOriented) (hwH : IsPosWeight wH) (hnorm : IsSourceNormalized H wH)
    (hwh : IsWeightedOrientedWhiskerWith D wD H wH e) :
    IsUnmixedIdeal (weightedEdgeIdeal K H wH) ↔
      ∀ x : V, H.Adj (e (.inl x)) (e (.inr x)) → wH (e (.inl x)) = 1 := by
  rw [isUnmixedIdeal_weightedEdgeIdeal_iff K hH.isLoopless hwH]
  have hwc : H.toSimpleGraphInclusive.IsWellCovered :=
    isWellCovered_of_isWhiskerGraph hwh.isWhiskerGraph
  simp only [hwc, true_and]
  exact hasMinimalStrongProperty_whisker_iff hH hnorm hwh

end WhiskerUnmixed

/-! ### Section 6: Theorem 4.17 — Bipartite Unmixedness and Isolated-Vertex Counterexample -/

section BipartiteUnmixed
variable {V : Type*}

/-- **Theorem 4.17**: Let `(D, w)` be a finite, source-normalized, bipartite weighted oriented
graph without isolated vertices. Then `weightedEdgeIdeal K D w` is unmixed if and only if the
underlying simple graph admits an unmixed bipartite matching `e : Fin s ⊕ Fin s ≃ V` such that
for every heavy vertex `x` and every `y ∈ D.outNeighborSet x`, the matching partner
`bipartiteMate e y` satisfies `neighborhood D (bipartiteMate e y) ⊆ D.outNeighborSet x` and
`D.inNeighborSet (bipartiteMate e y) ∩ heavyVertices w = ∅`. -/
theorem isUnmixedIdeal_weightedEdgeIdeal_bipartite_iff (K : Type*) [Field K] [Finite V]
    {D : Digraph V} {w : V → ℕ} (hD : D.IsOriented) (hw : IsPosWeight w)
    (hnorm : IsSourceNormalized D w) (hbip : D.toSimpleGraphInclusive.IsBipartite)
    (hnoiso : ∀ v : V, ∃ u : V, D.toSimpleGraphInclusive.Adj v u) :
    IsUnmixedIdeal (weightedEdgeIdeal K D w) ↔
      ∃ (s : ℕ) (e : Fin s ⊕ Fin s ≃ V),
        IsUnmixedBipartiteMatching D.toSimpleGraphInclusive e ∧
        ∀ x : V, w x ≠ 1 → ∀ y ∈ D.outNeighborSet x,
          neighborhood D (bipartiteMate e y) ⊆ D.outNeighborSet x ∧
            D.inNeighborSet (bipartiteMate e y) ∩ heavyVertices w = ∅ := by
  rw [isUnmixedIdeal_weightedEdgeIdeal_iff K hD.isLoopless hw]
  exact isWellCovered_and_hasMinimalStrongProperty_bipartite_iff hD hnorm hbip hnoiso

/-- The 3-vertex oriented digraph `(0 → 1) ⊔ {2}` with isolated vertex `2`, witnessing that the
no-isolated-vertices hypothesis is required in Theorem 4.17. -/
def erratumBipartiteDigraph : Digraph (Fin 3) where
  Adj u v := u = 0 ∧ v = 1

/-- Definitional unfolding of `erratumBipartiteDigraph`. -/
lemma erratumBipartiteDigraph_def :
    erratumBipartiteDigraph = ⟨fun u v ↦ u = 0 ∧ v = 1⟩ := by rfl

/-- Adjacency characterization of `erratumBipartiteDigraph`. -/
@[simp, grind =] theorem erratumBipartiteDigraph_adj (u v : Fin 3) :
    erratumBipartiteDigraph.Adj u v ↔ u = 0 ∧ v = 1 := by rfl

/-- `erratumBipartiteDigraph` is an oriented digraph. -/
theorem erratumBipartiteDigraph_isOriented : erratumBipartiteDigraph.IsOriented := by
  rintro u v ⟨rfl, rfl⟩ ⟨h1, _⟩
  exact absurd h1 (by decide)

/-- The constant unit weight on `Fin 3` is positive. -/
theorem erratumBipartiteDigraph_isPosWeight : IsPosWeight (fun _ : Fin 3 ↦ 1) :=
  isPosWeight_iff.mpr fun _ ↦ le_rfl

/-- The constant unit weight is source-normalized on `erratumBipartiteDigraph`. -/
theorem erratumBipartiteDigraph_isSourceNormalized :
    IsSourceNormalized erratumBipartiteDigraph (fun _ : Fin 3 ↦ 1) :=
  isSourceNormalized_iff.mpr fun _ _ ↦ rfl

/-- The underlying simple graph of `erratumBipartiteDigraph` is bipartite. -/
theorem erratumBipartiteDigraph_isBipartite :
    erratumBipartiteDigraph.toSimpleGraphInclusive.IsBipartite := by
  refine SimpleGraph.isBipartite_iff_exists_isBipartiteWith.mpr ⟨{0, 2}, {1}, ?_, ?_⟩
  · rw [Set.disjoint_left]
    rintro x (rfl | rfl) hx <;> exact absurd hx (by decide)
  · intro u v hadj
    rcases hadj.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl ⟨by simp, by simp⟩
    · exact .inr ⟨by simp, by simp⟩

/-- For every field `K`, the weighted edge ideal of `erratumBipartiteDigraph` with unit weights is
unmixed. -/
theorem erratumBipartiteDigraph_isUnmixedIdeal (K : Type*) [Field K] :
    IsUnmixedIdeal (weightedEdgeIdeal K erratumBipartiteDigraph (fun _ ↦ 1)) := by
  have hL := erratumBipartiteDigraph_isOriented.isLoopless
  rw [isUnmixedIdeal_weightedEdgeIdeal_iff K hL erratumBipartiteDigraph_isPosWeight]
  refine ⟨isWellCovered_iff_minimalVertexCover.mpr ?_, hasMinimalStrongProperty_of_weight_one hL⟩
  have hcov₀ : erratumBipartiteDigraph.toSimpleGraphInclusive.IsVertexCover ({0} : Set (Fin 3)) :=
    fun u v huv ↦ by rcases huv.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  have hcov₁ : erratumBipartiteDigraph.toSimpleGraphInclusive.IsVertexCover ({1} : Set (Fin 3)) :=
    fun u v huv ↦ by rcases huv.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  have hcard : ∀ C : Set (Fin 3),
      erratumBipartiteDigraph.toSimpleGraphInclusive.IsMinimalVertexCover C → C.ncard = 1 := by
    intro C hC
    have hadj01 : erratumBipartiteDigraph.toSimpleGraphInclusive.Adj 0 1 :=
      ⟨by decide, .inl ⟨rfl, rfl⟩⟩
    have hC_iff := SimpleGraph.isMinimalVertexCover_iff.mp hC
    rcases hC_iff.1 hadj01 with h0 | h1
    · have hEq : C = {0} := Set.Subset.antisymm
        (hC_iff.2 hcov₀ (Set.singleton_subset_iff.mpr h0))
        (Set.singleton_subset_iff.mpr h0)
      rw [hEq, Set.ncard_singleton]
    · have hEq : C = {1} := Set.Subset.antisymm
        (hC_iff.2 hcov₁ (Set.singleton_subset_iff.mpr h1))
        (Set.singleton_subset_iff.mpr h1)
      rw [hEq, Set.ncard_singleton]
  intro C₁ C₂ hC₁ hC₂
  rw [hcard C₁ hC₁, hcard C₂ hC₂]

/-- The underlying simple graph of `erratumBipartiteDigraph` has odd vertex count `3` and hence
admits no unmixed bipartite matching. -/
theorem erratumBipartiteDigraph_not_hasUnmixedBipartiteMatching :
    ¬ HasUnmixedBipartiteMatching erratumBipartiteDigraph.toSimpleGraphInclusive := by
  intro h
  obtain ⟨s, e, _⟩ := hasUnmixedBipartiteMatching_iff.mp h
  have hcard := Fintype.card_congr e
  simp only [Fintype.card_sum, Fintype.card_fin] at hcard
  omega

/-- Combined counterexample showing that Theorem 4.17 fails for bipartite weighted oriented graphs
with isolated vertices: `(erratumBipartiteDigraph, fun _ ↦ 1)` is oriented, positive-weight,
source-normalized, bipartite, and unmixed over every field `K`, yet admits no perfect matching. -/
theorem erratum_bipartite_counterexample (K : Type*) [Field K] :
    erratumBipartiteDigraph.IsOriented ∧
    IsPosWeight (fun _ : Fin 3 ↦ 1) ∧
    IsSourceNormalized erratumBipartiteDigraph (fun _ : Fin 3 ↦ 1) ∧
    erratumBipartiteDigraph.toSimpleGraphInclusive.IsBipartite ∧
    IsUnmixedIdeal (weightedEdgeIdeal K erratumBipartiteDigraph (fun _ ↦ 1)) ∧
    ¬ HasUnmixedBipartiteMatching erratumBipartiteDigraph.toSimpleGraphInclusive :=
  ⟨erratumBipartiteDigraph_isOriented, erratumBipartiteDigraph_isPosWeight,
    erratumBipartiteDigraph_isSourceNormalized, erratumBipartiteDigraph_isBipartite,
    erratumBipartiteDigraph_isUnmixedIdeal K,
    erratumBipartiteDigraph_not_hasUnmixedBipartiteMatching⟩

end BipartiteUnmixed

end Papers.arxiv_1710_03785
