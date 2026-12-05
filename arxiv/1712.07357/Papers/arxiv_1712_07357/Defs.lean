module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. A. Makowsky, R. X. Zhang, "On P-unique
   hypergraphs", arXiv:1712.07357, https://arxiv.org/abs/1712.07357. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Combinatorics.Enumerative.Stirling
public import PaperLib.Combinatorics.Hypergraph.BergePath
public import PaperLib.Combinatorics.Hypergraph.BrokenCycle
public import PaperLib.Combinatorics.Hypergraph.Transversal
public import PaperLib.Combinatorics.Hypergraph.Uniform
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import PaperLib.Combinatorics.Enumerative.Twelvefold
import Mathlib.Algebra.Polynomial.Roots

/-!
# Foundational Hypergraph Polynomials, Uniqueness Invariants, and Counting Strategy

This module formalizes the foundational definitions, $P$-uniqueness invariants, order-$n$ labeled
and unlabeled counting functions, and Section 2 counting/asymptotic strategy lemmas for
J. A. Makowsky and R. X. Zhang, *On $P$-unique hypergraphs* (`arXiv:1712.07357v1`, Sections 1.1
and 2), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1712_07357.HypergraphPolynomial`, `IsPUnique`, `IsUniformPUnique`, `IsComplete`,
  `IsUniformComplete`: isomorphism-invariant univariate hypergraph polynomials in $\mathbb{Z}[X]$,
  $P$-uniqueness across arbitrary finite vertex sets, $r$-$P$-uniqueness, and completeness.
- `Papers.arxiv_1712_07357.LabeledHypergraph`, `labeledCount`, `labeledUniformCount`,
  `unlabeledCount`, `unlabeledUniformCount`, `uniqueCount`, `uniformUniqueCount`, `polyCount`,
  `uniformPolyCount`: labeled and unlabeled order-$n$ hypergraph counts $\overline{\mathcal{H}}(n)$,
  $\overline{\mathcal{H}}^r(n)$, $\mathcal{H}(n)$, $\mathcal{H}^r(n)$, unique-class counts
  $\mathcal{U}_P(n)$, $\mathcal{U}_P^r(n)$, and polynomial-value counts $\mathcal{B}_P(n)$,
  $\mathcal{B}_P^r(n)$.
- `Papers.arxiv_1712_07357.IsAlmostComplete`, `IsUniformAlmostComplete`,
  `IsWeaklyDistinguishing`, `IsUniformWeaklyDistinguishing`: asymptotic completeness and weak
  distinguishing predicates as $n \to \infty$.
- `Papers.arxiv_1712_07357.labeledCount_le_unlabeledCount_mul_factorial`,
  `labeledUniformCount_le_unlabeledUniformCount_mul_factorial`,
  `uniformPolyCount_le_polyCount`, `uniqueCount_le_polyCount`, `polyCount_le_unlabeledCount`,
  `uniformUniqueCount_le_uniformPolyCount`, `uniformPolyCount_le_unlabeledUniformCount`:
  orbit-counting bounds on labeled vs. unlabeled hypergraphs and structural inequalities between
  $\mathcal{U}_P$, $\mathcal{B}_P$, and $\mathcal{H}$.
- `Papers.arxiv_1712_07357.exists_monotone_tendsto_log_div_zero_not_tendsto_div_zero`,
  `tendsto_div_zero_of_tendsto_log_div_zero`, `tendsto_div_zero_of_tendsto_logb_two_div_zero`:
  counterexample to the literal bounded-denominator logarithmic ratio statement and sharp repaired
  asymptotic criterion under $g(n) \to \infty$.

## Source correspondence

- `Zhang-paper.tex` (`arXiv:1712.07357v1`):
  - Section 1.1 (`Background`, lines 88–150): `HypergraphPolynomial`, `IsPUnique`,
    `IsUniformPUnique`, `IsComplete`, `IsUniformComplete`, `unlabeledCount`,
    `unlabeledUniformCount`, `uniqueCount`, `uniformUniqueCount`, `IsAlmostComplete`,
    `IsUniformAlmostComplete`, `IsWeaklyDistinguishing`, `IsUniformWeaklyDistinguishing`.
  - Section 2 (`General strategy of the proofs`, lines 324–401): Lemma 6
    (`labeledCount_le`, `labeledCount_eq`, `labeledCount_le_unlabeledCount_mul_factorial`,
    `labeledUniformCount_le`, `labeledUniformCount_eq`,
    `labeledUniformCount_le_unlabeledUniformCount_mul_factorial`), Lemma 7
    (`uniformPolyCount_le_polyCount`, `uniqueCount_le_polyCount`, `polyCount_le_unlabeledCount`,
    `uniformUniqueCount_le_uniformPolyCount`, `uniformPolyCount_le_unlabeledUniformCount`), and
    Proposition 8 (`tendsto_div_zero_of_tendsto_log_div_zero`,
    `tendsto_div_zero_of_monotone_of_not_bddAbove`,
    `exists_monotone_tendsto_log_div_zero_not_tendsto_div_zero`).

## Formalization notes

- **Section 2, Proposition 8, lines 394–400 (`arXiv:1712.07357v1`)**: The
  compiled statement omits divergence $g(n) \to \infty$ (e.g. $f(n) = 1$, $g(n) = 2$ are
  non-decreasing with $\log f(n) / \log g(n) = 0 \to 0$ while $f(n) / g(n) = 1/2 \not\to 0$; see
  `exists_monotone_tendsto_log_div_zero_not_tendsto_div_zero`). Adding `Tendsto g atTop atTop`
  (satisfied by $\mathcal{H}(n)$ and $\mathcal{H}^r(n)$ in all downstream applications) yields the
  sharp repaired implication `tendsto_div_zero_of_tendsto_log_div_zero`.
-/

@[expose] public section

open scoped Finset Hypergraph Polynomial
open Filter Polynomial

namespace Papers.arxiv_1712_07357

/-! ### 1. Hypergraph Polynomials, Uniqueness, and Completeness -/

section HypergraphPolynomials

universe u

/-- A univariate **hypergraph polynomial** $P(H; X) \in \mathbb{Z}[X]$ assigns an integer polynomial
to every hypergraph on a ground type in `Type u` and is invariant under hypergraph isomorphisms on
finite-vertex hypergraphs. -/
@[ext]
structure HypergraphPolynomial : Type (u + 1) where
  /-- Underlying assignment $H \mapsto P(H; X) \in \mathbb{Z}[X]$. -/
  evalPoly : ∀ {V : Type u}, Hypergraph V → ℤ[X]
  /-- Isomorphic finite-vertex hypergraphs have the same polynomial. -/
  map_iso' : ∀ {V₁ V₂ : Type u} {H₁ : Hypergraph V₁} {H₂ : Hypergraph V₂},
    V(H₁).Finite → Nonempty (H₁.Iso H₂) → evalPoly H₁ = evalPoly H₂

/-- Isomorphic finite-vertex hypergraphs have equal evaluations under any `HypergraphPolynomial`. -/
theorem HypergraphPolynomial.evalPoly_eq_of_iso (P : HypergraphPolynomial.{u})
    {V₁ V₂ : Type u} {H₁ : Hypergraph V₁} {H₂ : Hypergraph V₂}
    (hV : V(H₁).Finite) (φ : H₁.Iso H₂) : P.evalPoly H₁ = P.evalPoly H₂ :=
  P.map_iso' hV ⟨φ⟩

/-- Evaluates a `HypergraphPolynomial` on a `TauCeti.UniformHypergraph r V` via `H.toHypergraph`. -/
def HypergraphPolynomial.evalUniform (P : HypergraphPolynomial.{u}) {r : ℕ} {V : Type u}
    (H : TauCeti.UniformHypergraph r V) : ℤ[X] :=
  P.evalPoly H.toHypergraph

/-- Definitional unfolding of `HypergraphPolynomial.evalUniform`. -/
@[simp, grind =]
theorem HypergraphPolynomial.evalUniform_def (P : HypergraphPolynomial.{u}) {r : ℕ} {V : Type u}
    (H : TauCeti.UniformHypergraph r V) :
    P.evalUniform H = P.evalPoly H.toHypergraph := rfl

/-- Canonical equivalence between the vertex set `V(H.toHypergraph)` and `V`. -/
def univVertexSetEquiv {r : ℕ} {V : Type*} (H : TauCeti.UniformHypergraph r V) :
    V(H.toHypergraph) ≃ V where
  toFun u := u.1
  invFun v := ⟨v, H.toHypergraph_vertexSet.symm ▸ Set.mem_univ v⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Canonical bridge from an isomorphism of `TauCeti.UniformHypergraph`s to an isomorphism of their
set-based `Hypergraph`s. -/
def uniformIsoToHypergraphIso {r : ℕ} {U V : Type*} {F : TauCeti.UniformHypergraph r U}
    {H : TauCeti.UniformHypergraph r V} (φ : F.Iso H) :
    F.toHypergraph.Iso H.toHypergraph where
  toEquiv := (univVertexSetEquiv F).trans (φ.toEquiv.trans (univVertexSetEquiv H).symm)
  map_edgeSet' := by
    ext e
    simp only [Set.mem_image, TauCeti.UniformHypergraph.toHypergraph_edgeSet, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, ⟨f, hf, rfl⟩, rfl⟩
      refine ⟨f.map φ.toEquiv.toEmbedding, φ.map_mem_edges_iff.mpr hf, ?_⟩
      ext v; simp [Hypergraph.mem_mapSet_iff, univVertexSetEquiv]
    · rintro ⟨g, hg, rfl⟩
      have hgF : g.map φ.toEquiv.symm.toEmbedding ∈ F.edges := by
        simpa using (φ.symm.map_mem_edges_iff (e := g)).mpr hg
      refine ⟨((g.map φ.toEquiv.symm.toEmbedding : Finset U) : Set U),
        ⟨g.map φ.toEquiv.symm.toEmbedding, hgF, rfl⟩, ?_⟩
      ext v
      simp only [Hypergraph.mem_mapSet_iff, Finset.mem_coe, Finset.mem_map, Equiv.coe_toEmbedding,
        univVertexSetEquiv, Equiv.trans_apply, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
      exact ⟨fun ⟨u, ⟨w, hw, huw⟩, huv⟩ ↦ by
          have hwv : w = v := by simpa [← huw] using huv
          exact hwv ▸ hw,
        fun hv ↦ ⟨⟨φ.toEquiv.symm v, F.toHypergraph_vertexSet.symm ▸ Set.mem_univ _⟩,
          ⟨v, hv, rfl⟩, φ.toEquiv.apply_symm_apply v⟩⟩

/-- Inverse bridge from an isomorphism `F.toHypergraph.Iso H.toHypergraph` to `F.Iso H`. -/
noncomputable def hypergraphIsoToUniformIso {r : ℕ} {U V : Type*}
    {F : TauCeti.UniformHypergraph r U} {H : TauCeti.UniformHypergraph r V}
    (ψ : F.toHypergraph.Iso H.toHypergraph) : F.Iso H where
  toEquiv := (univVertexSetEquiv F).symm.trans (ψ.toEquiv.trans (univVertexSetEquiv H))
  mem_edges_iff e _ := by
    have hsub : (e : Set U) ⊆ V(F.toHypergraph) := fun x _ ↦
      F.toHypergraph_vertexSet.symm ▸ Set.mem_univ x
    rw [← TauCeti.UniformHypergraph.coe_mem_toHypergraph_edgeSet,
      ← TauCeti.UniformHypergraph.coe_mem_toHypergraph_edgeSet,
      ← ψ.mapSet_mem_edgeSet_iff hsub]
    have heq : ((e.map ((univVertexSetEquiv F).symm.trans
        (ψ.toEquiv.trans (univVertexSetEquiv H))).toEmbedding : Finset V) : Set V) =
        Hypergraph.mapSet ψ.toEquiv (e : Set U) := by
      ext v
      simp only [Finset.mem_coe, Finset.mem_map, Equiv.coe_toEmbedding, Hypergraph.mem_mapSet_iff,
        univVertexSetEquiv, Equiv.trans_apply, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
      exact ⟨fun ⟨u, hu, huv⟩ ↦ ⟨⟨u, F.toHypergraph_vertexSet.symm ▸ Set.mem_univ u⟩, hu, huv⟩,
        fun ⟨u, hu, huv⟩ ↦ ⟨u.1, hu, huv⟩⟩
    rw [heq]

/-- Two `r`-uniform hypergraphs `F` and `H` are isomorphic as `TauCeti.UniformHypergraph`s if and
only if their set-based hypergraphs `F.toHypergraph` and `H.toHypergraph` are isomorphic. -/
theorem uniformIsIso_iff_nonempty_toHypergraph_iso {r : ℕ} {U V : Type*}
    (F : TauCeti.UniformHypergraph r U) (H : TauCeti.UniformHypergraph r V) :
    F.IsIso H ↔ Nonempty (F.toHypergraph.Iso H.toHypergraph) := by
  rw [TauCeti.UniformHypergraph.isIso_iff]
  exact ⟨fun ⟨φ⟩ ↦ ⟨uniformIsoToHypergraphIso φ⟩, fun ⟨ψ⟩ ↦ ⟨hypergraphIsoToUniformIso ψ⟩⟩

/-- Isomorphic `r`-uniform hypergraphs on finite vertex types have equal polynomial evaluations. -/
theorem HypergraphPolynomial.evalUniform_eq_of_isIso (P : HypergraphPolynomial.{u}) {r : ℕ}
    {U V : Type u} [Finite U] {F : TauCeti.UniformHypergraph r U}
    {H : TauCeti.UniformHypergraph r V} (h : F.IsIso H) :
    P.evalUniform F = P.evalUniform H :=
  P.map_iso' (Set.toFinite _) ((uniformIsIso_iff_nonempty_toHypergraph_iso F H).mp h)

/-- Helper showing that hypergraph isomorphisms preserve vertex-set finiteness. -/
theorem finite_vertexSet_of_iso {V₁ V₂ : Type u} {H₁ : Hypergraph V₁} {H₂ : Hypergraph V₂}
    (φ : H₁.Iso H₂) : V(H₁).Finite ↔ V(H₂).Finite := by
  rw [← Set.finite_coe_iff, ← Set.finite_coe_iff]
  exact ⟨fun _ ↦ Finite.of_equiv V(H₁) φ.toEquiv, fun _ ↦ Finite.of_equiv V(H₂) φ.toEquiv.symm⟩

/-- A hypergraph `H` is **$P$-unique** if `V(H)` is finite and every finite-vertex hypergraph `H₁`
with $P(H_1; X) = P(H; X)$ is isomorphic to `H`. -/
def IsPUnique (P : HypergraphPolynomial.{u}) {V : Type u} (H : Hypergraph V) : Prop :=
  V(H).Finite ∧ ∀ {W : Type u} (H₁ : Hypergraph W),
    V(H₁).Finite → P.evalPoly H₁ = P.evalPoly H → Nonempty (H₁.Iso H)

/-- Definitional unfolding of `IsPUnique`. -/
lemma isPUnique_def (P : HypergraphPolynomial.{u}) {V : Type u} (H : Hypergraph V) :
    IsPUnique P H ↔ V(H).Finite ∧ ∀ {W : Type u} (H₁ : Hypergraph W),
      V(H₁).Finite → P.evalPoly H₁ = P.evalPoly H → Nonempty (H₁.Iso H) := Iff.rfl

/-- Every $P$-unique hypergraph has finite vertex set. -/
theorem IsPUnique.finite_vertexSet {P : HypergraphPolynomial.{u}} {V : Type u} {H : Hypergraph V}
    (h : IsPUnique P H) : V(H).Finite := h.1

/-- $P$-uniqueness transfers across hypergraph isomorphisms. -/
theorem IsPUnique.of_iso {P : HypergraphPolynomial.{u}} {V₁ V₂ : Type u}
    {H₁ : Hypergraph V₁} {H₂ : Hypergraph V₂} (φ : H₁.Iso H₂) (h₁ : IsPUnique P H₁) :
    IsPUnique P H₂ := by
  refine ⟨(finite_vertexSet_of_iso φ).mp h₁.1, fun H' hV' heq ↦ ?_⟩
  rw [← P.evalPoly_eq_of_iso h₁.1 φ] at heq
  exact let ⟨ψ⟩ := h₁.2 H' hV' heq; ⟨ψ.trans φ⟩

/-- Isomorphism invariance equivalence for `IsPUnique`. -/
theorem Iso.isPUnique_iff {P : HypergraphPolynomial.{u}} {V₁ V₂ : Type u}
    {H₁ : Hypergraph V₁} {H₂ : Hypergraph V₂} (φ : H₁.Iso H₂) :
    IsPUnique P H₁ ↔ IsPUnique P H₂ :=
  ⟨IsPUnique.of_iso φ, IsPUnique.of_iso φ.symm⟩

/-- A hypergraph `H` is **$r$-$P$-unique** if `V(H)` is finite, `H` is $r$-uniform, and every
finite-vertex $r$-uniform hypergraph `H₁` with $P(H_1; X) = P(H; X)$ is isomorphic to `H`. -/
def IsUniformPUnique (r : ℕ) (P : HypergraphPolynomial.{u}) {V : Type u}
    (H : Hypergraph V) : Prop :=
  V(H).Finite ∧ H.IsUniform r ∧ ∀ {W : Type u} (H₁ : Hypergraph W),
    V(H₁).Finite → H₁.IsUniform r → P.evalPoly H₁ = P.evalPoly H → Nonempty (H₁.Iso H)

/-- Definitional unfolding of `IsUniformPUnique`. -/
lemma isUniformPUnique_def (r : ℕ) (P : HypergraphPolynomial.{u}) {V : Type u}
    (H : Hypergraph V) :
    IsUniformPUnique r P H ↔ V(H).Finite ∧ H.IsUniform r ∧ ∀ {W : Type u} (H₁ : Hypergraph W),
      V(H₁).Finite → H₁.IsUniform r → P.evalPoly H₁ = P.evalPoly H → Nonempty (H₁.Iso H) :=
  Iff.rfl

/-- Every $P$-unique hypergraph that is $r$-uniform is also $r$-$P$-unique. -/
theorem IsPUnique.isUniformPUnique {r : ℕ} {P : HypergraphPolynomial.{u}} {V : Type u}
    {H : Hypergraph V} (h : IsPUnique P H) (hu : H.IsUniform r) :
    IsUniformPUnique r P H :=
  ⟨h.1, hu, fun H₁ hV₁ _ heq ↦ h.2 H₁ hV₁ heq⟩

/-- $r$-$P$-uniqueness transfers across hypergraph isomorphisms. -/
theorem IsUniformPUnique.of_iso {r : ℕ} {P : HypergraphPolynomial.{u}} {V₁ V₂ : Type u}
    {H₁ : Hypergraph V₁} {H₂ : Hypergraph V₂} (φ : H₁.Iso H₂) (h₁ : IsUniformPUnique r P H₁) :
    IsUniformPUnique r P H₂ := by
  refine ⟨(finite_vertexSet_of_iso φ).mp h₁.1, φ.isUniform h₁.2.1, fun H' hV' hu' heq ↦ ?_⟩
  rw [← P.evalPoly_eq_of_iso h₁.1 φ] at heq
  exact let ⟨ψ⟩ := h₁.2.2 H' hV' hu' heq; ⟨ψ.trans φ⟩

/-- Isomorphism invariance equivalence for `IsUniformPUnique`. -/
theorem Iso.isUniformPUnique_iff {r : ℕ} {P : HypergraphPolynomial.{u}} {V₁ V₂ : Type u}
    {H₁ : Hypergraph V₁} {H₂ : Hypergraph V₂} (φ : H₁.Iso H₂) :
    IsUniformPUnique r P H₁ ↔ IsUniformPUnique r P H₂ :=
  ⟨IsUniformPUnique.of_iso φ, IsUniformPUnique.of_iso φ.symm⟩

/-- A hypergraph polynomial `P` is **complete** if every finite-vertex hypergraph is $P$-unique. -/
def IsComplete (P : HypergraphPolynomial.{u}) : Prop :=
  ∀ {V : Type u} (H : Hypergraph V), V(H).Finite → IsPUnique P H

/-- Definitional unfolding of `IsComplete`. -/
lemma isComplete_def (P : HypergraphPolynomial.{u}) :
    IsComplete P ↔ ∀ {V : Type u} (H : Hypergraph V), V(H).Finite → IsPUnique P H := Iff.rfl

/-- A hypergraph polynomial `P` is **complete on $r$-uniform hypergraphs** if every finite-vertex
$r$-uniform hypergraph is $r$-$P$-unique. -/
def IsUniformComplete (r : ℕ) (P : HypergraphPolynomial.{u}) : Prop :=
  ∀ {V : Type u} (H : Hypergraph V), V(H).Finite → H.IsUniform r → IsUniformPUnique r P H

/-- Definitional unfolding of `IsUniformComplete`. -/
lemma isUniformComplete_def (r : ℕ) (P : HypergraphPolynomial.{u}) :
    IsUniformComplete r P ↔
      ∀ {V : Type u} (H : Hypergraph V), V(H).Finite → H.IsUniform r → IsUniformPUnique r P H :=
  Iff.rfl

/-- Every complete hypergraph polynomial is complete on $r$-uniform hypergraphs for every $r$. -/
theorem IsComplete.isUniformComplete {P : HypergraphPolynomial.{u}} (h : IsComplete P) (r : ℕ) :
    IsUniformComplete r P :=
  fun H hV hu ↦ (h H hV).isUniformPUnique hu

end HypergraphPolynomials

/-! ### 2. Spanning Reductions, Labeled/Unlabeled Order-$n$ Counts, and Asymptotic Limits -/

section OrderNCounts

private lemma exists_spanning_fin_iso {W : Type*} (H : Hypergraph W) (hV : V(H).Finite) :
    ∃ (H' : Hypergraph (Fin V(H).ncard)), V(H') = Set.univ ∧ Nonempty (H.Iso H') := by
  have : Finite V(H) := hV.to_subtype
  let e : V(H) ≃ Fin V(H).ncard := (Nat.card_coe_set_eq V(H)) ▸ Finite.equivFin V(H)
  exact ⟨H.transportToUniv e, rfl, ⟨H.transportToUnivIso e⟩⟩

/-- Reduction of `IsPUnique` in `Type 0` to spanning hypergraphs on `Fin m` across all `m : ℕ`. -/
theorem isPUnique_iff_forall_fin (P : HypergraphPolynomial.{0}) {V : Type}
    {H : Hypergraph V} (hV : V(H).Finite) :
    IsPUnique P H ↔ ∀ (m : ℕ) (H₁ : Hypergraph (Fin m)),
      V(H₁) = Set.univ → P.evalPoly H₁ = P.evalPoly H → Nonempty (H₁.Iso H) := by
  refine ⟨fun h m H₁ _ heq ↦ h.2 H₁ (Set.toFinite _) heq, fun h ↦ ⟨hV, fun H₁ hV₁ heq ↦ ?_⟩⟩
  obtain ⟨H', hspan, ⟨φ⟩⟩ := exists_spanning_fin_iso H₁ hV₁
  obtain ⟨ψ⟩ := h V(H₁).ncard H' hspan ((P.evalPoly_eq_of_iso hV₁ φ).symm.trans heq)
  exact ⟨φ.trans ψ⟩

/-- Reduction of `IsUniformPUnique` in `Type 0` to spanning $r$-uniform hypergraphs on `Fin m`. -/
theorem isUniformPUnique_iff_forall_fin (r : ℕ) (P : HypergraphPolynomial.{0}) {V : Type}
    {H : Hypergraph V} (hV : V(H).Finite) (hu : H.IsUniform r) :
    IsUniformPUnique r P H ↔ ∀ (m : ℕ) (H₁ : Hypergraph (Fin m)),
      V(H₁) = Set.univ → H₁.IsUniform r → P.evalPoly H₁ = P.evalPoly H → Nonempty (H₁.Iso H) := by
  refine ⟨fun h m H₁ _ hu₁ heq ↦ h.2.2 H₁ (Set.toFinite _) hu₁ heq,
    fun h ↦ ⟨hV, hu, fun H₁ hV₁ hu₁ heq ↦ ?_⟩⟩
  obtain ⟨H', hspan, ⟨φ⟩⟩ := exists_spanning_fin_iso H₁ hV₁
  obtain ⟨ψ⟩ := h V(H₁).ncard H' hspan (φ.isUniform hu₁)
    ((P.evalPoly_eq_of_iso hV₁ φ).symm.trans heq)
  exact ⟨φ.trans ψ⟩

/-- Equivalence of `IsUniformPUnique` on `F : TauCeti.UniformHypergraph r (Fin n)` with uniqueness
among all `TauCeti.UniformHypergraph r (Fin m)` across arbitrary finite orders `m : ℕ`. -/
theorem isUniformPUnique_toHypergraph_iff (r : ℕ) (P : HypergraphPolynomial.{0}) {n : ℕ}
    (F : TauCeti.UniformHypergraph r (Fin n)) :
    IsUniformPUnique r P F.toHypergraph ↔
      ∀ (m : ℕ) (G : TauCeti.UniformHypergraph r (Fin m)),
        P.evalUniform G = P.evalUniform F → G.IsIso F := by
  rw [isUniformPUnique_iff_forall_fin r P (Set.toFinite _) F.isUniform_toHypergraph]
  refine ⟨fun h m G heq ↦ (uniformIsIso_iff_nonempty_toHypergraph_iso G F).mpr
    (h m G.toHypergraph G.toHypergraph_vertexSet G.isUniform_toHypergraph heq),
    fun h m H₁ hs hu heq ↦ ?_⟩
  let G := (TauCeti.UniformHypergraph.equivSpanningUniform r).symm ⟨H₁, hs, hu⟩
  have hGH₁ : G.toHypergraph = H₁ :=
    congrArg Subtype.val ((TauCeti.UniformHypergraph.equivSpanningUniform r).apply_symm_apply _)
  simpa [hGH₁] using (uniformIsIso_iff_nonempty_toHypergraph_iso G F).mp
    (h m G (by simpa [HypergraphPolynomial.evalUniform, hGH₁] using heq))

/-- The carrier $\mathfrak{H}_n$ of **labeled hypergraphs of order $n$**: spanning hypergraphs on
`Fin n`. -/
abbrev LabeledHypergraph (n : ℕ) : Type :=
  {H : Hypergraph (Fin n) // V(H) = Set.univ}

/-- Canonical bijection between `LabeledHypergraph n` and `Set (Set (Fin n))`. -/
def labeledHypergraphEquivSet (n : ℕ) : LabeledHypergraph n ≃ Set (Set (Fin n)) where
  toFun H := E(H.1)
  invFun E := ⟨{ vertexSet := Set.univ, edgeSet := E,
                 subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ }, rfl⟩
  left_inv H := Subtype.ext (Hypergraph.ext H.2.symm rfl)
  right_inv _ := rfl

/-- Finite ground type `Fin n` equips `LabeledHypergraph n` with finiteness. -/
theorem finiteLabeledHypergraph (n : ℕ) : Finite (LabeledHypergraph n) :=
  Finite.of_equiv (Set (Set (Fin n))) (labeledHypergraphEquivSet n).symm

/-- The carrier $\mathfrak{H}_n^r$ of **labeled $r$-uniform hypergraphs of order $n$**. -/
abbrev LabeledUniformHypergraph (r n : ℕ) : Type :=
  TauCeti.UniformHypergraph r (Fin n)

/-- Canonical bijection between `TauCeti.UniformHypergraph r V` and subsets of
`Finset.univ.powersetCard r`. -/
def uniformHypergraphEquivPowerset {r : ℕ} {V : Type*} [Fintype V] :
    TauCeti.UniformHypergraph r V ≃
      {E : Finset (Finset V) // E ⊆ Finset.univ.powersetCard r} where
  toFun H := ⟨H.edges, H.edges_subset_powersetCard⟩
  invFun E := ⟨E.1, fun _ he ↦ (Finset.mem_powersetCard.mp (E.2 he)).2⟩
  left_inv _ := TauCeti.UniformHypergraph.ext rfl
  right_inv _ := Subtype.ext rfl

/-- Finite vertex type `V` equips `TauCeti.UniformHypergraph r V` with finiteness. -/
theorem finiteUniformHypergraph {r : ℕ} {V : Type*} [Finite V] :
    Finite (TauCeti.UniformHypergraph r V) := by
  let _ : Fintype V := Fintype.ofFinite V
  exact Finite.of_equiv _ uniformHypergraphEquivPowerset.symm

/-- Number $\overline{\mathcal{H}}(n)$ of labeled hypergraphs on $n$ vertices. -/
noncomputable def labeledCount (n : ℕ) : ℕ := Nat.card (LabeledHypergraph n)

/-- Definitional unfolding of `labeledCount`. -/
lemma labeledCount_def (n : ℕ) : labeledCount n = Nat.card (LabeledHypergraph n) := rfl

/-- Exact formula $\overline{\mathcal{H}}(n) = 2^{2^n}$ for the number of labeled hypergraphs on
$n$ vertices. -/
@[simp, grind =]
theorem labeledCount_eq (n : ℕ) : labeledCount n = 2 ^ (2 ^ n) := by
  classical
  rw [labeledCount_def, Nat.card_congr (labeledHypergraphEquivSet n), Nat.card_eq_fintype_card,
    Fintype.card_set, Fintype.card_set, Fintype.card_fin]

/-- Number $\overline{\mathcal{H}}^r(n)$ of labeled $r$-uniform hypergraphs on $n$ vertices. -/
noncomputable def labeledUniformCount (r n : ℕ) : ℕ :=
  Nat.card (TauCeti.UniformHypergraph r (Fin n))

/-- Definitional unfolding of `labeledUniformCount`. -/
lemma labeledUniformCount_def (r n : ℕ) :
    labeledUniformCount r n = Nat.card (TauCeti.UniformHypergraph r (Fin n)) := rfl

/-- Exact formula $\overline{\mathcal{H}}^r(n) = 2^{\binom{n}{r}}$ for the number of labeled
$r$-uniform hypergraphs on $n$ vertices. -/
@[simp, grind =]
theorem labeledUniformCount_eq (r n : ℕ) : labeledUniformCount r n = 2 ^ n.choose r := by
  classical
  have heq : {E : Finset (Finset (Fin n)) // E ⊆ Finset.univ.powersetCard r} ≃
      (Finset.univ.powersetCard r : Finset (Finset (Fin n))).powerset :=
    Equiv.subtypeEquivRight fun _ ↦ Finset.mem_powerset.symm
  rw [labeledUniformCount_def, Nat.card_congr uniformHypergraphEquivPowerset,
    Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_powerset,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Setoid of hypergraph isomorphism on `LabeledHypergraph n`. -/
def labeledIsoSetoid (n : ℕ) : Setoid (LabeledHypergraph n) where
  r H₁ H₂ := Nonempty (H₁.1.Iso H₂.1)
  iseqv := ⟨fun H ↦ ⟨Hypergraph.Iso.refl H.1⟩, fun ⟨φ⟩ ↦ ⟨φ.symm⟩, fun ⟨φ⟩ ⟨ψ⟩ ↦ ⟨φ.trans ψ⟩⟩

/-- Setoid of uniform hypergraph isomorphism on `TauCeti.UniformHypergraph r (Fin n)`. -/
def uniformIsoSetoid (r n : ℕ) : Setoid (TauCeti.UniformHypergraph r (Fin n)) where
  r := TauCeti.UniformHypergraph.IsIso
  iseqv := TauCeti.UniformHypergraph.isIso_equivalence

/-- Number $\mathcal{H}(n)$ of non-isomorphic hypergraphs on $n$ vertices. -/
noncomputable def unlabeledCount (n : ℕ) : ℕ := Nat.card (Quotient (labeledIsoSetoid n))

/-- Definitional unfolding of `unlabeledCount`. -/
lemma unlabeledCount_def (n : ℕ) : unlabeledCount n = Nat.card (Quotient (labeledIsoSetoid n)) :=
  rfl

/-- Positivity $\mathcal{H}(n) > 0$ for all $n \in \mathbb{N}$. -/
theorem unlabeledCount_pos (n : ℕ) : 0 < unlabeledCount n := by
  let _ : Finite (LabeledHypergraph n) := finiteLabeledHypergraph n
  rw [unlabeledCount_def]
  have : Nonempty (Quotient (labeledIsoSetoid n)) :=
    ⟨Quotient.mk _ ⟨Hypergraph.trivialOn Set.univ, rfl⟩⟩
  exact Nat.card_pos

/-- Number $\mathcal{H}^r(n)$ of non-isomorphic $r$-uniform hypergraphs on $n$ vertices. -/
noncomputable def unlabeledUniformCount (r n : ℕ) : ℕ :=
  Nat.card (Quotient (uniformIsoSetoid r n))

/-- Definitional unfolding of `unlabeledUniformCount`. -/
lemma unlabeledUniformCount_def (r n : ℕ) :
    unlabeledUniformCount r n = Nat.card (Quotient (uniformIsoSetoid r n)) := rfl

/-- Positivity $\mathcal{H}^r(n) > 0$ for all $r, n \in \mathbb{N}$. -/
theorem unlabeledUniformCount_pos (r n : ℕ) : 0 < unlabeledUniformCount r n := by
  let _ : Finite (TauCeti.UniformHypergraph r (Fin n)) := finiteUniformHypergraph
  rw [unlabeledUniformCount_def]
  have : Nonempty (Quotient (uniformIsoSetoid r n)) :=
    ⟨Quotient.mk _ (TauCeti.UniformHypergraph.empty r (Fin n))⟩
  exact Nat.card_pos

/-- Well-defined `IsPUnique` predicate on isomorphism classes in `Quotient (labeledIsoSetoid n)`. -/
def IsClassPUnique (P : HypergraphPolynomial.{0}) {n : ℕ} :
    Quotient (labeledIsoSetoid n) → Prop :=
  Quotient.lift (fun H : LabeledHypergraph n ↦ IsPUnique P H.1)
    fun _ _ ⟨φ⟩ ↦ propext (Iso.isPUnique_iff φ)

@[simp]
theorem isClassPUnique_mk (P : HypergraphPolynomial.{0}) {n : ℕ} (H : LabeledHypergraph n) :
    IsClassPUnique P (Quotient.mk (labeledIsoSetoid n) H) ↔ IsPUnique P H.1 := Iff.rfl

/-- Well-defined `IsUniformPUnique` predicate on `Quotient (uniformIsoSetoid r n)`. -/
def IsClassUniformPUnique (r : ℕ) (P : HypergraphPolynomial.{0}) {n : ℕ} :
    Quotient (uniformIsoSetoid r n) → Prop :=
  Quotient.lift (fun H : TauCeti.UniformHypergraph r (Fin n) ↦ IsUniformPUnique r P H.toHypergraph)
    fun F G hFG ↦ let ⟨φ⟩ := (uniformIsIso_iff_nonempty_toHypergraph_iso F G).mp hFG;
      propext (Iso.isUniformPUnique_iff φ)

@[simp]
theorem isClassUniformPUnique_mk (r : ℕ) (P : HypergraphPolynomial.{0}) {n : ℕ}
    (H : TauCeti.UniformHypergraph r (Fin n)) :
    IsClassUniformPUnique r P (Quotient.mk (uniformIsoSetoid r n) H) ↔
      IsUniformPUnique r P H.toHypergraph := Iff.rfl

/-- Number $\mathcal{U}_P(n)$ of non-isomorphic $P$-unique hypergraphs on $n$ vertices. -/
noncomputable def uniqueCount (P : HypergraphPolynomial.{0}) (n : ℕ) : ℕ :=
  Nat.card {C : Quotient (labeledIsoSetoid n) // IsClassPUnique P C}

/-- Definitional unfolding of `uniqueCount`. -/
lemma uniqueCount_def (P : HypergraphPolynomial.{0}) (n : ℕ) :
    uniqueCount P n = Nat.card {C : Quotient (labeledIsoSetoid n) // IsClassPUnique P C} := rfl

/-- Number $\mathcal{U}_P^r(n)$ of non-isomorphic $r$-$P$-unique $r$-uniform hypergraphs on $n$
vertices. -/
noncomputable def uniformUniqueCount (r : ℕ) (P : HypergraphPolynomial.{0}) (n : ℕ) : ℕ :=
  Nat.card {C : Quotient (uniformIsoSetoid r n) // IsClassUniformPUnique r P C}

/-- Definitional unfolding of `uniformUniqueCount`. -/
lemma uniformUniqueCount_def (r : ℕ) (P : HypergraphPolynomial.{0}) (n : ℕ) :
    uniformUniqueCount r P n =
      Nat.card {C : Quotient (uniformIsoSetoid r n) // IsClassUniformPUnique r P C} := rfl

/-- Number $\mathcal{B}_P(n)$ of distinct polynomials $P(H; X)$ realized by hypergraphs $H$ of
order $n$. -/
noncomputable def polyCount (P : HypergraphPolynomial.{0}) (n : ℕ) : ℕ :=
  Nat.card (Set.range fun H : LabeledHypergraph n ↦ P.evalPoly H.1)

/-- Definitional unfolding of `polyCount`. -/
lemma polyCount_def (P : HypergraphPolynomial.{0}) (n : ℕ) :
    polyCount P n = Nat.card (Set.range fun H : LabeledHypergraph n ↦ P.evalPoly H.1) := rfl

/-- Number $\mathcal{B}_P^r(n)$ of distinct polynomials $P(H; X)$ realized by $r$-uniform
hypergraphs $H$ of order $n$. -/
noncomputable def uniformPolyCount (r : ℕ) (P : HypergraphPolynomial.{0}) (n : ℕ) : ℕ :=
  Nat.card (Set.range fun H : TauCeti.UniformHypergraph r (Fin n) ↦ P.evalPoly H.toHypergraph)

/-- Definitional unfolding of `uniformPolyCount`. -/
lemma uniformPolyCount_def (r : ℕ) (P : HypergraphPolynomial.{0}) (n : ℕ) :
    uniformPolyCount r P n =
      Nat.card (Set.range fun H : TauCeti.UniformHypergraph r (Fin n) ↦
        P.evalPoly H.toHypergraph) := rfl

/-- A hypergraph polynomial $P$ is **almost complete** if
$\lim_{n \to \infty} \mathcal{U}_P(n) / \mathcal{H}(n) = 1$. -/
def IsAlmostComplete (P : HypergraphPolynomial.{0}) : Prop :=
  Tendsto (fun n : ℕ ↦ (uniqueCount P n : ℝ) / (unlabeledCount n : ℝ)) atTop (nhds 1)

/-- Definitional unfolding of `IsAlmostComplete`. -/
lemma isAlmostComplete_def (P : HypergraphPolynomial.{0}) :
    IsAlmostComplete P ↔
      Tendsto (fun n : ℕ ↦ (uniqueCount P n : ℝ) / (unlabeledCount n : ℝ)) atTop (nhds 1) :=
  Iff.rfl

/-- A hypergraph polynomial $P$ is **almost complete on $r$-uniform hypergraphs** if
$\lim_{n \to \infty} \mathcal{U}_P^r(n) / \mathcal{H}^r(n) = 1$. -/
def IsUniformAlmostComplete (r : ℕ) (P : HypergraphPolynomial.{0}) : Prop :=
  Tendsto (fun n : ℕ ↦ (uniformUniqueCount r P n : ℝ) / (unlabeledUniformCount r n : ℝ))
    atTop (nhds 1)

/-- Definitional unfolding of `IsUniformAlmostComplete`. -/
lemma isUniformAlmostComplete_def (r : ℕ) (P : HypergraphPolynomial.{0}) :
    IsUniformAlmostComplete r P ↔
      Tendsto (fun n : ℕ ↦ (uniformUniqueCount r P n : ℝ) / (unlabeledUniformCount r n : ℝ))
        atTop (nhds 1) := Iff.rfl

/-- A hypergraph polynomial $P$ is **weakly distinguishing** if
$\lim_{n \to \infty} \mathcal{U}_P(n) / \mathcal{H}(n) = 0$. -/
def IsWeaklyDistinguishing (P : HypergraphPolynomial.{0}) : Prop :=
  Tendsto (fun n : ℕ ↦ (uniqueCount P n : ℝ) / (unlabeledCount n : ℝ)) atTop (nhds 0)

/-- Definitional unfolding of `IsWeaklyDistinguishing`. -/
lemma isWeaklyDistinguishing_def (P : HypergraphPolynomial.{0}) :
    IsWeaklyDistinguishing P ↔
      Tendsto (fun n : ℕ ↦ (uniqueCount P n : ℝ) / (unlabeledCount n : ℝ)) atTop (nhds 0) :=
  Iff.rfl

/-- A hypergraph polynomial $P$ is **weakly distinguishing on $r$-uniform hypergraphs** if
$\lim_{n \to \infty} \mathcal{U}_P^r(n) / \mathcal{H}^r(n) = 0$. -/
def IsUniformWeaklyDistinguishing (r : ℕ) (P : HypergraphPolynomial.{0}) : Prop :=
  Tendsto (fun n : ℕ ↦ (uniformUniqueCount r P n : ℝ) / (unlabeledUniformCount r n : ℝ))
    atTop (nhds 0)

/-- Definitional unfolding of `IsUniformWeaklyDistinguishing`. -/
lemma isUniformWeaklyDistinguishing_def (r : ℕ) (P : HypergraphPolynomial.{0}) :
    IsUniformWeaklyDistinguishing r P ↔
      Tendsto (fun n : ℕ ↦ (uniformUniqueCount r P n : ℝ) / (unlabeledUniformCount r n : ℝ))
        atTop (nhds 0) := Iff.rfl

end OrderNCounts

/-! ### 3. Section 2 Lemmas (6 and 7) and Repaired Proposition 8 -/

section LabeledAndStrategyLemmas

/-- **Lemma 6(i)**: $\overline{\mathcal{H}}(n) \le 2^{2^n}$. -/
theorem labeledCount_le (n : ℕ) : labeledCount n ≤ 2 ^ (2 ^ n) :=
  (labeledCount_eq n).le

/-- **Lemma 6(iii)**: $\overline{\mathcal{H}}^r(n) \le 2^{\binom{n}{r}}$. -/
theorem labeledUniformCount_le (r n : ℕ) : labeledUniformCount r n ≤ 2 ^ n.choose r :=
  (labeledUniformCount_eq r n).le

private def permLabeled (n : ℕ) (σ : Equiv.Perm (Fin n)) (H : LabeledHypergraph n) :
    LabeledHypergraph n :=
  ⟨{ vertexSet := Set.univ
     edgeSet := (fun e : Set (Fin n) ↦ σ '' e) '' E(H.1)
     subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ }, rfl⟩

private def spanningVertexEquiv {n : ℕ} (H : LabeledHypergraph n) : V(H.1) ≃ Fin n where
  toFun u := u.1
  invFun x := ⟨x, H.2.symm ▸ Set.mem_univ x⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma iso_permLabeled_iff {n : ℕ} (H₁ H₂ : LabeledHypergraph n) :
    Nonempty (H₁.1.Iso H₂.1) ↔ ∃ σ : Equiv.Perm (Fin n), permLabeled n σ H₁ = H₂ := by
  constructor
  · rintro ⟨φ⟩
    let σ : Equiv.Perm (Fin n) :=
      (spanningVertexEquiv H₁).symm.trans (φ.toEquiv.trans (spanningVertexEquiv H₂))
    refine ⟨σ, Subtype.ext <| Hypergraph.ext H₂.2.symm ?_⟩
    rw [← φ.map_edgeSet]
    ext f
    simp only [permLabeled, Set.mem_image]
    have hmap : ∀ e : Set (Fin n), e ⊆ V(H₁.1) → Hypergraph.mapSet φ.toEquiv e = σ '' e := by
      intro e he
      ext y
      simp only [Hypergraph.mem_mapSet_iff, Set.mem_image]
      constructor
      · rintro ⟨u, hu, rfl⟩
        refine ⟨u.1, hu, ?_⟩
        change (spanningVertexEquiv H₂) (φ.toEquiv ((spanningVertexEquiv H₁).symm
          (spanningVertexEquiv H₁ u))) = _
        simp [spanningVertexEquiv]
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨x, he hx⟩, hx, rfl⟩
    refine ⟨fun ⟨e, he, h⟩ ↦ ⟨e, he, ?_⟩, fun ⟨e, he, h⟩ ↦ ⟨e, he, ?_⟩⟩
    · rw [← h, hmap e (H₁.1.subset_vertexSet_of_mem_edgeSet he)]
    · rw [← h, hmap e (H₁.1.subset_vertexSet_of_mem_edgeSet he)]
  · rintro ⟨σ, rfl⟩
    let ψ : V(H₁.1) ≃ V((permLabeled n σ H₁).1) :=
      (spanningVertexEquiv H₁).trans (σ.trans (spanningVertexEquiv (permLabeled n σ H₁)).symm)
    have hmap : ∀ e : Set (Fin n), e ⊆ V(H₁.1) → Hypergraph.mapSet ψ e = σ '' e := by
      intro e he
      ext y
      simp only [Hypergraph.mem_mapSet_iff, Set.mem_image, ψ, spanningVertexEquiv,
        Equiv.trans_apply, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
      exact ⟨fun ⟨u, hu, huv⟩ ↦ ⟨u.1, hu, huv⟩, fun ⟨x, hx, hxy⟩ ↦ ⟨⟨x, he hx⟩, hx, hxy⟩⟩
    refine ⟨{ toEquiv := ψ, map_edgeSet' := ?_ }⟩
    ext f
    simp only [Set.mem_image, permLabeled]
    refine ⟨fun ⟨e, he, h⟩ ↦ ⟨e, he, ?_⟩, fun ⟨e, he, h⟩ ↦ ⟨e, he, ?_⟩⟩
    · rw [← h]; exact (hmap e (H₁.1.subset_vertexSet_of_mem_edgeSet he)).symm
    · rw [← h]; exact hmap e (H₁.1.subset_vertexSet_of_mem_edgeSet he)

/-- **Lemma 6(ii)**: $\overline{\mathcal{H}}(n) \le \mathcal{H}(n) \cdot n!$. -/
theorem labeledCount_le_unlabeledCount_mul_factorial (n : ℕ) :
    labeledCount n ≤ unlabeledCount n * n.factorial := by
  classical
  let _ : Finite (LabeledHypergraph n) := finiteLabeledHypergraph n
  let _ : Fintype (LabeledHypergraph n) := Fintype.ofFinite _
  let _ : Fintype (Quotient (labeledIsoSetoid n)) := Fintype.ofFinite _
  have hunl : unlabeledCount n = Fintype.card (Quotient (labeledIsoSetoid n)) := by
    rw [unlabeledCount_def, Nat.card_eq_fintype_card]
  rw [labeledCount_def, Nat.card_eq_fintype_card, hunl, ← Finset.card_univ,
    Finset.card_eq_sum_card_fiberwise (f := Quotient.mk (labeledIsoSetoid n))
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  calc
    ∑ C : Quotient (labeledIsoSetoid n),
        #(Finset.univ.filter fun H : LabeledHypergraph n ↦
          Quotient.mk (labeledIsoSetoid n) H = C)
        ≤ ∑ _C : Quotient (labeledIsoSetoid n), n.factorial := by
          refine Finset.sum_le_sum fun C _ ↦ ?_
          obtain ⟨H₀, rfl⟩ := Quotient.exists_rep C
          have hsub : (Finset.univ.filter fun H : LabeledHypergraph n ↦
              Quotient.mk (labeledIsoSetoid n) H = Quotient.mk (labeledIsoSetoid n) H₀) ⊆
              Finset.univ.image (fun σ : Equiv.Perm (Fin n) ↦ permLabeled n σ H₀) := fun H hH ↦ by
            obtain ⟨σ, rfl⟩ :=
              (iso_permLabeled_iff H₀ H).mp (Quotient.exact (Finset.mem_filter.mp hH).2.symm)
            exact Finset.mem_image_of_mem _ (Finset.mem_univ σ)
          exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq
            (by rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]))
    _ = Fintype.card (Quotient (labeledIsoSetoid n)) * n.factorial := by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- **Lemma 6(iv)**:
$\overline{\mathcal{H}}^r(n) \le \mathcal{H}^r(n) \cdot n!$. -/
theorem labeledUniformCount_le_unlabeledUniformCount_mul_factorial (r n : ℕ) :
    labeledUniformCount r n ≤ unlabeledUniformCount r n * n.factorial := by
  classical
  let _ : Finite (TauCeti.UniformHypergraph r (Fin n)) := finiteUniformHypergraph
  let _ : Fintype (TauCeti.UniformHypergraph r (Fin n)) := Fintype.ofFinite _
  let _ : Fintype (Quotient (uniformIsoSetoid r n)) := Fintype.ofFinite _
  have hunl : unlabeledUniformCount r n = Fintype.card (Quotient (uniformIsoSetoid r n)) := by
    rw [unlabeledUniformCount_def, Nat.card_eq_fintype_card]
  rw [labeledUniformCount_def, Nat.card_eq_fintype_card, hunl, ← Finset.card_univ,
    Finset.card_eq_sum_card_fiberwise (f := Quotient.mk (uniformIsoSetoid r n))
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  calc
    ∑ C : Quotient (uniformIsoSetoid r n),
        #(Finset.univ.filter fun H : TauCeti.UniformHypergraph r (Fin n) ↦
          Quotient.mk (uniformIsoSetoid r n) H = C)
        ≤ ∑ _C : Quotient (uniformIsoSetoid r n), n.factorial := by
          refine Finset.sum_le_sum fun C _ ↦ ?_
          obtain ⟨H₀, rfl⟩ := Quotient.exists_rep C
          have hsub : (Finset.univ.filter fun H : TauCeti.UniformHypergraph r (Fin n) ↦
              Quotient.mk (uniformIsoSetoid r n) H = Quotient.mk (uniformIsoSetoid r n) H₀) ⊆
              Finset.univ.image (fun σ : Equiv.Perm (Fin n) ↦ H₀.mapEquiv σ) := fun H hH ↦ by
            have hiso : Nonempty (H₀.Iso H) :=
              TauCeti.UniformHypergraph.isIso_iff.mp
                (Quotient.exact (Finset.mem_filter.mp hH).2.symm)
            obtain ⟨φ⟩ := hiso
            exact Finset.mem_image.mpr ⟨φ.toEquiv, Finset.mem_univ _, φ.mapEquiv_eq⟩
          exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq
            (by rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]))
    _ = Fintype.card (Quotient (uniformIsoSetoid r n)) * n.factorial := by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- **Lemma 7(i)**: $\mathcal{B}_P^r(n) \le \mathcal{B}_P(n)$. -/
theorem uniformPolyCount_le_polyCount (r : ℕ) (P : HypergraphPolynomial.{0}) (n : ℕ) :
    uniformPolyCount r P n ≤ polyCount P n := by
  let _ : Finite (LabeledHypergraph n) := finiteLabeledHypergraph n
  have hsub : (Set.range fun H : TauCeti.UniformHypergraph r (Fin n) ↦
      P.evalPoly H.toHypergraph) ⊆
      Set.range fun H : LabeledHypergraph n ↦ P.evalPoly H.1 := by
    rintro _ ⟨H, rfl⟩; exact ⟨⟨H.toHypergraph, H.toHypergraph_vertexSet⟩, rfl⟩
  rw [uniformPolyCount_def, polyCount_def, Nat.card_coe_set_eq, Nat.card_coe_set_eq]
  exact Set.ncard_le_ncard hsub (Set.finite_range _)

/-- Well-defined polynomial evaluation on `Quotient (labeledIsoSetoid n)`. -/
noncomputable def evalClassPoly (P : HypergraphPolynomial.{0}) {n : ℕ} :
    Quotient (labeledIsoSetoid n) → ℤ[X] :=
  Quotient.lift (fun H : LabeledHypergraph n ↦ P.evalPoly H.1)
    fun _ _ h ↦ P.map_iso' (Set.toFinite _) h

@[simp]
theorem evalClassPoly_mk (P : HypergraphPolynomial.{0}) {n : ℕ} (H : LabeledHypergraph n) :
    evalClassPoly P (Quotient.mk (labeledIsoSetoid n) H) = P.evalPoly H.1 := rfl

/-- Well-defined polynomial evaluation on `Quotient (uniformIsoSetoid r n)`. -/
noncomputable def evalUniformClassPoly (r : ℕ) (P : HypergraphPolynomial.{0}) {n : ℕ} :
    Quotient (uniformIsoSetoid r n) → ℤ[X] :=
  Quotient.lift (fun H : TauCeti.UniformHypergraph r (Fin n) ↦ P.evalPoly H.toHypergraph)
    fun _ _ h ↦ P.evalUniform_eq_of_isIso h

@[simp]
theorem evalUniformClassPoly_mk (r : ℕ) (P : HypergraphPolynomial.{0}) {n : ℕ}
    (H : TauCeti.UniformHypergraph r (Fin n)) :
    evalUniformClassPoly r P (Quotient.mk (uniformIsoSetoid r n) H) =
      P.evalPoly H.toHypergraph := rfl

/-- **Lemma 7(ii), left**: $\mathcal{U}_P(n) \le \mathcal{B}_P(n)$. -/
theorem uniqueCount_le_polyCount (P : HypergraphPolynomial.{0}) (n : ℕ) :
    uniqueCount P n ≤ polyCount P n := by
  let _ : Finite (LabeledHypergraph n) := finiteLabeledHypergraph n
  let toRange : {C : Quotient (labeledIsoSetoid n) // IsClassPUnique P C} →
      Set.range (fun H : LabeledHypergraph n ↦ P.evalPoly H.1) := fun C ↦
    ⟨evalClassPoly P C.1, by obtain ⟨H, hH⟩ := Quotient.exists_rep C.1; rw [← hH]; exact ⟨H, rfl⟩⟩
  have hinj : Function.Injective toRange := by
    rintro ⟨C₁, hC₁⟩ ⟨C₂, _⟩ hEq
    obtain ⟨H₁, rfl⟩ := Quotient.exists_rep C₁
    obtain ⟨H₂, rfl⟩ := Quotient.exists_rep C₂
    have heval : P.evalPoly H₁.1 = P.evalPoly H₂.1 := congrArg Subtype.val hEq
    have hiso : Nonempty (H₂.1.Iso H₁.1) := hC₁.2 H₂.1 (Set.toFinite _) heval.symm
    exact Subtype.ext (Quotient.sound ⟨hiso.some.symm⟩)
  have : Finite (Set.range fun H : LabeledHypergraph n ↦ P.evalPoly H.1) :=
    (Set.finite_range _).to_subtype
  exact Nat.card_le_card_of_injective toRange hinj

/-- **Lemma 7(ii), right**: $\mathcal{B}_P(n) \le \mathcal{H}(n)$. -/
theorem polyCount_le_unlabeledCount (P : HypergraphPolynomial.{0}) (n : ℕ) :
    polyCount P n ≤ unlabeledCount n := by
  let _ : Finite (LabeledHypergraph n) := finiteLabeledHypergraph n
  let surjMap : Quotient (labeledIsoSetoid n) →
      Set.range (fun H : LabeledHypergraph n ↦ P.evalPoly H.1) := fun C ↦
    ⟨evalClassPoly P C, by obtain ⟨H, rfl⟩ := Quotient.exists_rep C; exact ⟨H, rfl⟩⟩
  have hsurj : Function.Surjective surjMap := fun ⟨_, H, rfl⟩ ↦ ⟨Quotient.mk _ H, rfl⟩
  have : Finite (Quotient (labeledIsoSetoid n)) := Finite.of_surjective _ Quotient.mk_surjective
  exact Nat.card_le_card_of_surjective surjMap hsurj

/-- Combined **Lemma 7(ii)**:
$\mathcal{U}_P(n) \le \mathcal{B}_P(n) \le \mathcal{H}(n)$. -/
theorem uniqueCount_le_polyCount_and_le_unlabeledCount (P : HypergraphPolynomial.{0}) (n : ℕ) :
    uniqueCount P n ≤ polyCount P n ∧ polyCount P n ≤ unlabeledCount n :=
  ⟨uniqueCount_le_polyCount P n, polyCount_le_unlabeledCount P n⟩

/-- **Lemma 7(iii), left**: $\mathcal{U}_P^r(n) \le \mathcal{B}_P^r(n)$. -/
theorem uniformUniqueCount_le_uniformPolyCount (r : ℕ) (P : HypergraphPolynomial.{0}) (n : ℕ) :
    uniformUniqueCount r P n ≤ uniformPolyCount r P n := by
  let _ : Finite (TauCeti.UniformHypergraph r (Fin n)) := finiteUniformHypergraph
  let toRange : {C : Quotient (uniformIsoSetoid r n) // IsClassUniformPUnique r P C} →
      Set.range (fun H : TauCeti.UniformHypergraph r (Fin n) ↦ P.evalPoly H.toHypergraph) :=
    fun C ↦ ⟨evalUniformClassPoly r P C.1, by
      obtain ⟨H, hH⟩ := Quotient.exists_rep C.1; rw [← hH]; exact ⟨H, rfl⟩⟩
  have hinj : Function.Injective toRange := by
    rintro ⟨C₁, hC₁⟩ ⟨C₂, _⟩ hEq
    obtain ⟨H₁, rfl⟩ := Quotient.exists_rep C₁
    obtain ⟨H₂, rfl⟩ := Quotient.exists_rep C₂
    have heval : P.evalUniform H₂ = P.evalUniform H₁ := (congrArg Subtype.val hEq).symm
    have hiso : H₂.IsIso H₁ := ((isUniformPUnique_toHypergraph_iff r P H₁).mp hC₁) n H₂ heval
    exact Subtype.ext (Quotient.sound hiso.symm)
  have : Finite (Set.range fun H : TauCeti.UniformHypergraph r (Fin n) ↦
      P.evalPoly H.toHypergraph) := (Set.finite_range _).to_subtype
  exact Nat.card_le_card_of_injective toRange hinj

/-- **Lemma 7(iii), right**: $\mathcal{B}_P^r(n) \le \mathcal{H}^r(n)$. -/
theorem uniformPolyCount_le_unlabeledUniformCount (r : ℕ) (P : HypergraphPolynomial.{0}) (n : ℕ) :
    uniformPolyCount r P n ≤ unlabeledUniformCount r n := by
  let _ : Finite (TauCeti.UniformHypergraph r (Fin n)) := finiteUniformHypergraph
  let surjMap : Quotient (uniformIsoSetoid r n) →
      Set.range (fun H : TauCeti.UniformHypergraph r (Fin n) ↦ P.evalPoly H.toHypergraph) :=
    fun C ↦ ⟨evalUniformClassPoly r P C, by
      obtain ⟨H, rfl⟩ := Quotient.exists_rep C; exact ⟨H, rfl⟩⟩
  have hsurj : Function.Surjective surjMap := fun ⟨_, H, rfl⟩ ↦ ⟨Quotient.mk _ H, rfl⟩
  have : Finite (Quotient (uniformIsoSetoid r n)) := Finite.of_surjective _ Quotient.mk_surjective
  exact Nat.card_le_card_of_surjective surjMap hsurj

/-- Combined **Lemma 7(iii)**:
$\mathcal{U}_P^r(n) \le \mathcal{B}_P^r(n) \le \mathcal{H}^r(n)$. -/
theorem uniformUniqueCount_le_uniformPolyCount_and_le_unlabeledUniformCount (r : ℕ)
    (P : HypergraphPolynomial.{0}) (n : ℕ) :
    uniformUniqueCount r P n ≤ uniformPolyCount r P n ∧
      uniformPolyCount r P n ≤ unlabeledUniformCount r n :=
  ⟨uniformUniqueCount_le_uniformPolyCount r P n, uniformPolyCount_le_unlabeledUniformCount r P n⟩

/-- If $\mathcal{B}_P(n) / \mathcal{H}(n) \to 0$ as $n \to \infty$, then $P$ is weakly
distinguishing. -/
theorem isWeaklyDistinguishing_of_tendsto_polyCount_div {P : HypergraphPolynomial.{0}}
    (h : Tendsto (fun n : ℕ ↦ (polyCount P n : ℝ) / (unlabeledCount n : ℝ)) atTop (nhds 0)) :
    IsWeaklyDistinguishing P :=
  squeeze_zero (fun _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (fun n ↦ div_le_div_of_nonneg_right (Nat.cast_le.mpr (uniqueCount_le_polyCount P n))
      (Nat.cast_nonneg _)) h

/-- If $\mathcal{B}_P^r(n) / \mathcal{H}^r(n) \to 0$ as $n \to \infty$, then $P$ is weakly
distinguishing on $r$-uniform hypergraphs. -/
theorem isUniformWeaklyDistinguishing_of_tendsto_uniformPolyCount_div {r : ℕ}
    {P : HypergraphPolynomial.{0}}
    (h : Tendsto (fun n : ℕ ↦ (uniformPolyCount r P n : ℝ) / (unlabeledUniformCount r n : ℝ))
      atTop (nhds 0)) :
    IsUniformWeaklyDistinguishing r P :=
  squeeze_zero (fun _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (fun n ↦ div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (uniformUniqueCount_le_uniformPolyCount r P n)) (Nat.cast_nonneg _)) h

end LabeledAndStrategyLemmas

section PrecalculusAsymptotics

/-- **Counterexample to the literal bounded-denominator statement of Proposition 8
(`arXiv:1712.07357v1`, lines 394–400)**: The constant positive functions
$f(x) = 1$ and $g(x) = 2$ on $\mathbb{R}$ are monotone (`Monotone f`, `Monotone g`) and satisfy
$\lim_{n \to \infty} \log f(n) / \log g(n) = 0$, yet $f(n) / g(n) = 1/2$ does not tend to $0$. -/
theorem exists_monotone_tendsto_log_div_zero_not_tendsto_div_zero :
    ∃ f g : ℝ → ℝ, Monotone f ∧ Monotone g ∧ (∀ x, 0 < f x) ∧ (∀ x, 0 < g x) ∧
      Tendsto (fun n : ℕ ↦ Real.log (f n) / Real.log (g n)) atTop (nhds 0) ∧
      ¬ Tendsto (fun n : ℕ ↦ f n / g n) atTop (nhds 0) := by
  refine ⟨fun _ ↦ 1, fun _ ↦ 2, monotone_const, monotone_const,
    fun _ ↦ one_pos, fun _ ↦ two_pos, by simp [Real.log_one], fun h ↦ ?_⟩
  have hlim : (1 : ℝ) / 2 = 0 := tendsto_nhds_unique tendsto_const_nhds h
  norm_num at hlim

/-- **Repaired Proposition 8**: If $f, g : \mathbb{N} \to \mathbb{R}$ satisfy
$0 \le f(n)$ eventually, $g(n) \to +\infty$, and $\log f(n) / \log g(n) \to 0$, then
$f(n) / g(n) \to 0$. -/
theorem tendsto_div_zero_of_tendsto_log_div_zero {f g : ℕ → ℝ}
    (hf : ∀ᶠ n in atTop, 0 ≤ f n) (hg : Tendsto g atTop atTop)
    (hlog : Tendsto (fun n ↦ Real.log (f n) / Real.log (g n)) atTop (nhds 0)) :
    Tendsto (fun n ↦ f n / g n) atTop (nhds 0) := by
  have hlog_g : Tendsto (fun n ↦ Real.log (g n)) atTop atTop := Real.tendsto_log_atTop.comp hg
  have hg_gt_one : ∀ᶠ n in atTop, 1 < g n := hg.eventually_gt_atTop 1
  have hlog_ratio_lt : ∀ᶠ n in atTop, Real.log (f n) / Real.log (g n) < 1 / 2 :=
    hlog.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hbound : ∀ᶠ n in atTop, f n / g n ≤ Real.exp (-(1 / 2) * Real.log (g n)) := by
    filter_upwards [hf, hg_gt_one, hlog_ratio_lt] with n hfn hgn hrat
    have hg_pos : 0 < g n := zero_lt_one.trans hgn
    have hlg_pos : 0 < Real.log (g n) := Real.log_pos hgn
    rcases eq_or_lt_of_le hfn with hf0 | hf_pos
    · rw [← hf0, zero_div]; exact (Real.exp_pos _).le
    · have hlf_lt : Real.log (f n) < (1 / 2) * Real.log (g n) := (div_lt_iff₀ hlg_pos).mp hrat
      have heq : f n / g n = Real.exp (Real.log (f n) - Real.log (g n)) := by
        rw [Real.exp_sub, Real.exp_log hf_pos, Real.exp_log hg_pos]
      rw [heq]
      exact Real.exp_le_exp.mpr (by linarith)
  have hnonneg : ∀ᶠ n in atTop, 0 ≤ f n / g n := by
    filter_upwards [hf, hg_gt_one] with n hfn hgn
    exact div_nonneg hfn (zero_lt_one.trans hgn).le
  have hexp_zero : Tendsto (fun n ↦ Real.exp (-(1 / 2) * Real.log (g n))) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp
      (hlog_g.const_mul_atTop_of_neg (by norm_num : -(1 / 2 : ℝ) < 0))
  exact squeeze_zero' hnonneg hbound hexp_zero

/-- Corollary of `tendsto_div_zero_of_tendsto_log_div_zero` for non-decreasing functions
`f g : ℕ → ℝ` with `0 ≤ f 0` and unbounded `g` (`¬ BddAbove (Set.range g)`). -/
theorem tendsto_div_zero_of_monotone_of_not_bddAbove {f g : ℕ → ℝ}
    (hf_mono : Monotone f) (hg_mono : Monotone g)
    (hf0 : 0 ≤ f 0) (hg_unbdd : ¬ BddAbove (Set.range g))
    (hlog : Tendsto (fun n ↦ Real.log (f n) / Real.log (g n)) atTop (nhds 0)) :
    Tendsto (fun n ↦ f n / g n) atTop (nhds 0) :=
  tendsto_div_zero_of_tendsto_log_div_zero
    (Eventually.of_forall fun n ↦ hf0.trans (hf_mono (Nat.zero_le n)))
    (tendsto_atTop_atTop_of_monotone hg_mono fun b ↦ by
      by_contra! hall
      exact hg_unbdd ⟨b, by rintro _ ⟨n, rfl⟩; exact (hall n).le⟩)
    hlog

/-- Base-$2$ logarithm form of `tendsto_div_zero_of_tendsto_log_div_zero` for downstream Stirling
and binomial entropy estimates using `Real.logb 2`. -/
theorem tendsto_div_zero_of_tendsto_logb_two_div_zero {f g : ℕ → ℝ}
    (hf : ∀ᶠ n in atTop, 0 ≤ f n) (hg : Tendsto g atTop atTop)
    (hlog : Tendsto (fun n ↦ Real.logb 2 (f n) / Real.logb 2 (g n)) atTop (nhds 0)) :
    Tendsto (fun n ↦ f n / g n) atTop (nhds 0) := by
  have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  refine tendsto_div_zero_of_tendsto_log_div_zero hf hg ?_
  have heq : (fun n ↦ Real.logb 2 (f n) / Real.logb 2 (g n)) =
      fun n ↦ Real.log (f n) / Real.log (g n) :=
    funext fun _ ↦ by simp only [Real.logb, div_div_div_cancel_right₀ hlog2_ne]
  rwa [← heq]

end PrecalculusAsymptotics

end Papers.arxiv_1712_07357
