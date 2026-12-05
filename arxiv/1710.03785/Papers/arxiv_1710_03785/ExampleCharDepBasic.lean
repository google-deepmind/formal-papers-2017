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

public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.RingTheory.MvPolynomial.CohenMacaulayRadical
public import PaperLib.RingTheory.MvPolynomial.WeightedEdgeIdeal
public import PaperLib.RingTheory.StanleyReisner.EdgeIdeal
public import Papers.arxiv_1710_03785.VertexCovers
public import Papers.arxiv_1710_03785.WellCoveredGraphs
public import TauCeti.RingTheory.CohenMacaulay.Ring
public import TauCeti.RingTheory.GradedAlgebra.HilbertSeries.RegularSequence

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Example 5.8: Graph Construction, Well-Coveredness, Hilbert Function, and `I(D)` Reduction

This module establishes the foundational combinatorics and ideal-theoretic reduction for
Example 5.8 of Pitones, Reyes, and Toledo, *Monomial ideals of weighted oriented graphs*
(`arXiv:1710.03785v1`, Section 5):

1. **Graph, weights, and 25-generator ideal**: defines the 11-vertex oriented graph
   `charDepDigraph`, its vertex weight function `charDepWeights`, and its underlying simple graph
   `charDepSimpleGraph` (Madadi–Zaare-Nahandi 2014, Example 2.3), verifies orientation, positivity,
   source-normalization, and sink properties, and proves the exact 25-generator presentation
   `weightedEdgeIdeal_charDepDigraph_eq_span`.
2. **Facet classification, well-coveredness, and Hilbert function**: classifies all 20 maximal
   independent sets (facets) of cardinality 3 (`isWellCovered_charDepSimpleGraph`) and computes
   the graded $K$-dimension `finrank_quotientPiece_edgeIdeal` ($10 d^2 + 1$ in every degree $d$).
3. **Exact reduction from $I(D)$ to $I(G)$**: since $\{x_1, x_2, x_3\}$ is an independent set of
   sinks of weight 2, $I(D)$ is the iterated extension of $I(G)$ along `sqVarAlgHom 0`,
   `sqVarAlgHom 1`, and `sqVarAlgHom 2`, yielding
   `isCohenMacaulay_charDepDigraph_iff_charDepSimpleGraph`.

## Main declarations

- `Papers.arxiv_1710_03785.charDepArcs`, `Papers.arxiv_1710_03785.charDepDigraph`,
  `Papers.arxiv_1710_03785.charDepWeights`, `Papers.arxiv_1710_03785.charDepSimpleGraph`
- `Papers.arxiv_1710_03785.charDepDigraph_isOriented`,
  `Papers.arxiv_1710_03785.charDepWeights_isPosWeight`,
  `Papers.arxiv_1710_03785.charDepDigraph_isSourceNormalized`,
  `Papers.arxiv_1710_03785.charDepDigraph_heavyVertices_isSink`,
  `Papers.arxiv_1710_03785.weightedEdgeIdeal_charDepDigraph_eq_span`
- `Papers.arxiv_1710_03785.isWellCovered_charDepSimpleGraph`,
  `Papers.arxiv_1710_03785.finrank_quotientPiece_edgeIdeal`
- `Papers.arxiv_1710_03785.weightedEdgeIdeal_charDepDigraph_eq_map_sqVar`,
  `Papers.arxiv_1710_03785.isCohenMacaulay_charDepDigraph_iff_charDepSimpleGraph`

## Source correspondence

- `main.tex` (Section 5, Example 5.8, lines 809–890).
-/

public section

namespace Papers.arxiv_1710_03785

open Finset MvPolynomial TauCeti.GradedAlgebra

/-! ### Section 1: The 11-Vertex Weighted Oriented Graph and Underlying Simple Graph -/

section GraphDefs

/-- The 25 directed arcs of the 11-vertex oriented graph `D` in Example 5.8 (0-indexed: vertex
`i : Fin 11` corresponds to `x_{i+1}`). -/
@[expose] def charDepArcs : List (Fin 11 × Fin 11) :=
  [(3, 0), (7, 0), (4, 0), (8, 0),
   (9, 1), (4, 1), (10, 1), (7, 1), (5, 1),
   (6, 2), (9, 2), (5, 2), (8, 2),
   (3, 7), (6, 3), (3, 10),
   (9, 4), (10, 4), (8, 4),
   (8, 5), (5, 7), (5, 10),
   (9, 6), (10, 6), (10, 8)]

/-- Definitional unfolding of `charDepArcs`. -/
lemma charDepArcs_def :
    charDepArcs =
      [(3, 0), (7, 0), (4, 0), (8, 0),
       (9, 1), (4, 1), (10, 1), (7, 1), (5, 1),
       (6, 2), (9, 2), (5, 2), (8, 2),
       (3, 7), (6, 3), (3, 10),
       (9, 4), (10, 4), (8, 4),
       (8, 5), (5, 7), (5, 10),
       (9, 6), (10, 6), (10, 8)] := by rfl

/-- The 11-vertex oriented graph `D` of Example 5.8. -/
def charDepDigraph : Digraph (Fin 11) := ⟨fun u v ↦ (u, v) ∈ charDepArcs⟩

/-- Definitional unfolding of `charDepDigraph`. -/
lemma charDepDigraph_def : charDepDigraph = ⟨fun u v ↦ (u, v) ∈ charDepArcs⟩ := by rfl

/-- Adjacency characterization for `charDepDigraph`. -/
@[simp, grind =] theorem charDepDigraph_adj (u v : Fin 11) :
    charDepDigraph.Adj u v ↔ (u, v) ∈ charDepArcs := by rfl

/-- The vertex weights of `D` in Example 5.8: `w(0) = w(1) = w(2) = 2` and `w(3..10) = 1`. -/
def charDepWeights : Fin 11 → ℕ := ![2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]

/-- Definitional unfolding of `charDepWeights`. -/
lemma charDepWeights_def : charDepWeights = ![2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1] := by rfl

/-- Evaluation of `charDepWeights`. -/
@[simp, grind =] theorem charDepWeights_apply (v : Fin 11) :
    charDepWeights v = ![2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1] v := by rfl

/-- The underlying 11-vertex simple graph `G` of `D` (Madadi–Zaare-Nahandi 2014, Example 2.3). -/
def charDepSimpleGraph : SimpleGraph (Fin 11) := charDepDigraph.toSimpleGraphInclusive

/-- Definitional unfolding of `charDepSimpleGraph`. -/
lemma charDepSimpleGraph_def :
    charDepSimpleGraph = charDepDigraph.toSimpleGraphInclusive := by rfl

/-- Adjacency characterization for `charDepSimpleGraph`. -/
@[simp, grind =] theorem charDepSimpleGraph_adj (u v : Fin 11) :
    charDepSimpleGraph.Adj u v ↔ u ≠ v ∧ ((u, v) ∈ charDepArcs ∨ (v, u) ∈ charDepArcs) := by rfl

/-- `charDepDigraph` is oriented (asymmetric and loopless). -/
theorem charDepDigraph_isOriented : charDepDigraph.IsOriented := by
  have h : charDepArcs.all (fun p ↦ !charDepArcs.contains (p.2, p.1)) = true := by decide
  intro u v huv hvu
  have h1 := List.all_eq_true.mp h (u, v) huv
  simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h1
  exact h1 hvu

/-- Every vertex of `charDepDigraph` has positive weight under `charDepWeights`. -/
theorem charDepWeights_isPosWeight : IsPosWeight charDepWeights := by
  rw [isPosWeight_iff]
  decide

/-- `charDepDigraph` with `charDepWeights` is source-normalized. -/
theorem charDepDigraph_isSourceNormalized :
    IsSourceNormalized charDepDigraph charDepWeights := by
  rw [isSourceNormalized_iff]
  have h : ∀ v : Fin 11, (∀ u : Fin 11, (u, v) ∉ charDepArcs) → charDepWeights v = 1 := by
    intro v; fin_cases v <;> decide
  intro v hv
  exact h v fun u hu ↦ hv u hu

/-- Every heavy vertex (`w(v) ≠ 1`) of `charDepDigraph` is a sink. -/
theorem charDepDigraph_heavyVertices_isSink :
    ∀ v ∈ heavyVertices charDepWeights, charDepDigraph.IsSink v := by
  have h : ∀ v : Fin 11, charDepWeights v ≠ 1 → ∀ w : Fin 11, (v, w) ∉ charDepArcs := by
    intro v; fin_cases v <;> decide
  intro v hv w hw
  exact h v (mem_heavyVertices_iff.mp hv) w hw

/-- Exact 25-generator presentation of `I(D)` matching Example 5.8 in the paper. -/
theorem weightedEdgeIdeal_charDepDigraph_eq_span (K : Type*) [CommSemiring K] :
    MvPolynomial.weightedEdgeIdeal K charDepDigraph charDepWeights =
      Ideal.span ({
        X (0 : Fin 11) ^ 2 * X 3, X 0 ^ 2 * X 7, X 0 ^ 2 * X 4, X 0 ^ 2 * X 8,
        X 1 ^ 2 * X 9, X 1 ^ 2 * X 4, X 1 ^ 2 * X 10, X 1 ^ 2 * X 7, X 1 ^ 2 * X 5,
        X 2 ^ 2 * X 6, X 2 ^ 2 * X 9, X 2 ^ 2 * X 5, X 2 ^ 2 * X 8,
        X 3 * X 7, X 3 * X 6, X 3 * X 10,
        X 4 * X 9, X 4 * X 8, X 4 * X 10,
        X 5 * X 7, X 5 * X 8, X 5 * X 10,
        X 6 * X 9, X 6 * X 10, X 8 * X 10} : Set (MvPolynomial (Fin 11) K)) := by
  rw [weightedEdgeIdeal_def]
  congr 1; ext m
  simp only [Set.mem_ofPred_eq, charDepDigraph_adj, charDepArcs_def, List.mem_cons,
    List.not_mem_nil, or_false, Prod.mk.injEq, Set.mem_insert_iff, Set.mem_singleton_iff,
    weightedEdgeMonomial_def]
  constructor
  · rintro ⟨u, v, huv, rfl⟩
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [charDepWeights_apply, mul_comm]
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨3, 0, by simp, by simp [mul_comm]⟩
    · exact ⟨7, 0, by simp, by simp [mul_comm]⟩
    · exact ⟨4, 0, by simp, by simp [mul_comm]⟩
    · exact ⟨8, 0, by simp, by simp [mul_comm]⟩
    · exact ⟨9, 1, by simp, by simp [mul_comm]⟩
    · exact ⟨4, 1, by simp, by simp [mul_comm]⟩
    · exact ⟨10, 1, by simp, by simp [mul_comm]⟩
    · exact ⟨7, 1, by simp, by simp [mul_comm]⟩
    · exact ⟨5, 1, by simp, by simp [mul_comm]⟩
    · exact ⟨6, 2, by simp, by simp [mul_comm]⟩
    · exact ⟨9, 2, by simp, by simp [mul_comm]⟩
    · exact ⟨5, 2, by simp, by simp [mul_comm]⟩
    · exact ⟨8, 2, by simp, by simp [mul_comm]⟩
    · exact ⟨3, 7, by simp, by simp⟩
    · exact ⟨6, 3, by simp, by simp [mul_comm]⟩
    · exact ⟨3, 10, by simp, by simp⟩
    · exact ⟨9, 4, by simp, by simp [mul_comm]⟩
    · exact ⟨8, 4, by simp, by simp [mul_comm]⟩
    · exact ⟨10, 4, by simp, by simp [mul_comm]⟩
    · exact ⟨5, 7, by simp, by simp⟩
    · exact ⟨8, 5, by simp, by simp [mul_comm]⟩
    · exact ⟨5, 10, by simp, by simp⟩
    · exact ⟨9, 6, by simp, by simp [mul_comm]⟩
    · exact ⟨10, 6, by simp, by simp [mul_comm]⟩
    · exact ⟨10, 8, by simp, by simp [mul_comm]⟩

end GraphDefs

/-! ### Section 2: Facet Classification, Well-Coveredness, and Hilbert Function -/

section FacetsAndHilbert

/-- Neighbor lists (as natural numbers) of `charDepSimpleGraph` for fast kernel evaluation. -/
@[expose] def charDepNbrs : Fin 11 → List ℕ
  | 0 => [3, 4, 7, 8]
  | 1 => [4, 5, 7, 9, 10]
  | 2 => [5, 6, 8, 9]
  | 3 => [0, 6, 7, 10]
  | 4 => [0, 1, 8, 9, 10]
  | 5 => [1, 2, 7, 8, 10]
  | 6 => [2, 3, 9, 10]
  | 7 => [0, 1, 3, 5]
  | 8 => [0, 2, 4, 5, 10]
  | 9 => [1, 2, 4, 6]
  | 10 => [1, 3, 4, 5, 6, 8]

/-- Fast computable Boolean adjacency predicate for `charDepSimpleGraph`. -/
@[expose] def charDepAdjBool (u v : Fin 11) : Bool :=
  (charDepNbrs u).contains v.1

/-- `charDepAdjBool` agrees with adjacency in `charDepSimpleGraph`. -/
theorem charDepAdjBool_eq_true_iff (u v : Fin 11) :
    charDepAdjBool u v = true ↔ charDepSimpleGraph.Adj u v := by
  have h : ∀ u v : Fin 11, charDepAdjBool u v = true ↔
      u ≠ v ∧ ((u, v) ∈ charDepArcs ∨ (v, u) ∈ charDepArcs) := by
    intro u; fin_cases u <;> decide
  exact (h u v).trans (charDepSimpleGraph_adj u v).symm

/-- The 20 maximal independent sets (facets) of `charDepSimpleGraph`, each listed in strictly
increasing order of vertex index. -/
@[expose] def charDepFacetVert : Fin 20 → Fin 3 → Fin 11 :=
  ![![0, 1, 2], ![0, 1, 6], ![0, 2, 10], ![0, 5, 6], ![0, 5, 9],
    ![0, 9, 10], ![1, 2, 3], ![1, 3, 8], ![1, 6, 8], ![2, 3, 4],
    ![2, 4, 7], ![2, 7, 10], ![3, 4, 5], ![3, 5, 9], ![3, 8, 9],
    ![4, 5, 6], ![4, 6, 7], ![6, 7, 8], ![7, 8, 9], ![7, 9, 10]]

/-- The `j`-th facet of `charDepSimpleGraph` as a `Finset (Fin 11)`. -/
def charDepFacetFinset (j : Fin 20) : Finset (Fin 11) :=
  {charDepFacetVert j 0, charDepFacetVert j 1, charDepFacetVert j 2}

/-- Definitional unfolding of `charDepFacetFinset`. -/
lemma charDepFacetFinset_def (j : Fin 20) :
    charDepFacetFinset j =
      {charDepFacetVert j 0, charDepFacetVert j 1, charDepFacetVert j 2} := by rfl

/-- Membership in `charDepFacetFinset j` in terms of `charDepFacetVert j`. -/
lemma mem_charDepFacetFinset_iff (j : Fin 20) (x : Fin 11) :
    x ∈ charDepFacetFinset j ↔ ∃ c : Fin 3, charDepFacetVert j c = x := by
  rw [charDepFacetFinset_def]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  · rintro ⟨c, rfl⟩
    fin_cases c <;> simp

/-- Each facet's vertex enumeration is strictly increasing. -/
theorem charDepFacetVert_strictMono (j : Fin 20) : StrictMono (charDepFacetVert j) := by
  have h : ∀ j : Fin 20, ∀ a b : Fin 3,
      a < b → charDepFacetVert j a < charDepFacetVert j b := by decide
  exact h j

/-- Each facet's vertex enumeration is injective. -/
theorem charDepFacetVert_injective (j : Fin 20) : Function.Injective (charDepFacetVert j) :=
  (charDepFacetVert_strictMono j).injective

/-- Every facet has cardinality 3. -/
theorem charDepFacetFinset_card (j : Fin 20) : (charDepFacetFinset j).card = 3 := by
  have h01 : charDepFacetVert j 0 ≠ charDepFacetVert j 1 :=
    (charDepFacetVert_strictMono j (by decide)).ne
  have h02 : charDepFacetVert j 0 ≠ charDepFacetVert j 2 :=
    (charDepFacetVert_strictMono j (by decide)).ne
  have h12 : charDepFacetVert j 1 ≠ charDepFacetVert j 2 :=
    (charDepFacetVert_strictMono j (by decide)).ne
  rw [charDepFacetFinset_def, Finset.card_insert_of_notMem (by simp [h01, h02]),
    Finset.card_pair h12]

/-- Every facet is an independent set of `charDepSimpleGraph`. -/
theorem charDepFacetFinset_indep (j : Fin 20) :
    charDepSimpleGraph.IsIndepSet (charDepFacetFinset j : Set (Fin 11)) := by
  have h : ∀ j : Fin 20, ∀ a b : Fin 3,
      charDepAdjBool (charDepFacetVert j a) (charDepFacetVert j b) = false := by decide
  intro u hu v hv _ huv
  obtain ⟨a, rfl⟩ := (mem_charDepFacetFinset_iff j u).mp hu
  obtain ⟨b, rfl⟩ := (mem_charDepFacetFinset_iff j v).mp hv
  have ht := (charDepAdjBool_eq_true_iff _ _).mpr huv
  rw [h j a b] at ht
  exact Bool.false_ne_true ht

private def facetContainsBool (j : Fin 20) (x : Fin 11) : Bool :=
  (charDepFacetVert j 0 == x) || (charDepFacetVert j 1 == x) || (charDepFacetVert j 2 == x)

private lemma facetContainsBool_eq_true_iff (j : Fin 20) (x : Fin 11) :
    facetContainsBool j x = true ↔ x ∈ charDepFacetFinset j := by
  rw [charDepFacetFinset_def]
  simp only [facetContainsBool, Bool.or_eq_true, beq_iff_eq, Finset.mem_insert,
    Finset.mem_singleton]
  tauto

private def nonEdgePairs : List (Fin 11 × Fin 11) :=
  (List.finRange 11).flatMap fun a ↦
    (List.finRange 11).filterMap fun b ↦
      if decide (a.1 < b.1) && !charDepAdjBool a b then some (a, b) else none

private lemma mem_nonEdgePairs_iff {a b : Fin 11} :
    (a, b) ∈ nonEdgePairs ↔ a < b ∧ ¬ charDepSimpleGraph.Adj a b := by
  simp only [nonEdgePairs, List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap,
    Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq, Bool.and_eq_true,
    decide_eq_true_eq, Bool.not_eq_true', ← charDepAdjBool_eq_true_iff, Fin.lt_def]
  constructor
  · rintro ⟨a', b', ⟨hlt, hfalse⟩, rfl, rfl⟩
    exact ⟨hlt, by simp [hfalse]⟩
  · rintro ⟨hlt, hnot⟩
    refine ⟨a, b, ⟨hlt, ?_⟩, rfl, rfl⟩
    cases hb : charDepAdjBool a b <;> simp_all

private def commonNonNbrGt (p : Fin 11 × Fin 11) : List (Fin 11) :=
  (List.finRange 11).filter fun c ↦
    decide (p.2.1 < c.1) && !charDepAdjBool p.1 c && !charDepAdjBool p.2 c

private lemma mem_commonNonNbrGt_iff {a b c : Fin 11} :
    c ∈ commonNonNbrGt (a, b) ↔
      b < c ∧ ¬ charDepSimpleGraph.Adj a c ∧ ¬ charDepSimpleGraph.Adj b c := by
  simp only [commonNonNbrGt, List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true,
    decide_eq_true_eq, Bool.not_eq_true', ← charDepAdjBool_eq_true_iff, Fin.lt_def]
  constructor
  · rintro ⟨⟨hlt, h1⟩, h2⟩
    exact ⟨hlt, by simp [h1], by simp [h2]⟩
  · rintro ⟨hlt, h1, h2⟩
    refine ⟨⟨hlt, ?_⟩, ?_⟩
    · cases hb : charDepAdjBool a c <;> simp_all
    · cases hb : charDepAdjBool b c <;> simp_all

private lemma isIndepSet_card_le_three {s : Finset (Fin 11)}
    (hs : charDepSimpleGraph.IsIndepSet (s : Set (Fin 11))) : s.card ≤ 3 := by
  have hno4_b : nonEdgePairs.all (fun p ↦ (commonNonNbrGt p).all fun c ↦
      (commonNonNbrGt p).all fun d ↦ !decide (c < d) || charDepAdjBool c d) = true := by decide
  have hno4 : ∀ p ∈ nonEdgePairs, ∀ c ∈ commonNonNbrGt p, ∀ d ∈ commonNonNbrGt p,
      c < d → charDepAdjBool c d = true := fun p hp c hc d hd hcd ↦ by
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hno4_b p hp) c hc) d hd
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h1
    exact h1.resolve_left (not_not.mpr hcd)
  by_contra hgt
  have h4 : 4 ≤ s.card := by omega
  let a := s.min' (Finset.card_pos.mp (by omega))
  have ha : a ∈ s := Finset.min'_mem s _
  let s₁ := s.erase a
  have hs₁_card : 3 ≤ s₁.card := by rw [Finset.card_erase_of_mem ha]; omega
  let b := s₁.min' (Finset.card_pos.mp (by omega))
  have hb₁ : b ∈ s₁ := Finset.min'_mem s₁ _
  have hb : b ∈ s := Finset.mem_of_mem_erase hb₁
  have hab : a < b := lt_of_le_of_ne (Finset.min'_le s b hb) (Finset.ne_of_mem_erase hb₁).symm
  let s₂ := s₁.erase b
  have hs₂_card : 2 ≤ s₂.card := by rw [Finset.card_erase_of_mem hb₁]; omega
  let c := s₂.min' (Finset.card_pos.mp (by omega))
  have hc₂ : c ∈ s₂ := Finset.min'_mem s₂ _
  have hc₁ : c ∈ s₁ := Finset.mem_of_mem_erase hc₂
  have hc : c ∈ s := Finset.mem_of_mem_erase hc₁
  have hbc : b < c := lt_of_le_of_ne (Finset.min'_le s₁ c hc₁) (Finset.ne_of_mem_erase hc₂).symm
  let s₃ := s₂.erase c
  have hs₃_card : 1 ≤ s₃.card := by rw [Finset.card_erase_of_mem hc₂]; omega
  let d := s₃.min' (Finset.card_pos.mp (by omega))
  have hd₃ : d ∈ s₃ := Finset.min'_mem s₃ _
  have hd₂ : d ∈ s₂ := Finset.mem_of_mem_erase hd₃
  have hd₁ : d ∈ s₁ := Finset.mem_of_mem_erase hd₂
  have hd : d ∈ s := Finset.mem_of_mem_erase hd₁
  have hcd : c < d := lt_of_le_of_ne (Finset.min'_le s₂ d hd₂) (Finset.ne_of_mem_erase hd₃).symm
  have hp : (a, b) ∈ nonEdgePairs := mem_nonEdgePairs_iff.mpr ⟨hab, hs ha hb hab.ne⟩
  have hcm : c ∈ commonNonNbrGt (a, b) :=
    mem_commonNonNbrGt_iff.mpr ⟨hbc, hs ha hc (hab.trans hbc).ne, hs hb hc hbc.ne⟩
  have hdm : d ∈ commonNonNbrGt (a, b) :=
    mem_commonNonNbrGt_iff.mpr
      ⟨hbc.trans hcd, hs ha hd ((hab.trans hbc).trans hcd).ne, hs hb hd (hbc.trans hcd).ne⟩
  exact hs hc hd hcd.ne ((charDepAdjBool_eq_true_iff c d).mp (hno4 (a, b) hp c hcm d hdm hcd))

/-- Every independent set of `charDepSimpleGraph` is contained in one of the 20 facets. -/
theorem exists_charDepFacet_subset_of_isIndepSet {s : Finset (Fin 11)}
    (hs : charDepSimpleGraph.IsIndepSet (s : Set (Fin 11))) :
    ∃ j : Fin 20, s ⊆ charDepFacetFinset j := by
  have h1 : ∀ a : Fin 11, ∃ j : Fin 20, facetContainsBool j a = true := by decide
  have h2_b : nonEdgePairs.all (fun p ↦ (List.finRange 20).any fun j ↦
      facetContainsBool j p.1 && facetContainsBool j p.2) = true := by decide
  have h2 : ∀ p ∈ nonEdgePairs,
      ∃ j : Fin 20, facetContainsBool j p.1 = true ∧ facetContainsBool j p.2 = true := by
    intro p hp
    obtain ⟨j, _, hj⟩ := List.any_eq_true.mp (List.all_eq_true.mp h2_b p hp)
    exact ⟨j, Bool.and_eq_true_iff.mp hj⟩
  have h3_b : nonEdgePairs.all (fun p ↦ (commonNonNbrGt p).all fun c ↦
      (List.finRange 20).any fun j ↦
        (charDepFacetVert j 0 == p.1) && (charDepFacetVert j 1 == p.2) &&
          (charDepFacetVert j 2 == c)) = true := by decide
  have h3 : ∀ p ∈ nonEdgePairs, ∀ c ∈ commonNonNbrGt p,
      ∃ j : Fin 20, charDepFacetVert j 0 = p.1 ∧ charDepFacetVert j 1 = p.2 ∧
        charDepFacetVert j 2 = c := by
    intro p hp c hc
    obtain ⟨j, _, hj⟩ :=
      List.any_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h3_b p hp) c hc)
    simp only [Bool.and_eq_true, beq_iff_eq] at hj
    exact ⟨j, hj.1.1, hj.1.2, hj.2⟩
  have hle := isIndepSet_card_le_three hs
  have hcases : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 ∨ s.card = 3 := by omega
  rcases hcases with h0 | h1c | h2c | h3c
  · rw [Finset.card_eq_zero.mp h0]
    exact ⟨0, Finset.empty_subset _⟩
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1c
    obtain ⟨j, hj⟩ := h1 a
    exact ⟨j, Finset.singleton_subset_iff.mpr ((facetContainsBool_eq_true_iff j a).mp hj)⟩
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h2c
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · obtain ⟨j, hja, hjb⟩ := h2 (a, b)
        (mem_nonEdgePairs_iff.mpr ⟨hlt, hs (by simp) (by simp) hlt.ne⟩)
      exact ⟨j, fun x hx ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with hxa | hxb
        · rw [hxa]; exact (facetContainsBool_eq_true_iff j a).mp hja
        · rw [hxb]; exact (facetContainsBool_eq_true_iff j b).mp hjb⟩
    · obtain ⟨j, hjb, hja⟩ := h2 (b, a)
        (mem_nonEdgePairs_iff.mpr ⟨hgt, hs (by simp) (by simp) hgt.ne⟩)
      exact ⟨j, fun x hx ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with hxa | hxb
        · rw [hxa]; exact (facetContainsBool_eq_true_iff j a).mp hja
        · rw [hxb]; exact (facetContainsBool_eq_true_iff j b).mp hjb⟩
  · let a := s.min' (Finset.card_pos.mp (by omega))
    have ha : a ∈ s := Finset.min'_mem s _
    let s₁ := s.erase a
    have hs₁c : s₁.card = 2 := by rw [Finset.card_erase_of_mem ha, h3c]
    let b := s₁.min' (Finset.card_pos.mp (by omega))
    have hb₁ : b ∈ s₁ := Finset.min'_mem s₁ _
    have hb : b ∈ s := Finset.mem_of_mem_erase hb₁
    have hab : a < b := lt_of_le_of_ne (Finset.min'_le s b hb) (Finset.ne_of_mem_erase hb₁).symm
    let s₂ := s₁.erase b
    have hs₂c : s₂.card = 1 := by rw [Finset.card_erase_of_mem hb₁, hs₁c]
    obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hs₂c
    have hc₂ : c ∈ s₂ := hc_eq ▸ Finset.mem_singleton_self c
    have hc₁ : c ∈ s₁ := Finset.mem_of_mem_erase hc₂
    have hc : c ∈ s := Finset.mem_of_mem_erase hc₁
    have hbc : b < c := lt_of_le_of_ne (Finset.min'_le s₁ c hc₁) (Finset.ne_of_mem_erase hc₂).symm
    have hp : (a, b) ∈ nonEdgePairs := mem_nonEdgePairs_iff.mpr ⟨hab, hs ha hb hab.ne⟩
    have hcm : c ∈ commonNonNbrGt (a, b) :=
      mem_commonNonNbrGt_iff.mpr ⟨hbc, hs ha hc (hab.trans hbc).ne, hs hb hc hbc.ne⟩
    obtain ⟨j, hj0, hj1, hj2⟩ := h3 (a, b) hp c hcm
    refine ⟨j, fun x hx ↦ ?_⟩
    rw [charDepFacetFinset_def, hj0, hj1, hj2]
    by_cases hxa : x = a
    · simp [hxa]
    · have hx₁ : x ∈ s₁ := Finset.mem_erase.mpr ⟨hxa, hx⟩
      by_cases hxb : x = b
      · simp [hxb]
      · have hx₂ : x ∈ s₂ := Finset.mem_erase.mpr ⟨hxb, hx₁⟩
        rw [hc_eq, Finset.mem_singleton] at hx₂
        simp [hx₂]

/-- The 11-vertex simple graph `charDepSimpleGraph` is well-covered (every maximal independent set
has cardinality `3`, and every minimal vertex cover has cardinality `8`). -/
theorem isWellCovered_charDepSimpleGraph : charDepSimpleGraph.IsWellCovered := by
  classical
  rw [isWellCovered_iff_maximalIndep_ncard]
  have hcard3 : ∀ S : Set (Fin 11), Maximal charDepSimpleGraph.IsIndepSet S → S.ncard = 3 := by
    intro S hS
    let s : Finset (Fin 11) := S.toFinset
    have hs_eq : (s : Set (Fin 11)) = S := Set.coe_toFinset S
    have hs_ind : charDepSimpleGraph.IsIndepSet (s : Set (Fin 11)) := hs_eq.symm ▸ hS.prop
    obtain ⟨j, hsub⟩ := exists_charDepFacet_subset_of_isIndepSet hs_ind
    have hsubS : S ⊆ (charDepFacetFinset j : Set (Fin 11)) := by
      rw [← hs_eq]; exact Finset.coe_subset.mpr hsub
    have heqS : S = (charDepFacetFinset j : Set (Fin 11)) :=
      Set.Subset.antisymm hsubS (hS.le_of_ge (charDepFacetFinset_indep j) hsubS)
    rw [heqS, Set.ncard_coe_finset, charDepFacetFinset_card j]
  intro I₁ I₂ hI₁ hI₂
  rw [hcard3 I₁ hI₁, hcard3 I₂ hI₂]

private lemma finsupp_eq_zero_of_degree_eq_zero {ι : Type*} {m : ι →₀ ℕ} (h : m.degree = 0) :
    m = 0 := by
  rw [Finsupp.degree_apply, Finset.sum_eq_zero_iff] at h
  ext x
  by_cases hx : x ∈ m.support
  · exact h x hx
  · exact Finsupp.notMem_support_iff.mp hx

private lemma card_finsupp_support_eq_empty (d : ℕ) :
    Nat.card {m : Fin 11 →₀ ℕ // m.support = ∅ ∧ m.degree = d} = if d = 0 then 1 else 0 := by
  split_ifs with hd
  · subst hd
    have : Unique {m : Fin 11 →₀ ℕ // m.support = ∅ ∧ m.degree = 0} :=
      { default := ⟨0, by simp, by simp⟩
        uniq := fun ⟨m, hm, _⟩ ↦ Subtype.ext (Finsupp.support_eq_empty.mp hm) }
    exact Nat.card_unique
  · have hne : IsEmpty {m : Fin 11 →₀ ℕ // m.support = ∅ ∧ m.degree = d} :=
      ⟨fun ⟨m, hm, hdeg⟩ ↦
        hd (by rw [Finsupp.support_eq_empty.mp hm] at hdeg; simpa using hdeg.symm)⟩
    exact Nat.card_eq_zero.mpr (.inl hne)

private lemma card_finsupp_support_eq_singleton (a : Fin 11) (d : ℕ) :
    Nat.card {m : Fin 11 →₀ ℕ // m.support = {a} ∧ m.degree = d} = if d = 0 then 0 else 1 := by
  split_ifs with hd
  · subst hd
    have hne : IsEmpty {m : Fin 11 →₀ ℕ // m.support = {a} ∧ m.degree = 0} :=
      ⟨fun ⟨m, hm, hdeg⟩ ↦ by
        have h0 : m = 0 := finsupp_eq_zero_of_degree_eq_zero hdeg
        rw [h0, Finsupp.support_zero] at hm
        exact Finset.empty_ne_singleton a hm⟩
    exact Nat.card_eq_zero.mpr (.inl hne)
  · have : Unique {m : Fin 11 →₀ ℕ // m.support = {a} ∧ m.degree = d} :=
      { default := ⟨Finsupp.single a d, Finsupp.support_single a hd, Finsupp.degree_single a d⟩
        uniq := fun ⟨m, hm, hdeg⟩ ↦ Subtype.ext <| by
          have hma : m a = d := by
            rw [Finsupp.degree_apply, hm, Finset.sum_singleton] at hdeg
            exact hdeg
          ext x
          by_cases hxa : x = a
          · subst hxa; simp [hma]
          · have hx : x ∉ m.support := by rw [hm]; simp [hxa]
            simp [Finsupp.notMem_support_iff.mp hx, Ne.symm hxa] }
    exact Nat.card_unique

private lemma card_finsupp_support_eq_pair {a b : Fin 11} (hab : a ≠ b) (d : ℕ) :
    Nat.card {m : Fin 11 →₀ ℕ // m.support = {a, b} ∧ m.degree = d} = d - 1 := by
  have hsum2 : ∀ {m : Fin 11 →₀ ℕ}, m.support = {a, b} → m.degree = d →
      m a + m b = d ∧ 0 < m a ∧ 0 < m b := fun {m} hm hdeg ↦ by
    have hha : 0 < m a := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by rw [hm]; simp))
    have hhb : 0 < m b := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by rw [hm]; simp))
    rw [Finsupp.degree_apply, hm, Finset.sum_pair hab] at hdeg
    exact ⟨hdeg, hha, hhb⟩
  let e : {m : Fin 11 →₀ ℕ // m.support = {a, b} ∧ m.degree = d} ≃ Fin (d - 1) :=
    { toFun := fun ⟨m, hm, hdeg⟩ ↦
        have ⟨hsum, ha, hb⟩ := hsum2 hm hdeg
        ⟨m a - 1, by omega⟩
      invFun := fun i ↦
        ⟨Finsupp.single a (i.1 + 1) + Finsupp.single b (d - 1 - i.1), by
          have hi : i.1 < d - 1 := i.2
          refine ⟨?_, ?_⟩
          · ext x
            simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finset.mem_insert,
              Finset.mem_singleton]
            by_cases hxa : x = a
            · subst hxa; simp [Finsupp.single_apply]
            · by_cases hxb : x = b
              · subst hxb; simp [Finsupp.single_apply]; omega
              · simp [hxa, hxb]
          · rw [map_add, Finsupp.degree_single, Finsupp.degree_single]; omega⟩
      left_inv := fun ⟨m, hm, hdeg⟩ ↦ Subtype.ext <| by
        have ⟨hsum, ha, hb⟩ := hsum2 hm hdeg
        ext x
        simp only [Finsupp.add_apply, Finsupp.single_apply]
        by_cases hxa : x = a
        · subst hxa; simp [hab.symm]; omega
        · by_cases hxb : x = b
          · subst hxb; simp [hab]; omega
          · have hx : x ∉ m.support := by rw [hm]; simp [hxa, hxb]
            simp [Ne.symm hxa, Ne.symm hxb, Finsupp.notMem_support_iff.mp hx]
      right_inv := fun i ↦ Fin.ext <| by simp [Finsupp.add_apply, hab.symm] }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma card_finsupp_support_eq_triple {a b c : Fin 11} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (d : ℕ) :
    Nat.card {m : Fin 11 →₀ ℕ // m.support = {a, b, c} ∧ m.degree = d} = (d - 1).choose 2 := by
  let P := {p : Fin (d - 1) × Fin (d - 1) // p.1 < p.2}
  have hsum3 : ∀ {m : Fin 11 →₀ ℕ}, m.support = {a, b, c} → m.degree = d →
      m a + m b + m c = d ∧ 0 < m a ∧ 0 < m b ∧ 0 < m c := fun {m} hm hdeg ↦ by
    have hha : 0 < m a := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by rw [hm]; simp))
    have hhb : 0 < m b := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by rw [hm]; simp))
    have hhc : 0 < m c := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by rw [hm]; simp))
    rw [Finsupp.degree_apply, hm, Finset.sum_insert (by simp [hab, hac]),
      Finset.sum_pair hbc] at hdeg
    exact ⟨by omega, hha, hhb, hhc⟩
  let e : {m : Fin 11 →₀ ℕ // m.support = {a, b, c} ∧ m.degree = d} ≃ P :=
    { toFun := fun ⟨m, hm, hdeg⟩ ↦
        have ⟨hsum, ha, hb, hc⟩ := hsum3 hm hdeg
        ⟨(⟨m a - 1, by omega⟩, ⟨m a + m b - 1, by omega⟩), by
          change m a - 1 < m a + m b - 1; omega⟩
      invFun := fun ⟨(i, j), hij⟩ ↦
        have hi : i.1 < j.1 := hij
        have hj : j.1 < d - 1 := j.2
        ⟨Finsupp.single a (i.1 + 1) + Finsupp.single b (j.1 - i.1) +
          Finsupp.single c (d - 1 - j.1), by
          refine ⟨?_, ?_⟩
          · ext x
            simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finset.mem_insert,
              Finset.mem_singleton]
            by_cases hxa : x = a
            · subst hxa; simp [Finsupp.single_apply]
            · by_cases hxb : x = b
              · subst hxb; simp [Finsupp.single_apply]; omega
              · by_cases hxc : x = c
                · subst hxc; simp [Finsupp.single_apply]; omega
                · simp [hxa, hxb, hxc]
          · rw [map_add, map_add, Finsupp.degree_single, Finsupp.degree_single,
              Finsupp.degree_single]; omega⟩
      left_inv := fun ⟨m, hm, hdeg⟩ ↦ Subtype.ext <| by
        have ⟨hsum, ha, hb, hc⟩ := hsum3 hm hdeg
        ext x
        simp only [Finsupp.add_apply, Finsupp.single_apply]
        by_cases hxa : x = a
        · subst hxa; simp [hab.symm, hac.symm]; omega
        · by_cases hxb : x = b
          · subst hxb; simp [hab, hbc.symm]; omega
          · by_cases hxc : x = c
            · subst hxc; simp [hac, hbc]; omega
            · have hx : x ∉ m.support := by rw [hm]; simp [hxa, hxb, hxc]
              simp [Ne.symm hxa, Ne.symm hxb, Ne.symm hxc, Finsupp.notMem_support_iff.mp hx]
      right_inv := fun ⟨(i, j), hij⟩ ↦ Subtype.ext <| Prod.ext
        (Fin.ext <| by simp [Finsupp.add_apply, hab.symm, hac.symm])
        (Fin.ext <| by
          have hi : i.1 < j.1 := hij
          simp only [Finsupp.add_apply, Finsupp.single_apply, ↓reduceIte, hab.symm, hac.symm,
            hab, hbc.symm, add_zero, zero_add]
          omega) }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  have hP : Fintype.card P = ((Finset.univ : Finset (Fin (d - 1))).powersetCard 2).card := by
    let e2 : P ≃ ↥((Finset.univ : Finset (Fin (d - 1))).powersetCard 2) :=
      { toFun := fun ⟨(i, j), hij⟩ ↦
          ⟨{i, j}, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hij.ne⟩⟩
        invFun := fun ⟨s, hs⟩ ↦
          let h2 := (Finset.mem_powersetCard.mp hs).2
          let hpos : s.Nonempty := Finset.card_pos.mp (by omega)
          ⟨(s.min' hpos, s.max' hpos), by
            by_contra hle
            have heq : s.min' hpos = s.max' hpos :=
              le_antisymm (Finset.min'_le s _ (Finset.max'_mem s hpos)) (not_lt.mp hle)
            have hcard := Finset.card_le_card (s := s) (t := {s.min' hpos}) fun x hx ↦
              Finset.mem_singleton.mpr
                (le_antisymm (heq ▸ Finset.le_max' s x hx) (Finset.min'_le s x hx))
            rw [h2, Finset.card_singleton] at hcard; omega⟩
        left_inv := fun ⟨(i, j), hij⟩ ↦ Subtype.ext <| Prod.ext
          (le_antisymm (Finset.min'_le _ i (by simp))
            (Finset.le_min' _ (Finset.insert_nonempty i {j}) _ fun y hy ↦ by
              rcases Finset.mem_insert.mp hy with rfl | hy
              · exact le_rfl
              · rw [Finset.mem_singleton.mp hy]; exact hij.le))
          (le_antisymm
            (Finset.max'_le _ (Finset.insert_nonempty i {j}) _ fun y hy ↦ by
              rcases Finset.mem_insert.mp hy with rfl | hy
              · exact hij.le
              · rw [Finset.mem_singleton.mp hy])
            (Finset.le_max' _ j (by simp)))
        right_inv := fun ⟨s, hs⟩ ↦ Subtype.ext <| by
          have h2 := (Finset.mem_powersetCard.mp hs).2
          have hpos : s.Nonempty := Finset.card_pos.mp (by omega)
          have hne : s.min' hpos ≠ s.max' hpos := fun heq ↦ by
            have hc := Finset.card_le_card (s := s) (t := {s.min' hpos}) fun x hx ↦
              Finset.mem_singleton.mpr
                (le_antisymm (heq ▸ Finset.le_max' s x hx) (Finset.min'_le s x hx))
            rw [h2, Finset.card_singleton] at hc; omega
          exact Finset.eq_of_subset_of_card_le
            (fun x hx ↦ by
              rcases Finset.mem_insert.mp hx with rfl | hx
              · exact Finset.min'_mem s hpos
              · rw [Finset.mem_singleton.mp hx]; exact Finset.max'_mem s hpos)
            (by rw [Finset.card_pair hne, h2]) }
    rw [Fintype.card_congr e2, Fintype.card_coe]
  rw [hP, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma charDepFacetFinset_injective : Function.Injective charDepFacetFinset := by
  have hinj_vert : ∀ j₁ j₂ : Fin 20, charDepFacetVert j₁ = charDepFacetVert j₂ → j₁ = j₂ := by
    decide
  intro j₁ j₂ heq
  apply hinj_vert
  funext c
  have hord (j : Fin 20) :
      charDepFacetVert j 0 < charDepFacetVert j 1 ∧
      charDepFacetVert j 1 < charDepFacetVert j 2 :=
    ⟨charDepFacetVert_strictMono j (by decide), charDepFacetVert_strictMono j (by decide)⟩
  have hmem (a b : Fin 20) (h : charDepFacetFinset a = charDepFacetFinset b) (k : Fin 3) :
      charDepFacetVert a k = charDepFacetVert b 0 ∨
      charDepFacetVert a k = charDepFacetVert b 1 ∨
      charDepFacetVert a k = charDepFacetVert b 2 := by
    have hm : charDepFacetVert a k ∈ charDepFacetFinset b := by
      rw [← h, mem_charDepFacetFinset_iff]; exact ⟨k, rfl⟩
    rw [charDepFacetFinset_def] at hm
    simpa [Finset.mem_insert, Finset.mem_singleton] using hm
  obtain ⟨h10, h11⟩ := hord j₁
  obtain ⟨h20, h21⟩ := hord j₂
  have h0 : charDepFacetVert j₁ 0 = charDepFacetVert j₂ 0 := by
    rcases hmem j₁ j₂ heq 0 with h | h | h <;> rcases hmem j₂ j₁ heq.symm 0 with h' | h' | h' <;>
      omega
  have h2 : charDepFacetVert j₁ 2 = charDepFacetVert j₂ 2 := by
    rcases hmem j₁ j₂ heq 2 with h | h | h <;> rcases hmem j₂ j₁ heq.symm 2 with h' | h' | h' <;>
      omega
  have h1 : charDepFacetVert j₁ 1 = charDepFacetVert j₂ 1 := by
    rcases hmem j₁ j₂ heq 1 with h | h | h <;> omega
  fin_cases c
  · exact h0
  · exact h1
  · exact h2

private lemma card_indepMonomials_eq (d : ℕ) :
    Nat.card {m : Fin 11 →₀ ℕ //
        charDepSimpleGraph.IsIndepSet (m.support : Set (Fin 11)) ∧ m.degree = d} =
      10 * d ^ 2 + 1 := by
  classical
  let M := {m : Fin 11 →₀ ℕ //
    charDepSimpleGraph.IsIndepSet (m.support : Set (Fin 11)) ∧ m.degree = d}
  let P0 := {m : Fin 11 →₀ ℕ // m.support = ∅ ∧ m.degree = d}
  let P1 := Σ a : Fin 11, {m : Fin 11 →₀ ℕ // m.support = {a} ∧ m.degree = d}
  let P2 := Σ p : {p : Fin 11 × Fin 11 // p ∈ nonEdgePairs},
    {m : Fin 11 →₀ ℕ // m.support = {p.1.1, p.1.2} ∧ m.degree = d}
  let P3 := Σ j : Fin 20, {m : Fin 11 →₀ ℕ // m.support = charDepFacetFinset j ∧ m.degree = d}
  have hfin_deg : Finite {m : Fin 11 →₀ ℕ // m.degree = d} :=
    Finite.of_injective
      (fun m : {m : Fin 11 →₀ ℕ // m.degree = d} ↦
        (fun i : Fin 11 ↦ (⟨m.1 i, by
          have hle : m.1 i ≤ m.1.degree := by
            rw [Finsupp.degree_apply]
            by_cases hi : i ∈ m.1.support
            · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi
            · rw [Finsupp.notMem_support_iff.mp hi]; exact Nat.zero_le _
          have hmd : m.1.degree = d := m.2
          omega⟩ : Fin (d + 1))))
      (fun _ _ h ↦ Subtype.ext <| Finsupp.ext fun i ↦ congrArg Fin.val (congrFun h i))
  have hfin_sub (s : Finset (Fin 11)) :
      Finite {m : Fin 11 →₀ ℕ // m.support = s ∧ m.degree = d} :=
    Finite.of_injective
      (fun x : {m : Fin 11 →₀ ℕ // m.support = s ∧ m.degree = d} ↦
        (⟨x.1, x.2.2⟩ : {m : Fin 11 →₀ ℕ // m.degree = d}))
      (fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : {m : Fin 11 →₀ ℕ // m.degree = d} → _) h))
  let toSum : M → (P0 ⊕ P1) ⊕ (P2 ⊕ P3) := fun ⟨m, hind, hdeg⟩ ↦
    if h0 : m.support.card = 0 then .inl (.inl ⟨m, Finset.card_eq_zero.mp h0, hdeg⟩)
    else if h1 : m.support.card = 1 then
      let a := (Finset.card_eq_one.mp h1).choose
      .inl (.inr ⟨a, ⟨m, (Finset.card_eq_one.mp h1).choose_spec, hdeg⟩⟩)
    else if h2 : m.support.card = 2 then
      let hpos : m.support.Nonempty := Finset.card_pos.mp (by omega)
      let a := m.support.min' hpos
      let b := m.support.max' hpos
      have hab : a < b := by
        by_contra hle
        have heq : a = b :=
          le_antisymm (Finset.min'_le _ b (Finset.max'_mem _ hpos)) (not_lt.mp hle)
        have hc := Finset.card_le_card (s := m.support) (t := {a}) fun x hx ↦
          Finset.mem_singleton.mpr
            (le_antisymm (heq ▸ Finset.le_max' _ x hx) (Finset.min'_le _ x hx))
        rw [h2, Finset.card_singleton] at hc; omega
      have hsupp : m.support = {a, b} := Finset.eq_of_subset_of_card_le
        (fun x hx ↦ by
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact Finset.min'_mem _ hpos
          · rw [Finset.mem_singleton.mp hx]; exact Finset.max'_mem _ hpos)
        (by rw [Finset.card_pair hab.ne, h2]) |>.symm
      have hp : (a, b) ∈ nonEdgePairs := mem_nonEdgePairs_iff.mpr
        ⟨hab, hind (Finset.min'_mem _ hpos) (Finset.max'_mem _ hpos) hab.ne⟩
      .inr (.inl ⟨⟨(a, b), hp⟩, ⟨m, hsupp, hdeg⟩⟩)
    else
      have hle := isIndepSet_card_le_three hind
      have h3 : m.support.card = 3 := by omega
      let j := (exists_charDepFacet_subset_of_isIndepSet hind).choose
      have hsub := (exists_charDepFacet_subset_of_isIndepSet hind).choose_spec
      have hsupp : m.support = charDepFacetFinset j :=
        Finset.eq_of_subset_of_card_le hsub (by rw [h3, charDepFacetFinset_card j])
      .inr (.inr ⟨j, ⟨m, hsupp, hdeg⟩⟩)
  let ofSum : (P0 ⊕ P1) ⊕ (P2 ⊕ P3) → M
    | .inl (.inl ⟨m, hsupp, hdeg⟩) => ⟨m, by rw [hsupp]; simp, hdeg⟩
    | .inl (.inr ⟨_, ⟨m, hsupp, hdeg⟩⟩) => ⟨m, by rw [hsupp]; simp, hdeg⟩
    | .inr (.inl ⟨⟨(a, b), hp⟩, ⟨m, hsupp, hdeg⟩⟩) =>
      ⟨m, (by
        obtain ⟨_, hnot⟩ := mem_nonEdgePairs_iff.mp hp
        rw [hsupp]; intro u hu v hv hne huv
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        · exact hne rfl
        · exact hnot huv
        · exact hnot huv.symm
        · exact hne rfl), hdeg⟩
    | .inr (.inr ⟨j, ⟨m, hsupp, hdeg⟩⟩) => ⟨m, hsupp ▸ charDepFacetFinset_indep j, hdeg⟩
  have hbij : Function.Bijective ofSum := by
    refine ⟨?_, fun x ↦ ⟨toSum x, by
      rcases x with ⟨m, hind, hdeg⟩
      dsimp only [toSum]
      split_ifs <;> rfl⟩⟩
    intro x y hxy
    have hval : (ofSum x).1 = (ofSum y).1 := congrArg Subtype.val hxy
    rcases x with (⟨m, hm, hd⟩ | ⟨a, ⟨m, hm, hd⟩⟩) |
        (⟨⟨⟨a, b⟩, hp⟩, ⟨m, hm, hd⟩⟩ | ⟨j, ⟨m, hm, hd⟩⟩) <;>
    rcases y with (⟨m', hm', hd'⟩ | ⟨a', ⟨m', hm', hd'⟩⟩) |
        (⟨⟨⟨a', b'⟩, hp'⟩, ⟨m', hm', hd'⟩⟩ | ⟨j', ⟨m', hm', hd'⟩⟩) <;>
      dsimp only [ofSum] at hval <;> subst hval
    · rfl
    · exfalso; have h := congrArg Finset.card (hm.symm.trans hm'); simp at h
    · exfalso; have h := congrArg Finset.card (hm.symm.trans hm')
      rw [Finset.card_empty, Finset.card_pair (mem_nonEdgePairs_iff.mp hp').1.ne] at h; omega
    · exfalso; have h := congrArg Finset.card (hm.symm.trans hm')
      rw [Finset.card_empty, charDepFacetFinset_card] at h; omega
    · exfalso; have h := congrArg Finset.card (hm.symm.trans hm'); simp at h
    · obtain rfl : a = a' := Finset.singleton_injective (hm.symm.trans hm'); rfl
    · exfalso; have h := congrArg Finset.card (hm.symm.trans hm')
      rw [Finset.card_singleton, Finset.card_pair (mem_nonEdgePairs_iff.mp hp').1.ne] at h; omega
    · exfalso; have h := congrArg Finset.card (hm.symm.trans hm')
      rw [Finset.card_singleton, charDepFacetFinset_card] at h; omega
    · exfalso; have h := congrArg Finset.card (hm.symm.trans hm')
      rw [Finset.card_pair (mem_nonEdgePairs_iff.mp hp).1.ne, Finset.card_empty] at h; omega
    · exfalso; have h := congrArg Finset.card (hm.symm.trans hm')
      rw [Finset.card_pair (mem_nonEdgePairs_iff.mp hp).1.ne, Finset.card_singleton] at h; omega
    · have heq : ({a, b} : Finset (Fin 11)) = {a', b'} := hm.symm.trans hm'
      have hlt := (mem_nonEdgePairs_iff.mp hp).1
      have hlt' := (mem_nonEdgePairs_iff.mp hp').1
      have ha : a ∈ ({a', b'} : Finset (Fin 11)) := by rw [← heq]; simp
      have hb : b ∈ ({a', b'} : Finset (Fin 11)) := by rw [← heq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact (hlt.ne rfl).elim
      · rfl
      · exact (lt_asymm hlt hlt').elim
      · exact (hlt.ne rfl).elim
    · exfalso; have h := congrArg Finset.card (hm.symm.trans hm')
      rw [Finset.card_pair (mem_nonEdgePairs_iff.mp hp).1.ne, charDepFacetFinset_card] at h; omega
    · exfalso; have h := congrArg Finset.card (hm.symm.trans hm')
      rw [charDepFacetFinset_card, Finset.card_empty] at h; omega
    · exfalso; have h := congrArg Finset.card (hm.symm.trans hm')
      rw [charDepFacetFinset_card, Finset.card_singleton] at h; omega
    · exfalso; have h := congrArg Finset.card (hm.symm.trans hm')
      rw [charDepFacetFinset_card, Finset.card_pair (mem_nonEdgePairs_iff.mp hp').1.ne] at h; omega
    · obtain rfl : j = j' := charDepFacetFinset_injective (hm.symm.trans hm'); rfl
  have hfinP0 : Finite P0 := hfin_sub ∅
  have hfinP1 : Finite P1 := @Finite.instSigma _ _ inferInstance (fun a ↦ hfin_sub {a})
  have hfinP2 : Finite P2 := @Finite.instSigma _ _ inferInstance (fun p ↦ hfin_sub {p.1.1, p.1.2})
  have hfinP3 : Finite P3 := @Finite.instSigma _ _ inferInstance (fun j ↦ hfin_sub _)
  have heq_card : Nat.card M = Nat.card P0 + Nat.card P1 + (Nat.card P2 + Nat.card P3) := by
    rw [← Nat.card_congr (Equiv.ofBijective ofSum hbij), Nat.card_sum, Nat.card_sum, Nat.card_sum]
  rw [heq_card]
  have hc0 : Nat.card P0 = if d = 0 then 1 else 0 := card_finsupp_support_eq_empty d
  have hc1 : Nat.card P1 = 11 * (if d = 0 then 0 else 1) := by
    rw [Nat.card_sigma]
    simp only [card_finsupp_support_eq_singleton, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
  have hc2 : Nat.card P2 = 30 * (d - 1) := by
    have hnd : nonEdgePairs.Nodup := by decide
    have hlen : nonEdgePairs.length = 30 := by decide
    rw [Nat.card_sigma]
    have hsum : (∑ p : {p : Fin 11 × Fin 11 // p ∈ nonEdgePairs},
        Nat.card {m : Fin 11 →₀ ℕ // m.support = {p.1.1, p.1.2} ∧ m.degree = d}) =
        ∑ _p : {p : Fin 11 × Fin 11 // p ∈ nonEdgePairs}, (d - 1) :=
      Finset.sum_congr rfl fun p _ ↦
        card_finsupp_support_eq_pair (mem_nonEdgePairs_iff.mp p.2).1.ne d
    rw [hsum, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have hcard_ne : Fintype.card {p : Fin 11 × Fin 11 // p ∈ nonEdgePairs} = 30 := by
      have e_ne : {p : Fin 11 × Fin 11 // p ∈ nonEdgePairs} ≃ ↥nonEdgePairs.toFinset :=
        Equiv.subtypeEquivRight fun _ ↦ List.mem_toFinset.symm
      rw [Fintype.card_congr e_ne, Fintype.card_coe, List.toFinset_card_of_nodup hnd, hlen]
    rw [hcard_ne]
  have hc3 : Nat.card P3 = 20 * (d - 1).choose 2 := by
    rw [Nat.card_sigma]
    have hsum : (∑ j : Fin 20,
        Nat.card {m : Fin 11 →₀ ℕ // m.support = charDepFacetFinset j ∧ m.degree = d}) =
        ∑ _j : Fin 20, (d - 1).choose 2 := Finset.sum_congr rfl fun j _ ↦ by
      have h01 : charDepFacetVert j 0 ≠ charDepFacetVert j 1 :=
        (charDepFacetVert_strictMono j (by decide)).ne
      have h02 : charDepFacetVert j 0 ≠ charDepFacetVert j 2 :=
        (charDepFacetVert_strictMono j (by decide)).ne
      have h12 : charDepFacetVert j 1 ≠ charDepFacetVert j 2 :=
        (charDepFacetVert_strictMono j (by decide)).ne
      simpa only [charDepFacetFinset_def] using card_finsupp_support_eq_triple h01 h02 h12 d
    rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [hc0, hc1, hc2, hc3]
  rcases d with _ | d
  · simp
  · simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
    have hch : 20 * d.choose 2 = 10 * (d * (d - 1)) := by
      rw [Nat.choose_two_right]
      have heven : 2 ∣ d * (d - 1) := by
        rcases Nat.even_or_odd d with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨k * (k + k - 1), by ring⟩
        · refine ⟨(2 * k + 1) * k, ?_⟩
          have hsub : 2 * k + 1 - 1 = 2 * k := by omega
          rw [hsub]; ring
      obtain ⟨q, hq⟩ := heven
      rw [hq, Nat.mul_div_right q (by decide)]; ring
    rw [hch]
    rcases d with _ | k
    · simp
    · simp only [Nat.add_sub_cancel]; ring

private lemma weight_one_eq_degree {ι : Type*} (m : ι →₀ ℕ) :
    Finsupp.weight (1 : ι → ℕ) m = m.degree := by
  simp [Finsupp.weight_apply, Finsupp.degree_apply, Finsupp.sum]

/-- The degree-`d` graded piece of `K[x₁..x₁₁] / I(G)` has `K`-dimension `10 * d ^ 2 + 1`. -/
theorem finrank_quotientPiece_edgeIdeal (K : Type*) [Field K] (d : ℕ) :
    Module.finrank K
        (quotientPiece (homogeneousSubmodule (Fin 11) K) (charDepSimpleGraph.edgeIdeal K) d) =
      10 * d ^ 2 + 1 := by
  classical
  let G := charDepSimpleGraph
  let I := G.edgeIdeal K
  let e := G.edgeRingAlgEquivStanleyReisnerRing K
  let F := G.indepComplex.faceIdeal
  let b := MvPolynomial.stanleyReisnerMonomialBasis K F
  let Idx := {m : Fin 11 →₀ ℕ // G.IsIndepSet (m.support : Set (Fin 11)) ∧ m.degree = d}
  have hF_iff : ∀ s : Set (Fin 11), s ∈ F ↔ G.IsIndepSet s := fun s ↦ by
    dsimp only [F]
    rw [SimpleGraph.faceIdeal_indepComplex, SimpleGraph.mem_indepLowerSet_iff]
  let toFace : Idx ↪ {m : Fin 11 →₀ ℕ // (m.support : Set (Fin 11)) ∈ F} :=
    ⟨fun m ↦ ⟨m.1, (hF_iff _).mpr m.2.1⟩, fun _ _ h ↦ Subtype.ext <|
      congrArg (Subtype.val : {m : Fin 11 →₀ ℕ // (m.support : Set (Fin 11)) ∈ F} → _) h⟩
  let vec : Idx → quotientPiece (homogeneousSubmodule (Fin 11) K) I d :=
    fun m ↦ ⟨Ideal.Quotient.mk I (monomial m.1 1),
      mk_mem_quotientPiece _ _ ((mem_homogeneousSubmodule d _).mpr
        (isHomogeneous_monomial 1 m.2.2))⟩
  have hlin : LinearIndependent K vec := by
    have hcomp :
        (e.toLinearEquiv.toLinearMap ∘ₗ
          (quotientPiece (homogeneousSubmodule (Fin 11) K) I d).subtype) ∘ vec =
          b ∘ toFace := by
      funext m
      change e (Ideal.Quotient.mkₐ K (G.edgeIdeal K) (monomial m.1 1)) = b (toFace m)
      rw [← SimpleGraph.edgeRingMk_def, SimpleGraph.edgeRingAlgEquivStanleyReisnerRing_mk,
        MvPolynomial.stanleyReisnerMonomialBasis_apply]
      rfl
    have hbi : LinearIndependent K (b ∘ toFace) := b.linearIndependent.comp toFace toFace.injective
    rw [← hcomp] at hbi
    exact LinearIndependent.of_comp _ hbi
  have hspan : Submodule.span K (Set.range vec) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨x, hx⟩ _
    obtain ⟨f, hf_hom, rfl⟩ := (mem_quotientPiece_iff _ _).mp hx
    have hf_deg : f.IsHomogeneous d := (mem_homogeneousSubmodule d f).mp hf_hom
    have hdeg_of_mem : ∀ m ∈ f.support, m.degree = d := fun m hm ↦ by
      rw [← weight_one_eq_degree]; exact hf_deg (mem_support_iff.mp hm)
    have hf_sum : f = ∑ m ∈ f.support, monomial m (f.coeff m) := f.as_sum
    have hmem_span : ∀ m (hm : m ∈ f.support),
        (⟨Ideal.Quotient.mk I (monomial m (f.coeff m)),
          mk_mem_quotientPiece _ _ ((mem_homogeneousSubmodule d _).mpr
            (isHomogeneous_monomial _ (hdeg_of_mem m hm)))⟩ :
          quotientPiece (homogeneousSubmodule (Fin 11) K) I d) ∈
          Submodule.span K (Set.range vec) := by
      intro m hm
      have hmd : m.degree = d := hdeg_of_mem m hm
      by_cases hind : G.IsIndepSet (m.support : Set (Fin 11))
      · have hsmul : (⟨Ideal.Quotient.mk I (monomial m (f.coeff m)),
            mk_mem_quotientPiece _ _ ((mem_homogeneousSubmodule d _).mpr
              (isHomogeneous_monomial _ hmd))⟩ :
            quotientPiece (homogeneousSubmodule (Fin 11) K) I d) =
            f.coeff m • vec ⟨m, hind, hmd⟩ := by
          apply Subtype.ext
          change Ideal.Quotient.mkₐ K I (monomial m (f.coeff m)) =
            f.coeff m • Ideal.Quotient.mkₐ K I (monomial m 1)
          rw [← map_smul, smul_monomial, smul_eq_mul, mul_one]
        rw [hsmul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨m, hind, hmd⟩, rfl⟩)
      · have hzero : Ideal.Quotient.mk I (monomial m (f.coeff m)) = 0 := by
          rw [Ideal.Quotient.eq_zero_iff_mem, SimpleGraph.mem_edgeIdeal_iff]
          intro n hn
          have hnm : n = m := Finset.mem_singleton.mp (support_monomial_subset hn)
          exact hnm ▸ hind
        have hsub0 : (⟨Ideal.Quotient.mk I (monomial m (f.coeff m)),
            mk_mem_quotientPiece _ _ ((mem_homogeneousSubmodule d _).mpr
              (isHomogeneous_monomial _ hmd))⟩ :
            quotientPiece (homogeneousSubmodule (Fin 11) K) I d) = 0 := Subtype.ext hzero
        rw [hsub0]
        exact Submodule.zero_mem _
    have hx_eq : (⟨Ideal.Quotient.mk I f, hx⟩ :
        quotientPiece (homogeneousSubmodule (Fin 11) K) I d) =
        ∑ m ∈ f.support.attach,
          (⟨Ideal.Quotient.mk I (monomial m.1 (f.coeff m.1)),
            mk_mem_quotientPiece _ _ ((mem_homogeneousSubmodule d _).mpr
              (isHomogeneous_monomial _ (hdeg_of_mem m.1 m.2)))⟩ :
            quotientPiece (homogeneousSubmodule (Fin 11) K) I d) := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      change Ideal.Quotient.mk I f =
        ∑ m ∈ f.support.attach, Ideal.Quotient.mk I (monomial m.1 (f.coeff m.1))
      conv_lhs => rw [hf_sum, map_sum]
      exact (Finset.sum_attach f.support
        (fun m ↦ Ideal.Quotient.mk I (monomial m (f.coeff m)))).symm
    rw [hx_eq]
    exact Submodule.sum_mem _ fun m _ ↦ hmem_span m.1 m.2
  let basisD : Module.Basis Idx K (quotientPiece (homogeneousSubmodule (Fin 11) K) I d) :=
    Module.Basis.mk hlin hspan.ge
  rw [Module.finrank_eq_nat_card_basis basisD, card_indepMonomials_eq d]

end FacetsAndHilbert

/-! ### Section 3: Exact Cohen–Macaulay Reduction from `I(D)` to `I(G)` -/

section SqVarReduction

/-- `I(D)` is obtained from `I(G)` by extending along `sqVarAlgHom 0`, `sqVarAlgHom 1`, and
`sqVarAlgHom 2`. -/
theorem weightedEdgeIdeal_charDepDigraph_eq_map_sqVar (K : Type*) [CommRing K] :
    MvPolynomial.weightedEdgeIdeal K charDepDigraph charDepWeights =
      (((charDepSimpleGraph.edgeIdeal K).map
        (MvPolynomial.sqVarAlgHom (R := K) (0 : Fin 11)).toRingHom).map
        (MvPolynomial.sqVarAlgHom (R := K) (1 : Fin 11)).toRingHom).map
        (MvPolynomial.sqVarAlgHom (R := K) (2 : Fin 11)).toRingHom := by
  let φ0 := (MvPolynomial.sqVarAlgHom (R := K) (0 : Fin 11)).toRingHom
  let φ1 := (MvPolynomial.sqVarAlgHom (R := K) (1 : Fin 11)).toRingHom
  let φ2 := (MvPolynomial.sqVarAlgHom (R := K) (2 : Fin 11)).toRingHom
  have hφ : ∀ v : Fin 11, φ2 (φ1 (φ0 (X v))) = X v ^ charDepWeights v := fun v ↦ by
    fin_cases v <;> simp [φ0, φ1, φ2, sqVarAlgHom_X, charDepWeights_apply]
  have hno_heavy : ∀ u v : Fin 11, (u, v) ∈ charDepArcs → charDepWeights u = 1 := by
    have hge3 : charDepArcs.all (fun p ↦ decide (3 ≤ p.1.1)) = true := by decide
    intro u v huv
    have hu : 3 ≤ u.1 := of_decide_eq_true (List.all_eq_true.mp hge3 (u, v) huv)
    fin_cases u <;> simp_all [charDepWeights_apply]
  rw [weightedEdgeIdeal_def, SimpleGraph.edgeIdeal_def, Ideal.map_span, Ideal.map_span,
    Ideal.map_span]
  refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
  · rintro _ ⟨u, v, huv, rfl⟩
    have huv' : (u, v) ∈ charDepArcs := huv
    have hne : u ≠ v := charDepDigraph_isOriented.isLoopless.ne_of_adj huv
    have hwu : charDepWeights u = 1 := hno_heavy u v huv'
    have hgen : φ2 (φ1 (φ0 (X u * X v))) = weightedEdgeMonomial K charDepWeights u v := by
      simp only [map_mul, hφ, hwu, pow_one, weightedEdgeMonomial_def]
    rw [← hgen]
    exact Ideal.subset_span ⟨φ1 (φ0 (X u * X v)),
      ⟨φ0 (X u * X v), ⟨X u * X v, ⟨u, v, ⟨hne, .inl huv'⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
  · rintro _ ⟨_, ⟨_, ⟨_, ⟨u, v, huv, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    rw [charDepSimpleGraph_adj] at huv
    rcases huv.2 with huv' | hvu'
    · have hwu : charDepWeights u = 1 := hno_heavy u v huv'
      have hgen : φ2 (φ1 (φ0 (X u * X v))) = weightedEdgeMonomial K charDepWeights u v := by
        simp only [map_mul, hφ, hwu, pow_one, weightedEdgeMonomial_def]
      rw [hgen]
      exact Ideal.subset_span ⟨u, v, huv', rfl⟩
    · have hwv : charDepWeights v = 1 := hno_heavy v u hvu'
      have hgen : φ2 (φ1 (φ0 (X u * X v))) = weightedEdgeMonomial K charDepWeights v u := by
        simp only [map_mul, hφ, hwv, pow_one, weightedEdgeMonomial_def, mul_comm]
      rw [hgen]
      exact Ideal.subset_span ⟨v, u, hvu', rfl⟩

/-- For every field `K`, `K[x₁..x₁₁] / I(D)` is Cohen–Macaulay if and only if
`K[x₁..x₁₁] / I(G)` is Cohen–Macaulay. -/
theorem isCohenMacaulay_charDepDigraph_iff_charDepSimpleGraph (K : Type*) [Field K] :
    TauCeti.Ring.IsCohenMacaulay
        (MvPolynomial (Fin 11) K ⧸
          MvPolynomial.weightedEdgeIdeal K charDepDigraph charDepWeights) ↔
      TauCeti.Ring.IsCohenMacaulay
        (MvPolynomial (Fin 11) K ⧸ charDepSimpleGraph.edgeIdeal K) := by
  rw [weightedEdgeIdeal_charDepDigraph_eq_map_sqVar K]
  have h0 : MvPolynomial.IsMonomialIdeal (charDepSimpleGraph.edgeIdeal K) := by
    rw [SimpleGraph.edgeIdeal_eq_stanleyReisnerIdeal_indepLowerSet]
    exact MvPolynomial.isMonomialIdeal_stanleyReisnerIdeal K _
  have h1 := h0.isMonomialIdeal_map_sqVarAlgHom (0 : Fin 11)
  have h2 := h1.isMonomialIdeal_map_sqVarAlgHom (1 : Fin 11)
  rw [h2.isCohenMacaulay_quotient_map_sqVarAlgHom_iff 2,
    h1.isCohenMacaulay_quotient_map_sqVarAlgHom_iff 1,
    h0.isCohenMacaulay_quotient_map_sqVarAlgHom_iff 0]

end SqVarReduction

end Papers.arxiv_1710_03785
