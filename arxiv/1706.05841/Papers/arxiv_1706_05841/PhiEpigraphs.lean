module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: Absos
Ali Shaikh, Akhlad Iqbal, and Chandan Kumar Mondal, "Some results on \varphi-convex functions and
geodesic \varphi-convex functions", arXiv:1706.05841 (v1), https://arxiv.org/abs/1706.05841.
Original paper copyright (c) 2017 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_1706_05841.GeodesicPhiConvex

import Mathlib.Tactic.Linarith

/-!
# Geodesic $\varphi$-Convex Sets and $\varphi$-Epigraphs

This module formalizes Section 5 of Shaikh, Iqbal, and Mondal (`arXiv:1706.05841v1`): geodesic
$\varphi$-convex subsets of $M \times \mathbb{R}$, the $\varphi$-epigraph $E_\varphi(f)$ of a
function on a totally convex set $A \subseteq M$, the product stability remark, the epigraph
characterization of geodesic $\varphi$-convex functions (Theorem 5.1), arbitrary
intersections of geodesic $\varphi$-convex sets (Theorem 5.2), and the supremum
corollary for families of geodesic $\varphi$-convex functions with non-decreasing $\varphi$.

## Main declarations

* `Papers.arxiv_1706_05841.IsGeodesicPhiConvexSet`: geodesic $\varphi$-convex subsets of $M \times
  \mathbb{R}$ (Definition 5.1).
* `Papers.arxiv_1706_05841.phiEpigraph`: the $\varphi$-epigraph $E_\varphi(f) = \{(x, \alpha) \in
  A \times \mathbb{R} : f(x) \le \alpha\}$ (Section 5).
* `Papers.arxiv_1706_05841.IsTotallyConvex.prod_isGeodesicPhiConvexSet`: if $A \subseteq M$ is
  totally convex and $K \subseteq \mathbb{R}$ is invex with respect to $\varphi$, then $A \times K$
  is geodesic $\varphi$-convex (Section 5 remark after Definition 5.1).
* `Papers.arxiv_1706_05841.geodesicPhiConvexOn_iff_isGeodesicPhiConvexSet_phiEpigraph`:
  Theorem 5.1.
* `Papers.arxiv_1706_05841.isGeodesicPhiConvexSet_iInter`: Theorem 5.2.
* `Papers.arxiv_1706_05841.geodesicPhiConvexOn_iSup_of_nonDecreasing`: unnumbered Corollary after
  Theorem 5.2.

## Source correspondence

* Section 5, Definition 5.1: `Papers.arxiv_1706_05841.IsGeodesicPhiConvexSet`.
* Section 5, Remark (after Definition 5.1):
  `Papers.arxiv_1706_05841.IsTotallyConvex.prod_isGeodesicPhiConvexSet`.
* Section 5, $\varphi$-epigraph definition: `Papers.arxiv_1706_05841.phiEpigraph`.
* Section 5, Theorem 5.1:
  `Papers.arxiv_1706_05841.geodesicPhiConvexOn_iff_isGeodesicPhiConvexSet_phiEpigraph`.
* Section 5, Theorem 5.2:
  `Papers.arxiv_1706_05841.isGeodesicPhiConvexSet_iInter`.
* Section 5, Corollary (after Theorem 5.2):
  `Papers.arxiv_1706_05841.geodesicPhiConvexOn_iSup_of_nonDecreasing`.

## Formalization notes

* Section 5, Corollary after Theorem 5.2: for a non-empty index set $\Lambda$ (which ensures
  pointwise bounded-above real suprema satisfy $f(x) \le \alpha \iff \forall i, f_i(x) \le \alpha$),
  the intersection identity $\bigcap_{i \in \Lambda} E_\varphi(f_i) = E_\varphi(\sup_i f_i)$ holds
  verbatim and yields the corollary directly from Theorems 5.1 and 5.2.
-/

@[expose] public section

namespace Papers.arxiv_1706_05841

open Bundle Convex Set TauCeti.Manifold
open scoped Manifold

noncomputable section

section EpigraphSet

/-- The *$\varphi$-epigraph* (epigraph over `A`) of `f : X → ℝ` on `A ⊆ X`:
`E_φ(f) = {(x, α) ∈ A × ℝ : f x ≤ α}`. -/
def phiEpigraph {X : Type*} (A : Set X) (f : X → ℝ) : Set (X × ℝ) :=
  {p : X × ℝ | p.1 ∈ A ∧ f p.1 ≤ p.2}

/-- Definitional unfolding of `phiEpigraph`. -/
theorem phiEpigraph_def {X : Type*} (A : Set X) (f : X → ℝ) :
    phiEpigraph A f = {p : X × ℝ | p.1 ∈ A ∧ f p.1 ≤ p.2} := rfl

@[simp, grind =]
theorem mem_phiEpigraph_iff {X : Type*} {A : Set X} {f : X → ℝ} {x : X} {α : ℝ} :
    (x, α) ∈ phiEpigraph A f ↔ x ∈ A ∧ f x ≤ α :=
  Iff.rfl

/-- Epigraph intersection identity: for a nonempty family of pointwise bounded-above functions
`f : ι → X → ℝ` on `A`, the epigraph of `x ↦ ⨆ i, f i x` is the intersection of the epigraphs
`phiEpigraph A (f i)`. -/
theorem phiEpigraph_iSup_eq_iInter {ι X : Type*} [Nonempty ι] {A : Set X} {f : ι → X → ℝ}
    (hbdd : ∀ x ∈ A, BddAbove (range fun i ↦ f i x)) :
    phiEpigraph A (fun x ↦ ⨆ i, f i x) = ⋂ i, phiEpigraph A (f i) := by
  ext ⟨x, α⟩
  simp only [mem_phiEpigraph_iff, mem_iInter]
  constructor
  · rintro ⟨hx, hle⟩ i
    exact ⟨hx, (le_ciSup (hbdd x hx) i).trans hle⟩
  · intro h
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have hx : x ∈ A := (h i₀).1
    exact ⟨hx, ciSup_le fun i ↦ (h i).2⟩

end EpigraphSet

section GeodesicEpigraph

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-! ### Geodesic $\varphi$-convex sets and $\varphi$-epigraphs -/

variable (I) in
/-- A subset `B ⊆ M × ℝ` is *geodesic $\varphi$-convex* if for any `(x, α), (y, β) ∈ B`, every
Levi-Civita geodesic segment `γ : [0, 1] → M` with `γ 0 = x` and `γ 1 = y`, and every `t ∈ [0, 1]`,
we have `(γ t, α + t * φ β α) ∈ B`. -/
def IsGeodesicPhiConvexSet (φ : ℝ → ℝ → ℝ) (B : Set (M × ℝ)) : Prop :=
  ∀ ⦃γ : ℝ → M⦄ ⦃α β : ℝ⦄,
    IsGeodesicCurveOn I γ (Icc (0 : ℝ) 1) →
    (γ 0, α) ∈ B → (γ 1, β) ∈ B →
    ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 → (γ t, α + t * φ β α) ∈ B

/-- Definitional unfolding of `IsGeodesicPhiConvexSet`. -/
theorem isGeodesicPhiConvexSet_def (φ : ℝ → ℝ → ℝ) (B : Set (M × ℝ)) :
    IsGeodesicPhiConvexSet I φ B =
      (∀ ⦃γ : ℝ → M⦄ ⦃α β : ℝ⦄,
        IsGeodesicCurveOn I γ (Icc (0 : ℝ) 1) →
        (γ 0, α) ∈ B → (γ 1, β) ∈ B →
        ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 → (γ t, α + t * φ β α) ∈ B) := rfl

@[simp, grind =]
theorem isGeodesicPhiConvexSet_iff (φ : ℝ → ℝ → ℝ) (B : Set (M × ℝ)) :
    IsGeodesicPhiConvexSet I φ B ↔
      ∀ ⦃γ : ℝ → M⦄ ⦃α β : ℝ⦄,
        IsGeodesicCurveOn I γ (Icc (0 : ℝ) 1) →
        (γ 0, α) ∈ B → (γ 1, β) ∈ B →
        ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 → (γ t, α + t * φ β α) ∈ B :=
  Iff.rfl

/-- Product stability for geodesic $\varphi$-convex sets: if `A ⊆ M` is totally convex and
`K ⊆ ℝ` is invex with respect to `φ`, then `A ×ˢ K` is a geodesic $\varphi$-convex subset of
`M × ℝ`. -/
theorem IsTotallyConvex.prod_isGeodesicPhiConvexSet {φ : ℝ → ℝ → ℝ} {A : Set M} {K : Set ℝ}
    (hA : IsTotallyConvex I A) (hK : IsInvexSet φ K) :
    IsGeodesicPhiConvexSet I φ (A ×ˢ K) := by
  intro γ α β hγ h0 h1 t ht
  refine ⟨hA.2 hγ h0.1 h1.1 ht, ?_⟩
  simpa [smul_eq_mul] using hK h1.2 h0.2 ht

/-! ### Epigraph characterization, intersections, and suprema -/

/-- Epigraph characterization of geodesic $\varphi$-convexity: let `A ⊆ M` be totally convex and
`φ : ℝ → ℝ → ℝ` be non-decreasing. Then `f : M → ℝ` is geodesic $\varphi$-convex on `A` if and
only if its epigraph `phiEpigraph A f` is a geodesic $\varphi$-convex set in `M × ℝ`. -/
theorem geodesicPhiConvexOn_iff_isGeodesicPhiConvexSet_phiEpigraph
    {φ : ℝ → ℝ → ℝ} {A : Set M} (hA : IsTotallyConvex I A) (hφ : IsNonDecreasingBifunction φ)
    {f : M → ℝ} :
    GeodesicPhiConvexOn I φ A f ↔ IsGeodesicPhiConvexSet I φ (phiEpigraph A f) := by
  constructor
  · intro hf γ α β hγ h0 h1 t ht
    rw [mem_phiEpigraph_iff] at h0 h1 ⊢
    refine ⟨hA.2 hγ h0.1 h1.1 ht, ?_⟩
    have hgeod := hf.2 hγ h0.1 h1.1 ht
    have hmono : φ (f (γ 1)) (f (γ 0)) ≤ φ β α := hφ h1.2 h0.2
    have hmul : t * φ (f (γ 1)) (f (γ 0)) ≤ t * φ β α :=
      mul_le_mul_of_nonneg_left hmono ht.1
    linarith [h0.2]
  · intro hB
    refine ⟨hA, fun γ hγ h0 h1 t ht ↦ ?_⟩
    have hmem := hB hγ (mem_phiEpigraph_iff.mpr ⟨h0, le_rfl⟩)
      (mem_phiEpigraph_iff.mpr ⟨h1, le_rfl⟩) ht
    exact (mem_phiEpigraph_iff.mp hmem).2

/-- Arbitrary intersections of geodesic $\varphi$-convex subsets of `M × ℝ` are geodesic
$\varphi$-convex. -/
theorem isGeodesicPhiConvexSet_iInter {ι : Type*} {φ : ℝ → ℝ → ℝ} {B : ι → Set (M × ℝ)}
    (hB : ∀ i, IsGeodesicPhiConvexSet I φ (B i)) :
    IsGeodesicPhiConvexSet I φ (⋂ i, B i) := by
  intro γ α β hγ h0 h1 t ht
  rw [mem_iInter] at h0 h1 ⊢
  intro i
  exact hB i hγ (h0 i) (h1 i) ht

/-- Supremum of a family of geodesic $\varphi$-convex functions: let `{f_i}_{i ∈ ι}` be a
nonempty family of geodesic $\varphi$-convex functions on a totally convex set `A ⊆ M` which is
pointwise bounded above on `A`, and let `φ` be non-decreasing. Then `x ↦ ⨆ i, f i x` is geodesic
$\varphi$-convex on `A`. -/
theorem geodesicPhiConvexOn_iSup_of_nonDecreasing {ι : Type*} [Nonempty ι]
    {φ : ℝ → ℝ → ℝ} {A : Set M} (hA : IsTotallyConvex I A) (hφ : IsNonDecreasingBifunction φ)
    {f : ι → M → ℝ} (hf : ∀ i, GeodesicPhiConvexOn I φ A (f i))
    (hbdd : ∀ x ∈ A, BddAbove (range fun i ↦ f i x)) :
    GeodesicPhiConvexOn I φ A (fun x ↦ ⨆ i, f i x) := by
  rw [geodesicPhiConvexOn_iff_isGeodesicPhiConvexSet_phiEpigraph hA hφ,
    phiEpigraph_iSup_eq_iInter hbdd]
  refine isGeodesicPhiConvexSet_iInter fun i ↦ ?_
  exact (geodesicPhiConvexOn_iff_isGeodesicPhiConvexSet_phiEpigraph hA hφ).mp (hf i)

end GeodesicEpigraph

end

end Papers.arxiv_1706_05841
