module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jozsef Solymosi, Ching Wong, "Intersecting
   hexagons in 3-space", arXiv:1705.01272 (v3), https://arxiv.org/abs/1705.01272. Original paper
   copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Polygon.Convex.WeylMinkowski
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Data.Set.Card
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
public import Mathlib.Order.Lattice.Nat

import PaperLib.Geometry.Polygon.Convex.FanDissection

/-!
# Planar Convex Polygons, Intersection Predicates, and Fat Hexagons in 3-Space

This module formalizes the geometric definitions and core invariance and boundary properties from
Section 1 of József Solymosi and Ching Wong, *Intersecting hexagons in 3-space*
(`arXiv:1705.01272v3`, `Hexagons.tex`).

## Main declarations

* `Papers.arxiv_1705_01272.IsConvexPlanarPolygon`: planar strictly convex `k`-gons embedded
  isometrically into `EuclideanSpace ℝ (Fin 3)`, with vertex injectivity, extreme-point
  characterization, relative-interior transport, boundary disjointness, and vertex deletion.
* `Papers.arxiv_1705_01272.AlmostDisjoint`, `Papers.arxiv_1705_01272.IntersectsInAtMostEdge`,
  `Papers.arxiv_1705_01272.IntersectBadly` (Definition 3, *intersect heavily*),
  `Papers.arxiv_1705_01272.IntersectStronglyBadly`: the four pairwise hull-intersection relations
  on polygons in `ℝ³`.
* `Papers.arxiv_1705_01272.f₁`, `Papers.arxiv_1705_01272.f₂`, `Papers.arxiv_1705_01272.f₃`,
  `Papers.arxiv_1705_01272.f₃Strong`: extremal polygon counts on `n`-point sets in `ℝ³`.
* `Papers.arxiv_1705_01272.AreAdjacentVertices`, `Papers.arxiv_1705_01272.polygonInteriorAngle`,
  `Papers.arxiv_1705_01272.IsFatHexagon` (Definition 4), `Papers.arxiv_1705_01272.maxFatHexagons`,
  `Papers.arxiv_1705_01272.maxFatHexagonsStrong`: `(c, α)`-fat hexagons in `ℝ³`, odd-index
  interior-angle normalization up to `Polygon.rotate`, and extremal fat-hexagon counts.

## Source correspondence

* Section 1.1 (`Hexagons.tex`, lines 75–96): `IsConvexPlanarPolygon`, `AlmostDisjoint`
  (Definition 1), `f₁`.
* Section 1.1 (`Hexagons.tex`, lines 100–108): `IntersectsInAtMostEdge`, `f₂`.
* Section 1.2 (`Hexagons.tex`, lines 112–164): `IntersectBadly` (Definition 3, *intersect
  heavily*), `IntersectStronglyBadly`, `f₃`, `f₃Strong`, `AreAdjacentVertices`,
  `polygonInteriorAngle`, `IsFatHexagon` (Definition 4), `fin6_three_nonAdjacent_eq`,
  `IsFatHexagon.exists_odd_angles`, `maxFatHexagons`, `maxFatHexagonsStrong`.
-/

@[expose] public section

open Set EuclideanGeometry
open scoped RealInnerProductSpace EuclideanGeometry

namespace Papers.arxiv_1705_01272

/-! ### Section 1: Planar Strictly Convex Polygons in `EuclideanSpace ℝ (Fin 3)` -/

/-- A `k`-gon `P` in `EuclideanSpace ℝ (Fin 3)` is a planar strictly convex polygon if it is the
image under an affine isometric embedding `EuclideanSpace ℝ (Fin 2) →ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3)`
of a strictly positively convex `k`-gon in `EuclideanSpace ℝ (Fin 2)`. -/
def IsConvexPlanarPolygon {k : ℕ} (P : Polygon (EuclideanSpace ℝ (Fin 3)) k) : Prop :=
  ∃ (ι : EuclideanSpace ℝ (Fin 2) →ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3))
    (Q : Polygon (EuclideanSpace ℝ (Fin 2)) k),
    P = Q.map ι.toAffineMap ∧ Q.IsStrictlyPosConvex EuclideanGeometry.stdPlaneOrientation

/-- Definitional unfolding of `IsConvexPlanarPolygon`. -/
theorem isConvexPlanarPolygon_def {k : ℕ} (P : Polygon (EuclideanSpace ℝ (Fin 3)) k) :
    IsConvexPlanarPolygon P =
      ∃ (ι : EuclideanSpace ℝ (Fin 2) →ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3))
        (Q : Polygon (EuclideanSpace ℝ (Fin 2)) k),
        P = Q.map ι.toAffineMap ∧
          Q.IsStrictlyPosConvex EuclideanGeometry.stdPlaneOrientation :=
  rfl

/-- Logical characterization of `IsConvexPlanarPolygon`. -/
@[simp, grind =]
theorem isConvexPlanarPolygon_iff {k : ℕ} {P : Polygon (EuclideanSpace ℝ (Fin 3)) k} :
    IsConvexPlanarPolygon P ↔
      ∃ (ι : EuclideanSpace ℝ (Fin 2) →ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3))
        (Q : Polygon (EuclideanSpace ℝ (Fin 2)) k),
        P = Q.map ι.toAffineMap ∧
          Q.IsStrictlyPosConvex EuclideanGeometry.stdPlaneOrientation :=
  Iff.rfl

/-- Every planar strictly convex `k`-gon in `3`-space has at least `3` vertices. -/
theorem IsConvexPlanarPolygon.three_le {k : ℕ} {P : Polygon (EuclideanSpace ℝ (Fin 3)) k}
    (h : IsConvexPlanarPolygon P) : 3 ≤ k := by
  rcases h with ⟨_, _, -, hQ⟩
  exact hQ.three_le

/-- All vertices of a planar strictly convex polygon in `3`-space are pairwise distinct. -/
theorem IsConvexPlanarPolygon.injective {k : ℕ} {P : Polygon (EuclideanSpace ℝ (Fin 3)) k}
    (h : IsConvexPlanarPolygon P) : Function.Injective P := by
  rcases h with ⟨ι, Q, rfl, hQ⟩
  intro i j hij
  simp only [Polygon.map_apply, AffineIsometry.coe_toAffineMap] at hij
  exact hQ.injective (ι.injective hij)

/-- A planar strictly convex `k`-gon in `3`-space has vertex set of cardinality `k`. -/
theorem IsConvexPlanarPolygon.ncard_vertexSet {k : ℕ} {P : Polygon (EuclideanSpace ℝ (Fin 3)) k}
    (h : IsConvexPlanarPolygon P) : P.vertexSet.ncard = k := by
  rw [Polygon.vertexSet_def, Set.ncard_range_of_injective h.injective, Nat.card_fin]

/-- Every edge of a planar strictly convex polygon in `3`-space has distinct endpoints. -/
theorem IsConvexPlanarPolygon.hasNondegenerateEdges {k : ℕ}
    {P : Polygon (EuclideanSpace ℝ (Fin 3)) k} (h : IsConvexPlanarPolygon P) :
    P.HasNondegenerateEdges := by
  rcases h with ⟨ι, Q, rfl, hQ⟩
  intro i
  rw [Polygon.map_apply, Polygon.map_apply, AffineIsometry.coe_toAffineMap]
  exact ι.injective.ne (hQ.isWeaklyPosConvex.hasNondegenerateEdges i)

/-- Every edge of a planar strictly convex polygon in `3`-space has strictly positive length. -/
theorem IsConvexPlanarPolygon.edgeLength_pos {k : ℕ} {P : Polygon (EuclideanSpace ℝ (Fin 3)) k}
    (h : IsConvexPlanarPolygon P) (i : Fin k) : 0 < P.edgeLength i :=
  (P.hasNondegenerateEdges_iff_edgeLength_pos.mp h.hasNondegenerateEdges) i

/-- Cyclic vertex relabelling preserves and reflects `IsConvexPlanarPolygon`. -/
theorem isConvexPlanarPolygon_rotate_iff {k : ℕ} (P : Polygon (EuclideanSpace ℝ (Fin 3)) k) :
    IsConvexPlanarPolygon P.rotate ↔ IsConvexPlanarPolygon P := by
  refine ⟨?_, ?_⟩
  · rintro ⟨ι, Q, hrot, hQ⟩
    let Q' : Polygon (EuclideanSpace ℝ (Fin 2)) k := ⟨Q.vertices ∘ (finRotate k).symm⟩
    have hQ'_rot : Q'.rotate = Q :=
      Polygon.ext fun i ↦ by
        rw [Polygon.rotate_apply]
        exact congrArg Q ((finRotate k).symm_apply_apply i)
    refine ⟨ι, Q', Polygon.ext fun i ↦ ?_,
      (Polygon.isStrictlyPosConvex_rotate_iff _ Q').mp (hQ'_rot.symm ▸ hQ)⟩
    have hi := congrArg (fun R : Polygon _ k ↦ R ((finRotate k).symm i)) hrot
    rw [Polygon.rotate_apply, (finRotate k).apply_symm_apply, Polygon.map_apply] at hi
    rw [Polygon.map_apply]
    exact hi
  · rintro ⟨ι, Q, rfl, hQ⟩
    exact ⟨ι, Q.rotate, Polygon.ext fun i ↦ by simp,
      (Polygon.isStrictlyPosConvex_rotate_iff _ Q).mpr hQ⟩

/-- Coordinate-`1` negation reflection on `EuclideanSpace ℝ (Fin 2)` reversing orientation. -/
private noncomputable def planeCoord1Refl :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let f : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x ↦ !₂[x 0, -x 1]
      map_add' := fun x y ↦ by
        ext i; fin_cases i
        · simp
        · simp; ring
      map_smul' := fun r x ↦ by
        ext i; fin_cases i <;> simp }
  have hinv : ∀ x, f (f x) = x := fun x ↦ by
    ext i; fin_cases i <;> simp [f]
  { LinearEquiv.ofInvolutive f hinv with
    norm_map' := fun x ↦ by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
        Fin.sum_univ_two]
      change (f x 0) ^ 2 + (f x 1) ^ 2 = x 0 ^ 2 + x 1 ^ 2
      simp [f] }

private lemma planeCoord1Refl_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    planeCoord1Refl x 0 = x 0 := rfl

private lemma planeCoord1Refl_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    planeCoord1Refl x 1 = -x 1 := rfl

private lemma planeCoord1Refl_areaForm (u v : EuclideanSpace ℝ (Fin 2)) :
    stdPlaneOrientation.areaForm (planeCoord1Refl u) (planeCoord1Refl v) =
      -stdPlaneOrientation.areaForm u v := by
  rw [stdPlaneOrientation_areaForm_apply, stdPlaneOrientation_areaForm_apply,
    planeCoord1Refl_apply_zero, planeCoord1Refl_apply_one,
    planeCoord1Refl_apply_zero, planeCoord1Refl_apply_one]
  ring

private lemma planeCoord1Refl_involutive (x : EuclideanSpace ℝ (Fin 2)) :
    planeCoord1Refl (planeCoord1Refl x) = x := by
  ext i
  fin_cases i
  · exact rfl
  · simp [planeCoord1Refl_apply_one]

/-- Orientation reversal preserves and reflects `IsConvexPlanarPolygon`. -/
theorem isConvexPlanarPolygon_reverse_iff {k : ℕ} (P : Polygon (EuclideanSpace ℝ (Fin 3)) k) :
    IsConvexPlanarPolygon P.reverse ↔ IsConvexPlanarPolygon P := by
  suffices hrev : ∀ Q : Polygon (EuclideanSpace ℝ (Fin 3)) k,
      IsConvexPlanarPolygon Q → IsConvexPlanarPolygon Q.reverse from
    ⟨fun h ↦ P.reverse_reverse ▸ hrev P.reverse h, hrev P⟩
  rintro Q ⟨ι, R, rfl, hR⟩
  let ρ := planeCoord1Refl.toAffineIsometryEquiv
  let R' : Polygon (EuclideanSpace ℝ (Fin 2)) k := R.reverse.map ρ.toAffineIsometry.toAffineMap
  have hR_neg : R.reverse.IsStrictlyPosConvex (-stdPlaneOrientation) :=
    (Polygon.isStrictlyPosConvex_reverse_neg_orientation_iff stdPlaneOrientation R).mpr hR
  refine ⟨ι.comp ρ.toAffineIsometry, R', Polygon.ext fun i ↦ ?_, ?_⟩
  · simp [R', ρ, planeCoord1Refl_involutive]
  · refine ⟨hR.three_le, fun i m hmi hmr ↦ ?_⟩
    rw [Polygon.mem_openEdgeHalfPlane_iff]
    have hmem := Polygon.mem_openEdgeHalfPlane_iff.mp
      (hR_neg.vertex_mem_openEdgeHalfPlane i m hmi hmr)
    rw [Orientation.areaForm_neg_orientation, LinearMap.neg_apply, LinearMap.neg_apply] at hmem
    have hev : R'.edgeVec i = planeCoord1Refl (R.reverse.edgeVec i) :=
      R.reverse.edgeVec_map_affineMap ρ.toAffineIsometry.toAffineMap i
    have hvsub : R' m -ᵥ R' i = planeCoord1Refl (R.reverse m -ᵥ R.reverse i) := by
      dsimp only [R']
      rw [Polygon.map_apply, Polygon.map_apply]
      exact (ρ.toAffineIsometry.toAffineMap.linear_apply_vsub (R.reverse m) (R.reverse i)).symm
    rw [hev, hvsub, planeCoord1Refl_areaForm]
    exact hmem

/-- Mapping by an ambient affine isometric equivalence of `ℝ³` preserves `IsConvexPlanarPolygon`. -/
theorem IsConvexPlanarPolygon.map_affineIsometryEquiv {k : ℕ}
    {P : Polygon (EuclideanSpace ℝ (Fin 3)) k} (h : IsConvexPlanarPolygon P)
    (e : EuclideanSpace ℝ (Fin 3) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    IsConvexPlanarPolygon (P.map e) := by
  rcases h with ⟨ι, Q, rfl, hQ⟩
  exact ⟨e.toAffineIsometry.comp ι, Q, Polygon.ext fun i ↦ by simp, hQ⟩

private lemma extremePoints_image_of_injective_affineMap {E₁ E₂ : Type*}
    [AddCommGroup E₁] [Module ℝ E₁] [AddCommGroup E₂] [Module ℝ E₂]
    {f : E₁ →ᵃ[ℝ] E₂} (hf : Function.Injective f) (s : Set E₁) :
    (f '' s).extremePoints ℝ = f '' (s.extremePoints ℝ) := by
  ext y
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨x, hx, rfl⟩, hex⟩
    refine ⟨x, ⟨hx, fun x₁ hx₁ x₂ hx₂ hseg ↦ hf ?_⟩, rfl⟩
    refine hex ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, rfl⟩ ?_
    rw [← image_openSegment ℝ f x₁ x₂]
    exact mem_image_of_mem f hseg
  · rintro ⟨x, ⟨hx, hex⟩, rfl⟩
    refine ⟨mem_image_of_mem f hx, ?_⟩
    rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ hseg
    rw [← image_openSegment ℝ f x₁ x₂, hf.mem_set_image] at hseg
    exact congrArg f (hex hx₁ hx₂ hseg)

/-- The extreme points of the convex hull of a planar strictly convex polygon in `3`-space are
precisely its vertices. -/
theorem IsConvexPlanarPolygon.extremePoints_hull {k : ℕ}
    {P : Polygon (EuclideanSpace ℝ (Fin 3)) k} (h : IsConvexPlanarPolygon P) :
    (P.hull ℝ).extremePoints ℝ = P.vertexSet := by
  rcases h with ⟨ι, Q, rfl, hQ⟩
  rw [Q.hull_map ι.toAffineMap, Q.vertexSet_map]
  change (ι.toAffineMap '' Q.hull ℝ).extremePoints ℝ = ι.toAffineMap '' Q.vertexSet
  rw [extremePoints_image_of_injective_affineMap ι.injective, hQ.extremePoints_hull]

private lemma intrinsicInterior_eq_interior_of_nonempty_interior
    {s : Set (EuclideanSpace ℝ (Fin 2))} (hs : Convex ℝ s) (hne : (interior s).Nonempty) :
    intrinsicInterior ℝ s = interior s := by
  refine Subset.antisymm ?_ interior_subset_intrinsicInterior
  have htop : affineSpan ℝ s = ⊤ := hs.interior_nonempty_iff_affineSpan_eq_top.mp hne
  have hop : IsOpen (affineSpan ℝ s : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [htop]; exact isOpen_univ
  exact (hop.isOpenMap_subtype_val _ isOpen_interior).subset_interior_iff.mpr
    intrinsicInterior_subset

/-- If `P = Q.map ι.toAffineMap` for an affine isometry `ι : ℝ² →ᵃⁱ[ℝ] ℝ³` and a strictly
positively convex planar polygon `Q`, then `intrinsicInterior ℝ (P.hull ℝ)` equals
`ι '' interior (Q.hull ℝ)`. -/
theorem IsConvexPlanarPolygon.intrinsicInterior_hull_eq {k : ℕ}
    {P : Polygon (EuclideanSpace ℝ (Fin 3)) k}
    {ι : EuclideanSpace ℝ (Fin 2) →ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3)}
    {Q : Polygon (EuclideanSpace ℝ (Fin 2)) k}
    (hP : P = Q.map ι.toAffineMap)
    (hQ : Q.IsStrictlyPosConvex EuclideanGeometry.stdPlaneOrientation) :
    intrinsicInterior ℝ (P.hull ℝ) = ι '' interior (Q.hull ℝ) := by
  rw [hP, Q.hull_map ι.toAffineMap]
  change intrinsicInterior ℝ (ι '' Q.hull ℝ) = ι '' interior (Q.hull ℝ)
  rw [ι.intrinsicInterior_image,
    intrinsicInterior_eq_interior_of_nonempty_interior (Q.convex_hull ℝ)
      ⟨_, hQ.centroid_mem_interior_hull⟩]

/-- The relative interior of the convex hull of any planar strictly convex polygon is nonempty. -/
theorem IsConvexPlanarPolygon.intrinsicInterior_hull_nonempty {k : ℕ}
    {P : Polygon (EuclideanSpace ℝ (Fin 3)) k} (h : IsConvexPlanarPolygon P) :
    (intrinsicInterior ℝ (P.hull ℝ)).Nonempty := by
  rcases h with ⟨ι, Q, hP, hQ⟩
  rw [IsConvexPlanarPolygon.intrinsicInterior_hull_eq hP hQ]
  exact ⟨_, mem_image_of_mem ι hQ.centroid_mem_interior_hull⟩

/-- For any planar strictly convex polygon in `3`-space, the relative interior of its convex hull
is disjoint from its polygonal boundary. -/
theorem IsConvexPlanarPolygon.disjoint_intrinsicInterior_hull_boundary {k : ℕ}
    {P : Polygon (EuclideanSpace ℝ (Fin 3)) k} (h : IsConvexPlanarPolygon P) :
    Disjoint (intrinsicInterior ℝ (P.hull ℝ)) (P.boundary ℝ) := by
  rcases h with ⟨ι, Q, hP, hQ⟩
  rw [IsConvexPlanarPolygon.intrinsicInterior_hull_eq hP hQ, hP, Q.boundary_map ι.toAffineMap]
  change Disjoint (ι '' interior (Q.hull ℝ)) (ι '' Q.boundary ℝ)
  rw [← hQ.frontier_hull_eq_boundary]
  exact disjoint_image_of_injective ι.injective disjoint_interior_frontier

/-- Two planar strictly convex polygons in `3`-space have the same convex hull if and only if they
have the same vertex set. -/
theorem IsConvexPlanarPolygon.hull_eq_iff_vertexSet_eq {k₁ k₂ : ℕ}
    {P₁ : Polygon (EuclideanSpace ℝ (Fin 3)) k₁}
    {P₂ : Polygon (EuclideanSpace ℝ (Fin 3)) k₂}
    (h₁ : IsConvexPlanarPolygon P₁) (h₂ : IsConvexPlanarPolygon P₂) :
    P₁.hull ℝ = P₂.hull ℝ ↔ P₁.vertexSet = P₂.vertexSet := by
  refine ⟨fun hh ↦ ?_, fun hv ↦ by rw [Polygon.hull_def, Polygon.hull_def, hv]⟩
  rw [← h₁.extremePoints_hull, ← h₂.extremePoints_hull, hh]

private lemma succAbove_finRotate_cases {k : ℕ} (hk : 1 ≤ k) (i : Fin (k + 1)) (m : Fin k) :
    i.succAbove (finRotate k m) = finRotate (k + 1) (i.succAbove m) ∨
      (finRotate (k + 1) (i.succAbove m) = i ∧
        i.succAbove (finRotate k m) = finRotate (k + 1) i) := by
  have hm := m.isLt
  have hi := i.isLt
  simp only [Fin.ext_iff, Fin.val_succAbove, Fin.coe_finRotate_eq_ite]
  split_ifs <;> omega

private lemma rotate_iterate_apply {P : Type*} {n : ℕ} (r : ℕ) (poly : Polygon P n) (j : Fin n) :
    (Polygon.rotate^[r] poly) j = poly ((finRotate n ^ r) j) := by
  induction r generalizing poly with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply, ih, Polygon.rotate_apply, pow_succ', Equiv.Perm.mul_apply]

private lemma isStrictlyPosConvex_iterate_rotate {k : ℕ} (r : ℕ)
    {Q : Polygon (EuclideanSpace ℝ (Fin 2)) k}
    (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation) :
    (Polygon.rotate^[r] Q).IsStrictlyPosConvex stdPlaneOrientation := by
  induction r generalizing Q with
  | zero => exact hQ
  | succ r ih =>
    rw [Function.iterate_succ_apply]
    exact ih ((Polygon.isStrictlyPosConvex_rotate_iff _ Q).mpr hQ)

private lemma areaForm_two_step_chord_pos {k : ℕ} (hk : 3 ≤ k)
    {Q : Polygon (EuclideanSpace ℝ (Fin 2)) (k + 1)}
    (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation)
    (a q : Fin (k + 1)) (hqa : q ≠ a) (hq1 : q ≠ finRotate (k + 1) a)
    (hq2 : q ≠ finRotate (k + 1) (finRotate (k + 1) a)) :
    0 < stdPlaneOrientation.areaForm
      (Q (finRotate (k + 1) (finRotate (k + 1) a)) -ᵥ Q a) (Q q -ᵥ Q a) := by
  obtain ⟨d, rfl⟩ : ∃ d, k = d + 2 := ⟨k - 2, by omega⟩
  let Q' : Polygon (EuclideanSpace ℝ (Fin 2)) (d + 3) := Polygon.rotate^[a.val] Q
  have hQ' : Q'.IsStrictlyPosConvex stdPlaneOrientation :=
    isStrictlyPosConvex_iterate_rotate a.val hQ
  let σ : Equiv.Perm (Fin (d + 3)) := finRotate (d + 3) ^ a.val
  have hQ'_eq : ∀ j : Fin (d + 3), Q' j = Q (σ j) := rotate_iterate_apply a.val Q
  have ha_lt : a.val < d + 3 := a.isLt
  have hσ0 : σ 0 = a := by
    ext
    rw [show σ 0 = (finRotate (d + 3) ^ a.val) 0 from rfl, Fin.coe_finRotate_pow,
      Fin.val_zero, zero_add, Nat.mod_eq_of_lt ha_lt]
  have hσ1 : σ ⟨1, by omega⟩ = finRotate (d + 3) a := by
    ext
    rw [show σ ⟨1, by omega⟩ = (finRotate (d + 3) ^ a.val) ⟨1, by omega⟩ from rfl,
      Fin.coe_finRotate_pow, Fin.coe_finRotate_eq_ite]
    change (1 + a.val) % (d + 3) = if a.val + 1 = d + 3 then 0 else a.val + 1
    split_ifs with hlast
    · have : 1 + a.val = d + 3 := by omega
      simp [this]
    · rw [add_comm]; exact Nat.mod_eq_of_lt (by omega)
  have hσ2 : σ ⟨2, by omega⟩ = finRotate (d + 3) (finRotate (d + 3) a) := by
    have hpow2 : (finRotate (d + 3) ^ a.val) ⟨2, by omega⟩ =
        finRotate (d + 3) ((finRotate (d + 3) ^ a.val) ⟨1, by omega⟩) := by
      ext
      rw [Fin.coe_finRotate_pow, Fin.coe_finRotate_eq_ite, Fin.coe_finRotate_pow]
      change (2 + a.val) % (d + 3) =
        if (1 + a.val) % (d + 3) + 1 = d + 3 then 0 else (1 + a.val) % (d + 3) + 1
      by_cases h1 : 1 + a.val < d + 3
      · rw [Nat.mod_eq_of_lt h1]
        split_ifs with h2
        · have : 2 + a.val = d + 3 := by omega
          simp [this]
        · rw [show 2 + a.val = 1 + a.val + 1 by omega]
          exact Nat.mod_eq_of_lt (by omega)
      · have h1_eq : 1 + a.val = d + 3 := by omega
        have hmod : (1 + a.val) % (d + 3) = 0 := by rw [h1_eq, Nat.mod_self]
        rw [hmod]
        split_ifs with h2
        · omega
        · have h2_eq : 2 + a.val = 1 + (d + 3) := by omega
          rw [h2_eq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), zero_add]
    exact hpow2.trans (congrArg (finRotate (d + 3)) hσ1)
  let t : Fin (d + 3) := σ.symm q
  have hσt : σ t = q := σ.apply_symm_apply q
  have ht0 : t ≠ 0 := fun h0 ↦ hqa (by rw [← hσt, h0, hσ0])
  have ht1 : t ≠ ⟨1, by omega⟩ := fun h1 ↦ hq1 (by rw [← hσt, h1, hσ1])
  have ht2 : t ≠ ⟨2, by omega⟩ := fun h2 ↦ hq2 (by rw [← hσt, h2, hσ2])
  have hlt : (⟨2, by omega⟩ : Fin (d + 3)) < t := by
    rw [Fin.lt_def]
    change 2 < t.val
    have : t.val ≠ 0 := fun hv ↦ ht0 (Fin.ext hv)
    have : t.val ≠ 1 := fun hv ↦ ht1 (Fin.ext hv)
    have : t.val ≠ 2 := fun hv ↦ ht2 (Fin.ext hv)
    omega
  have hpos := hQ'.areaForm_vsub_zero_pos (a := ⟨2, by omega⟩) (b := t) (by simp) hlt
  rwa [hQ'_eq, hQ'_eq, hQ'_eq, hσ0, hσ2, hσt] at hpos

private lemma isStrictlyPosConvex_eraseVertex_planar {k : ℕ} (hk : 3 ≤ k)
    {Q : Polygon (EuclideanSpace ℝ (Fin 2)) (k + 1)}
    (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation) (i : Fin (k + 1)) :
    (Q.eraseVertex i).IsStrictlyPosConvex stdPlaneOrientation := by
  refine ⟨hk, fun m r hrm hrr ↦ ?_⟩
  rw [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def, Polygon.eraseVertex_apply,
    Polygon.eraseVertex_apply, Polygon.eraseVertex_apply]
  rcases succAbove_finRotate_cases (by omega) i m with horig | ⟨hmid, hend⟩
  · rw [horig]
    exact Polygon.mem_openEdgeHalfPlane_iff.mp (hQ.vertex_mem_openEdgeHalfPlane (i.succAbove m)
      (i.succAbove r) (i.succAbove_right_injective.ne hrm)
      (horig ▸ i.succAbove_right_injective.ne hrr))
  · have h2 : i.succAbove (finRotate k m) =
        finRotate (k + 1) (finRotate (k + 1) (i.succAbove m)) :=
      hend.trans (congrArg (finRotate (k + 1)) hmid.symm)
    rw [h2]
    exact areaForm_two_step_chord_pos hk hQ (i.succAbove m) (i.succAbove r)
      (i.succAbove_right_injective.ne hrm)
      (hmid.symm ▸ Fin.succAbove_ne i r)
      (h2 ▸ i.succAbove_right_injective.ne hrr)

/-- Deleting any vertex of a planar strictly convex `(k + 1)`-gon in `3`-space with `3 ≤ k` yields
a planar strictly convex `k`-gon. -/
theorem IsConvexPlanarPolygon.eraseVertex {k : ℕ} {P : Polygon (EuclideanSpace ℝ (Fin 3)) (k + 1)}
    (hk : 3 ≤ k) (h : IsConvexPlanarPolygon P) (i : Fin (k + 1)) :
    IsConvexPlanarPolygon (P.eraseVertex i) := by
  rcases h with ⟨ι, Q, rfl, hQ⟩
  exact ⟨ι, Q.eraseVertex i, Q.eraseVertex_map ι.toAffineMap i,
    isStrictlyPosConvex_eraseVertex_planar hk hQ i⟩

/-- Deleting a vertex from any `(k + 1)`-gon shrinks its convex hull. -/
theorem hull_eraseVertex_subset {k : ℕ} (P : Polygon (EuclideanSpace ℝ (Fin 3)) (k + 1))
    (i : Fin (k + 1)) :
    (P.eraseVertex i).hull ℝ ⊆ P.hull ℝ :=
  convexHull_mono (P.vertexSet_eraseVertex_subset i)

/-- Deleting any vertex from a planar strictly convex `(k + 1)`-gon in `3`-space (`3 ≤ k`) maps its
relative interior into the relative interior of the original `(k + 1)`-gon. -/
theorem IsConvexPlanarPolygon.intrinsicInterior_hull_eraseVertex_subset {k : ℕ}
    {P : Polygon (EuclideanSpace ℝ (Fin 3)) (k + 1)} (hk : 3 ≤ k)
    (h : IsConvexPlanarPolygon P) (i : Fin (k + 1)) :
    intrinsicInterior ℝ ((P.eraseVertex i).hull ℝ) ⊆ intrinsicInterior ℝ (P.hull ℝ) := by
  rcases h with ⟨ι, Q, hP, hQ⟩
  have hP' : P.eraseVertex i = (Q.eraseVertex i).map ι.toAffineMap := by
    rw [hP, Q.eraseVertex_map]
  have hQ' := isStrictlyPosConvex_eraseVertex_planar hk hQ i
  rw [IsConvexPlanarPolygon.intrinsicInterior_hull_eq hP' hQ',
    IsConvexPlanarPolygon.intrinsicInterior_hull_eq hP hQ]
  exact image_mono (interior_mono (convexHull_mono (Q.vertexSet_eraseVertex_subset i)))

/-! ### Section 2: Pairwise Intersection Predicates and Extremal Functions (`f₁`, `f₂`, `f₃`) -/

/-- Two polygons in `3`-space are almost disjoint if the intersection of their convex hulls is
either empty or consists of a single shared vertex. -/
def AlmostDisjoint {k₁ k₂ : ℕ} (P₁ : Polygon (EuclideanSpace ℝ (Fin 3)) k₁)
    (P₂ : Polygon (EuclideanSpace ℝ (Fin 3)) k₂) : Prop :=
  P₁.hull ℝ ∩ P₂.hull ℝ = ∅ ∨
    ∃ v ∈ P₁.vertexSet ∩ P₂.vertexSet, P₁.hull ℝ ∩ P₂.hull ℝ = {v}

/-- Definitional unfolding of `AlmostDisjoint`. -/
theorem almostDisjoint_def {k₁ k₂ : ℕ} (P₁ : Polygon (EuclideanSpace ℝ (Fin 3)) k₁)
    (P₂ : Polygon (EuclideanSpace ℝ (Fin 3)) k₂) :
    AlmostDisjoint P₁ P₂ =
      (P₁.hull ℝ ∩ P₂.hull ℝ = ∅ ∨
        ∃ v ∈ P₁.vertexSet ∩ P₂.vertexSet, P₁.hull ℝ ∩ P₂.hull ℝ = {v}) :=
  rfl

/-- Logical characterization of `AlmostDisjoint`. -/
@[simp, grind =]
theorem almostDisjoint_iff {k₁ k₂ : ℕ} {P₁ : Polygon (EuclideanSpace ℝ (Fin 3)) k₁}
    {P₂ : Polygon (EuclideanSpace ℝ (Fin 3)) k₂} :
    AlmostDisjoint P₁ P₂ ↔
      P₁.hull ℝ ∩ P₂.hull ℝ = ∅ ∨
        ∃ v ∈ P₁.vertexSet ∩ P₂.vertexSet, P₁.hull ℝ ∩ P₂.hull ℝ = {v} :=
  Iff.rfl

/-- `AlmostDisjoint` is symmetric. -/
theorem AlmostDisjoint.symm {k₁ k₂ : ℕ} {P₁ : Polygon (EuclideanSpace ℝ (Fin 3)) k₁}
    {P₂ : Polygon (EuclideanSpace ℝ (Fin 3)) k₂} (h : AlmostDisjoint P₁ P₂) :
    AlmostDisjoint P₂ P₁ := by
  rcases h with hempty | ⟨v, hv, hsingle⟩
  · exact Or.inl (inter_comm _ _ ▸ hempty)
  · exact Or.inr ⟨v, inter_comm _ _ ▸ hv, inter_comm _ _ ▸ hsingle⟩

/-- Symmetry equivalence for `AlmostDisjoint`. -/
theorem almostDisjoint_comm {k₁ k₂ : ℕ} {P₁ : Polygon (EuclideanSpace ℝ (Fin 3)) k₁}
    {P₂ : Polygon (EuclideanSpace ℝ (Fin 3)) k₂} :
    AlmostDisjoint P₁ P₂ ↔ AlmostDisjoint P₂ P₁ :=
  ⟨AlmostDisjoint.symm, AlmostDisjoint.symm⟩

/-- Two polygons in `3`-space intersect in at most an edge if they are almost disjoint or their
convex hulls meet in a common entire edge of both polygons. -/
def IntersectsInAtMostEdge {k₁ k₂ : ℕ} (P₁ : Polygon (EuclideanSpace ℝ (Fin 3)) k₁)
    (P₂ : Polygon (EuclideanSpace ℝ (Fin 3)) k₂) : Prop :=
  AlmostDisjoint P₁ P₂ ∨
    ∃ (i : Fin k₁) (j : Fin k₂),
      P₁.edgeSet ℝ i = P₂.edgeSet ℝ j ∧ P₁.hull ℝ ∩ P₂.hull ℝ = P₁.edgeSet ℝ i

/-- Definitional unfolding of `IntersectsInAtMostEdge`. -/
theorem intersectsInAtMostEdge_def {k₁ k₂ : ℕ} (P₁ : Polygon (EuclideanSpace ℝ (Fin 3)) k₁)
    (P₂ : Polygon (EuclideanSpace ℝ (Fin 3)) k₂) :
    IntersectsInAtMostEdge P₁ P₂ =
      (AlmostDisjoint P₁ P₂ ∨
        ∃ (i : Fin k₁) (j : Fin k₂),
          P₁.edgeSet ℝ i = P₂.edgeSet ℝ j ∧ P₁.hull ℝ ∩ P₂.hull ℝ = P₁.edgeSet ℝ i) :=
  rfl

/-- Logical characterization of `IntersectsInAtMostEdge`. -/
@[simp, grind =]
theorem intersectsInAtMostEdge_iff {k₁ k₂ : ℕ} {P₁ : Polygon (EuclideanSpace ℝ (Fin 3)) k₁}
    {P₂ : Polygon (EuclideanSpace ℝ (Fin 3)) k₂} :
    IntersectsInAtMostEdge P₁ P₂ ↔
      AlmostDisjoint P₁ P₂ ∨
        ∃ (i : Fin k₁) (j : Fin k₂),
          P₁.edgeSet ℝ i = P₂.edgeSet ℝ j ∧ P₁.hull ℝ ∩ P₂.hull ℝ = P₁.edgeSet ℝ i :=
  Iff.rfl

/-- Almost disjoint polygons intersect in at most an edge. -/
theorem AlmostDisjoint.intersectsInAtMostEdge {k₁ k₂ : ℕ}
    {P₁ : Polygon (EuclideanSpace ℝ (Fin 3)) k₁} {P₂ : Polygon (EuclideanSpace ℝ (Fin 3)) k₂}
    (h : AlmostDisjoint P₁ P₂) : IntersectsInAtMostEdge P₁ P₂ :=
  Or.inl h

/-- `IntersectsInAtMostEdge` is symmetric. -/
theorem IntersectsInAtMostEdge.symm {k₁ k₂ : ℕ} {P₁ : Polygon (EuclideanSpace ℝ (Fin 3)) k₁}
    {P₂ : Polygon (EuclideanSpace ℝ (Fin 3)) k₂} (h : IntersectsInAtMostEdge P₁ P₂) :
    IntersectsInAtMostEdge P₂ P₁ := by
  rcases h with had | ⟨i, j, hedge, hinter⟩
  · exact Or.inl had.symm
  · exact Or.inr ⟨j, i, hedge.symm, by rw [inter_comm, hinter, hedge]⟩

/-- Two polygons in `3`-space intersect heavily (Definition 3) if they share at least one vertex
and the intersection of their convex hulls contains a point in the relative interior of at least
one of the two hulls. -/
def IntersectBadly {k₁ k₂ : ℕ} (P₁ : Polygon (EuclideanSpace ℝ (Fin 3)) k₁)
    (P₂ : Polygon (EuclideanSpace ℝ (Fin 3)) k₂) : Prop :=
  (P₁.vertexSet ∩ P₂.vertexSet).Nonempty ∧
    ∃ x ∈ P₁.hull ℝ ∩ P₂.hull ℝ,
      x ∈ intrinsicInterior ℝ (P₁.hull ℝ) ∨ x ∈ intrinsicInterior ℝ (P₂.hull ℝ)

/-- Definitional unfolding of `IntersectBadly`. -/
theorem intersectBadly_def {k₁ k₂ : ℕ} (P₁ : Polygon (EuclideanSpace ℝ (Fin 3)) k₁)
    (P₂ : Polygon (EuclideanSpace ℝ (Fin 3)) k₂) :
    IntersectBadly P₁ P₂ =
      ((P₁.vertexSet ∩ P₂.vertexSet).Nonempty ∧
        ∃ x ∈ P₁.hull ℝ ∩ P₂.hull ℝ,
          x ∈ intrinsicInterior ℝ (P₁.hull ℝ) ∨ x ∈ intrinsicInterior ℝ (P₂.hull ℝ)) :=
  rfl

/-- Logical characterization of `IntersectBadly`. -/
@[simp, grind =]
theorem intersectBadly_iff {k₁ k₂ : ℕ} {P₁ : Polygon (EuclideanSpace ℝ (Fin 3)) k₁}
    {P₂ : Polygon (EuclideanSpace ℝ (Fin 3)) k₂} :
    IntersectBadly P₁ P₂ ↔
      (P₁.vertexSet ∩ P₂.vertexSet).Nonempty ∧
        ∃ x ∈ P₁.hull ℝ ∩ P₂.hull ℝ,
          x ∈ intrinsicInterior ℝ (P₁.hull ℝ) ∨ x ∈ intrinsicInterior ℝ (P₂.hull ℝ) :=
  Iff.rfl

/-- `IntersectBadly` is symmetric. -/
theorem IntersectBadly.symm {k₁ k₂ : ℕ} {P₁ : Polygon (EuclideanSpace ℝ (Fin 3)) k₁}
    {P₂ : Polygon (EuclideanSpace ℝ (Fin 3)) k₂} (h : IntersectBadly P₁ P₂) :
    IntersectBadly P₂ P₁ := by
  rcases h with ⟨hv, x, hx, hint⟩
  exact ⟨inter_comm _ _ ▸ hv, x, inter_comm _ _ ▸ hx, hint.symm⟩

/-- Symmetry equivalence for `IntersectBadly`. -/
theorem intersectBadly_comm {k₁ k₂ : ℕ} {P₁ : Polygon (EuclideanSpace ℝ (Fin 3)) k₁}
    {P₂ : Polygon (EuclideanSpace ℝ (Fin 3)) k₂} :
    IntersectBadly P₁ P₂ ↔ IntersectBadly P₂ P₁ :=
  ⟨IntersectBadly.symm, IntersectBadly.symm⟩

theorem intersectBadly_rotate_left {k₁ k₂ : ℕ} (P₁ : Polygon (EuclideanSpace ℝ (Fin 3)) k₁)
    (P₂ : Polygon (EuclideanSpace ℝ (Fin 3)) k₂) :
    IntersectBadly P₁.rotate P₂ ↔ IntersectBadly P₁ P₂ := by
  simp [intersectBadly_iff]

theorem intersectBadly_rotate_right {k₁ k₂ : ℕ} (P₁ : Polygon (EuclideanSpace ℝ (Fin 3)) k₁)
    (P₂ : Polygon (EuclideanSpace ℝ (Fin 3)) k₂) :
    IntersectBadly P₁ P₂.rotate ↔ IntersectBadly P₁ P₂ := by
  simp [intersectBadly_iff]

theorem intersectBadly_reverse_left {k₁ k₂ : ℕ} (P₁ : Polygon (EuclideanSpace ℝ (Fin 3)) k₁)
    (P₂ : Polygon (EuclideanSpace ℝ (Fin 3)) k₂) :
    IntersectBadly P₁.reverse P₂ ↔ IntersectBadly P₁ P₂ := by
  simp [intersectBadly_iff]

theorem intersectBadly_reverse_right {k₁ k₂ : ℕ} (P₁ : Polygon (EuclideanSpace ℝ (Fin 3)) k₁)
    (P₂ : Polygon (EuclideanSpace ℝ (Fin 3)) k₂) :
    IntersectBadly P₁ P₂.reverse ↔ IntersectBadly P₁ P₂ := by
  simp [intersectBadly_iff]

/-- Two polygons in `3`-space intersect strongly heavily if they share at least one vertex and
their relative hull interiors have nonempty intersection. -/
def IntersectStronglyBadly {k₁ k₂ : ℕ} (P₁ : Polygon (EuclideanSpace ℝ (Fin 3)) k₁)
    (P₂ : Polygon (EuclideanSpace ℝ (Fin 3)) k₂) : Prop :=
  (P₁.vertexSet ∩ P₂.vertexSet).Nonempty ∧
    (intrinsicInterior ℝ (P₁.hull ℝ) ∩ intrinsicInterior ℝ (P₂.hull ℝ)).Nonempty

/-- Definitional unfolding of `IntersectStronglyBadly`. -/
theorem intersectStronglyBadly_def {k₁ k₂ : ℕ} (P₁ : Polygon (EuclideanSpace ℝ (Fin 3)) k₁)
    (P₂ : Polygon (EuclideanSpace ℝ (Fin 3)) k₂) :
    IntersectStronglyBadly P₁ P₂ =
      ((P₁.vertexSet ∩ P₂.vertexSet).Nonempty ∧
        (intrinsicInterior ℝ (P₁.hull ℝ) ∩ intrinsicInterior ℝ (P₂.hull ℝ)).Nonempty) :=
  rfl

/-- Logical characterization of `IntersectStronglyBadly`. -/
@[simp, grind =]
theorem intersectStronglyBadly_iff {k₁ k₂ : ℕ} {P₁ : Polygon (EuclideanSpace ℝ (Fin 3)) k₁}
    {P₂ : Polygon (EuclideanSpace ℝ (Fin 3)) k₂} :
    IntersectStronglyBadly P₁ P₂ ↔
      (P₁.vertexSet ∩ P₂.vertexSet).Nonempty ∧
        (intrinsicInterior ℝ (P₁.hull ℝ) ∩ intrinsicInterior ℝ (P₂.hull ℝ)).Nonempty :=
  Iff.rfl

/-- `IntersectStronglyBadly` is symmetric. -/
theorem IntersectStronglyBadly.symm {k₁ k₂ : ℕ} {P₁ : Polygon (EuclideanSpace ℝ (Fin 3)) k₁}
    {P₂ : Polygon (EuclideanSpace ℝ (Fin 3)) k₂} (h : IntersectStronglyBadly P₁ P₂) :
    IntersectStronglyBadly P₂ P₁ :=
  ⟨inter_comm _ _ ▸ h.1, inter_comm _ _ ▸ h.2⟩

/-- Symmetry equivalence for `IntersectStronglyBadly`. -/
theorem intersectStronglyBadly_comm {k₁ k₂ : ℕ} {P₁ : Polygon (EuclideanSpace ℝ (Fin 3)) k₁}
    {P₂ : Polygon (EuclideanSpace ℝ (Fin 3)) k₂} :
    IntersectStronglyBadly P₁ P₂ ↔ IntersectStronglyBadly P₂ P₁ :=
  ⟨IntersectStronglyBadly.symm, IntersectStronglyBadly.symm⟩

/-- Strong heavy intersection implies heavy intersection (`IntersectBadly`). -/
theorem IntersectStronglyBadly.intersectBadly {k₁ k₂ : ℕ}
    {P₁ : Polygon (EuclideanSpace ℝ (Fin 3)) k₁} {P₂ : Polygon (EuclideanSpace ℝ (Fin 3)) k₂}
    (h : IntersectStronglyBadly P₁ P₂) : IntersectBadly P₁ P₂ := by
  rcases h with ⟨hv, x, hx₁, hx₂⟩
  exact ⟨hv, x, ⟨intrinsicInterior_subset hx₁, intrinsicInterior_subset hx₂⟩, Or.inl hx₁⟩

theorem intersectStronglyBadly_rotate_left {k₁ k₂ : ℕ}
    (P₁ : Polygon (EuclideanSpace ℝ (Fin 3)) k₁) (P₂ : Polygon (EuclideanSpace ℝ (Fin 3)) k₂) :
    IntersectStronglyBadly P₁.rotate P₂ ↔ IntersectStronglyBadly P₁ P₂ := by
  simp [intersectStronglyBadly_iff]

theorem intersectStronglyBadly_rotate_right {k₁ k₂ : ℕ}
    (P₁ : Polygon (EuclideanSpace ℝ (Fin 3)) k₁) (P₂ : Polygon (EuclideanSpace ℝ (Fin 3)) k₂) :
    IntersectStronglyBadly P₁ P₂.rotate ↔ IntersectStronglyBadly P₁ P₂ := by
  simp [intersectStronglyBadly_iff]

theorem intersectStronglyBadly_reverse_left {k₁ k₂ : ℕ}
    (P₁ : Polygon (EuclideanSpace ℝ (Fin 3)) k₁) (P₂ : Polygon (EuclideanSpace ℝ (Fin 3)) k₂) :
    IntersectStronglyBadly P₁.reverse P₂ ↔ IntersectStronglyBadly P₁ P₂ := by
  simp [intersectStronglyBadly_iff]

theorem intersectStronglyBadly_reverse_right {k₁ k₂ : ℕ}
    (P₁ : Polygon (EuclideanSpace ℝ (Fin 3)) k₁) (P₂ : Polygon (EuclideanSpace ℝ (Fin 3)) k₂) :
    IntersectStronglyBadly P₁ P₂.reverse ↔ IntersectStronglyBadly P₁ P₂ := by
  simp [intersectStronglyBadly_iff]

/-- Planar strictly convex polygons that intersect in at most an edge do not intersect heavily
(`IntersectBadly`). -/
theorem not_intersectBadly_of_intersectsInAtMostEdge {k₁ k₂ : ℕ}
    {P₁ : Polygon (EuclideanSpace ℝ (Fin 3)) k₁} {P₂ : Polygon (EuclideanSpace ℝ (Fin 3)) k₂}
    (h₁ : IsConvexPlanarPolygon P₁) (h₂ : IsConvexPlanarPolygon P₂)
    (he : IntersectsInAtMostEdge P₁ P₂) :
    ¬ IntersectBadly P₁ P₂ := by
  rintro ⟨_, x, hx_inter, hx_int⟩
  have hbd : x ∈ P₁.boundary ℝ ∧ x ∈ P₂.boundary ℝ := by
    rcases he with (hempty | ⟨v, ⟨hv₁, hv₂⟩, hsingle⟩) | ⟨i, j, hedge, hinter⟩
    · rw [hempty] at hx_inter; exact hx_inter.elim
    · rw [hsingle, mem_singleton_iff] at hx_inter
      subst hx_inter
      exact ⟨P₁.vertexSet_subset_boundary ℝ hv₁, P₂.vertexSet_subset_boundary ℝ hv₂⟩
    · rw [hinter] at hx_inter
      exact ⟨mem_iUnion.mpr ⟨i, hx_inter⟩, mem_iUnion.mpr ⟨j, hedge ▸ hx_inter⟩⟩
  rcases hx_int with hx₁ | hx₂
  · exact h₁.disjoint_intrinsicInterior_hull_boundary.le_bot ⟨hx₁, hbd.1⟩
  · exact h₂.disjoint_intrinsicInterior_hull_boundary.le_bot ⟨hx₂, hbd.2⟩

/-- Maximum number `f₁(n, k)` of pairwise almost disjoint planar strictly convex `k`-gons spanned
by `n` points in `3`-space. -/
noncomputable def f₁ (n k : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ (S : Finset (EuclideanSpace ℝ (Fin 3)))
    (F : Finset (Polygon (EuclideanSpace ℝ (Fin 3)) k)),
    S.card = n ∧
    (∀ P ∈ F, IsConvexPlanarPolygon P ∧ P.vertexSet ⊆ (S : Set (EuclideanSpace ℝ (Fin 3)))) ∧
    (F : Set (Polygon (EuclideanSpace ℝ (Fin 3)) k)).Pairwise AlmostDisjoint ∧
    F.card = m}

/-- Definitional unfolding of `f₁`. -/
theorem f₁_def (n k : ℕ) :
    f₁ n k = sSup {m : ℕ | ∃ (S : Finset (EuclideanSpace ℝ (Fin 3)))
      (F : Finset (Polygon (EuclideanSpace ℝ (Fin 3)) k)),
      S.card = n ∧
      (∀ P ∈ F, IsConvexPlanarPolygon P ∧ P.vertexSet ⊆ (S : Set (EuclideanSpace ℝ (Fin 3)))) ∧
      (F : Set (Polygon (EuclideanSpace ℝ (Fin 3)) k)).Pairwise AlmostDisjoint ∧
      F.card = m} :=
  rfl

/-- Maximum number `f₂(n, k)` of planar strictly convex `k`-gons on `n` points in `3`-space whose
convex hulls pairwise intersect in at most an edge. -/
noncomputable def f₂ (n k : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ (S : Finset (EuclideanSpace ℝ (Fin 3)))
    (F : Finset (Polygon (EuclideanSpace ℝ (Fin 3)) k)),
    S.card = n ∧
    (∀ P ∈ F, IsConvexPlanarPolygon P ∧ P.vertexSet ⊆ (S : Set (EuclideanSpace ℝ (Fin 3)))) ∧
    (F : Set (Polygon (EuclideanSpace ℝ (Fin 3)) k)).Pairwise IntersectsInAtMostEdge ∧
    F.card = m}

/-- Definitional unfolding of `f₂`. -/
theorem f₂_def (n k : ℕ) :
    f₂ n k = sSup {m : ℕ | ∃ (S : Finset (EuclideanSpace ℝ (Fin 3)))
      (F : Finset (Polygon (EuclideanSpace ℝ (Fin 3)) k)),
      S.card = n ∧
      (∀ P ∈ F, IsConvexPlanarPolygon P ∧ P.vertexSet ⊆ (S : Set (EuclideanSpace ℝ (Fin 3)))) ∧
      (F : Set (Polygon (EuclideanSpace ℝ (Fin 3)) k)).Pairwise IntersectsInAtMostEdge ∧
      F.card = m} :=
  rfl

/-- Maximum number `f₃(n, k)` of planar strictly convex `k`-gons without heavy intersections
(`IntersectBadly`) on `n` points in `3`-space. -/
noncomputable def f₃ (n k : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ (S : Finset (EuclideanSpace ℝ (Fin 3)))
    (F : Finset (Polygon (EuclideanSpace ℝ (Fin 3)) k)),
    S.card = n ∧
    (∀ P ∈ F, IsConvexPlanarPolygon P ∧ P.vertexSet ⊆ (S : Set (EuclideanSpace ℝ (Fin 3)))) ∧
    (F : Set (Polygon (EuclideanSpace ℝ (Fin 3)) k)).Pairwise
      (fun P₁ P₂ ↦ ¬ IntersectBadly P₁ P₂) ∧
    F.card = m}

/-- Definitional unfolding of `f₃`. -/
theorem f₃_def (n k : ℕ) :
    f₃ n k = sSup {m : ℕ | ∃ (S : Finset (EuclideanSpace ℝ (Fin 3)))
      (F : Finset (Polygon (EuclideanSpace ℝ (Fin 3)) k)),
      S.card = n ∧
      (∀ P ∈ F, IsConvexPlanarPolygon P ∧ P.vertexSet ⊆ (S : Set (EuclideanSpace ℝ (Fin 3)))) ∧
      (F : Set (Polygon (EuclideanSpace ℝ (Fin 3)) k)).Pairwise
        (fun P₁ P₂ ↦ ¬ IntersectBadly P₁ P₂) ∧
      F.card = m} :=
  rfl

/-- Maximum number of planar strictly convex `k`-gons without strong heavy intersections
(`IntersectStronglyBadly`) on `n` points in `3`-space. -/
noncomputable def f₃Strong (n k : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ (S : Finset (EuclideanSpace ℝ (Fin 3)))
    (F : Finset (Polygon (EuclideanSpace ℝ (Fin 3)) k)),
    S.card = n ∧
    (∀ P ∈ F, IsConvexPlanarPolygon P ∧ P.vertexSet ⊆ (S : Set (EuclideanSpace ℝ (Fin 3)))) ∧
    (F : Set (Polygon (EuclideanSpace ℝ (Fin 3)) k)).Pairwise
      (fun P₁ P₂ ↦ ¬ IntersectStronglyBadly P₁ P₂) ∧
    F.card = m}

/-- Definitional unfolding of `f₃Strong`. -/
theorem f₃Strong_def (n k : ℕ) :
    f₃Strong n k = sSup {m : ℕ | ∃ (S : Finset (EuclideanSpace ℝ (Fin 3)))
      (F : Finset (Polygon (EuclideanSpace ℝ (Fin 3)) k)),
      S.card = n ∧
      (∀ P ∈ F, IsConvexPlanarPolygon P ∧ P.vertexSet ⊆ (S : Set (EuclideanSpace ℝ (Fin 3)))) ∧
      (F : Set (Polygon (EuclideanSpace ℝ (Fin 3)) k)).Pairwise
        (fun P₁ P₂ ↦ ¬ IntersectStronglyBadly P₁ P₂) ∧
      F.card = m} :=
  rfl

/-! ### Section 3: Fat Hexagons (`IsFatHexagon`, `maxFatHexagons`) -/

/-- Two vertex indices `i, j : Fin k` are cyclically adjacent if one is the cyclic successor of the
other. -/
def AreAdjacentVertices {k : ℕ} (i j : Fin k) : Prop :=
  j = finRotate k i ∨ i = finRotate k j

/-- Definitional unfolding of `AreAdjacentVertices`. -/
theorem areAdjacentVertices_def {k : ℕ} (i j : Fin k) :
    AreAdjacentVertices i j = (j = finRotate k i ∨ i = finRotate k j) :=
  rfl

/-- Logical characterization of `AreAdjacentVertices`. -/
@[simp, grind =]
theorem areAdjacentVertices_iff {k : ℕ} {i j : Fin k} :
    AreAdjacentVertices i j ↔ j = finRotate k i ∨ i = finRotate k j :=
  Iff.rfl

/-- `AreAdjacentVertices` is symmetric. -/
theorem AreAdjacentVertices.symm {k : ℕ} {i j : Fin k} (h : AreAdjacentVertices i j) :
    AreAdjacentVertices j i :=
  Or.symm h

/-- Unoriented interior angle at vertex `i` of a polygon `P` in `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def polygonInteriorAngle {k : ℕ} (P : Polygon (EuclideanSpace ℝ (Fin 3)) k)
    (i : Fin k) : ℝ :=
  EuclideanGeometry.angle (P ((finRotate k).symm i)) (P i) (P (finRotate k i))

/-- Definitional unfolding of `polygonInteriorAngle`. -/
theorem polygonInteriorAngle_def {k : ℕ} (P : Polygon (EuclideanSpace ℝ (Fin 3)) k) (i : Fin k) :
    polygonInteriorAngle P i =
      EuclideanGeometry.angle (P ((finRotate k).symm i)) (P i) (P (finRotate k i)) :=
  rfl

/-- Cyclic relabelling shifts `polygonInteriorAngle` along `finRotate k`. -/
@[simp, grind =]
theorem polygonInteriorAngle_rotate {k : ℕ} (P : Polygon (EuclideanSpace ℝ (Fin 3)) k)
    (i : Fin k) :
    polygonInteriorAngle P.rotate i = polygonInteriorAngle P (finRotate k i) := by
  rw [polygonInteriorAngle_def, polygonInteriorAngle_def, Polygon.rotate_apply,
    Polygon.rotate_apply, Polygon.rotate_apply, (finRotate k).apply_symm_apply,
    (finRotate k).symm_apply_apply]

/-- Orientation reversal reindexes `polygonInteriorAngle` by negation `i ↦ -i`. -/
@[simp, grind =]
theorem polygonInteriorAngle_reverse {k : ℕ} (P : Polygon (EuclideanSpace ℝ (Fin 3)) k)
    (i : Fin k) :
    polygonInteriorAngle P.reverse i = polygonInteriorAngle P (-i) := by
  have h1 : -finRotate k i = (finRotate k).symm (-i) :=
    ((finRotate k).symm_apply_eq.mpr (Fin.finRotate_neg_finRotate i).symm).symm
  have h2 : -((finRotate k).symm i) = finRotate k (-i) := by
    have hinj : -finRotate k (-i) = (finRotate k).symm i :=
      (finRotate k).injective (by
        rw [Fin.finRotate_neg_finRotate (-i), neg_neg, (finRotate k).apply_symm_apply])
    rw [← hinj, neg_neg]
  rw [polygonInteriorAngle_def, polygonInteriorAngle_def, Polygon.reverse_apply,
    Polygon.reverse_apply, Polygon.reverse_apply, h1, h2, EuclideanGeometry.angle_comm]

/-- Mapping a polygon by an affine isometry into `ℝ³` preserves vertex interior angles. -/
theorem polygonInteriorAngle_map_affineIsometry {V P' : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P'] [NormedAddTorsor V P'] {k : ℕ}
    (f : P' →ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3)) (Q : Polygon P' k) (i : Fin k) :
    polygonInteriorAngle (Q.map f.toAffineMap) i =
      EuclideanGeometry.angle (Q ((finRotate k).symm i)) (Q i) (Q (finRotate k i)) := by
  rw [polygonInteriorAngle_def, Polygon.map_apply, Polygon.map_apply, Polygon.map_apply]
  exact f.angle_map _ _ _

/-- A hexagon `H` in `3`-space is `(c, α)`-fat if it is a planar strictly convex hexagon, the ratio
of any two edge lengths lies in `[1 / c, c]`, and three pairwise non-adjacent vertices have
interior angles in `[α, π - α]`. -/
def IsFatHexagon (c α : ℝ) (H : Polygon (EuclideanSpace ℝ (Fin 3)) 6) : Prop :=
  IsConvexPlanarPolygon H ∧
    (∀ i j : Fin 6, 1 / c ≤ H.edgeLength i / H.edgeLength j ∧
      H.edgeLength i / H.edgeLength j ≤ c) ∧
    ∃ s : Finset (Fin 6), s.card = 3 ∧
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ AreAdjacentVertices i j) ∧
      ∀ i ∈ s, α ≤ polygonInteriorAngle H i ∧ polygonInteriorAngle H i ≤ Real.pi - α

/-- Definitional unfolding of `IsFatHexagon`. -/
theorem isFatHexagon_def (c α : ℝ) (H : Polygon (EuclideanSpace ℝ (Fin 3)) 6) :
    IsFatHexagon c α H =
      (IsConvexPlanarPolygon H ∧
        (∀ i j : Fin 6, 1 / c ≤ H.edgeLength i / H.edgeLength j ∧
          H.edgeLength i / H.edgeLength j ≤ c) ∧
        ∃ s : Finset (Fin 6), s.card = 3 ∧
          (∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ AreAdjacentVertices i j) ∧
          ∀ i ∈ s, α ≤ polygonInteriorAngle H i ∧ polygonInteriorAngle H i ≤ Real.pi - α) :=
  rfl

/-- Logical characterization of `IsFatHexagon`. -/
@[simp, grind =]
theorem isFatHexagon_iff {c α : ℝ} {H : Polygon (EuclideanSpace ℝ (Fin 3)) 6} :
    IsFatHexagon c α H ↔
      IsConvexPlanarPolygon H ∧
        (∀ i j : Fin 6, 1 / c ≤ H.edgeLength i / H.edgeLength j ∧
          H.edgeLength i / H.edgeLength j ≤ c) ∧
        ∃ s : Finset (Fin 6), s.card = 3 ∧
          (∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ AreAdjacentVertices i j) ∧
          ∀ i ∈ s, α ≤ polygonInteriorAngle H i ∧ polygonInteriorAngle H i ≤ Real.pi - α :=
  Iff.rfl

private lemma isFatHexagon_rotate {c α : ℝ} {H : Polygon (EuclideanSpace ℝ (Fin 3)) 6}
    (h : IsFatHexagon c α H) : IsFatHexagon c α H.rotate := by
  rcases h with ⟨hconv, hrat, s, hscard, hsadj, hsang⟩
  refine ⟨(isConvexPlanarPolygon_rotate_iff H).mpr hconv, fun i j ↦ ?_,
    s.map (finRotate 6).symm.toEmbedding, by simp [hscard], ?_, ?_⟩
  · simpa only [Polygon.edgeLength_rotate] using hrat (finRotate 6 i) (finRotate 6 j)
  · intro i hi j hj hij hadj
    rcases Finset.mem_map.mp hi with ⟨i', hi', rfl⟩
    rcases Finset.mem_map.mp hj with ⟨j', hj', rfl⟩
    refine hsadj i' hi' j' hj' (fun heq ↦ hij (congrArg _ heq)) ?_
    rcases hadj with h1 | h2
    · exact Or.inl (by
        have := congrArg (finRotate 6) h1
        simpa using this)
    · exact Or.inr (by
        have := congrArg (finRotate 6) h2
        simpa using this)
  · intro i hi
    rcases Finset.mem_map.mp hi with ⟨i', hi', rfl⟩
    simpa [polygonInteriorAngle_rotate] using hsang i' hi'

/-- Cyclic vertex relabelling preserves and reflects `IsFatHexagon`. -/
theorem isFatHexagon_rotate_iff {c α : ℝ} (H : Polygon (EuclideanSpace ℝ (Fin 3)) 6) :
    IsFatHexagon c α H.rotate ↔ IsFatHexagon c α H := by
  refine ⟨fun h ↦ ?_, isFatHexagon_rotate⟩
  have h6 : H.rotate.rotate.rotate.rotate.rotate.rotate = H :=
    Polygon.ext fun i ↦ by
      simp only [Polygon.rotate_apply]
      congr 1
      fin_cases i <;> decide
  exact h6 ▸ isFatHexagon_rotate (isFatHexagon_rotate (isFatHexagon_rotate
    (isFatHexagon_rotate (isFatHexagon_rotate h))))

/-- Orientation reversal preserves and reflects `IsFatHexagon`. -/
theorem isFatHexagon_reverse_iff {c α : ℝ} (H : Polygon (EuclideanSpace ℝ (Fin 3)) 6) :
    IsFatHexagon c α H.reverse ↔ IsFatHexagon c α H := by
  suffices hrev : ∀ Q : Polygon (EuclideanSpace ℝ (Fin 3)) 6,
      IsFatHexagon c α Q → IsFatHexagon c α Q.reverse from
    ⟨fun h ↦ H.reverse_reverse ▸ hrev H.reverse h, hrev H⟩
  rintro Q ⟨hconv, hrat, s, hscard, hsadj, hsang⟩
  refine ⟨(isConvexPlanarPolygon_reverse_iff Q).mpr hconv, fun i j ↦ ?_,
    s.map (Equiv.neg (Fin 6)).toEmbedding, by simp [hscard], ?_, ?_⟩
  · simpa only [Polygon.edgeLength_reverse] using hrat (-finRotate 6 i) (-finRotate 6 j)
  · intro i hi j hj hij hadj
    rcases Finset.mem_map.mp hi with ⟨i', hi', rfl⟩
    rcases Finset.mem_map.mp hj with ⟨j', hj', rfl⟩
    refine hsadj i' hi' j' hj' (fun heq ↦ hij (congrArg _ heq)) ?_
    change -j' = finRotate 6 (-i') ∨ -i' = finRotate 6 (-j') at hadj
    rcases hadj with h1 | h2
    · exact Or.inr (by
        have hrot := Fin.finRotate_neg_finRotate (-i')
        rw [← h1, neg_neg, neg_neg] at hrot
        exact hrot.symm)
    · exact Or.inl (by
        have hrot := Fin.finRotate_neg_finRotate (-j')
        rw [← h2, neg_neg, neg_neg] at hrot
        exact hrot.symm)
  · intro i hi
    rcases Finset.mem_map.mp hi with ⟨i', hi', rfl⟩
    simpa [polygonInteriorAngle_reverse] using hsang i' hi'

/-- Any `3`-element subset of `Fin 6` with no two cyclically adjacent elements is either
`{0, 2, 4}` or `{1, 3, 5}`. -/
theorem fin6_three_nonAdjacent_eq {s : Finset (Fin 6)} (hcard : s.card = 3)
    (hadj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ AreAdjacentVertices i j) :
    s = {0, 2, 4} ∨ s = {1, 3, 5} := by
  have hnot : ∀ a b : Fin 6, a ≠ b → AreAdjacentVertices a b → ¬ (a ∈ s ∧ b ∈ s) :=
    fun a b hab h ⟨ha, hb⟩ ↦ hadj a ha b hb hab h
  have h01 := hnot 0 1 (by decide) (Or.inl (by decide))
  have h12 := hnot 1 2 (by decide) (Or.inl (by decide))
  have h23 := hnot 2 3 (by decide) (Or.inl (by decide))
  have h34 := hnot 3 4 (by decide) (Or.inl (by decide))
  have h45 := hnot 4 5 (by decide) (Or.inl (by decide))
  have h50 := hnot 5 0 (by decide) (Or.inl (by decide))
  have hbad_pair : ∀ a b : Fin 6, s ⊆ {a, b} → False := fun a b hsub ↦ by
    have hle : 3 ≤ ({a, b} : Finset (Fin 6)).card := hcard ▸ Finset.card_le_card hsub
    have hle2 : ({a, b} : Finset (Fin 6)).card ≤ 2 := Finset.card_le_two
    omega
  by_cases h0 : (0 : Fin 6) ∈ s
  · have hn1 : (1 : Fin 6) ∉ s := fun h1 ↦ h01 ⟨h0, h1⟩
    have hn5 : (5 : Fin 6) ∉ s := fun h5 ↦ h50 ⟨h5, h0⟩
    by_cases h3 : (3 : Fin 6) ∈ s
    · have hn2 : (2 : Fin 6) ∉ s := fun h2 ↦ h23 ⟨h2, h3⟩
      have hn4 : (4 : Fin 6) ∉ s := fun h4 ↦ h34 ⟨h3, h4⟩
      exact (hbad_pair 0 3 fun x hx ↦ by fin_cases x <;> simp_all).elim
    · have hsub : s ⊆ {0, 2, 4} := fun x hx ↦ by fin_cases x <;> simp_all
      exact Or.inl (Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; decide))
  · by_cases h2 : (2 : Fin 6) ∈ s
    · have hn1 : (1 : Fin 6) ∉ s := fun h1 ↦ h12 ⟨h1, h2⟩
      have hn3 : (3 : Fin 6) ∉ s := fun h3 ↦ h23 ⟨h2, h3⟩
      by_cases h4 : (4 : Fin 6) ∈ s
      · have hn5 : (5 : Fin 6) ∉ s := fun h5 ↦ h45 ⟨h4, h5⟩
        exact (hbad_pair 2 4 fun x hx ↦ by fin_cases x <;> simp_all).elim
      · exact (hbad_pair 2 5 fun x hx ↦ by fin_cases x <;> simp_all).elim
    · by_cases h4 : (4 : Fin 6) ∈ s
      · have hn3 : (3 : Fin 6) ∉ s := fun h3 ↦ h34 ⟨h3, h4⟩
        have hn5 : (5 : Fin 6) ∉ s := fun h5 ↦ h45 ⟨h4, h5⟩
        exact (hbad_pair 1 4 fun x hx ↦ by fin_cases x <;> simp_all).elim
      · have hsub : s ⊆ {1, 3, 5} := fun x hx ↦ by fin_cases x <;> simp_all
        exact Or.inr (Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; decide))

/-- Every `(c, α)`-fat hexagon `H` has interior angles in `[α, π - α]` at odd indices `1, 3, 5`
either directly on `H` or after one cyclic rotation `H.rotate`. -/
theorem IsFatHexagon.exists_odd_angles {c α : ℝ} {H : Polygon (EuclideanSpace ℝ (Fin 3)) 6}
    (h : IsFatHexagon c α H) :
    (∀ i ∈ ({1, 3, 5} : Finset (Fin 6)),
      α ≤ polygonInteriorAngle H i ∧ polygonInteriorAngle H i ≤ Real.pi - α) ∨
    (∀ i ∈ ({1, 3, 5} : Finset (Fin 6)),
      α ≤ polygonInteriorAngle H.rotate i ∧
        polygonInteriorAngle H.rotate i ≤ Real.pi - α) := by
  rcases h.2.2 with ⟨s, hcard, hadj, hang⟩
  rcases fin6_three_nonAdjacent_eq hcard hadj with rfl | rfl
  · refine Or.inr fun i hi ↦ ?_
    rw [polygonInteriorAngle_rotate]
    have hmem : finRotate 6 i ∈ ({0, 2, 4} : Finset (Fin 6)) := by
      fin_cases i <;> simp_all
    exact hang _ hmem
  · exact Or.inl hang

/-- Maximum number of `(c, α)`-fat hexagons without heavy intersections (`IntersectBadly`) on `n`
points in `3`-space. -/
noncomputable def maxFatHexagons (c α : ℝ) (n : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ (S : Finset (EuclideanSpace ℝ (Fin 3)))
    (F : Finset (Polygon (EuclideanSpace ℝ (Fin 3)) 6)),
    S.card = n ∧
    (∀ H ∈ F, IsFatHexagon c α H ∧ H.vertexSet ⊆ (S : Set (EuclideanSpace ℝ (Fin 3)))) ∧
    (F : Set (Polygon (EuclideanSpace ℝ (Fin 3)) 6)).Pairwise
      (fun H₁ H₂ ↦ ¬ IntersectBadly H₁ H₂) ∧
    F.card = m}

/-- Definitional unfolding of `maxFatHexagons`. -/
theorem maxFatHexagons_def (c α : ℝ) (n : ℕ) :
    maxFatHexagons c α n = sSup {m : ℕ | ∃ (S : Finset (EuclideanSpace ℝ (Fin 3)))
      (F : Finset (Polygon (EuclideanSpace ℝ (Fin 3)) 6)),
      S.card = n ∧
      (∀ H ∈ F, IsFatHexagon c α H ∧ H.vertexSet ⊆ (S : Set (EuclideanSpace ℝ (Fin 3)))) ∧
      (F : Set (Polygon (EuclideanSpace ℝ (Fin 3)) 6)).Pairwise
        (fun H₁ H₂ ↦ ¬ IntersectBadly H₁ H₂) ∧
      F.card = m} :=
  rfl

/-- Maximum number of `(c, α)`-fat hexagons without strong heavy intersections
(`IntersectStronglyBadly`) on `n` points in `3`-space. -/
noncomputable def maxFatHexagonsStrong (c α : ℝ) (n : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ (S : Finset (EuclideanSpace ℝ (Fin 3)))
    (F : Finset (Polygon (EuclideanSpace ℝ (Fin 3)) 6)),
    S.card = n ∧
    (∀ H ∈ F, IsFatHexagon c α H ∧ H.vertexSet ⊆ (S : Set (EuclideanSpace ℝ (Fin 3)))) ∧
    (F : Set (Polygon (EuclideanSpace ℝ (Fin 3)) 6)).Pairwise
      (fun H₁ H₂ ↦ ¬ IntersectStronglyBadly H₁ H₂) ∧
    F.card = m}

/-- Definitional unfolding of `maxFatHexagonsStrong`. -/
theorem maxFatHexagonsStrong_def (c α : ℝ) (n : ℕ) :
    maxFatHexagonsStrong c α n = sSup {m : ℕ | ∃ (S : Finset (EuclideanSpace ℝ (Fin 3)))
      (F : Finset (Polygon (EuclideanSpace ℝ (Fin 3)) 6)),
      S.card = n ∧
      (∀ H ∈ F, IsFatHexagon c α H ∧ H.vertexSet ⊆ (S : Set (EuclideanSpace ℝ (Fin 3)))) ∧
      (F : Set (Polygon (EuclideanSpace ℝ (Fin 3)) 6)).Pairwise
        (fun H₁ H₂ ↦ ¬ IntersectStronglyBadly H₁ H₂) ∧
      F.card = m} :=
  rfl

end Papers.arxiv_1705_01272
