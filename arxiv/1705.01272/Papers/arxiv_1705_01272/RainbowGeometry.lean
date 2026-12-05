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

public import Papers.arxiv_1705_01272.PlanarWedgeLift

import PaperLib.Geometry.Polygon.Convex.FanDissection
import Mathlib.Geometry.Euclidean.Triangle

/-!
# 3D Unprojection for Aligned Rainbow Triangles

This module formalizes the three-hexagon rainbow triangle unprojection step at the end of Section 3
of József Solymosi and Ching Wong, *Intersecting hexagons in 3-space* (`arXiv:1705.01272v3`,
`Hexagons.tex`, lines 217–229, Figure 7):

* **`exists_badly_intersecting_pair_of_rainbow`**: given an orthonormal frame `(e₁, e₂, N)` and
  three `(c, α)`-fat hexagons `H₁, H₂, H₃` in `ℝ³` projecting to strictly positively convex
  `(c', α')`-fat hexagons `Q₁, Q₂, Q₃` in `ℝ²` with odd-index angles at `{1, 3, 5}` and pairwise
  similar edge directions within
  `φ < min (planarCornerAngleLowerBound c' α' / 2) (inscribedAngleLowerBound c' α' / 3)`, if
  `(H₁, H₂, H₃)` form an aligned rainbow triangle `X = H₁ 0 = H₃ 0`, `Y = H₁ 2 = H₂ 2`,
  `Z = H₂ 4 = H₃ 4`, then two of `H₁, H₂, H₃` lie on the same closed side of the plane of the
  lifted 3D triangle `△ X Y Z` (up to replacing `N` by `-N`) and therefore intersect heavily
  (`IntersectBadly`) via `intersectBadly_of_same_zero_and_side`.

## References

* J. Solymosi and C. Wong, *Intersecting hexagons in 3-space*, `arXiv:1705.01272v3`, Section 3.
-/

public section

open Set Finset EuclideanGeometry
open scoped RealInnerProductSpace EuclideanGeometry

namespace Papers.arxiv_1705_01272

private lemma rotate_two_map_proj {e₁ e₂ : EuclideanSpace ℝ (Fin 3)}
    (H : Polygon (EuclideanSpace ℝ (Fin 3)) 6) :
    H.rotate.rotate.map (orthoProj2Affine e₁ e₂) =
      (H.map (orthoProj2Affine e₁ e₂)).rotate.rotate := by
  ext i
  simp [Polygon.rotate_apply, Polygon.map_apply]

private lemma rotate_two_proj_fat {c' α' : ℝ}
    {e₁ e₂ : EuclideanSpace ℝ (Fin 3)} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h12 : ⟪e₁, e₂⟫ = 0)
    {Q : Polygon (EuclideanSpace ℝ (Fin 2)) 6}
    (hproj : IsFatHexagon c' α' (Q.map (liftPlane2Affine he₁ he₂ h12).toAffineMap)) :
    IsFatHexagon c' α' (Q.rotate.rotate.map (liftPlane2Affine he₁ he₂ h12).toAffineMap) := by
  have heq : Q.rotate.rotate.map (liftPlane2Affine he₁ he₂ h12).toAffineMap =
      (Q.map (liftPlane2Affine he₁ he₂ h12).toAffineMap).rotate.rotate := by
    ext i
    simp [Polygon.rotate_apply, Polygon.map_apply]
  rw [heq]
  exact (isFatHexagon_rotate_iff _).mpr ((isFatHexagon_rotate_iff _).mpr hproj)

private lemma rotate_two_proj_odd {α' : ℝ}
    {e₁ e₂ : EuclideanSpace ℝ (Fin 3)} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h12 : ⟪e₁, e₂⟫ = 0)
    {Q : Polygon (EuclideanSpace ℝ (Fin 2)) 6}
    (hodd : ∀ i ∈ ({1, 3, 5} : Finset (Fin 6)),
      α' ≤ polygonInteriorAngle (Q.map (liftPlane2Affine he₁ he₂ h12).toAffineMap) i ∧
      polygonInteriorAngle (Q.map (liftPlane2Affine he₁ he₂ h12).toAffineMap) i ≤ Real.pi - α') :
    ∀ i ∈ ({1, 3, 5} : Finset (Fin 6)),
      α' ≤ polygonInteriorAngle
          (Q.rotate.rotate.map (liftPlane2Affine he₁ he₂ h12).toAffineMap) i ∧
        polygonInteriorAngle
          (Q.rotate.rotate.map (liftPlane2Affine he₁ he₂ h12).toAffineMap) i ≤ Real.pi - α' := by
  intro i hi
  have heq : Q.rotate.rotate.map (liftPlane2Affine he₁ he₂ h12).toAffineMap =
      (Q.map (liftPlane2Affine he₁ he₂ h12).toAffineMap).rotate.rotate := by
    ext j
    simp [Polygon.rotate_apply, Polygon.map_apply]
  rw [heq, polygonInteriorAngle_rotate, polygonInteriorAngle_rotate]
  have hmem : finRotate 6 (finRotate 6 i) ∈ ({1, 3, 5} : Finset (Fin 6)) := by
    fin_cases i <;> simp_all
  exact hodd _ hmem

private lemma inscribed_angle_at_zero_ge_rg {c' α' : ℝ}
    (hc' : 1 ≤ c') (hα'0 : 0 < α') (hα'pi : α' < Real.pi / 2)
    {e₁ e₂ : EuclideanSpace ℝ (Fin 3)}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h12 : ⟪e₁, e₂⟫ = 0)
    {Q : Polygon (EuclideanSpace ℝ (Fin 2)) 6}
    (hproj : IsFatHexagon c' α' (Q.map (liftPlane2Affine he₁ he₂ h12).toAffineMap))
    (hpos : Q.IsStrictlyPosConvex stdPlaneOrientation)
    (hodd : ∀ i ∈ ({1, 3, 5} : Finset (Fin 6)),
      α' ≤ polygonInteriorAngle (Q.map (liftPlane2Affine he₁ he₂ h12).toAffineMap) i ∧
      polygonInteriorAngle (Q.map (liftPlane2Affine he₁ he₂ h12).toAffineMap) i ≤ Real.pi - α') :
    inscribedAngleLowerBound c' α' ≤ EuclideanGeometry.angle (Q 2) (Q 0) (Q 4) ∧
    inscribedAngleLowerBound c' α' ≤ EuclideanGeometry.angle (Q 4) (Q 2) (Q 0) ∧
    inscribedAngleLowerBound c' α' ≤ EuclideanGeometry.angle (Q 0) (Q 4) (Q 2) := by
  have hlen_iso : ∀ i : Fin 6,
      (Q.map (liftPlane2Affine he₁ he₂ h12).toAffineMap).edgeLength i = Q.edgeLength i := by
    intro i
    rw [Polygon.edgeLength_def, Polygon.edgeLength_def, Polygon.map_apply, Polygon.map_apply]
    exact (liftPlane2Affine he₁ he₂ h12).dist_map _ _
  have hang_iso : ∀ i : Fin 6,
      polygonInteriorAngle (Q.map (liftPlane2Affine he₁ he₂ h12).toAffineMap) i =
        EuclideanGeometry.angle (Q ((finRotate 6).symm i)) (Q i) (Q (finRotate 6 i)) :=
    fun i ↦ polygonInteriorAngle_map_affineIsometry (liftPlane2Affine he₁ he₂ h12) Q i
  have hrat : ∀ i j : Fin 6, 1 / c' ≤ Q.edgeLength i / Q.edgeLength j ∧
      Q.edgeLength i / Q.edgeLength j ≤ c' := fun i j ↦ by
    have h := hproj.2.1 i j
    rwa [hlen_iso, hlen_iso] at h
  have hang : ∀ i ∈ ({1, 3, 5} : Finset (Fin 6)),
      α' ≤ EuclideanGeometry.angle (Q ((finRotate 6).symm i)) (Q i) (Q (finRotate 6 i)) ∧
        EuclideanGeometry.angle (Q ((finRotate 6).symm i)) (Q i) (Q (finRotate 6 i)) ≤
          Real.pi - α' := fun i hi ↦ by
    have h := hodd i hi
    rwa [hang_iso] at h
  obtain ⟨_, _, hQ₀⟩ := corner_and_inscribed_angles_at_zero hc' hα'0 hα'pi hpos hrat hang
  obtain ⟨_, _, hQ₂⟩ := corner_and_inscribed_angles_at_zero hc' hα'0 hα'pi
    (rotate_two_posConvex hpos) (rotate_two_edgeRatios hrat) (rotate_two_oddAngles hang)
  obtain ⟨_, _, hQ₄⟩ := corner_and_inscribed_angles_at_zero hc' hα'0 hα'pi
    (rotate_two_posConvex (rotate_two_posConvex hpos))
    (rotate_two_edgeRatios (rotate_two_edgeRatios hrat))
    (rotate_two_oddAngles (rotate_two_oddAngles hang))
  refine ⟨hQ₀, ?_, ?_⟩
  · have hv0 : (Q.rotate.rotate) 0 = Q 2 := by
      rw [Polygon.rotate_apply, Polygon.rotate_apply]; exact congrArg Q (by decide)
    have hv2 : (Q.rotate.rotate) 2 = Q 4 := by
      rw [Polygon.rotate_apply, Polygon.rotate_apply]; exact congrArg Q (by decide)
    have hv4 : (Q.rotate.rotate) 4 = Q 0 := by
      rw [Polygon.rotate_apply, Polygon.rotate_apply]; exact congrArg Q (by decide)
    rw [← hv2, ← hv0, ← hv4]; exact hQ₂
  · have hv0 : ((Q.rotate.rotate).rotate.rotate) 0 = Q 4 := by
      simp only [Polygon.rotate_apply]; exact congrArg Q (by decide)
    have hv2 : ((Q.rotate.rotate).rotate.rotate) 2 = Q 0 := by
      simp only [Polygon.rotate_apply]; exact congrArg Q (by decide)
    have hv4 : ((Q.rotate.rotate).rotate.rotate) 4 = Q 2 := by
      simp only [Polygon.rotate_apply]; exact congrArg Q (by decide)
    rw [← hv2, ← hv0, ← hv4]; exact hQ₄

private lemma diag_angle_bounds_rg {c' α' φ : ℝ}
    (hc' : 1 ≤ c') (hα'0 : 0 < α') (hα'pi : α' < Real.pi / 2)
    (hφ0 : 0 < φ)
    (hφ_inscr : φ < inscribedAngleLowerBound c' α' / 3)
    {e₁ e₂ : EuclideanSpace ℝ (Fin 3)}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h12 : ⟪e₁, e₂⟫ = 0)
    {Q : Polygon (EuclideanSpace ℝ (Fin 2)) 6}
    (hproj : IsFatHexagon c' α' (Q.map (liftPlane2Affine he₁ he₂ h12).toAffineMap))
    (hpos : Q.IsStrictlyPosConvex stdPlaneOrientation)
    (hodd : ∀ i ∈ ({1, 3, 5} : Finset (Fin 6)),
      α' ≤ polygonInteriorAngle (Q.map (liftPlane2Affine he₁ he₂ h12).toAffineMap) i ∧
      polygonInteriorAngle (Q.map (liftPlane2Affine he₁ he₂ h12).toAffineMap) i ≤ Real.pi - α') :
    2 * φ ≤ InnerProductGeometry.angle (Q 2 - Q 0) (Q 4 - Q 0) ∧
    InnerProductGeometry.angle (Q 2 - Q 0) (Q 4 - Q 0) ≤ Real.pi - 2 * φ := by
  obtain ⟨hQ₀, h2, h4⟩ :=
    inscribed_angle_at_zero_ge_rg hc' hα'0 hα'pi he₁ he₂ h12 hproj hpos hodd
  have hQ_sum_pi :
      EuclideanGeometry.angle (Q 2) (Q 0) (Q 4) +
      EuclideanGeometry.angle (Q 0) (Q 4) (Q 2) +
      EuclideanGeometry.angle (Q 4) (Q 2) (Q 0) = Real.pi :=
    EuclideanGeometry.angle_add_angle_add_angle_eq_pi (Q 4) (hpos.injective.ne (by decide))
  rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub] at hQ₀ hQ_sum_pi
  have h_3phi : 3 * φ ≤ inscribedAngleLowerBound c' α' := by linarith only [hφ_inscr]
  exact ⟨by linarith only [hQ₀, h_3phi, hφ0],
    by linarith only [hQ_sum_pi, h2, h4, h_3phi, hφ0]⟩

private lemma rainbow_base_area_pos {c' α' φ : ℝ}
    (hc' : 1 ≤ c') (hα'0 : 0 < α') (hα'pi : α' < Real.pi / 2)
    (hφ0 : 0 < φ)
    (hφ_corner : φ < planarCornerAngleLowerBound c' α' / 2)
    (hφ_inscr : φ < inscribedAngleLowerBound c' α' / 3)
    {e₁ e₂ : EuclideanSpace ℝ (Fin 3)}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h12 : ⟪e₁, e₂⟫ = 0)
    {Q₁ Q₂ Q₃ : Polygon (EuclideanSpace ℝ (Fin 2)) 6}
    (hproj₁ : IsFatHexagon c' α' (Q₁.map (liftPlane2Affine he₁ he₂ h12).toAffineMap))
    (hpos₁ : Q₁.IsStrictlyPosConvex stdPlaneOrientation)
    (hpos₃ : Q₃.IsStrictlyPosConvex stdPlaneOrientation)
    (hodd₁ : ∀ i ∈ ({1, 3, 5} : Finset (Fin 6)),
      α' ≤ polygonInteriorAngle (Q₁.map (liftPlane2Affine he₁ he₂ h12).toAffineMap) i ∧
      polygonInteriorAngle (Q₁.map (liftPlane2Affine he₁ he₂ h12).toAffineMap) i ≤ Real.pi - α')
    (hslope13 : InnerProductGeometry.angle (Q₁ 0 - Q₁ 4) (Q₃ 0 - Q₃ 4) ≤ φ)
    (hX_eq2 : Q₁ 0 = Q₃ 0)
    (hZ_eq2 : Q₂ 4 = Q₃ 4) :
    0 < stdPlaneOrientation.areaForm (Q₁ 2 - Q₁ 0) (Q₂ 4 - Q₁ 0) := by
  have hφ_pi4 : φ < Real.pi / 4 := by
    linarith only [hφ_corner, planarCornerAngleLowerBound_lt_pi_div_two c' α']
  have hQ₁_ang_bounds :=
    diag_angle_bounds_rg hc' hα'0 hα'pi hφ0 hφ_inscr he₁ he₂ h12 hproj₁ hpos₁ hodd₁
  have ha_Q₁_24 : 0 < stdPlaneOrientation.areaForm (Q₁ 2 - Q₁ 0) (Q₁ 4 - Q₁ 0) :=
    hpos₁.areaForm_vsub_zero_pos (by decide) (by decide)
  have hQ₂_4_ne : Q₂ 4 - Q₁ 0 ≠ 0 := by
    rw [hZ_eq2, hX_eq2]
    exact sub_ne_zero.mpr (hpos₃.injective.ne (by decide))
  have hslope04_13 : InnerProductGeometry.angle (Q₁ 4 - Q₁ 0) (Q₂ 4 - Q₁ 0) ≤ φ := by
    rw [hZ_eq2]
    have hneg : InnerProductGeometry.angle (Q₁ 0 - Q₁ 4) (Q₃ 0 - Q₃ 4) =
        InnerProductGeometry.angle (Q₁ 4 - Q₁ 0) (Q₃ 4 - Q₃ 0) := by
      have h1 : Q₁ 0 - Q₁ 4 = -(Q₁ 4 - Q₁ 0) := by abel
      have h2 : Q₃ 0 - Q₃ 4 = -(Q₃ 4 - Q₃ 0) := by abel
      rw [h1, h2, InnerProductGeometry.angle_neg_neg]
    conv_lhs => arg 2; rw [hX_eq2]
    rw [← hneg]
    exact hslope13
  exact areaForm_pos_of_angle_close (u := Q₁ 2 - Q₁ 0) (w := Q₁ 4 - Q₁ 0) (v := Q₂ 4 - Q₁ 0)
    hφ0 hφ_pi4 ha_Q₁_24 hQ₁_ang_bounds.1 hQ₁_ang_bounds.2 hQ₂_4_ne hslope04_13

private lemma rainbow_one_case_pos {c α c' α' φ : ℝ}
    (hc' : 1 ≤ c') (hα'0 : 0 < α') (hα'pi : α' < Real.pi / 2)
    (hφ0 : 0 < φ)
    (hφ_corner : φ < planarCornerAngleLowerBound c' α' / 2)
    (hφ_inscr : φ < inscribedAngleLowerBound c' α' / 3)
    {e₁ e₂ N' : EuclideanSpace ℝ (Fin 3)}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (hN' : ‖N'‖ = 1)
    (h12 : ⟪e₁, e₂⟫ = 0) (h1N' : ⟪e₁, N'⟫ = 0) (h2N' : ⟪e₂, N'⟫ = 0)
    {H₁ H₂ H₃ : Polygon (EuclideanSpace ℝ (Fin 3)) 6}
    (hH₁ : IsFatHexagon c α H₁) (hH₂ : IsFatHexagon c α H₂) (hH₃ : IsFatHexagon c α H₃)
    {Q₁ Q₂ Q₃ : Polygon (EuclideanSpace ℝ (Fin 2)) 6}
    (hQ₁_eq : Q₁ = H₁.map (orthoProj2Affine e₁ e₂))
    (hQ₂_eq : Q₂ = H₂.map (orthoProj2Affine e₁ e₂))
    (hQ₃_eq : Q₃ = H₃.map (orthoProj2Affine e₁ e₂))
    (hproj₁ : IsFatHexagon c' α' (Q₁.map (liftPlane2Affine he₁ he₂ h12).toAffineMap))
    (hproj₂ : IsFatHexagon c' α' (Q₂.map (liftPlane2Affine he₁ he₂ h12).toAffineMap))
    (hproj₃ : IsFatHexagon c' α' (Q₃.map (liftPlane2Affine he₁ he₂ h12).toAffineMap))
    (hpos₁ : Q₁.IsStrictlyPosConvex stdPlaneOrientation)
    (hpos₂ : Q₂.IsStrictlyPosConvex stdPlaneOrientation)
    (hpos₃ : Q₃.IsStrictlyPosConvex stdPlaneOrientation)
    (hodd₁ : ∀ i ∈ ({1, 3, 5} : Finset (Fin 6)),
      α' ≤ polygonInteriorAngle (Q₁.map (liftPlane2Affine he₁ he₂ h12).toAffineMap) i ∧
      polygonInteriorAngle (Q₁.map (liftPlane2Affine he₁ he₂ h12).toAffineMap) i ≤ Real.pi - α')
    (hodd₂ : ∀ i ∈ ({1, 3, 5} : Finset (Fin 6)),
      α' ≤ polygonInteriorAngle (Q₂.map (liftPlane2Affine he₁ he₂ h12).toAffineMap) i ∧
      polygonInteriorAngle (Q₂.map (liftPlane2Affine he₁ he₂ h12).toAffineMap) i ≤ Real.pi - α')
    (hodd₃ : ∀ i ∈ ({1, 3, 5} : Finset (Fin 6)),
      α' ≤ polygonInteriorAngle (Q₃.map (liftPlane2Affine he₁ he₂ h12).toAffineMap) i ∧
      polygonInteriorAngle (Q₃.map (liftPlane2Affine he₁ he₂ h12).toAffineMap) i ≤ Real.pi - α')
    (hslope : ∀ Qₐ ∈ ({Q₁, Q₂, Q₃} : Set (Polygon (EuclideanSpace ℝ (Fin 2)) 6)),
      ∀ Qb ∈ ({Q₁, Q₂, Q₃} : Set (Polygon (EuclideanSpace ℝ (Fin 2)) 6)),
        InnerProductGeometry.angle (Qₐ 2 - Qₐ 0) (Qb 2 - Qb 0) ≤ φ ∧
        InnerProductGeometry.angle (Qₐ 4 - Qₐ 2) (Qb 4 - Qb 2) ≤ φ ∧
        InnerProductGeometry.angle (Qₐ 0 - Qₐ 4) (Qb 0 - Qb 4) ≤ φ)
    (hX_eq : H₁ 0 = H₃ 0)
    (hY_eq : H₁ 2 = H₂ 2)
    (hZ_eq : H₂ 4 = H₃ 4)
    {z_T' : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ}
    (hz0' : z_T' (Q₁ 0) = ⟪N', H₁ 0⟫)
    (hz1' : z_T' (Q₁ 2) = ⟪N', H₁ 2⟫)
    (hz2' : z_T' (Q₂ 4) = ⟪N', H₂ 4⟫)
    (hcases : (z_T' (Q₁ 4) ≤ ⟪N', H₁ 4⟫ ∧ z_T' (Q₂ 0) ≤ ⟪N', H₂ 0⟫) ∨
      (z_T' (Q₂ 0) ≤ ⟪N', H₂ 0⟫ ∧ z_T' (Q₃ 2) ≤ ⟪N', H₃ 2⟫) ∨
      (z_T' (Q₃ 2) ≤ ⟪N', H₃ 2⟫ ∧ z_T' (Q₁ 4) ≤ ⟪N', H₁ 4⟫)) :
    IntersectBadly H₁ H₂ ∨ IntersectBadly H₂ H₃ ∨ IntersectBadly H₃ H₁ := by
  have hQ₁_mem : Q₁ ∈ ({Q₁, Q₂, Q₃} : Set _) := by simp
  have hQ₂_mem : Q₂ ∈ ({Q₁, Q₂, Q₃} : Set _) := by simp
  have hQ₃_mem : Q₃ ∈ ({Q₁, Q₂, Q₃} : Set _) := by simp
  have hX_eq2 : Q₁ 0 = Q₃ 0 := by
    rw [hQ₁_eq, hQ₃_eq, Polygon.map_apply, Polygon.map_apply, hX_eq]
  have hY_eq2 : Q₁ 2 = Q₂ 2 := by
    rw [hQ₁_eq, hQ₂_eq, Polygon.map_apply, Polygon.map_apply, hY_eq]
  have hZ_eq2 : Q₂ 4 = Q₃ 4 := by
    rw [hQ₂_eq, hQ₃_eq, Polygon.map_apply, Polygon.map_apply, hZ_eq]
  rcases hcases with ⟨hs1, hs2⟩ | ⟨hs2, hs3⟩ | ⟨hs3, hs1⟩
  · refine Or.inl ?_
    have hv0 : ∀ Q : Polygon (EuclideanSpace ℝ (Fin 2)) 6, (Q.rotate.rotate) 0 = Q 2 := fun Q ↦ by
      rw [Polygon.rotate_apply, Polygon.rotate_apply]; exact congrArg Q (by decide)
    have hv2 : ∀ Q : Polygon (EuclideanSpace ℝ (Fin 2)) 6, (Q.rotate.rotate) 2 = Q 4 := fun Q ↦ by
      rw [Polygon.rotate_apply, Polygon.rotate_apply]; exact congrArg Q (by decide)
    have hv4 : ∀ Q : Polygon (EuclideanSpace ℝ (Fin 2)) 6, (Q.rotate.rotate) 4 = Q 0 := fun Q ↦ by
      rw [Polygon.rotate_apply, Polygon.rotate_apply]; exact congrArg Q (by decide)
    have hH0 : H₁.rotate.rotate 0 = H₂.rotate.rotate 0 := by
      rw [Polygon.rotate_apply, Polygon.rotate_apply, Polygon.rotate_apply, Polygon.rotate_apply]
      have hi : finRotate 6 (finRotate 6 0) = 2 := by decide
      rw [hi]; exact hY_eq
    have hbad := intersectBadly_of_same_zero_and_side hc' hα'0 hα'pi hφ0 hφ_corner hφ_inscr
      he₁ he₂ hN' h12 h1N' h2N'
      ((isFatHexagon_rotate_iff _).mpr ((isFatHexagon_rotate_iff _).mpr hH₁))
      ((isFatHexagon_rotate_iff _).mpr ((isFatHexagon_rotate_iff _).mpr hH₂))
      (by rw [rotate_two_map_proj, ← hQ₁_eq])
      (by rw [rotate_two_map_proj, ← hQ₂_eq])
      (rotate_two_proj_fat he₁ he₂ h12 hproj₁)
      (rotate_two_proj_fat he₁ he₂ h12 hproj₂)
      (rotate_two_posConvex hpos₁)
      (rotate_two_posConvex hpos₂)
      (rotate_two_proj_odd he₁ he₂ h12 hodd₁)
      (rotate_two_proj_odd he₁ he₂ h12 hodd₂)
      (by rw [hv2 Q₁, hv0 Q₁, hv2 Q₂, hv0 Q₂]; exact (hslope Q₁ hQ₁_mem Q₂ hQ₂_mem).2.1)
      (by rw [hv0 Q₁, hv4 Q₁, hv0 Q₂, hv4 Q₂]; exact (hslope Q₁ hQ₁_mem Q₂ hQ₂_mem).1)
      hH0
      (z_T := z_T')
      (by rw [hv0 Q₁, Polygon.rotate_apply, Polygon.rotate_apply]; exact hz1')
      (by rw [hv4 Q₁, Polygon.rotate_apply, Polygon.rotate_apply]; exact hz0')
      (by rw [hv2 Q₂, Polygon.rotate_apply, Polygon.rotate_apply]; exact hz2')
      (by rw [hv2 Q₁, Polygon.rotate_apply, Polygon.rotate_apply]; exact hs1)
      (by rw [hv4 Q₂, Polygon.rotate_apply, Polygon.rotate_apply]; exact hs2)
    rwa [intersectBadly_rotate_left, intersectBadly_rotate_left,
      intersectBadly_rotate_right, intersectBadly_rotate_right] at hbad
  · refine Or.inr (Or.inl ?_)
    have hv0 : ∀ Q : Polygon (EuclideanSpace ℝ (Fin 2)) 6,
        ((Q.rotate.rotate).rotate.rotate) 0 = Q 4 := fun Q ↦ by
      simp only [Polygon.rotate_apply]; exact congrArg Q (by decide)
    have hv2 : ∀ Q : Polygon (EuclideanSpace ℝ (Fin 2)) 6,
        ((Q.rotate.rotate).rotate.rotate) 2 = Q 0 := fun Q ↦ by
      simp only [Polygon.rotate_apply]; exact congrArg Q (by decide)
    have hv4 : ∀ Q : Polygon (EuclideanSpace ℝ (Fin 2)) 6,
        ((Q.rotate.rotate).rotate.rotate) 4 = Q 2 := fun Q ↦ by
      simp only [Polygon.rotate_apply]; exact congrArg Q (by decide)
    have hH0 : ((H₂.rotate.rotate).rotate.rotate) 0 =
        ((H₃.rotate.rotate).rotate.rotate) 0 := by
      simp only [Polygon.rotate_apply]
      have hi : finRotate 6 (finRotate 6 (finRotate 6 (finRotate 6 0))) = 4 := by decide
      rw [hi]; exact hZ_eq
    have hbad := intersectBadly_of_same_zero_and_side hc' hα'0 hα'pi hφ0 hφ_corner hφ_inscr
      he₁ he₂ hN' h12 h1N' h2N'
      ((isFatHexagon_rotate_iff _).mpr ((isFatHexagon_rotate_iff _).mpr
        ((isFatHexagon_rotate_iff _).mpr ((isFatHexagon_rotate_iff _).mpr hH₂))))
      ((isFatHexagon_rotate_iff _).mpr ((isFatHexagon_rotate_iff _).mpr
        ((isFatHexagon_rotate_iff _).mpr ((isFatHexagon_rotate_iff _).mpr hH₃))))
      (by rw [rotate_two_map_proj, rotate_two_map_proj, ← hQ₂_eq])
      (by rw [rotate_two_map_proj, rotate_two_map_proj, ← hQ₃_eq])
      (rotate_two_proj_fat he₁ he₂ h12 (rotate_two_proj_fat he₁ he₂ h12 hproj₂))
      (rotate_two_proj_fat he₁ he₂ h12 (rotate_two_proj_fat he₁ he₂ h12 hproj₃))
      (rotate_two_posConvex (rotate_two_posConvex hpos₂))
      (rotate_two_posConvex (rotate_two_posConvex hpos₃))
      (rotate_two_proj_odd he₁ he₂ h12 (rotate_two_proj_odd he₁ he₂ h12 hodd₂))
      (rotate_two_proj_odd he₁ he₂ h12 (rotate_two_proj_odd he₁ he₂ h12 hodd₃))
      (by rw [hv2 Q₂, hv0 Q₂, hv2 Q₃, hv0 Q₃]; exact (hslope Q₂ hQ₂_mem Q₃ hQ₃_mem).2.2)
      (by rw [hv0 Q₂, hv4 Q₂, hv0 Q₃, hv4 Q₃]; exact (hslope Q₂ hQ₂_mem Q₃ hQ₃_mem).2.1)
      hH0
      (z_T := z_T')
      (by rw [hv0 Q₂]; simp only [Polygon.rotate_apply]; exact hz2')
      (by
        rw [hv4 Q₂, ← hY_eq2]; simp only [Polygon.rotate_apply]
        have hi : finRotate 6 (finRotate 6 (finRotate 6 (finRotate 6 4))) = 2 := by decide
        rw [hi, ← hY_eq]; exact hz1')
      (by
        rw [hv2 Q₃, ← hX_eq2]; simp only [Polygon.rotate_apply]
        have hi : finRotate 6 (finRotate 6 (finRotate 6 (finRotate 6 2))) = 0 := by decide
        rw [hi, ← hX_eq]; exact hz0')
      (by rw [hv2 Q₂]; simp only [Polygon.rotate_apply]; exact hs2)
      (by rw [hv4 Q₃]; simp only [Polygon.rotate_apply]; exact hs3)
    rwa [intersectBadly_rotate_left, intersectBadly_rotate_left,
      intersectBadly_rotate_left, intersectBadly_rotate_left,
      intersectBadly_rotate_right, intersectBadly_rotate_right,
      intersectBadly_rotate_right, intersectBadly_rotate_right] at hbad
  · refine Or.inr (Or.inr ?_)
    exact intersectBadly_of_same_zero_and_side hc' hα'0 hα'pi hφ0 hφ_corner hφ_inscr
      he₁ he₂ hN' h12 h1N' h2N' hH₃ hH₁ hQ₃_eq hQ₁_eq hproj₃ hproj₁ hpos₃ hpos₁ hodd₃ hodd₁
      (hslope Q₃ hQ₃_mem Q₁ hQ₁_mem).1
      (hslope Q₃ hQ₃_mem Q₁ hQ₁_mem).2.2
      hX_eq.symm
      (z_T := z_T')
      (by rw [← hX_eq2, ← hX_eq]; exact hz0')
      (by rw [← hZ_eq2, ← hZ_eq]; exact hz2')
      hz1'
      hs3
      hs1

/-- **3D Unprojection for Aligned Rainbow Triangles**: given an orthonormal frame `(e₁, e₂, N)` and
three `(c, α)`-fat hexagons `H₁, H₂, H₃` in `ℝ³` projecting to positively oriented `(c', α')`-fat
hexagons `Q₁, Q₂, Q₃` in `ℝ²` with odd-index angles at `{1, 3, 5}` and pairwise similar edge
directions within `φ < min (planarCornerAngleLowerBound c' α' / 2)
(inscribedAngleLowerBound c' α' / 3)`, if `(H₁, H₂, H₃)` form an aligned rainbow triangle
`X = H₁ 0 = H₃ 0`, `Y = H₁ 2 = H₂ 2`, `Z = H₂ 4 = H₃ 4`, then at least two of `H₁, H₂, H₃`
intersect heavily (`IntersectBadly`) in `ℝ³`. -/
theorem exists_badly_intersecting_pair_of_rainbow {c α c' α' φ : ℝ}
    (hc' : 1 ≤ c') (hα'0 : 0 < α') (hα'pi : α' < Real.pi / 2)
    (hφ0 : 0 < φ)
    (hφ_corner : φ < planarCornerAngleLowerBound c' α' / 2)
    (hφ_inscr : φ < inscribedAngleLowerBound c' α' / 3)
    {e₁ e₂ N : EuclideanSpace ℝ (Fin 3)}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (hN : ‖N‖ = 1)
    (h12 : ⟪e₁, e₂⟫ = 0) (h1N : ⟪e₁, N⟫ = 0) (h2N : ⟪e₂, N⟫ = 0)
    {H₁ H₂ H₃ : Polygon (EuclideanSpace ℝ (Fin 3)) 6}
    (hH₁ : IsFatHexagon c α H₁) (hH₂ : IsFatHexagon c α H₂) (hH₃ : IsFatHexagon c α H₃)
    {Q₁ Q₂ Q₃ : Polygon (EuclideanSpace ℝ (Fin 2)) 6}
    (hQ₁_eq : Q₁ = H₁.map (orthoProj2Affine e₁ e₂))
    (hQ₂_eq : Q₂ = H₂.map (orthoProj2Affine e₁ e₂))
    (hQ₃_eq : Q₃ = H₃.map (orthoProj2Affine e₁ e₂))
    (hproj₁ : IsFatHexagon c' α' (Q₁.map (liftPlane2Affine he₁ he₂ h12).toAffineMap))
    (hproj₂ : IsFatHexagon c' α' (Q₂.map (liftPlane2Affine he₁ he₂ h12).toAffineMap))
    (hproj₃ : IsFatHexagon c' α' (Q₃.map (liftPlane2Affine he₁ he₂ h12).toAffineMap))
    (hpos₁ : Q₁.IsStrictlyPosConvex stdPlaneOrientation)
    (hpos₂ : Q₂.IsStrictlyPosConvex stdPlaneOrientation)
    (hpos₃ : Q₃.IsStrictlyPosConvex stdPlaneOrientation)
    (hodd₁ : ∀ i ∈ ({1, 3, 5} : Finset (Fin 6)),
      α' ≤ polygonInteriorAngle (Q₁.map (liftPlane2Affine he₁ he₂ h12).toAffineMap) i ∧
      polygonInteriorAngle (Q₁.map (liftPlane2Affine he₁ he₂ h12).toAffineMap) i ≤ Real.pi - α')
    (hodd₂ : ∀ i ∈ ({1, 3, 5} : Finset (Fin 6)),
      α' ≤ polygonInteriorAngle (Q₂.map (liftPlane2Affine he₁ he₂ h12).toAffineMap) i ∧
      polygonInteriorAngle (Q₂.map (liftPlane2Affine he₁ he₂ h12).toAffineMap) i ≤ Real.pi - α')
    (hodd₃ : ∀ i ∈ ({1, 3, 5} : Finset (Fin 6)),
      α' ≤ polygonInteriorAngle (Q₃.map (liftPlane2Affine he₁ he₂ h12).toAffineMap) i ∧
      polygonInteriorAngle (Q₃.map (liftPlane2Affine he₁ he₂ h12).toAffineMap) i ≤ Real.pi - α')
    (hslope : ∀ Qₐ ∈ ({Q₁, Q₂, Q₃} : Set (Polygon (EuclideanSpace ℝ (Fin 2)) 6)),
      ∀ Qb ∈ ({Q₁, Q₂, Q₃} : Set (Polygon (EuclideanSpace ℝ (Fin 2)) 6)),
        InnerProductGeometry.angle (Qₐ 2 - Qₐ 0) (Qb 2 - Qb 0) ≤ φ ∧
        InnerProductGeometry.angle (Qₐ 4 - Qₐ 2) (Qb 4 - Qb 2) ≤ φ ∧
        InnerProductGeometry.angle (Qₐ 0 - Qₐ 4) (Qb 0 - Qb 4) ≤ φ)
    (hX_eq : H₁ 0 = H₃ 0)
    (hY_eq : H₁ 2 = H₂ 2)
    (hZ_eq : H₂ 4 = H₃ 4) :
    IntersectBadly H₁ H₂ ∨ IntersectBadly H₂ H₃ ∨ IntersectBadly H₃ H₁ := by
  have hQ₁_mem : Q₁ ∈ ({Q₁, Q₂, Q₃} : Set _) := by simp
  have hQ₃_mem : Q₃ ∈ ({Q₁, Q₂, Q₃} : Set _) := by simp
  have hX_eq2 : Q₁ 0 = Q₃ 0 := by
    rw [hQ₁_eq, hQ₃_eq, Polygon.map_apply, Polygon.map_apply, hX_eq]
  have hZ_eq2 : Q₂ 4 = Q₃ 4 := by
    rw [hQ₂_eq, hQ₃_eq, Polygon.map_apply, Polygon.map_apply, hZ_eq]
  have ha_XYZ : 0 < stdPlaneOrientation.areaForm (Q₁ 2 - Q₁ 0) (Q₂ 4 - Q₁ 0) :=
    rainbow_base_area_pos hc' hα'0 hα'pi hφ0 hφ_corner hφ_inscr he₁ he₂ h12
      hproj₁ hpos₁ hpos₃ hodd₁ (hslope Q₁ hQ₁_mem Q₃ hQ₃_mem).2.2 hX_eq2 hZ_eq2
  let z_T : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ :=
    affineInterp2 (Q₁ 0) (Q₁ 2) (Q₂ 4) ⟪N, H₁ 0⟫ ⟪N, H₁ 2⟫ ⟪N, H₂ 4⟫
  have hzT0 : z_T (Q₁ 0) = ⟪N, H₁ 0⟫ := affineInterp2_apply_zero _ _ _
  have hzT1 : z_T (Q₁ 2) = ⟪N, H₁ 2⟫ := affineInterp2_apply_one ha_XYZ.ne' _ _ _
  have hzT2 : z_T (Q₂ 4) = ⟪N, H₂ 4⟫ := affineInterp2_apply_two ha_XYZ.ne' _ _ _
  let s₁ := ⟪N, H₁ 4⟫ - z_T (Q₁ 4)
  let s₂ := ⟪N, H₂ 0⟫ - z_T (Q₂ 0)
  let s₃ := ⟪N, H₃ 2⟫ - z_T (Q₃ 2)
  by_cases h12_nn : 0 ≤ s₁ ∧ 0 ≤ s₂
  · exact rainbow_one_case_pos hc' hα'0 hα'pi hφ0 hφ_corner hφ_inscr he₁ he₂ hN h12 h1N h2N
      hH₁ hH₂ hH₃ hQ₁_eq hQ₂_eq hQ₃_eq hproj₁ hproj₂ hproj₃ hpos₁ hpos₂ hpos₃
      hodd₁ hodd₂ hodd₃ hslope hX_eq hY_eq hZ_eq hzT0 hzT1 hzT2
      (Or.inl ⟨sub_nonneg.mp h12_nn.1, sub_nonneg.mp h12_nn.2⟩)
  · by_cases h23_nn : 0 ≤ s₂ ∧ 0 ≤ s₃
    · exact rainbow_one_case_pos hc' hα'0 hα'pi hφ0 hφ_corner hφ_inscr he₁ he₂ hN h12 h1N h2N
        hH₁ hH₂ hH₃ hQ₁_eq hQ₂_eq hQ₃_eq hproj₁ hproj₂ hproj₃ hpos₁ hpos₂ hpos₃
        hodd₁ hodd₂ hodd₃ hslope hX_eq hY_eq hZ_eq hzT0 hzT1 hzT2
        (Or.inr (Or.inl ⟨sub_nonneg.mp h23_nn.1, sub_nonneg.mp h23_nn.2⟩))
    · by_cases h31_nn : 0 ≤ s₃ ∧ 0 ≤ s₁
      · exact rainbow_one_case_pos hc' hα'0 hα'pi hφ0 hφ_corner hφ_inscr he₁ he₂ hN h12 h1N h2N
          hH₁ hH₂ hH₃ hQ₁_eq hQ₂_eq hQ₃_eq hproj₁ hproj₂ hproj₃ hpos₁ hpos₂ hpos₃
          hodd₁ hodd₂ hodd₃ hslope hX_eq hY_eq hZ_eq hzT0 hzT1 hzT2
          (Or.inr (Or.inr ⟨sub_nonneg.mp h31_nn.1, sub_nonneg.mp h31_nn.2⟩))
      · have hneg_pair : (s₁ ≤ 0 ∧ s₂ ≤ 0) ∨ (s₂ ≤ 0 ∧ s₃ ≤ 0) ∨ (s₃ ≤ 0 ∧ s₁ ≤ 0) := by
          by_cases h1 : 0 ≤ s₁
          · have h2 : s₂ < 0 := lt_of_not_ge fun h2 ↦ h12_nn ⟨h1, h2⟩
            have h3 : s₃ < 0 := lt_of_not_ge fun h3 ↦ h31_nn ⟨h3, h1⟩
            exact Or.inr (Or.inl ⟨h2.le, h3.le⟩)
          · push Not at h1
            by_cases h2 : 0 ≤ s₂
            · have h3 : s₃ < 0 := lt_of_not_ge fun h3 ↦ h23_nn ⟨h2, h3⟩
              exact Or.inr (Or.inr ⟨h3.le, h1.le⟩)
            · push Not at h2
              exact Or.inl ⟨h1.le, h2.le⟩
        have h1N_neg : ⟪e₁, -N⟫ = 0 := by rw [inner_neg_right, h1N, neg_zero]
        have h2N_neg : ⟪e₂, -N⟫ = 0 := by rw [inner_neg_right, h2N, neg_zero]
        have hz0_neg : (-z_T) (Q₁ 0) = ⟪-N, H₁ 0⟫ := by
          change -(z_T (Q₁ 0)) = ⟪-N, H₁ 0⟫; rw [hzT0, inner_neg_left]
        have hz1_neg : (-z_T) (Q₁ 2) = ⟪-N, H₁ 2⟫ := by
          change -(z_T (Q₁ 2)) = ⟪-N, H₁ 2⟫; rw [hzT1, inner_neg_left]
        have hz2_neg : (-z_T) (Q₂ 4) = ⟪-N, H₂ 4⟫ := by
          change -(z_T (Q₂ 4)) = ⟪-N, H₂ 4⟫; rw [hzT2, inner_neg_left]
        refine rainbow_one_case_pos hc' hα'0 hα'pi hφ0 hφ_corner hφ_inscr he₁ he₂
          (by rwa [norm_neg]) h12 h1N_neg h2N_neg
          hH₁ hH₂ hH₃ hQ₁_eq hQ₂_eq hQ₃_eq hproj₁ hproj₂ hproj₃ hpos₁ hpos₂ hpos₃
          hodd₁ hodd₂ hodd₃ hslope hX_eq hY_eq hZ_eq hz0_neg hz1_neg hz2_neg ?_
        rcases hneg_pair with ⟨h1, h2⟩ | ⟨h2, h3⟩ | ⟨h3, h1⟩
        · refine Or.inl ⟨?_, ?_⟩
          · change -(z_T (Q₁ 4)) ≤ ⟪-N, H₁ 4⟫; rw [inner_neg_left]; dsimp [s₁] at h1
            linarith only [h1]
          · change -(z_T (Q₂ 0)) ≤ ⟪-N, H₂ 0⟫; rw [inner_neg_left]; dsimp [s₂] at h2
            linarith only [h2]
        · refine Or.inr (Or.inl ⟨?_, ?_⟩)
          · change -(z_T (Q₂ 0)) ≤ ⟪-N, H₂ 0⟫; rw [inner_neg_left]; dsimp [s₂] at h2
            linarith only [h2]
          · change -(z_T (Q₃ 2)) ≤ ⟪-N, H₃ 2⟫; rw [inner_neg_left]; dsimp [s₃] at h3
            linarith only [h3]
        · refine Or.inr (Or.inr ⟨?_, ?_⟩)
          · change -(z_T (Q₃ 2)) ≤ ⟪-N, H₃ 2⟫; rw [inner_neg_left]; dsimp [s₃] at h3
            linarith only [h3]
          · change -(z_T (Q₁ 4)) ≤ ⟪-N, H₁ 4⟫; rw [inner_neg_left]; dsimp [s₁] at h1
            linarith only [h1]

end Papers.arxiv_1705_01272
