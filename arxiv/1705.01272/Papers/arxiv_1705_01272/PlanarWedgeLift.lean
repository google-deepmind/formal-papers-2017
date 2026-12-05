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

public import Papers.arxiv_1705_01272.PlanarWedge

import PaperLib.Geometry.Polygon.Convex.FanDissection
import PaperLib.Geometry.Polygon.SignedArea
import Mathlib.Geometry.Euclidean.Triangle
import Mathlib.Topology.Order.IntermediateValue

/-!
# Affine Height Lifting and Two-Hexagon Wedge Unprojection

This module provides the two-hexagon overlap and intermediate-value unprojection lemmas used in
Section 3 of József Solymosi and Ching Wong, *Intersecting hexagons in 3-space*
(`arXiv:1705.01272v3`, `Hexagons.tex`, lines 217–229, Figure 7):

1. **Affine height interpolation (`affineInterp2`, `exists_affine_plane_lift`)**:
   a planar strictly convex hexagon `H` in `ℝ³` projecting to a strictly positively convex hexagon
   `Q` in `ℝ²` is the graph of an affine height function `z : ℝ² →ᵃ[ℝ] ℝ` along `N`, lifting
   `Q.hull ℝ` into `H.hull ℝ` and `interior (Q.hull ℝ)` into `intrinsicInterior ℝ (H.hull ℝ)`.
2. **Two-hexagon wedge overlap and intermediate-value unprojection
   (`intersectBadly_of_same_zero_and_side`)**: if two `(c, α)`-fat hexagons `H₁, H₂` share a vertex
   `H₁ 0 = H₂ 0`, have projections `Q₁, Q₂` with edge directions within `φ`, and lie on the same
   closed side of a plane `z_T` passing through `H₁ 0, H₁ 4, H₂ 2`, then a ray from `Q₁ 0` along
   `Q₂ 2 - Q₂ 0` meets `openSegment ℝ (Q₁ 2) (Q₁ 4)` at a point `R` where `z₁ - z₂` changes sign
   along `segment ℝ (Q₁ 4) R`, producing a common 3D point in `intrinsicInterior ℝ (H₂.hull ℝ)`
   and witnessing heavy intersection (`IntersectBadly H₁ H₂`).

## References

* J. Solymosi and C. Wong, *Intersecting hexagons in 3-space*, `arXiv:1705.01272v3`, Section 3.
-/

public section

open Set Finset EuclideanGeometry
open scoped RealInnerProductSpace EuclideanGeometry

namespace Papers.arxiv_1705_01272

private noncomputable def rot2 (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[-v 1, v 0]

private lemma areaForm_eq_inner_rot2 (u v : EuclideanSpace ℝ (Fin 2)) :
    stdPlaneOrientation.areaForm u v = ⟪rot2 u, v⟫ := by
  rw [stdPlaneOrientation_areaForm_apply, PiLp.inner_apply, Fin.sum_univ_two]
  simp [rot2, RCLike.inner_apply]
  ring

private lemma inner_rot2_rot2 (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪rot2 u, rot2 v⟫ = ⟪u, v⟫ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [rot2, RCLike.inner_apply]
  ring

private lemma norm_rot2_eq (u : EuclideanSpace ℝ (Fin 2)) : ‖rot2 u‖ = ‖u‖ := by
  have hsq : ‖rot2 u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_rot2_rot2]
  nlinarith [norm_nonneg (rot2 u), norm_nonneg u]

private lemma inner_self_rot2_zero (u : EuclideanSpace ℝ (Fin 2)) : ⟪u, rot2 u⟫ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [rot2, RCLike.inner_apply]
  ring

private lemma decomp_rot2 {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1)
    (w : EuclideanSpace ℝ (Fin 2)) :
    w = ⟪u, w⟫ • u + ⟪rot2 u, w⟫ • rot2 u := by
  have hu_sq : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    have h := congrArg (· ^ 2) hu
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at h
    linarith
  ext m
  fin_cases m
  · simp [PiLp.inner_apply, Fin.sum_univ_two, rot2, RCLike.inner_apply]
    linear_combination -(w 0) * hu_sq
  · simp [PiLp.inner_apply, Fin.sum_univ_two, rot2, RCLike.inner_apply]
    linear_combination -(w 1) * hu_sq

/-- Explicit affine map `ℝ² →ᵃ[ℝ] ℝ` taking values `h₀, h₁, h₂` at non-collinear points
`P₀, P₁, P₂` (`stdPlaneOrientation.areaForm (P₁ - P₀) (P₂ - P₀) ≠ 0`). -/
noncomputable def affineInterp2
    (P₀ P₁ P₂ : EuclideanSpace ℝ (Fin 2)) (h₀ h₁ h₂ : ℝ) :
    EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ :=
  let u₁ := P₁ - P₀
  let u₂ := P₂ - P₀
  let Δ := stdPlaneOrientation.areaForm u₁ u₂
  let L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
    ((h₁ - h₀) / Δ) • stdPlaneOrientation.areaForm.flip u₂ +
      ((h₂ - h₀) / Δ) • stdPlaneOrientation.areaForm u₁
  L.toAffineMap + AffineMap.const ℝ (EuclideanSpace ℝ (Fin 2)) (h₀ - L P₀)

theorem affineInterp2_apply_zero
    {P₀ P₁ P₂ : EuclideanSpace ℝ (Fin 2)} (h₀ h₁ h₂ : ℝ) :
    affineInterp2 P₀ P₁ P₂ h₀ h₁ h₂ P₀ = h₀ := by
  simp [affineInterp2]

theorem affineInterp2_apply_one
    {P₀ P₁ P₂ : EuclideanSpace ℝ (Fin 2)}
    (hΔ : stdPlaneOrientation.areaForm (P₁ - P₀) (P₂ - P₀) ≠ 0) (h₀ h₁ h₂ : ℝ) :
    affineInterp2 P₀ P₁ P₂ h₀ h₁ h₂ P₁ = h₁ := by
  let u₁ := P₁ - P₀
  let u₂ := P₂ - P₀
  let Δ := stdPlaneOrientation.areaForm u₁ u₂
  let L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
    ((h₁ - h₀) / Δ) • stdPlaneOrientation.areaForm.flip u₂ +
      ((h₂ - h₀) / Δ) • stdPlaneOrientation.areaForm u₁
  have hval : affineInterp2 P₀ P₁ P₂ h₀ h₁ h₂ P₁ = L u₁ + h₀ := by
    change L P₁ + (h₀ - L P₀) = L (P₁ - P₀) + h₀
    rw [map_sub]
    ring
  rw [hval]
  have hLu₁ : L u₁ = h₁ - h₀ := by
    simp only [L, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.flip_apply,
      smul_eq_mul, stdPlaneOrientation.areaForm_apply_self, mul_zero, add_zero]
    exact div_mul_cancel₀ (h₁ - h₀) hΔ
  linarith

theorem affineInterp2_apply_two
    {P₀ P₁ P₂ : EuclideanSpace ℝ (Fin 2)}
    (hΔ : stdPlaneOrientation.areaForm (P₁ - P₀) (P₂ - P₀) ≠ 0) (h₀ h₁ h₂ : ℝ) :
    affineInterp2 P₀ P₁ P₂ h₀ h₁ h₂ P₂ = h₂ := by
  let u₁ := P₁ - P₀
  let u₂ := P₂ - P₀
  let Δ := stdPlaneOrientation.areaForm u₁ u₂
  let L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
    ((h₁ - h₀) / Δ) • stdPlaneOrientation.areaForm.flip u₂ +
      ((h₂ - h₀) / Δ) • stdPlaneOrientation.areaForm u₁
  have hval : affineInterp2 P₀ P₁ P₂ h₀ h₁ h₂ P₂ = L u₂ + h₀ := by
    change L P₂ + (h₀ - L P₀) = L (P₂ - P₀) + h₀
    rw [map_sub]
    ring
  rw [hval]
  have hLu₂ : L u₂ = h₂ - h₀ := by
    simp only [L, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.flip_apply,
      smul_eq_mul, stdPlaneOrientation.areaForm_apply_self, mul_zero, zero_add]
    exact div_mul_cancel₀ (h₂ - h₀) hΔ
  linarith

private lemma affineMap2_eq_of_agree_three
    {P₀ P₁ P₂ : EuclideanSpace ℝ (Fin 2)}
    (hΔ : stdPlaneOrientation.areaForm (P₁ - P₀) (P₂ - P₀) ≠ 0)
    {ψ₁ ψ₂ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ}
    (ha₀ : ψ₁ P₀ = ψ₂ P₀) (ha₁ : ψ₁ P₁ = ψ₂ P₁) (ha₂ : ψ₁ P₂ = ψ₂ P₂)
    (u : EuclideanSpace ℝ (Fin 2)) :
    ψ₁ u = ψ₂ u := by
  let u₁ := P₁ - P₀
  let u₂ := P₂ - P₀
  let Δ := stdPlaneOrientation.areaForm u₁ u₂
  let a := stdPlaneOrientation.areaForm (u - P₀) u₂ / Δ
  let b := stdPlaneOrientation.areaForm u₁ (u - P₀) / Δ
  have hu_comb : u = P₀ + a • u₁ + b • u₂ := by
    have h1m := stdPlaneOrientation_areaForm_apply u₁ u₂
    have h2m := stdPlaneOrientation_areaForm_apply (u - P₀) u₂
    have h3m := stdPlaneOrientation_areaForm_apply u₁ (u - P₀)
    have hΔ' : u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0 ≠ 0 := by rwa [h1m] at hΔ
    have hΔ'' : u₂ 1 * u₁ 0 - u₂ 0 * u₁ 1 ≠ 0 := by
      intro h0; apply hΔ'; linarith
    have hsub0 : (u - P₀) 0 = u 0 - P₀ 0 := rfl
    have hsub1 : (u - P₀) 1 = u 1 - P₀ 1 := rfl
    ext m
    fin_cases m
    · simp only [Fin.zero_eta, Fin.isValue, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, a, b, Δ]
      rw [h1m, h2m, h3m, hsub0, hsub1]
      field_simp [hΔ', hΔ'']
      ring
    · simp only [Fin.mk_one, Fin.isValue, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, a, b, Δ]
      rw [h1m, h2m, h3m, hsub0, hsub1]
      field_simp [hΔ', hΔ'']
      ring
  have hlin₁ : ψ₁.linear u₁ = ψ₂.linear u₁ := by
    have h1 : ψ₁.linear (P₁ -ᵥ P₀) = ψ₁ P₁ -ᵥ ψ₁ P₀ := AffineMap.linear_apply_vsub ψ₁ P₁ P₀
    have h2 : ψ₂.linear (P₁ -ᵥ P₀) = ψ₂ P₁ -ᵥ ψ₂ P₀ := AffineMap.linear_apply_vsub ψ₂ P₁ P₀
    rw [vsub_eq_sub, vsub_eq_sub] at h1 h2
    linarith
  have hlin₂ : ψ₁.linear u₂ = ψ₂.linear u₂ := by
    have h1 : ψ₁.linear (P₂ -ᵥ P₀) = ψ₁ P₂ -ᵥ ψ₁ P₀ := AffineMap.linear_apply_vsub ψ₁ P₂ P₀
    have h2 : ψ₂.linear (P₂ -ᵥ P₀) = ψ₂ P₂ -ᵥ ψ₂ P₀ := AffineMap.linear_apply_vsub ψ₂ P₂ P₀
    rw [vsub_eq_sub, vsub_eq_sub] at h1 h2
    linarith
  have hev₁ : ψ₁ u = ψ₁ P₀ + a * ψ₁.linear u₁ + b * ψ₁.linear u₂ := by
    have h1 : ψ₁.linear (u -ᵥ P₀) = ψ₁ u -ᵥ ψ₁ P₀ := AffineMap.linear_apply_vsub ψ₁ u P₀
    have hsub : u -ᵥ P₀ = a • u₁ + b • u₂ := by rw [vsub_eq_sub, hu_comb]; abel
    rw [hsub, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, vsub_eq_sub] at h1
    linarith
  have hev₂ : ψ₂ u = ψ₂ P₀ + a * ψ₂.linear u₁ + b * ψ₂.linear u₂ := by
    have h2 : ψ₂.linear (u -ᵥ P₀) = ψ₂ u -ᵥ ψ₂ P₀ := AffineMap.linear_apply_vsub ψ₂ u P₀
    have hsub : u -ᵥ P₀ = a • u₁ + b • u₂ := by rw [vsub_eq_sub, hu_comb]; abel
    rw [hsub, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, vsub_eq_sub] at h2
    linarith
  rw [hev₁, hev₂, ha₀, hlin₁, hlin₂]

/-- For a planar strictly convex hexagon `H` in `ℝ³` projecting to a strictly positively convex
hexagon `Q = H.map (orthoProj2Affine e₁ e₂)` in `ℝ²`, there exists an affine height map
`z : ℝ² →ᵃ[ℝ] ℝ` such that `y ↦ liftPlane2 e₁ e₂ y + z y • N` lifts `Q.hull ℝ` into `H.hull ℝ`
and `interior (Q.hull ℝ)` into `intrinsicInterior ℝ (H.hull ℝ)`. -/
theorem exists_affine_plane_lift {e₁ e₂ N : EuclideanSpace ℝ (Fin 3)}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (hN : ‖N‖ = 1)
    (h12 : ⟪e₁, e₂⟫ = 0) (h1N : ⟪e₁, N⟫ = 0) (h2N : ⟪e₂, N⟫ = 0)
    {H : Polygon (EuclideanSpace ℝ (Fin 3)) 6} (hH : IsConvexPlanarPolygon H)
    (hQ : (H.map (orthoProj2Affine e₁ e₂)).IsStrictlyPosConvex stdPlaneOrientation) :
    ∃ z : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ,
      (∀ i : Fin 6, z (orthoProj2 e₁ e₂ (H i)) = ⟪N, H i⟫) ∧
      (∀ y ∈ (H.map (orthoProj2Affine e₁ e₂)).hull ℝ,
        liftPlane2 e₁ e₂ y + z y • N ∈ H.hull ℝ) ∧
      (∀ y ∈ interior ((H.map (orthoProj2Affine e₁ e₂)).hull ℝ),
        liftPlane2 e₁ e₂ y + z y • N ∈ intrinsicInterior ℝ (H.hull ℝ)) := by
  let Q := H.map (orthoProj2Affine e₁ e₂)
  have hpos : 0 < stdPlaneOrientation.areaForm (Q 1 - Q 0) (Q 2 - Q 0) := by
    have hmem := Polygon.mem_openEdgeHalfPlane_iff.mp
      (hQ.vertex_mem_openEdgeHalfPlane 0 2 (by decide) (by decide))
    simpa [Q, Polygon.edgeVec_def, vsub_eq_sub] using hmem
  let z : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ :=
    affineInterp2 (Q 0) (Q 1) (Q 2) ⟪N, H 0⟫ ⟪N, H 1⟫ ⟪N, H 2⟫
  have hz0 : z (Q 0) = ⟪N, H 0⟫ := affineInterp2_apply_zero _ _ _
  have hz1 : z (Q 1) = ⟪N, H 1⟫ := affineInterp2_apply_one hpos.ne' _ _ _
  have hz2 : z (Q 2) = ⟪N, H 2⟫ := affineInterp2_apply_two hpos.ne' _ _ _
  rcases hH with ⟨ι, Q₀, hHeq, hQ₀⟩
  let L : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (orthoProj2Affine e₁ e₂).comp ι.toAffineMap
  have hL_apply : ∀ u : EuclideanSpace ℝ (Fin 2), L u = orthoProj2 e₁ e₂ (ι u) := fun u ↦
    orthoProj2Affine_apply e₁ e₂ (ι u)
  have hQ_eq : Q = Q₀.map L := by
    ext i
    simp [Q, L, hHeq, Polygon.map_apply]
  have hpos₀ : 0 < stdPlaneOrientation.areaForm (Q₀ 1 - Q₀ 0) (Q₀ 2 - Q₀ 0) := by
    simpa [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def, vsub_eq_sub] using
      hQ₀.vertex_mem_openEdgeHalfPlane 0 2 (by decide) (by decide)
  have hι_z : ∀ u : EuclideanSpace ℝ (Fin 2), z (L u) = ⟪N, ι u⟫ := by
    let ψ₁ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ := z.comp L
    let ψ₂ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ :=
      (innerSL ℝ N).toLinearMap.toAffineMap.comp ι.toAffineMap
    intro u
    have hagree := affineMap2_eq_of_agree_three (P₀ := Q₀ 0) (P₁ := Q₀ 1) (P₂ := Q₀ 2) hpos₀.ne'
      (ψ₁ := ψ₁) (ψ₂ := ψ₂)
      (by simpa [ψ₁, ψ₂, Q, L, hHeq, Polygon.map_apply] using hz0)
      (by simpa [ψ₁, ψ₂, Q, L, hHeq, Polygon.map_apply] using hz1)
      (by simpa [ψ₁, ψ₂, Q, L, hHeq, Polygon.map_apply] using hz2) u
    simpa [ψ₁, ψ₂] using hagree
  let w₁ := Q 1 - Q 0
  let w₂ := Q 2 - Q 0
  let Δ := stdPlaneOrientation.areaForm w₁ w₂
  have hL_surj : Function.Surjective L := by
    intro y
    let a := stdPlaneOrientation.areaForm (y - Q 0) w₂ / Δ
    let b := stdPlaneOrientation.areaForm w₁ (y - Q 0) / Δ
    have hy_comb : y = Q 0 + a • w₁ + b • w₂ := by
      have h1m := stdPlaneOrientation_areaForm_apply w₁ w₂
      have h2m := stdPlaneOrientation_areaForm_apply (y - Q 0) w₂
      have h3m := stdPlaneOrientation_areaForm_apply w₁ (y - Q 0)
      have hpos_ne : Δ ≠ 0 := hpos.ne'
      dsimp [Δ] at hpos_ne
      have hΔ' : w₁ 0 * w₂ 1 - w₁ 1 * w₂ 0 ≠ 0 := by rwa [h1m] at hpos_ne
      have hΔ'' : w₂ 1 * w₁ 0 - w₂ 0 * w₁ 1 ≠ 0 := by
        intro h0; apply hΔ'; linarith
      have hsub0 : (y - Q 0) 0 = y 0 - (Q 0) 0 := rfl
      have hsub1 : (y - Q 0) 1 = y 1 - (Q 0) 1 := rfl
      ext m
      fin_cases m
      · simp only [Fin.zero_eta, Fin.isValue, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, a, b, Δ]
        rw [h1m, h2m, h3m, hsub0, hsub1]
        field_simp [hΔ', hΔ'']
        ring
      · simp only [Fin.mk_one, Fin.isValue, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, a, b, Δ]
        rw [h1m, h2m, h3m, hsub0, hsub1]
        field_simp [hΔ', hΔ'']
        ring
    refine ⟨Q₀ 0 + a • (Q₀ 1 - Q₀ 0) + b • (Q₀ 2 - Q₀ 0), ?_⟩
    have hL0 : L (Q₀ 0) = Q 0 := by simp [hQ_eq, Polygon.map_apply]
    have hL1 : L (Q₀ 1) = Q 1 := by simp [hQ_eq, Polygon.map_apply]
    have hL2 : L (Q₀ 2) = Q 2 := by simp [hQ_eq, Polygon.map_apply]
    have hlin₁ : L.linear (Q₀ 1 - Q₀ 0) = w₁ := by
      have h1 := AffineMap.linear_apply_vsub L (Q₀ 1) (Q₀ 0)
      rw [vsub_eq_sub, vsub_eq_sub, hL1, hL0] at h1
      exact h1
    have hlin₂ : L.linear (Q₀ 2 - Q₀ 0) = w₂ := by
      have h2 := AffineMap.linear_apply_vsub L (Q₀ 2) (Q₀ 0)
      rw [vsub_eq_sub, vsub_eq_sub, hL2, hL0] at h2
      exact h2
    have h1 := AffineMap.linear_apply_vsub L
      (Q₀ 0 + a • (Q₀ 1 - Q₀ 0) + b • (Q₀ 2 - Q₀ 0)) (Q₀ 0)
    have hsub : (Q₀ 0 + a • (Q₀ 1 - Q₀ 0) + b • (Q₀ 2 - Q₀ 0)) -ᵥ Q₀ 0 =
        a • (Q₀ 1 - Q₀ 0) + b • (Q₀ 2 - Q₀ 0) := by
      rw [vsub_eq_sub]; abel
    rw [hsub, map_add, map_smul, map_smul, hlin₁, hlin₂, vsub_eq_sub, hL0] at h1
    calc
      L (Q₀ 0 + a • (Q₀ 1 - Q₀ 0) + b • (Q₀ 2 - Q₀ 0))
          = (L (Q₀ 0 + a • (Q₀ 1 - Q₀ 0) + b • (Q₀ 2 - Q₀ 0)) - Q 0) + Q 0 := by abel
      _ = a • w₁ + b • w₂ + Q 0 := by rw [h1]
      _ = y := by rw [hy_comb]; abel
  have hL_lin_surj : Function.Surjective L.linear := by
    intro v
    obtain ⟨u, hu⟩ := hL_surj (L 0 + v)
    refine ⟨u - 0, ?_⟩
    rw [← vsub_eq_sub, AffineMap.linear_apply_vsub, hu, vsub_eq_sub, add_sub_cancel_left]
  have hL_lin_bij : Function.Bijective L.linear :=
    ⟨LinearMap.injective_iff_surjective.mpr hL_lin_surj, hL_lin_surj⟩
  have hL_bij : Function.Bijective L := by
    refine ⟨fun u₁ u₂ huv ↦ ?_, hL_surj⟩
    have h0 : L.linear (u₁ -ᵥ u₂) = L.linear 0 := by
      rw [AffineMap.linear_apply_vsub, huv, vsub_self, map_zero]
    exact vsub_eq_zero_iff_eq.mp (hL_lin_bij.1 h0)
  refine ⟨z, fun i ↦ ?_, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · have hHi : H i = ι (Q₀ i) := by simp [hHeq, Polygon.map_apply]
    rw [hHi, ← hL_apply]
    exact hι_z (Q₀ i)
  · have hy' : y ∈ (Q₀.map L).hull ℝ := by simpa [Q, hQ_eq] using hy
    rw [Q₀.hull_map L] at hy'
    rcases hy' with ⟨u, hu, rfl⟩
    have hmem : ι u ∈ H.hull ℝ := by
      rw [hHeq, Q₀.hull_map ι.toAffineMap]
      exact mem_image_of_mem _ hu
    have hrec := liftPlane2_orthoProj2 he₁ he₂ hN h12 h1N h2N (ι u)
    rw [← hL_apply, orthoProjVec_def] at hrec
    have heq_u : liftPlane2 e₁ e₂ (L u) + z (L u) • N = ι u := by
      rw [hι_z u, hrec]
      abel
    rwa [heq_u]
  · rw [IsConvexPlanarPolygon.intrinsicInterior_hull_eq hHeq hQ₀]
    let eL : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      AffineEquiv.ofBijective hL_bij
    have heL_apply : ∀ x, L (eL.symm x) = x := fun x ↦ eL.apply_symm_apply x
    have hL_cont : Continuous L := L.continuous_of_finiteDimensional
    have hint_sub : interior (L '' Q₀.hull ℝ) ⊆ L '' interior (Q₀.hull ℝ) := by
      intro x hx
      have hx_pre : eL.symm x ∈ interior (Q₀.hull ℝ) := by
        have hopen : IsOpen (L ⁻¹' interior (L '' Q₀.hull ℝ)) := isOpen_interior.preimage hL_cont
        have hsub : L ⁻¹' interior (L '' Q₀.hull ℝ) ⊆ Q₀.hull ℝ := by
          intro u hu
          exact hL_bij.1.mem_set_image.mp (interior_subset hu)
        refine (hopen.subset_interior_iff.mpr hsub) ?_
        change L (eL.symm x) ∈ interior (L '' Q₀.hull ℝ)
        rwa [heL_apply]
      exact ⟨eL.symm x, hx_pre, heL_apply x⟩
    have hy' : y ∈ interior ((Q₀.map L).hull ℝ) := by simpa [Q, hQ_eq] using hy
    rw [Q₀.hull_map L] at hy'
    rcases hint_sub hy' with ⟨u, hu, rfl⟩
    have hrec := liftPlane2_orthoProj2 he₁ he₂ hN h12 h1N h2N (ι u)
    rw [← hL_apply, orthoProjVec_def] at hrec
    have heq_u : liftPlane2 e₁ e₂ (L u) + z (L u) • N = ι u := by
      rw [hι_z u, hrec]
      abel
    rw [heq_u]
    exact mem_image_of_mem _ hu

/-- If an affine map `δ : ℝ² →ᵃ[ℝ] ℝ` vanishes at `A` and `B` (`B ≠ A`), then `δ x` has the
same sign as `stdPlaneOrientation.areaForm (B - A) (x - A)` determined by any witness `W` with
`0 < stdPlaneOrientation.areaForm (B - A) (W - A)`. -/
private lemma affine_sign_on_halfPlane {δ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ}
    {A B W x : EuclideanSpace ℝ (Fin 2)} (hAB : B ≠ A)
    (hδA : δ A = 0) (hδB : δ B = 0)
    (hW_area : 0 < stdPlaneOrientation.areaForm (B - A) (W - A))
    (hx_area : 0 < stdPlaneOrientation.areaForm (B - A) (x - A))
    (hδW : 0 ≤ δ W) :
    0 ≤ δ x := by
  let u := B - A
  have hu : u ≠ 0 := sub_ne_zero.mpr hAB
  have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu
  let u₁ := (‖u‖)⁻¹ • u
  have hu₁ : ‖u₁‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hun), inv_mul_cancel₀ hun.ne']
  have hlin_u : δ.linear u = 0 := by
    have h1 : δ.linear (B -ᵥ A) = δ B -ᵥ δ A := AffineMap.linear_apply_vsub δ B A
    rw [vsub_eq_sub, vsub_eq_sub, hδB, hδA, sub_zero] at h1
    exact h1
  have heval : ∀ P : EuclideanSpace ℝ (Fin 2),
      δ P = (⟪rot2 u₁, P - A⟫) * δ.linear (rot2 u₁) := by
    intro P
    have hP : δ P = δ.linear (P - A) := by
      have h1 : δ.linear (P -ᵥ A) = δ P -ᵥ δ A := AffineMap.linear_apply_vsub δ P A
      rw [vsub_eq_sub, vsub_eq_sub, hδA, sub_zero] at h1
      exact h1.symm
    rw [hP]
    conv_lhs => rhs; rw [decomp_rot2 hu₁ (P - A)]
    rw [map_add, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      hlin_u, mul_zero, mul_zero, zero_add]
  have harea_eq : ∀ P : EuclideanSpace ℝ (Fin 2),
      stdPlaneOrientation.areaForm u (P - A) = ‖u‖ * ⟪rot2 u₁, P - A⟫ := by
    intro P
    have hu_eq : u = ‖u‖ • u₁ := by
      dsimp [u₁]; rw [smul_smul, mul_inv_cancel₀ hun.ne', one_smul]
    conv_lhs => rw [hu_eq]
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, areaForm_eq_inner_rot2]
  have hW_pos : 0 < ⟪rot2 u₁, W - A⟫ := by
    have h1 : 0 < ‖u‖ * ⟪rot2 u₁, W - A⟫ := by
      rw [← harea_eq W]
      exact hW_area
    exact pos_of_mul_pos_right h1 hun.le
  have hx_pos : 0 < ⟪rot2 u₁, x - A⟫ := by
    have h1 : 0 < ‖u‖ * ⟪rot2 u₁, x - A⟫ := by
      rw [← harea_eq x]
      exact hx_area
    exact pos_of_mul_pos_right h1 hun.le
  have hc_nn : 0 ≤ δ.linear (rot2 u₁) := by
    rw [heval W] at hδW
    exact nonneg_of_mul_nonneg_right hδW hW_pos
  rw [heval x]
  exact mul_nonneg hx_pos.le hc_nn

private lemma inscribed_angle_at_zero_ge {c' α' : ℝ}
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

private lemma planar_wedge_diag_angle_bounds {c' α' φ : ℝ}
    (hc' : 1 ≤ c') (hα'0 : 0 < α') (hα'pi : α' < Real.pi / 2)
    (hφ0 : 0 < φ)
    (hφ_inscr : φ < inscribedAngleLowerBound c' α' / 3)
    {e₁ e₂ : EuclideanSpace ℝ (Fin 3)}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h12 : ⟪e₁, e₂⟫ = 0)
    {Q₁ : Polygon (EuclideanSpace ℝ (Fin 2)) 6}
    (hproj₁ : IsFatHexagon c' α' (Q₁.map (liftPlane2Affine he₁ he₂ h12).toAffineMap))
    (hpos₁ : Q₁.IsStrictlyPosConvex stdPlaneOrientation)
    (hodd₁ : ∀ i ∈ ({1, 3, 5} : Finset (Fin 6)),
      α' ≤ polygonInteriorAngle (Q₁.map (liftPlane2Affine he₁ he₂ h12).toAffineMap) i ∧
      polygonInteriorAngle (Q₁.map (liftPlane2Affine he₁ he₂ h12).toAffineMap) i ≤ Real.pi - α') :
    2 * φ ≤ InnerProductGeometry.angle (Q₁ 2 - Q₁ 0) (Q₁ 4 - Q₁ 0) ∧
    InnerProductGeometry.angle (Q₁ 2 - Q₁ 0) (Q₁ 4 - Q₁ 0) ≤ Real.pi - 2 * φ := by
  obtain ⟨hQ₁_0, h2, h4⟩ :=
    inscribed_angle_at_zero_ge hc' hα'0 hα'pi he₁ he₂ h12 hproj₁ hpos₁ hodd₁
  have hQ₁_sum_pi :
      EuclideanGeometry.angle (Q₁ 2) (Q₁ 0) (Q₁ 4) +
      EuclideanGeometry.angle (Q₁ 0) (Q₁ 4) (Q₁ 2) +
      EuclideanGeometry.angle (Q₁ 4) (Q₁ 2) (Q₁ 0) = Real.pi :=
    EuclideanGeometry.angle_add_angle_add_angle_eq_pi (Q₁ 4) (hpos₁.injective.ne (by decide))
  rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub] at hQ₁_0 hQ₁_sum_pi
  have h_3phi : 3 * φ ≤ inscribedAngleLowerBound c' α' := by linarith only [hφ_inscr]
  exact ⟨by linarith only [hQ₁_0, h_3phi, hφ0],
    by linarith only [hQ₁_sum_pi, h2, h4, h_3phi, hφ0]⟩

private lemma planar_wedge_cross_area_and_cones {c' α' φ : ℝ}
    (hc' : 1 ≤ c') (hα'0 : 0 < α') (hα'pi : α' < Real.pi / 2)
    (hφ0 : 0 < φ)
    (hφ_corner : φ < planarCornerAngleLowerBound c' α' / 2)
    (hφ_inscr : φ < inscribedAngleLowerBound c' α' / 3)
    {e₁ e₂ : EuclideanSpace ℝ (Fin 3)}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h12 : ⟪e₁, e₂⟫ = 0)
    {Q₁ Q₂ : Polygon (EuclideanSpace ℝ (Fin 2)) 6}
    (hproj₁ : IsFatHexagon c' α' (Q₁.map (liftPlane2Affine he₁ he₂ h12).toAffineMap))
    (hpos₁ : Q₁.IsStrictlyPosConvex stdPlaneOrientation)
    (hpos₂ : Q₂.IsStrictlyPosConvex stdPlaneOrientation)
    (hodd₁ : ∀ i ∈ ({1, 3, 5} : Finset (Fin 6)),
      α' ≤ polygonInteriorAngle (Q₁.map (liftPlane2Affine he₁ he₂ h12).toAffineMap) i ∧
      polygonInteriorAngle (Q₁.map (liftPlane2Affine he₁ he₂ h12).toAffineMap) i ≤ Real.pi - α')
    (hslope02 : InnerProductGeometry.angle (Q₁ 2 - Q₁ 0) (Q₂ 2 - Q₂ 0) ≤ φ)
    (hQA_eq : Q₂ 0 = Q₁ 0) :
    0 < stdPlaneOrientation.areaForm (Q₂ 2 - Q₁ 0) (Q₁ 4 - Q₁ 0) ∧
    0 < stdPlaneOrientation.areaForm (Q₁ 1 - Q₁ 0) (Q₂ 2 - Q₁ 0) ∧
    0 < stdPlaneOrientation.areaForm (Q₂ 2 - Q₁ 0) (Q₁ 5 - Q₁ 0) := by
  have hφ_pi4 : φ < Real.pi / 4 := by
    linarith only [hφ_corner, planarCornerAngleLowerBound_lt_pi_div_two c' α']
  have hQ₁_ang_bounds :=
    planar_wedge_diag_angle_bounds hc' hα'0 hα'pi hφ0 hφ_inscr he₁ he₂ h12 hproj₁ hpos₁ hodd₁
  have hlen_iso : ∀ i : Fin 6,
      (Q₁.map (liftPlane2Affine he₁ he₂ h12).toAffineMap).edgeLength i = Q₁.edgeLength i := by
    intro i
    rw [Polygon.edgeLength_def, Polygon.edgeLength_def, Polygon.map_apply, Polygon.map_apply]
    exact (liftPlane2Affine he₁ he₂ h12).dist_map _ _
  have hang_iso : ∀ i : Fin 6,
      polygonInteriorAngle (Q₁.map (liftPlane2Affine he₁ he₂ h12).toAffineMap) i =
        EuclideanGeometry.angle (Q₁ ((finRotate 6).symm i)) (Q₁ i) (Q₁ (finRotate 6 i)) :=
    fun i ↦ polygonInteriorAngle_map_affineIsometry (liftPlane2Affine he₁ he₂ h12) Q₁ i
  have hrat₁ : ∀ i j : Fin 6, 1 / c' ≤ Q₁.edgeLength i / Q₁.edgeLength j ∧
      Q₁.edgeLength i / Q₁.edgeLength j ≤ c' := fun i j ↦ by
    have h := hproj₁.2.1 i j
    rwa [hlen_iso, hlen_iso] at h
  have hang₁ : ∀ i ∈ ({1, 3, 5} : Finset (Fin 6)),
      α' ≤ EuclideanGeometry.angle (Q₁ ((finRotate 6).symm i)) (Q₁ i) (Q₁ (finRotate 6 i)) ∧
        EuclideanGeometry.angle (Q₁ ((finRotate 6).symm i)) (Q₁ i) (Q₁ (finRotate 6 i)) ≤
          Real.pi - α' := fun i hi ↦ by
    have h := hodd₁ i hi
    rwa [hang_iso] at h
  obtain ⟨hQ₁_c1, _, _⟩ := corner_and_inscribed_angles_at_zero hc' hα'0 hα'pi hpos₁ hrat₁ hang₁
  have hQ₂_2_ne : Q₂ 2 - Q₁ 0 ≠ 0 :=
    sub_ne_zero.mpr (by rw [← hQA_eq]; exact hpos₂.injective.ne (by decide))
  have ha_Q₁_24 : 0 < stdPlaneOrientation.areaForm (Q₁ 2 - Q₁ 0) (Q₁ 4 - Q₁ 0) :=
    hpos₁.areaForm_vsub_zero_pos (by decide) (by decide)
  have ha_Q₁_12 : 0 < stdPlaneOrientation.areaForm (Q₁ 1 - Q₁ 0) (Q₁ 2 - Q₁ 0) :=
    hpos₁.areaForm_vsub_zero_pos (by decide) (by decide)
  have ha_Q₁_25 : 0 < stdPlaneOrientation.areaForm (Q₁ 2 - Q₁ 0) (Q₁ 5 - Q₁ 0) :=
    hpos₁.areaForm_vsub_zero_pos (by decide) (by decide)
  have ha_Q₁_15 : 0 < stdPlaneOrientation.areaForm (Q₁ 1 - Q₁ 0) (Q₁ 5 - Q₁ 0) :=
    hpos₁.areaForm_vsub_zero_pos (by decide) (by decide)
  have hQ₁_15_le_pi : InnerProductGeometry.angle (Q₁ 1 - Q₁ 0) (Q₁ 5 - Q₁ 0) ≤ Real.pi :=
    InnerProductGeometry.angle_le_pi _ _
  have hQ₁_15_split :
      InnerProductGeometry.angle (Q₁ 1 - Q₁ 0) (Q₁ 2 - Q₁ 0) +
      InnerProductGeometry.angle (Q₁ 2 - Q₁ 0) (Q₁ 5 - Q₁ 0) =
      InnerProductGeometry.angle (Q₁ 1 - Q₁ 0) (Q₁ 5 - Q₁ 0) :=
    angle_add_of_areaForm_pos ha_Q₁_12 ha_Q₁_25 ha_Q₁_15
  have hQ₁_c1' : 2 * φ ≤ InnerProductGeometry.angle (Q₁ 1 - Q₁ 0) (Q₁ 2 - Q₁ 0) := by
    rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub] at hQ₁_c1
    linarith only [hφ_corner, hQ₁_c1]
  have hQ₁_25_nn : 0 ≤ InnerProductGeometry.angle (Q₁ 2 - Q₁ 0) (Q₁ 5 - Q₁ 0) :=
    InnerProductGeometry.angle_nonneg _ _
  have hslope02' : InnerProductGeometry.angle (Q₁ 2 - Q₁ 0) (Q₂ 2 - Q₁ 0) ≤ φ := by
    conv_lhs => rhs; rw [← hQA_eq]
    exact hslope02
  have ha_Q₂2_Q₁4 : 0 < stdPlaneOrientation.areaForm (Q₂ 2 - Q₁ 0) (Q₁ 4 - Q₁ 0) := by
    have hneg_area : 0 < stdPlaneOrientation.areaForm (-(Q₁ 4 - Q₁ 0)) (Q₁ 2 - Q₁ 0) := by
      rw [map_neg, LinearMap.neg_apply, stdPlaneOrientation.areaForm_swap, neg_neg]
      exact ha_Q₁_24
    have hang_neg : InnerProductGeometry.angle (-(Q₁ 4 - Q₁ 0)) (Q₁ 2 - Q₁ 0) =
        Real.pi - InnerProductGeometry.angle (Q₁ 2 - Q₁ 0) (Q₁ 4 - Q₁ 0) := by
      rw [InnerProductGeometry.angle_neg_left, InnerProductGeometry.angle_comm]
    have hres := areaForm_pos_of_angle_close (u := -(Q₁ 4 - Q₁ 0)) (w := Q₁ 2 - Q₁ 0)
      (v := Q₂ 2 - Q₁ 0) hφ0 hφ_pi4 hneg_area
      (by rw [hang_neg]; linarith only [hQ₁_ang_bounds.2])
      (by rw [hang_neg]; linarith only [hQ₁_ang_bounds.1]) hQ₂_2_ne hslope02'
    rw [map_neg, LinearMap.neg_apply, stdPlaneOrientation.areaForm_swap, neg_neg] at hres
    exact hres
  have ha_Q₁_45 : 0 < stdPlaneOrientation.areaForm (Q₁ 4 - Q₁ 0) (Q₁ 5 - Q₁ 0) :=
    hpos₁.areaForm_vsub_zero_pos (by decide) (by decide)
  have hQ₁_25_split :
      InnerProductGeometry.angle (Q₁ 2 - Q₁ 0) (Q₁ 4 - Q₁ 0) +
      InnerProductGeometry.angle (Q₁ 4 - Q₁ 0) (Q₁ 5 - Q₁ 0) =
      InnerProductGeometry.angle (Q₁ 2 - Q₁ 0) (Q₁ 5 - Q₁ 0) :=
    angle_add_of_areaForm_pos ha_Q₁_24 ha_Q₁_45 ha_Q₁_25
  have hQ₁_45_nn : 0 ≤ InnerProductGeometry.angle (Q₁ 4 - Q₁ 0) (Q₁ 5 - Q₁ 0) :=
    InnerProductGeometry.angle_nonneg _ _
  have hQ₁_25_ge : 2 * φ ≤ InnerProductGeometry.angle (Q₁ 2 - Q₁ 0) (Q₁ 5 - Q₁ 0) := by
    rw [← hQ₁_25_split]; linarith only [hQ₁_ang_bounds.1, hQ₁_45_nn]
  refine ⟨ha_Q₂2_Q₁4,
    areaForm_pos_of_angle_close (u := Q₁ 1 - Q₁ 0) (w := Q₁ 2 - Q₁ 0) (v := Q₂ 2 - Q₁ 0)
      hφ0 hφ_pi4 ha_Q₁_12 hQ₁_c1'
      (by rw [← hQ₁_15_split] at hQ₁_15_le_pi; linarith only [hQ₁_15_le_pi, hQ₁_25_ge])
      hQ₂_2_ne hslope02',
    areaForm_pos_of_angle_close_left (u := Q₁ 2 - Q₁ 0) (w := Q₁ 5 - Q₁ 0) (v := Q₂ 2 - Q₁ 0)
      hφ0 hφ_pi4 ha_Q₁_25 hQ₁_25_ge
      (by rw [← hQ₁_15_split] at hQ₁_15_le_pi; linarith only [hQ₁_15_le_pi, hQ₁_c1'])
      hQ₂_2_ne hslope02'⟩

private lemma planar_wedge_cone_bounds {c' α' φ : ℝ}
    (hc' : 1 ≤ c') (hα'0 : 0 < α') (hα'pi : α' < Real.pi / 2)
    (hφ0 : 0 < φ)
    (hφ_corner : φ < planarCornerAngleLowerBound c' α' / 2)
    {e₁ e₂ : EuclideanSpace ℝ (Fin 3)}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h12 : ⟪e₁, e₂⟫ = 0)
    {Q₁ Q₂ : Polygon (EuclideanSpace ℝ (Fin 2)) 6}
    (hproj₂ : IsFatHexagon c' α' (Q₂.map (liftPlane2Affine he₁ he₂ h12).toAffineMap))
    (hpos₁ : Q₁.IsStrictlyPosConvex stdPlaneOrientation)
    (hpos₂ : Q₂.IsStrictlyPosConvex stdPlaneOrientation)
    (hodd₂ : ∀ i ∈ ({1, 3, 5} : Finset (Fin 6)),
      α' ≤ polygonInteriorAngle (Q₂.map (liftPlane2Affine he₁ he₂ h12).toAffineMap) i ∧
      polygonInteriorAngle (Q₂.map (liftPlane2Affine he₁ he₂ h12).toAffineMap) i ≤ Real.pi - α')
    (hslope02 : InnerProductGeometry.angle (Q₁ 2 - Q₁ 0) (Q₂ 2 - Q₂ 0) ≤ φ)
    (hslope04 : InnerProductGeometry.angle (Q₁ 0 - Q₁ 4) (Q₂ 0 - Q₂ 4) ≤ φ)
    (hQA_eq : Q₂ 0 = Q₁ 0) :
    0 < stdPlaneOrientation.areaForm (Q₂ 1 - Q₁ 0) (Q₁ 2 - Q₁ 0) ∧
    0 < stdPlaneOrientation.areaForm (Q₁ 2 - Q₁ 0) (Q₂ 5 - Q₁ 0) ∧
    0 < stdPlaneOrientation.areaForm (Q₂ 1 - Q₁ 0) (Q₁ 4 - Q₁ 0) ∧
    0 < stdPlaneOrientation.areaForm (Q₁ 4 - Q₁ 0) (Q₂ 5 - Q₁ 0) := by
  have hφ_pi4 : φ < Real.pi / 4 := by
    linarith only [hφ_corner, planarCornerAngleLowerBound_lt_pi_div_two c' α']
  have hlen_iso : ∀ i : Fin 6,
      (Q₂.map (liftPlane2Affine he₁ he₂ h12).toAffineMap).edgeLength i = Q₂.edgeLength i := by
    intro i
    rw [Polygon.edgeLength_def, Polygon.edgeLength_def, Polygon.map_apply, Polygon.map_apply]
    exact (liftPlane2Affine he₁ he₂ h12).dist_map _ _
  have hang_iso : ∀ i : Fin 6,
      polygonInteriorAngle (Q₂.map (liftPlane2Affine he₁ he₂ h12).toAffineMap) i =
        EuclideanGeometry.angle (Q₂ ((finRotate 6).symm i)) (Q₂ i) (Q₂ (finRotate 6 i)) :=
    fun i ↦ polygonInteriorAngle_map_affineIsometry (liftPlane2Affine he₁ he₂ h12) Q₂ i
  have hrat₂ : ∀ i j : Fin 6, 1 / c' ≤ Q₂.edgeLength i / Q₂.edgeLength j ∧
      Q₂.edgeLength i / Q₂.edgeLength j ≤ c' := fun i j ↦ by
    have h := hproj₂.2.1 i j
    rwa [hlen_iso, hlen_iso] at h
  have hang₂ : ∀ i ∈ ({1, 3, 5} : Finset (Fin 6)),
      α' ≤ EuclideanGeometry.angle (Q₂ ((finRotate 6).symm i)) (Q₂ i) (Q₂ (finRotate 6 i)) ∧
        EuclideanGeometry.angle (Q₂ ((finRotate 6).symm i)) (Q₂ i) (Q₂ (finRotate 6 i)) ≤
          Real.pi - α' := fun i hi ↦ by
    have h := hodd₂ i hi
    rwa [hang_iso] at h
  obtain ⟨hQ₂_c1, hQ₂_c5, _⟩ :=
    corner_and_inscribed_angles_at_zero hc' hα'0 hα'pi hpos₂ hrat₂ hang₂
  have hQ₁_2_ne : Q₁ 2 - Q₁ 0 ≠ 0 := sub_ne_zero.mpr (hpos₁.injective.ne (by decide))
  have hQ₁_4_ne : Q₁ 4 - Q₁ 0 ≠ 0 := sub_ne_zero.mpr (hpos₁.injective.ne (by decide))
  have ha_Q₂_12 : 0 < stdPlaneOrientation.areaForm (Q₂ 1 - Q₁ 0) (Q₂ 2 - Q₁ 0) := by
    rw [← hQA_eq]; exact hpos₂.areaForm_vsub_zero_pos (by decide) (by decide)
  have ha_Q₂_24 : 0 < stdPlaneOrientation.areaForm (Q₂ 2 - Q₁ 0) (Q₂ 4 - Q₁ 0) := by
    rw [← hQA_eq]; exact hpos₂.areaForm_vsub_zero_pos (by decide) (by decide)
  have ha_Q₂_45 : 0 < stdPlaneOrientation.areaForm (Q₂ 4 - Q₁ 0) (Q₂ 5 - Q₁ 0) := by
    rw [← hQA_eq]; exact hpos₂.areaForm_vsub_zero_pos (by decide) (by decide)
  have ha_Q₂_14 : 0 < stdPlaneOrientation.areaForm (Q₂ 1 - Q₁ 0) (Q₂ 4 - Q₁ 0) := by
    rw [← hQA_eq]; exact hpos₂.areaForm_vsub_zero_pos (by decide) (by decide)
  have ha_Q₂_25 : 0 < stdPlaneOrientation.areaForm (Q₂ 2 - Q₁ 0) (Q₂ 5 - Q₁ 0) := by
    rw [← hQA_eq]; exact hpos₂.areaForm_vsub_zero_pos (by decide) (by decide)
  have ha_Q₂_15 : 0 < stdPlaneOrientation.areaForm (Q₂ 1 - Q₁ 0) (Q₂ 5 - Q₁ 0) := by
    rw [← hQA_eq]; exact hpos₂.areaForm_vsub_zero_pos (by decide) (by decide)
  have hQ₂_15_le_pi : InnerProductGeometry.angle (Q₂ 1 - Q₁ 0) (Q₂ 5 - Q₁ 0) ≤ Real.pi :=
    InnerProductGeometry.angle_le_pi _ _
  have hQ₂_ang_split :
      InnerProductGeometry.angle (Q₂ 1 - Q₁ 0) (Q₂ 2 - Q₁ 0) +
      InnerProductGeometry.angle (Q₂ 2 - Q₁ 0) (Q₂ 4 - Q₁ 0) +
      InnerProductGeometry.angle (Q₂ 4 - Q₁ 0) (Q₂ 5 - Q₁ 0) =
      InnerProductGeometry.angle (Q₂ 1 - Q₁ 0) (Q₂ 5 - Q₁ 0) := by
    have h1 := angle_add_of_areaForm_pos ha_Q₂_12 ha_Q₂_24 ha_Q₂_14
    have h2 := angle_add_of_areaForm_pos ha_Q₂_14 ha_Q₂_45 ha_Q₂_15
    linarith only [h1, h2]
  have hQ₂_25_split :
      InnerProductGeometry.angle (Q₂ 2 - Q₁ 0) (Q₂ 4 - Q₁ 0) +
      InnerProductGeometry.angle (Q₂ 4 - Q₁ 0) (Q₂ 5 - Q₁ 0) =
      InnerProductGeometry.angle (Q₂ 2 - Q₁ 0) (Q₂ 5 - Q₁ 0) :=
    angle_add_of_areaForm_pos ha_Q₂_24 ha_Q₂_45 ha_Q₂_25
  have hQ₂_14_split :
      InnerProductGeometry.angle (Q₂ 1 - Q₁ 0) (Q₂ 2 - Q₁ 0) +
      InnerProductGeometry.angle (Q₂ 2 - Q₁ 0) (Q₂ 4 - Q₁ 0) =
      InnerProductGeometry.angle (Q₂ 1 - Q₁ 0) (Q₂ 4 - Q₁ 0) :=
    angle_add_of_areaForm_pos ha_Q₂_12 ha_Q₂_24 ha_Q₂_14
  have hQ₂_c1' : 2 * φ ≤ InnerProductGeometry.angle (Q₂ 1 - Q₁ 0) (Q₂ 2 - Q₁ 0) := by
    rw [← hQA_eq]
    rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub] at hQ₂_c1
    linarith only [hφ_corner, hQ₂_c1]
  have hQ₂_c5' : 2 * φ ≤ InnerProductGeometry.angle (Q₂ 4 - Q₁ 0) (Q₂ 5 - Q₁ 0) := by
    rw [← hQA_eq, InnerProductGeometry.angle_comm]
    rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub] at hQ₂_c5
    linarith only [hφ_corner, hQ₂_c5]
  have hQ₂_24_nn : 0 ≤ InnerProductGeometry.angle (Q₂ 2 - Q₁ 0) (Q₂ 4 - Q₁ 0) :=
    InnerProductGeometry.angle_nonneg _ _
  have hslope02' : InnerProductGeometry.angle (Q₁ 2 - Q₁ 0) (Q₂ 2 - Q₁ 0) ≤ φ := by
    conv_lhs => rhs; rw [← hQA_eq]
    exact hslope02
  have hslope04' : InnerProductGeometry.angle (Q₂ 4 - Q₁ 0) (Q₁ 4 - Q₁ 0) ≤ φ := by
    have hneg : InnerProductGeometry.angle (Q₁ 0 - Q₁ 4) (Q₂ 0 - Q₂ 4) =
        InnerProductGeometry.angle (Q₂ 4 - Q₁ 0) (Q₁ 4 - Q₁ 0) := by
      have h1 : Q₁ 0 - Q₁ 4 = -(Q₁ 4 - Q₁ 0) := by abel
      have h2 : Q₂ 0 - Q₂ 4 = -(Q₂ 4 - Q₁ 0) := by rw [hQA_eq]; abel
      rw [h1, h2, InnerProductGeometry.angle_neg_neg, InnerProductGeometry.angle_comm]
    rwa [← hneg]
  refine ⟨
    areaForm_pos_of_angle_close (u := Q₂ 1 - Q₁ 0) (w := Q₂ 2 - Q₁ 0) (v := Q₁ 2 - Q₁ 0)
      hφ0 hφ_pi4 ha_Q₂_12 hQ₂_c1'
      (by rw [← hQ₂_ang_split] at hQ₂_15_le_pi
          linarith only [hQ₂_15_le_pi, hQ₂_24_nn, hQ₂_c5', hφ0])
      hQ₁_2_ne (by rwa [InnerProductGeometry.angle_comm]),
    areaForm_pos_of_angle_close_left (u := Q₂ 2 - Q₁ 0) (w := Q₂ 5 - Q₁ 0) (v := Q₁ 2 - Q₁ 0)
      hφ0 hφ_pi4 ha_Q₂_25
      (by rw [← hQ₂_25_split]; linarith only [hQ₂_24_nn, hQ₂_c5'])
      (by rw [← hQ₂_25_split]; rw [← hQ₂_ang_split] at hQ₂_15_le_pi
          linarith only [hQ₂_15_le_pi, hQ₂_c1', hφ0])
      hQ₁_2_ne (by rwa [InnerProductGeometry.angle_comm]),
    areaForm_pos_of_angle_close (u := Q₂ 1 - Q₁ 0) (w := Q₂ 4 - Q₁ 0) (v := Q₁ 4 - Q₁ 0)
      hφ0 hφ_pi4 ha_Q₂_14
      (by rw [← hQ₂_14_split]; linarith only [hQ₂_c1', hQ₂_24_nn])
      (by rw [← hQ₂_14_split]; rw [← hQ₂_ang_split] at hQ₂_15_le_pi
          linarith only [hQ₂_15_le_pi, hQ₂_c5', hφ0])
      hQ₁_4_ne hslope04',
    areaForm_pos_of_angle_close_left (u := Q₂ 4 - Q₁ 0) (w := Q₂ 5 - Q₁ 0) (v := Q₁ 4 - Q₁ 0)
      hφ0 hφ_pi4 ha_Q₂_45 hQ₂_c5'
      (by rw [← hQ₂_ang_split] at hQ₂_15_le_pi
          linarith only [hQ₂_15_le_pi, hQ₂_c1', hQ₂_24_nn, hφ0])
      hQ₁_4_ne hslope04'⟩

/-- Core two-hexagon overlap + IVT unprojection step when `Q₁` and `Q₂` share `A = Q₁ 0 = Q₂ 0`,
agree on edge directions within `φ`, and lie on the same side of the rainbow triangle plane
(`z_T (Q₁ 2) ≤ ⟪N, H₁ 2⟫` and `z_T (Q₂ 4) ≤ ⟪N, H₂ 4⟫`). -/
theorem intersectBadly_of_same_zero_and_side {c α c' α' φ : ℝ}
    (hc' : 1 ≤ c') (hα'0 : 0 < α') (hα'pi : α' < Real.pi / 2)
    (hφ0 : 0 < φ)
    (hφ_corner : φ < planarCornerAngleLowerBound c' α' / 2)
    (hφ_inscr : φ < inscribedAngleLowerBound c' α' / 3)
    {e₁ e₂ N : EuclideanSpace ℝ (Fin 3)}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (hN : ‖N‖ = 1)
    (h12 : ⟪e₁, e₂⟫ = 0) (h1N : ⟪e₁, N⟫ = 0) (h2N : ⟪e₂, N⟫ = 0)
    {H₁ H₂ : Polygon (EuclideanSpace ℝ (Fin 3)) 6}
    (hH₁ : IsFatHexagon c α H₁) (hH₂ : IsFatHexagon c α H₂)
    {Q₁ Q₂ : Polygon (EuclideanSpace ℝ (Fin 2)) 6}
    (hQ₁_eq : Q₁ = H₁.map (orthoProj2Affine e₁ e₂))
    (hQ₂_eq : Q₂ = H₂.map (orthoProj2Affine e₁ e₂))
    (hproj₁ : IsFatHexagon c' α' (Q₁.map (liftPlane2Affine he₁ he₂ h12).toAffineMap))
    (hproj₂ : IsFatHexagon c' α' (Q₂.map (liftPlane2Affine he₁ he₂ h12).toAffineMap))
    (hpos₁ : Q₁.IsStrictlyPosConvex stdPlaneOrientation)
    (hpos₂ : Q₂.IsStrictlyPosConvex stdPlaneOrientation)
    (hodd₁ : ∀ i ∈ ({1, 3, 5} : Finset (Fin 6)),
      α' ≤ polygonInteriorAngle (Q₁.map (liftPlane2Affine he₁ he₂ h12).toAffineMap) i ∧
      polygonInteriorAngle (Q₁.map (liftPlane2Affine he₁ he₂ h12).toAffineMap) i ≤ Real.pi - α')
    (hodd₂ : ∀ i ∈ ({1, 3, 5} : Finset (Fin 6)),
      α' ≤ polygonInteriorAngle (Q₂.map (liftPlane2Affine he₁ he₂ h12).toAffineMap) i ∧
      polygonInteriorAngle (Q₂.map (liftPlane2Affine he₁ he₂ h12).toAffineMap) i ≤ Real.pi - α')
    (hslope02 : InnerProductGeometry.angle (Q₁ 2 - Q₁ 0) (Q₂ 2 - Q₂ 0) ≤ φ)
    (hslope04 : InnerProductGeometry.angle (Q₁ 0 - Q₁ 4) (Q₂ 0 - Q₂ 4) ≤ φ)
    (hA_eq : H₁ 0 = H₂ 0)
    {z_T : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ}
    (hzT_A : z_T (Q₁ 0) = ⟪N, H₁ 0⟫)
    (hzT_E₁ : z_T (Q₁ 4) = ⟪N, H₁ 4⟫)
    (hzT_C₂ : z_T (Q₂ 2) = ⟪N, H₂ 2⟫)
    (hside₁ : z_T (Q₁ 2) ≤ ⟪N, H₁ 2⟫)
    (hside₂ : z_T (Q₂ 4) ≤ ⟪N, H₂ 4⟫) :
    IntersectBadly H₁ H₂ := by
  have hQ₁_vert : ∀ i : Fin 6, Q₁ i = orthoProj2 e₁ e₂ (H₁ i) := fun i ↦ by
    rw [hQ₁_eq, Polygon.map_apply, orthoProj2Affine_apply]
  have hQ₂_vert : ∀ i : Fin 6, Q₂ i = orthoProj2 e₁ e₂ (H₂ i) := fun i ↦ by
    rw [hQ₂_eq, Polygon.map_apply, orthoProj2Affine_apply]
  have hQA_eq : Q₂ 0 = Q₁ 0 := by
    rw [hQ₁_vert 0, hQ₂_vert 0, hA_eq]
  obtain ⟨ha_Q₂2_Q₁4, hcone_C₂_1, hcone_C₂_5⟩ :=
    planar_wedge_cross_area_and_cones hc' hα'0 hα'pi hφ0 hφ_corner hφ_inscr he₁ he₂ h12
      hproj₁ hpos₁ hpos₂ hodd₁ hslope02 hQA_eq
  obtain ⟨_, _, hcone_E₁_1, hcone_E₁_5⟩ :=
    planar_wedge_cone_bounds hc' hα'0 hα'pi hφ0 hφ_corner he₁ he₂ h12
      hproj₂ hpos₁ hpos₂ hodd₂ hslope02 hslope04 hQA_eq
  have ha_Q₁_24 : 0 < stdPlaneOrientation.areaForm (Q₁ 2 - Q₁ 0) (Q₁ 4 - Q₁ 0) :=
    hpos₁.areaForm_vsub_zero_pos (by decide) (by decide)
  have ha_Q₁_14 : 0 < stdPlaneOrientation.areaForm (Q₁ 1 - Q₁ 0) (Q₁ 4 - Q₁ 0) :=
    hpos₁.areaForm_vsub_zero_pos (by decide) (by decide)
  have ha_Q₁_45 : 0 < stdPlaneOrientation.areaForm (Q₁ 4 - Q₁ 0) (Q₁ 5 - Q₁ 0) :=
    hpos₁.areaForm_vsub_zero_pos (by decide) (by decide)
  have ha_Q₂_12 : 0 < stdPlaneOrientation.areaForm (Q₂ 1 - Q₁ 0) (Q₂ 2 - Q₁ 0) := by
    rw [← hQA_eq]; exact hpos₂.areaForm_vsub_zero_pos (by decide) (by decide)
  have ha_Q₂_24 : 0 < stdPlaneOrientation.areaForm (Q₂ 2 - Q₁ 0) (Q₂ 4 - Q₁ 0) := by
    rw [← hQA_eq]; exact hpos₂.areaForm_vsub_zero_pos (by decide) (by decide)
  have ha_Q₂_25 : 0 < stdPlaneOrientation.areaForm (Q₂ 2 - Q₁ 0) (Q₂ 5 - Q₁ 0) := by
    rw [← hQA_eq]; exact hpos₂.areaForm_vsub_zero_pos (by decide) (by decide)
  have hQ₂_2_ne : Q₂ 2 - Q₁ 0 ≠ 0 :=
    sub_ne_zero.mpr (by rw [← hQA_eq]; exact hpos₂.injective.ne (by decide))
  obtain ⟨z₁, hz₁_vert, _, hz₁_int⟩ :=
    exists_affine_plane_lift he₁ he₂ hN h12 h1N h2N hH₁.1 (hQ₁_eq ▸ hpos₁)
  obtain ⟨z₂, hz₂_vert, _, hz₂_int⟩ :=
    exists_affine_plane_lift he₁ he₂ hN h12 h1N h2N hH₂.1 (hQ₂_eq ▸ hpos₂)
  have hδ₁_A : (z₁ - z_T) (Q₁ 0) = 0 := by
    have hz0 : z₁ (Q₁ 0) = ⟪N, H₁ 0⟫ := by rw [hQ₁_vert 0]; exact hz₁_vert 0
    change z₁ (Q₁ 0) - z_T (Q₁ 0) = 0
    linarith only [hz0, hzT_A]
  have hδ₁_E₁ : (z₁ - z_T) (Q₁ 4) = 0 := by
    have hz4 : z₁ (Q₁ 4) = ⟪N, H₁ 4⟫ := by rw [hQ₁_vert 4]; exact hz₁_vert 4
    change z₁ (Q₁ 4) - z_T (Q₁ 4) = 0
    linarith only [hz4, hzT_E₁]
  have hδ₁_C₁ : 0 ≤ (z₁ - z_T) (Q₁ 2) := by
    have hz2 : z₁ (Q₁ 2) = ⟪N, H₁ 2⟫ := by rw [hQ₁_vert 2]; exact hz₁_vert 2
    change 0 ≤ z₁ (Q₁ 2) - z_T (Q₁ 2)
    linarith only [hz2, hside₁]
  have hδ₂_A : (z₂ - z_T) (Q₁ 0) = 0 := by
    rw [← hQA_eq]
    change z₂ (Q₂ 0) - z_T (Q₂ 0) = 0
    rw [hQ₂_vert 0, hz₂_vert 0, ← hA_eq, ← hQ₁_vert 0, hzT_A, sub_self]
  have hδ₂_C₂ : (z₂ - z_T) (Q₂ 2) = 0 := by
    have hz2 : z₂ (Q₂ 2) = ⟪N, H₂ 2⟫ := by rw [hQ₂_vert 2]; exact hz₂_vert 2
    change z₂ (Q₂ 2) - z_T (Q₂ 2) = 0
    linarith only [hz2, hzT_C₂]
  have hδ₂_E₂ : 0 ≤ (z₂ - z_T) (Q₂ 4) := by
    have hz4 : z₂ (Q₂ 4) = ⟪N, H₂ 4⟫ := by rw [hQ₂_vert 4]; exact hz₂_vert 4
    change 0 ≤ z₂ (Q₂ 4) - z_T (Q₂ 4)
    linarith only [hz4, hside₂]
  have hδ₂_E₁ : 0 ≤ (z₂ - z_T) (Q₁ 4) :=
    affine_sign_on_halfPlane (sub_ne_zero.mp hQ₂_2_ne) hδ₂_A hδ₂_C₂ ha_Q₂_24 ha_Q₂2_Q₁4 hδ₂_E₂
  have hδ₁_C₂ : 0 ≤ (z₁ - z_T) (Q₂ 2) := by
    have hW_area : 0 < stdPlaneOrientation.areaForm (Q₁ 0 - Q₁ 4) (Q₁ 2 - Q₁ 4) := by
      have heq : (Q₁ 0 - Q₁ 4) = -(Q₁ 4 - Q₁ 0) := by abel
      have heq2 : (Q₁ 2 - Q₁ 4) = (Q₁ 2 - Q₁ 0) - (Q₁ 4 - Q₁ 0) := by abel
      rw [heq, heq2, map_neg, LinearMap.neg_apply, map_sub,
        stdPlaneOrientation.areaForm_apply_self, sub_zero,
        stdPlaneOrientation.areaForm_swap, neg_neg]
      exact ha_Q₁_24
    have hx_area : 0 < stdPlaneOrientation.areaForm (Q₁ 0 - Q₁ 4) (Q₂ 2 - Q₁ 4) := by
      have heq : (Q₁ 0 - Q₁ 4) = -(Q₁ 4 - Q₁ 0) := by abel
      have heq2 : (Q₂ 2 - Q₁ 4) = (Q₂ 2 - Q₁ 0) - (Q₁ 4 - Q₁ 0) := by abel
      rw [heq, heq2, map_neg, LinearMap.neg_apply, map_sub,
        stdPlaneOrientation.areaForm_apply_self, sub_zero,
        stdPlaneOrientation.areaForm_swap, neg_neg]
      exact ha_Q₂2_Q₁4
    exact affine_sign_on_halfPlane (A := Q₁ 4) (B := Q₁ 0) (W := Q₁ 2) (x := Q₂ 2)
      (hpos₁.injective.ne (by decide)) hδ₁_E₁ hδ₁_A hW_area hx_area hδ₁_C₁
  obtain ⟨s₁, hs₁_pos, hs₁_mem⟩ :=
    ray_mem_interior_hull_of_cone (Q := Q₁) (v := Q₂ 2 - Q₁ 0) hpos₁ hcone_C₂_1 hcone_C₂_5
  obtain ⟨s₂, hs₂_pos, hs₂_mem⟩ :=
    ray_mem_interior_hull_of_cone (Q := Q₂) (v := Q₂ 2 - Q₁ 0) hpos₂
      (by rwa [hQA_eq]) (by rwa [hQA_eq])
  obtain ⟨s₃, hs₃_pos, hs₃_mem⟩ :=
    ray_mem_interior_hull_of_cone (Q := Q₁) (v := Q₁ 4 - Q₁ 0) hpos₁ ha_Q₁_14 ha_Q₁_45
  obtain ⟨s₄, hs₄_pos, hs₄_mem⟩ :=
    ray_mem_interior_hull_of_cone (Q := Q₂) (v := Q₁ 4 - Q₁ 0) hpos₂
      (by rwa [hQA_eq]) (by rwa [hQA_eq])
  set s := min (min s₁ s₂) (min s₃ s₄) / 2
  have hs_pos : 0 < s := half_pos (lt_min (lt_min hs₁_pos hs₂_pos) (lt_min hs₃_pos hs₄_pos))
  have hs_lt_s₁ : s < s₁ :=
    lt_of_lt_of_le (half_lt_self (lt_min (lt_min hs₁_pos hs₂_pos) (lt_min hs₃_pos hs₄_pos)))
      (le_trans (min_le_left _ _) (min_le_left _ _))
  have hs_lt_s₂ : s < s₂ :=
    lt_of_lt_of_le (half_lt_self (lt_min (lt_min hs₁_pos hs₂_pos) (lt_min hs₃_pos hs₄_pos)))
      (le_trans (min_le_left _ _) (min_le_right _ _))
  have hs_lt_s₃ : s < s₃ :=
    lt_of_lt_of_le (half_lt_self (lt_min (lt_min hs₁_pos hs₂_pos) (lt_min hs₃_pos hs₄_pos)))
      (le_trans (min_le_right _ _) (min_le_left _ _))
  have hs_lt_s₄ : s < s₄ :=
    lt_of_lt_of_le (half_lt_self (lt_min (lt_min hs₁_pos hs₂_pos) (lt_min hs₃_pos hs₄_pos)))
      (le_trans (min_le_right _ _) (min_le_right _ _))
  set P_C := Q₁ 0 + s • (Q₂ 2 - Q₁ 0)
  set P_E := Q₁ 0 + s • (Q₁ 4 - Q₁ 0)
  have hPC_int₁ : P_C ∈ interior (Q₁.hull ℝ) := hs₁_mem s ⟨hs_pos, hs_lt_s₁⟩
  have hPC_int₂ : P_C ∈ interior (Q₂.hull ℝ) := by
    have h1 := hs₂_mem s ⟨hs_pos, hs_lt_s₂⟩
    rwa [hQA_eq] at h1
  have hPE_int₁ : P_E ∈ interior (Q₁.hull ℝ) := hs₃_mem s ⟨hs_pos, hs_lt_s₃⟩
  have hPE_int₂ : P_E ∈ interior (Q₂.hull ℝ) := by
    have h1 := hs₄_mem s ⟨hs_pos, hs_lt_s₄⟩
    rwa [hQA_eq] at h1
  have hdiff_A : (z₁ - z₂) (Q₁ 0) = 0 := by
    change z₁ (Q₁ 0) - z₂ (Q₁ 0) = 0
    have h1 : z₁ (Q₁ 0) - z_T (Q₁ 0) = 0 := hδ₁_A
    have h2 : z₂ (Q₁ 0) - z_T (Q₁ 0) = 0 := hδ₂_A
    linarith only [h1, h2]
  have hdiff_PE : (z₁ - z₂) P_E ≤ 0 := by
    have hline : P_E = AffineMap.lineMap (Q₁ 0) (Q₁ 4) s := by
      rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]; dsimp [P_E]; abel
    have hE : (z₁ - z₂) (Q₁ 4) ≤ 0 := by
      change z₁ (Q₁ 4) - z₂ (Q₁ 4) ≤ 0
      have h1 : z₁ (Q₁ 4) - z_T (Q₁ 4) = 0 := hδ₁_E₁
      have h2 : 0 ≤ z₂ (Q₁ 4) - z_T (Q₁ 4) := hδ₂_E₁
      linarith only [h1, h2]
    rw [hline, (z₁ - z₂).apply_lineMap, hdiff_A, AffineMap.lineMap_apply,
      vsub_eq_sub, vadd_eq_add, smul_eq_mul, sub_zero, add_zero]
    exact mul_nonpos_of_nonneg_of_nonpos hs_pos.le hE
  have hdiff_PC : 0 ≤ (z₁ - z₂) P_C := by
    have hline : P_C = AffineMap.lineMap (Q₁ 0) (Q₂ 2) s := by
      rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]; dsimp [P_C]; abel
    have hC : 0 ≤ (z₁ - z₂) (Q₂ 2) := by
      change 0 ≤ z₁ (Q₂ 2) - z₂ (Q₂ 2)
      have h1 : 0 ≤ z₁ (Q₂ 2) - z_T (Q₂ 2) := hδ₁_C₂
      have h2 : z₂ (Q₂ 2) - z_T (Q₂ 2) = 0 := hδ₂_C₂
      linarith only [h1, h2]
    rw [hline, (z₁ - z₂).apply_lineMap, hdiff_A, AffineMap.lineMap_apply,
      vsub_eq_sub, vadd_eq_add, smul_eq_mul, sub_zero, add_zero]
    exact mul_nonneg hs_pos.le hC
  have hg_cont : Continuous (fun t : ℝ ↦ (z₁ - z₂) (AffineMap.lineMap P_E P_C t)) :=
    (z₁ - z₂).continuous_of_finiteDimensional.comp AffineMap.lineMap_continuous
  have hg0 : (z₁ - z₂) (AffineMap.lineMap P_E P_C (0 : ℝ)) ≤ 0 := by
    rw [AffineMap.lineMap_apply_zero]; exact hdiff_PE
  have hg1 : 0 ≤ (z₁ - z₂) (AffineMap.lineMap P_E P_C (1 : ℝ)) := by
    rw [AffineMap.lineMap_apply_one]; exact hdiff_PC
  obtain ⟨t₀, ht₀_mem, ht₀_zero⟩ :=
    intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hg_cont.continuousOn ⟨hg0, hg1⟩
  set P := AffineMap.lineMap P_E P_C t₀
  have hP_z : z₁ P = z₂ P := sub_eq_zero.mp ht₀_zero
  have hP_seg : P ∈ segment ℝ P_E P_C := by
    have hP_comb : (1 - t₀) • P_E + t₀ • P_C = P := by
      dsimp [P]; rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]; module
    exact ⟨1 - t₀, t₀, sub_nonneg.mpr ht₀_mem.2, ht₀_mem.1, sub_add_cancel 1 t₀, hP_comb⟩
  have hP_int₁ : P ∈ interior (Q₁.hull ℝ) :=
    (Q₁.convex_hull ℝ).interior.segment_subset hPE_int₁ hPC_int₁ hP_seg
  have hP_int₂ : P ∈ interior (Q₂.hull ℝ) :=
    (Q₂.convex_hull ℝ).interior.segment_subset hPE_int₂ hPC_int₂ hP_seg
  have hz₁_int' : P ∈ interior ((H₁.map (orthoProj2Affine e₁ e₂)).hull ℝ) := by rwa [← hQ₁_eq]
  have hz₂_int' : P ∈ interior ((H₂.map (orthoProj2Affine e₁ e₂)).hull ℝ) := by rwa [← hQ₂_eq]
  refine ⟨⟨H₁ 0, H₁.apply_mem_vertexSet 0, hA_eq ▸ H₂.apply_mem_vertexSet 0⟩,
    liftPlane2 e₁ e₂ P + z₁ P • N,
    ⟨intrinsicInterior_subset (hz₁_int P hz₁_int'),
      hP_z ▸ intrinsicInterior_subset (hz₂_int P hz₂_int')⟩,
    Or.inl (hz₁_int P hz₁_int')⟩

end Papers.arxiv_1705_01272
