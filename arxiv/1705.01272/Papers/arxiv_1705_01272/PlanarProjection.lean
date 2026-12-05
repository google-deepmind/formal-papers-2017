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

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_1705_01272.SphericalLink

import PaperLib.Geometry.Polygon.SignedArea
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-!
# Orthogonal Projection Preserving `(c, α)`-Fatness

This module formalizes the dimension-reduction step at the beginning of Section 3 of József
Solymosi and Ching Wong, *Intersecting hexagons in 3-space* (`arXiv:1705.01272v3`,
`Hexagons.tex`, lines 204–205):

1. When a `(c, α)`-fat hexagon `H` in `ℝ³` is orthogonally projected onto a plane making dihedral
   angle at most `θ < π / 2` with the plane of `H` (with `θ` sufficiently small that
   `(cos α + sin² θ) / cos² θ < 1`, i.e. `2 * sin² θ < 1 - cos α`), the projected hexagon is
   `(c', α')`-fat where `c' = c / cos θ` and `α' = arccos ((cos α + sin² θ) / cos² θ)`.
2. By compactness of the unit sphere `S² ⊆ ℝ³` (covering `S²` by finitely many spherical caps
   whose count `M` depends only on `α`) and avoiding the finitely many hyperplanes orthogonal to
   pairwise differences of points in `S`, there exists an orthonormal frame `(e₁, e₂, N)` such
   that the orthogonal projection `x ↦ (⟪e₁, x⟫, ⟪e₂, x⟫)` is injective on `S` and preserves
   `(c', α')`-fatness (with positive planar orientation) on at least `F.card / M` hexagons.

## Main declarations

* `Papers.arxiv_1705_01272.projectedFatRatio`
* `Papers.arxiv_1705_01272.projectedFatAngle`
* `Papers.arxiv_1705_01272.orthoProjVec`, `Papers.arxiv_1705_01272.orthoProj2`,
  `Papers.arxiv_1705_01272.liftPlane2`
* `Papers.arxiv_1705_01272.isFatHexagon_orthoProj`
* `Papers.arxiv_1705_01272.exists_good_planar_projection`

## Source correspondence

* Section 3 (`Hexagons.tex`, lines 204–205): `projectedFatRatio`, `projectedFatAngle`,
  `isFatHexagon_orthoProj`, `exists_good_planar_projection`.
-/

public section

open Set EuclideanGeometry
open scoped RealInnerProductSpace EuclideanGeometry

namespace Papers.arxiv_1705_01272

/-- Projected side-length ratio bound `c' = c / cos θ`. -/
noncomputable def projectedFatRatio (c θ : ℝ) : ℝ :=
  c / Real.cos θ

/-- Projected interior-angle bound `α' = arccos ((cos α + sin² θ) / cos² θ)`. -/
noncomputable def projectedFatAngle (α θ : ℝ) : ℝ :=
  Real.arccos ((Real.cos α + Real.sin θ ^ 2) / Real.cos θ ^ 2)

/-- Orthogonal projection of `x ∈ ℝ³` onto the plane `N⊥`. -/
noncomputable def orthoProjVec (N x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  x - ⟪N, x⟫ • N

theorem orthoProjVec_def (N x : EuclideanSpace ℝ (Fin 3)) :
    orthoProjVec N x = x - ⟪N, x⟫ • N := by
  simp [orthoProjVec]

/-- Planar coordinates `(⟪e₁, x⟫, ⟪e₂, x⟫) ∈ ℝ²` of the orthogonal projection onto
`span {e₁, e₂}`. -/
noncomputable def orthoProj2 (e₁ e₂ x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[⟪e₁, x⟫, ⟪e₂, x⟫]

/-- Linear embedding `u ↦ u₀ • e₁ + u₁ • e₂` from `ℝ²` into `ℝ³`. -/
noncomputable def liftPlane2 (e₁ e₂ : EuclideanSpace ℝ (Fin 3)) (u : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 3) :=
  u 0 • e₁ + u 1 • e₂

private noncomputable def orthoProj2Linear (e₁ e₂ : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun := orthoProj2 e₁ e₂
  map_add' x y := by
    ext i
    fin_cases i <;> simp [orthoProj2, inner_add_right]
  map_smul' r x := by
    ext i
    fin_cases i <;> simp [orthoProj2, real_inner_smul_right]

/-- Affine map `x ↦ (⟪e₁, x⟫, ⟪e₂, x⟫)` from `ℝ³` to `ℝ²`. -/
noncomputable def orthoProj2Affine (e₁ e₂ : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (orthoProj2Linear e₁ e₂).toAffineMap

theorem orthoProj2Affine_apply (e₁ e₂ x : EuclideanSpace ℝ (Fin 3)) :
    orthoProj2Affine e₁ e₂ x = orthoProj2 e₁ e₂ x := by
  rfl

private noncomputable def liftPlane2Linear (e₁ e₂ : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun := liftPlane2 e₁ e₂
  map_add' u v := by
    simp only [liftPlane2, PiLp.add_apply, add_smul]
    abel
  map_smul' r u := by
    simp only [liftPlane2, PiLp.smul_apply, smul_eq_mul, mul_smul, smul_add, RingHom.id_apply]

/-- Isometric affine embedding `u ↦ u₀ • e₁ + u₁ • e₂` for an orthonormal pair `(e₁, e₂)`. -/
noncomputable def liftPlane2Affine {e₁ e₂ : EuclideanSpace ℝ (Fin 3)}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h12 : ⟪e₁, e₂⟫ = 0) :
    EuclideanSpace ℝ (Fin 2) →ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearIsometry.toAffineIsometry
    { toLinearMap := liftPlane2Linear e₁ e₂
      norm_map' := fun u ↦ by
        have h1sq : ⟪e₁, e₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he₁, one_pow]
        have h2sq : ⟪e₂, e₂⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he₂, one_pow]
        have h21 : ⟪e₂, e₁⟫ = 0 := by rw [real_inner_comm]; exact h12
        have hsq : ‖liftPlane2Linear e₁ e₂ u‖ ^ 2 = ‖u‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
          dsimp [liftPlane2Linear, liftPlane2]
          rw [inner_add_left, inner_add_right, inner_add_right,
            real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
            real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
            real_inner_smul_right, h1sq, h2sq, h12, h21]
          ring
        nlinarith [norm_nonneg (liftPlane2Linear e₁ e₂ u), norm_nonneg u] }

theorem liftPlane2Affine_apply {e₁ e₂ : EuclideanSpace ℝ (Fin 3)}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h12 : ⟪e₁, e₂⟫ = 0)
    (u : EuclideanSpace ℝ (Fin 2)) :
    liftPlane2Affine he₁ he₂ h12 u = liftPlane2 e₁ e₂ u := by
  rfl

theorem liftPlane2_orthoProj2 {e₁ e₂ N : EuclideanSpace ℝ (Fin 3)}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (hN : ‖N‖ = 1)
    (h12 : ⟪e₁, e₂⟫ = 0) (h1N : ⟪e₁, N⟫ = 0) (h2N : ⟪e₂, N⟫ = 0)
    (x : EuclideanSpace ℝ (Fin 3)) :
    liftPlane2 e₁ e₂ (orthoProj2 e₁ e₂ x) = orthoProjVec N x := by
  have he21 : ⟪e₂, e₁⟫ = 0 := by rw [real_inner_comm]; exact h12
  have hNe1 : ⟪N, e₁⟫ = 0 := by rw [real_inner_comm]; exact h1N
  have hNe2 : ⟪N, e₂⟫ = 0 := by rw [real_inner_comm]; exact h2N
  have hrecon : x = ⟪e₁, x⟫ • e₁ + ⟪e₂, x⟫ • e₂ + ⟪N, x⟫ • N := by
    by_contra hne
    let r : EuclideanSpace ℝ (Fin 3) := x - (⟪e₁, x⟫ • e₁ + ⟪e₂, x⟫ • e₂ + ⟪N, x⟫ • N)
    have hr_pos : 0 < ‖r‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hr1 : ⟪e₁, r⟫ = 0 := by
      dsimp [r]
      rw [inner_sub_right, inner_add_right, inner_add_right, real_inner_smul_right,
        real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq, he₁, h12, h1N]
      ring
    have hr2 : ⟪e₂, r⟫ = 0 := by
      dsimp [r]
      rw [inner_sub_right, inner_add_right, inner_add_right, real_inner_smul_right,
        real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq, he21, he₂, h2N]
      ring
    have hrN : ⟪N, r⟫ = 0 := by
      dsimp [r]
      rw [inner_sub_right, inner_add_right, inner_add_right, real_inner_smul_right,
        real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hNe1, hNe2, hN]
      ring
    let e₄ : EuclideanSpace ℝ (Fin 3) := ‖r‖⁻¹ • r
    have he₄ : ‖e₄‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos),
        inv_mul_cancel₀ hr_pos.ne']
    have horth : Orthonormal ℝ ![e₁, e₂, N, e₄] := by
      rw [orthonormal_iff_ite]
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [e₄, he₁, he₂, hN, he₄, h12, h1N, h2N, hr1, hr2, hrN,
          real_inner_smul_right, real_inner_comm]
    have hcard := horth.linearIndependent.fintype_card_le_finrank
    simp [finrank_euclideanSpace] at hcard
  calc
    liftPlane2 e₁ e₂ (orthoProj2 e₁ e₂ x)
        = ⟪e₁, x⟫ • e₁ + ⟪e₂, x⟫ • e₂ := by
          simp [liftPlane2, orthoProj2]
    _ = (⟪e₁, x⟫ • e₁ + ⟪e₂, x⟫ • e₂ + ⟪N, x⟫ • N) - ⟪N, x⟫ • N := by abel
    _ = orthoProjVec N x := by rw [← hrecon, orthoProjVec]

theorem norm_orthoProj2_eq {e₁ e₂ N : EuclideanSpace ℝ (Fin 3)}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (hN : ‖N‖ = 1)
    (h12 : ⟪e₁, e₂⟫ = 0) (h1N : ⟪e₁, N⟫ = 0) (h2N : ⟪e₂, N⟫ = 0)
    (x : EuclideanSpace ℝ (Fin 3)) :
    ‖orthoProj2 e₁ e₂ x‖ = ‖orthoProjVec N x‖ := by
  rw [← liftPlane2_orthoProj2 he₁ he₂ hN h12 h1N h2N x,
    ← liftPlane2Affine_apply he₁ he₂ h12]
  exact ((liftPlane2Affine he₁ he₂ h12).linearIsometry.norm_map _).symm

/-- Pythagoras identity `‖orthoProjVec N v‖² + ⟪N, v⟫² = ‖v‖²` for unit `N`. -/
theorem norm_sq_orthoProjVec_add_inner_sq {N v : EuclideanSpace ℝ (Fin 3)} (hN : ‖N‖ = 1) :
    ‖orthoProjVec N v‖ ^ 2 + ⟪N, v⟫ ^ 2 = ‖v‖ ^ 2 := by
  have hNsq : ⟪N, N⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hN, one_pow]
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq v, orthoProjVec,
    inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    hNsq, real_inner_comm v N]
  ring

/-- For any vector `v` orthogonal to unit normal `n_H` of a plane making dihedral angle at most
`θ` with `N⊥` (`cos θ ≤ |⟪N, n_H⟫|`), we have `|⟪N, v⟫| ≤ sin θ * ‖v‖` and
`cos θ * ‖v‖ ≤ ‖orthoProjVec N v‖ ≤ ‖v‖`. -/
theorem orthoProjVec_plane_bounds {N n_H v : EuclideanSpace ℝ (Fin 3)}
    (hN : ‖N‖ = 1) (hn : ‖n_H‖ = 1) (hv : ⟪n_H, v⟫ = 0)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθpi : θ < Real.pi / 2)
    (hcos : Real.cos θ ≤ |⟪N, n_H⟫|) :
    |⟪N, v⟫| ≤ Real.sin θ * ‖v‖ ∧
      Real.cos θ * ‖v‖ ≤ ‖orthoProjVec N v‖ ∧ ‖orthoProjVec N v‖ ≤ ‖v‖ := by
  obtain ⟨u₁, u₂, hu₁, hu₂, h12, h1n, h2n⟩ := exists_orthonormal_with_third hn
  have hdecomp : ∀ x : EuclideanSpace ℝ (Fin 3),
      x = ⟪u₁, x⟫ • u₁ + ⟪u₂, x⟫ • u₂ + ⟪n_H, x⟫ • n_H := by
    intro x
    have h1 := liftPlane2_orthoProj2 hu₁ hu₂ hn h12 h1n h2n x
    simp only [liftPlane2, orthoProj2, orthoProjVec, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h1
    calc
      x = (x - ⟪n_H, x⟫ • n_H) + ⟪n_H, x⟫ • n_H := by abel
      _ = ⟪u₁, x⟫ • u₁ + ⟪u₂, x⟫ • u₂ + ⟪n_H, x⟫ • n_H := by rw [← h1]
  have hparseval : ∀ x : EuclideanSpace ℝ (Fin 3),
      ⟪u₁, x⟫ ^ 2 + ⟪u₂, x⟫ ^ 2 + ⟪n_H, x⟫ ^ 2 = ‖x‖ ^ 2 := by
    intro x
    have hpyth := norm_sq_orthoProjVec_add_inner_sq (v := x) hn
    rw [← norm_orthoProj2_eq hu₁ hu₂ hn h12 h1n h2n x,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at hpyth
    simpa [orthoProj2] using hpyth
  have hN_par := hparseval N
  rw [hN, one_pow] at hN_par
  have hv_par := hparseval v
  rw [hv, zero_pow two_ne_zero, add_zero] at hv_par
  have hinner_Nv : ⟪N, v⟫ = ⟪u₁, N⟫ * ⟪u₁, v⟫ + ⟪u₂, N⟫ * ⟪u₂, v⟫ := by
    have hv_eq := hdecomp v
    have hN_eq := hdecomp N
    have hu1sq : ⟪u₁, u₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu₁, one_pow]
    have hu2sq : ⟪u₂, u₂⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu₂, one_pow]
    have hu21 : ⟪u₂, u₁⟫ = 0 := by rw [real_inner_comm]; exact h12
    calc
      ⟪N, v⟫ = ⟪⟪u₁, N⟫ • u₁ + ⟪u₂, N⟫ • u₂ + ⟪n_H, N⟫ • n_H,
          ⟪u₁, v⟫ • u₁ + ⟪u₂, v⟫ • u₂ + ⟪n_H, v⟫ • n_H⟫ := by rw [← hN_eq, ← hv_eq]
      _ = ⟪u₁, N⟫ * ⟪u₁, v⟫ + ⟪u₂, N⟫ * ⟪u₂, v⟫ := by
          have h1n' : ⟪n_H, u₁⟫ = 0 := by rw [real_inner_comm]; exact h1n
          have h2n' : ⟪n_H, u₂⟫ = 0 := by rw [real_inner_comm]; exact h2n
          rw [hv, zero_smul, add_zero]
          simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
            hu1sq, hu2sq, h12, hu21, h1n', h2n']
          ring
  have hcos_nn : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hθpi.le⟩
  have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_mem_Icc ⟨hθ0, by linarith [Real.pi_pos]⟩
  have hN3_sq : Real.cos θ ^ 2 ≤ ⟪n_H, N⟫ ^ 2 := by
    rw [real_inner_comm] at hcos
    have h1 := mul_self_le_mul_self hcos_nn hcos
    simpa [sq, abs_mul_abs_self] using h1
  have hN12_sq : ⟪u₁, N⟫ ^ 2 + ⟪u₂, N⟫ ^ 2 ≤ Real.sin θ ^ 2 := by
    have hsc := Real.sin_sq_add_cos_sq θ
    linarith
  have hcs_sq : ⟪N, v⟫ ^ 2 ≤ Real.sin θ ^ 2 * ‖v‖ ^ 2 := by
    rw [hinner_Nv]
    have hlag : (⟪u₁, N⟫ * ⟪u₁, v⟫ + ⟪u₂, N⟫ * ⟪u₂, v⟫) ^ 2 ≤
        (⟪u₁, N⟫ ^ 2 + ⟪u₂, N⟫ ^ 2) * (⟪u₁, v⟫ ^ 2 + ⟪u₂, v⟫ ^ 2) := by
      nlinarith [sq_nonneg (⟪u₁, N⟫ * ⟪u₂, v⟫ - ⟪u₂, N⟫ * ⟪u₁, v⟫)]
    rw [hv_par] at hlag
    nlinarith [sq_nonneg ‖v‖]
  have habs_Nv : |⟪N, v⟫| ≤ Real.sin θ * ‖v‖ := by
    have hrhs : 0 ≤ Real.sin θ * ‖v‖ := mul_nonneg hsin_nn (norm_nonneg v)
    nlinarith [abs_nonneg ⟪N, v⟫, sq_abs ⟪N, v⟫]
  have hpyth := norm_sq_orthoProjVec_add_inner_sq (v := v) hN
  have hsc := Real.sin_sq_add_cos_sq θ
  have hproj_lb : Real.cos θ * ‖v‖ ≤ ‖orthoProjVec N v‖ := by
    have hlhs : 0 ≤ Real.cos θ * ‖v‖ := mul_nonneg hcos_nn (norm_nonneg v)
    nlinarith [norm_nonneg (orthoProjVec N v)]
  have hproj_ub : ‖orthoProjVec N v‖ ≤ ‖v‖ := by
    nlinarith [norm_nonneg (orthoProjVec N v), norm_nonneg v, sq_nonneg ⟪N, v⟫]
  exact ⟨habs_Nv, hproj_lb, hproj_ub⟩

/-- Unit normal vector `n_H` to the plane of a planar strictly convex polygon `P = ι(Q)`. -/
noncomputable def planarPolygonNormal
    (ι : EuclideanSpace ℝ (Fin 2) →ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  let e₁ := ι.linearIsometry !₂[1, 0]
  let e₂ := ι.linearIsometry !₂[0, 1]
  !₂[e₁ 1 * e₂ 2 - e₁ 2 * e₂ 1, e₁ 2 * e₂ 0 - e₁ 0 * e₂ 2, e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0]

theorem planarPolygonNormal_spec {k : ℕ}
    (ι : EuclideanSpace ℝ (Fin 2) →ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3))
    (Q : Polygon (EuclideanSpace ℝ (Fin 2)) k) :
    ‖planarPolygonNormal ι‖ = 1 ∧
      ∀ i j : Fin k,
        ⟪planarPolygonNormal ι, (Q.map ι.toAffineMap) i - (Q.map ι.toAffineMap) j⟫ = 0 := by
  let u₁ := ι.linearIsometry !₂[1, 0]
  let u₂ := ι.linearIsometry !₂[0, 1]
  have hu₁ : ‖u₁‖ = 1 := by
    rw [LinearIsometry.norm_map, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    norm_num
  have hu₂ : ‖u₂‖ = 1 := by
    rw [LinearIsometry.norm_map, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    norm_num
  have hu12 : ⟪u₁, u₂⟫ = 0 := by
    rw [LinearIsometry.inner_map_map, PiLp.inner_apply, Fin.sum_univ_two]
    simp [RCLike.inner_apply]
  have hu1_sq : u₁ 0 ^ 2 + u₁ 1 ^ 2 + u₁ 2 ^ 2 = 1 := by
    have h := congrArg (· ^ 2) hu₁
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] at h
    linarith
  have hu2_sq : u₂ 0 ^ 2 + u₂ 1 ^ 2 + u₂ 2 ^ 2 = 1 := by
    have h := congrArg (· ^ 2) hu₂
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] at h
    linarith
  have hu12' : u₁ 0 * u₂ 0 + u₁ 1 * u₂ 1 + u₁ 2 * u₂ 2 = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_three] at hu12
    simp only [RCLike.inner_apply, conj_trivial] at hu12
    linarith
  refine ⟨?_, fun i j ↦ ?_⟩
  · have hsq : ‖planarPolygonNormal ι‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      dsimp [planarPolygonNormal]
      nlinarith [sq_nonneg (u₁ 0 * u₂ 0 + u₁ 1 * u₂ 1 + u₁ 2 * u₂ 2)]
    nlinarith [norm_nonneg (planarPolygonNormal ι)]
  · have hdiff : (Q.map ι.toAffineMap) i - (Q.map ι.toAffineMap) j =
        ((Q i - Q j) 0) • u₁ + ((Q i - Q j) 1) • u₂ := by
      have hv : Q i - Q j = ((Q i - Q j) 0) • !₂[(1 : ℝ), 0] + ((Q i - Q j) 1) • !₂[0, 1] := by
        ext m; fin_cases m <;> simp
      calc
        (Q.map ι.toAffineMap) i - (Q.map ι.toAffineMap) j
            = ι (Q i) -ᵥ ι (Q j) := by simp [Polygon.map_apply, vsub_eq_sub]
        _ = ι.linearIsometry (Q i -ᵥ Q j) := (AffineIsometry.map_vsub ι (Q i) (Q j)).symm
        _ = ι.linearIsometry (((Q i - Q j) 0) • !₂[(1 : ℝ), 0] +
              ((Q i - Q j) 1) • !₂[0, 1]) :=
            congrArg _ (by rw [vsub_eq_sub]; exact hv)
        _ = ((Q i - Q j) 0) • u₁ + ((Q i - Q j) 1) • u₂ := by
          rw [map_add, map_smul, map_smul]
    rw [hdiff, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have hnu1 : ⟪planarPolygonNormal ι, u₁⟫ = 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp [planarPolygonNormal, u₁, RCLike.inner_apply]
      ring
    have hnu2 : ⟪planarPolygonNormal ι, u₂⟫ = 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp [planarPolygonNormal, u₂, RCLike.inner_apply]
      ring
    rw [hnu1, hnu2, mul_zero, mul_zero, add_zero]

private lemma arccos_bound_of_abs_cos_le {x y : ℝ} (hx : |x| ≤ y) :
    Real.arccos y ≤ Real.arccos x ∧ Real.arccos x ≤ Real.pi - Real.arccos y := by
  have hx_lo : -y ≤ x := (abs_le.mp hx).1
  have hx_hi : x ≤ y := (abs_le.mp hx).2
  refine ⟨Real.arccos_le_arccos hx_hi, ?_⟩
  have h1 := Real.arccos_le_arccos hx_lo
  rw [Real.arccos_neg] at h1
  linarith

/-- Projecting a `(c, α)`-fat hexagon `H` onto `span {e₁, e₂}` (with unit normal `N` satisfying
`cos θ ≤ |⟪N, n_H⟫|`) produces a `(projectedFatRatio c θ, projectedFatAngle α θ)`-fat hexagon
whose 2D projection can be chosen strictly positively convex (possibly after reversing). -/
theorem isFatHexagon_orthoProj {c α θ : ℝ}
    (hc : 1 ≤ c) (hα0 : 0 < α) (hαpi : α < Real.pi / 2)
    (hθ0 : 0 ≤ θ) (hθpi : θ < Real.pi / 2)
    {H : Polygon (EuclideanSpace ℝ (Fin 3)) 6} (hH : IsFatHexagon c α H)
    {e₁ e₂ N : EuclideanSpace ℝ (Fin 3)}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (hN : ‖N‖ = 1)
    (h12 : ⟪e₁, e₂⟫ = 0) (h1N : ⟪e₁, N⟫ = 0) (h2N : ⟪e₂, N⟫ = 0)
    (n_H : EuclideanSpace ℝ (Fin 3)) (hn : ‖n_H‖ = 1)
    (hn_ortho : ∀ i j : Fin 6, ⟪n_H, H i - H j⟫ = 0)
    (hcos : Real.cos θ ≤ |⟪N, n_H⟫|) :
    let H2 : Polygon (EuclideanSpace ℝ (Fin 2)) 6 := H.map (orthoProj2Affine e₁ e₂)
    let H3 : Polygon (EuclideanSpace ℝ (Fin 3)) 6 :=
      H2.map (liftPlane2Affine he₁ he₂ h12).toAffineMap
    IsFatHexagon (projectedFatRatio c θ) (projectedFatAngle α θ) H3 ∧
      (Polygon.IsStrictlyPosConvex stdPlaneOrientation H2 ∨
        Polygon.IsStrictlyPosConvex stdPlaneOrientation H2.reverse) := by
  intro H2 H3
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθpi⟩
  have hcos_le1 : Real.cos θ ≤ 1 := Real.cos_le_one θ
  have hproj_edge : ∀ i : Fin 6,
      Real.cos θ * H.edgeLength i ≤ H3.edgeLength i ∧ H3.edgeLength i ≤ H.edgeLength i := by
    intro i
    have hv : ⟪n_H, H (finRotate 6 i) - H i⟫ = 0 := hn_ortho _ _
    have hb := orthoProjVec_plane_bounds hN hn hv hθ0 hθpi hcos
    have heq : H3.edgeLength i = ‖orthoProjVec N (H (finRotate 6 i) - H i)‖ := by
      rw [Polygon.edgeLength_def, dist_eq_norm_vsub', vsub_eq_sub]
      have hdiff : H3 (finRotate 6 i) - H3 i = orthoProjVec N (H (finRotate 6 i) - H i) := by
        simp only [H3, H2, Polygon.map_apply, liftPlane2Affine_apply, orthoProj2Affine_apply,
          AffineIsometry.coe_toAffineMap]
        rw [liftPlane2_orthoProj2 he₁ he₂ hN h12 h1N h2N,
          liftPlane2_orthoProj2 he₁ he₂ hN h12 h1N h2N]
        dsimp [orthoProjVec]
        rw [inner_sub_right, sub_smul]
        abel
      rw [hdiff]
    rw [heq, Polygon.edgeLength_def, dist_eq_norm_vsub', vsub_eq_sub]
    exact ⟨hb.2.1, hb.2.2⟩
  have hrat' : ∀ i j : Fin 6,
      1 / projectedFatRatio c θ ≤ H3.edgeLength i / H3.edgeLength j ∧
        H3.edgeLength i / H3.edgeLength j ≤ projectedFatRatio c θ := by
    intro i j
    have hli : 0 < H.edgeLength i := hH.1.edgeLength_pos i
    have hlj : 0 < H.edgeLength j := hH.1.edgeLength_pos j
    have hli3 : 0 < H3.edgeLength i := lt_of_lt_of_le (mul_pos hcos_pos hli) (hproj_edge i).1
    have hlj3 : 0 < H3.edgeLength j := lt_of_lt_of_le (mul_pos hcos_pos hlj) (hproj_edge j).1
    have hrij := hH.2.1 i j
    dsimp [projectedFatRatio]
    refine ⟨?_, ?_⟩
    · rw [one_div_div, div_le_div_iff₀ (by linarith) hlj3]
      have h1 : Real.cos θ * H.edgeLength j ≤ Real.cos θ * (c * H.edgeLength i) := by
        have hle : H.edgeLength j ≤ c * H.edgeLength i := by
          have := (div_le_div_iff₀ (by linarith) hlj).mp hrij.1
          linarith
        exact mul_le_mul_of_nonneg_left hle hcos_pos.le
      have h2 := mul_le_mul_of_nonneg_right (hproj_edge i).1 (by linarith : 0 ≤ c)
      have h3 := mul_le_mul_of_nonneg_left (hproj_edge j).2 hcos_pos.le
      have h4 : Real.cos θ * (c * H.edgeLength i) = Real.cos θ * H.edgeLength i * c := by ring
      linarith
    · rw [div_le_div_iff₀ hlj3 hcos_pos]
      have h2 : H.edgeLength i ≤ c * H.edgeLength j := (div_le_iff₀ hlj).mp hrij.2
      nlinarith [(hproj_edge i).2, (hproj_edge j).1]
  have hang' : ∀ i : Fin 6,
      α ≤ polygonInteriorAngle H i ∧ polygonInteriorAngle H i ≤ Real.pi - α →
        projectedFatAngle α θ ≤ polygonInteriorAngle H3 i ∧
          polygonInteriorAngle H3 i ≤ Real.pi - projectedFatAngle α θ := by
    intro i ⟨hlo, hhi⟩
    let A := H ((finRotate 6).symm i)
    let B := H i
    let C := H (finRotate 6 i)
    have hBA : A ≠ B := hH.1.injective.ne (by fin_cases i <;> decide)
    have hBC : C ≠ B := hH.1.injective.ne (by fin_cases i <;> decide)
    let u := rayDir B A
    let w := rayDir B C
    have hu_norm : ‖u‖ = 1 := norm_rayDir hBA
    have hw_norm : ‖w‖ = 1 := norm_rayDir hBC
    have hu_ortho : ⟪n_H, u⟫ = 0 := by
      dsimp [u]
      rw [rayDir_def, real_inner_smul_right, hn_ortho, mul_zero]
    have hw_ortho : ⟪n_H, w⟫ = 0 := by
      dsimp [w]
      rw [rayDir_def, real_inner_smul_right, hn_ortho, mul_zero]
    have hu_b := orthoProjVec_plane_bounds hN hn hu_ortho hθ0 hθpi hcos
    have hw_b := orthoProjVec_plane_bounds hN hn hw_ortho hθ0 hθpi hcos
    rw [hu_norm, mul_one] at hu_b
    rw [hw_norm, mul_one] at hw_b
    let u' := orthoProjVec N u
    let w' := orthoProjVec N w
    have hu'_pos : 0 < ‖u'‖ := by dsimp [u']; linarith [hu_b.2.1]
    have hw'_pos : 0 < ‖w'‖ := by dsimp [w']; linarith [hw_b.2.1]
    have hcos_uw : ⟪u, w⟫ = Real.cos (polygonInteriorAngle H i) := by
      change ⟪u, w⟫ = Real.cos (InnerProductGeometry.angle (A -ᵥ B) (C -ᵥ B))
      rw [InnerProductGeometry.cos_angle]
      have h1 : A -ᵥ B = ‖A - B‖ • u := by
        dsimp [u]
        rw [rayDir_def, smul_smul,
          mul_inv_cancel₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hBA)).ne', one_smul]
      have h2 : C -ᵥ B = ‖C - B‖ • w := by
        dsimp [w]
        rw [rayDir_def, smul_smul,
          mul_inv_cancel₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hBC)).ne', one_smul]
      rw [h1, h2, real_inner_smul_left, real_inner_smul_right,
        norm_smul, norm_smul, hu_norm, hw_norm, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hBA)),
        abs_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hBC))]
      field_simp [(norm_pos_iff.mpr (sub_ne_zero.mpr hBA)).ne',
        (norm_pos_iff.mpr (sub_ne_zero.mpr hBC)).ne']
    have habs_uw : |⟪u, w⟫| ≤ Real.cos α := by
      rw [hcos_uw, abs_le]
      refine ⟨?_, Real.cos_le_cos_of_nonneg_of_le_pi hα0.le (by linarith) hlo⟩
      have h := Real.cos_le_cos_of_nonneg_of_le_pi
        (x := polygonInteriorAngle H i) (y := Real.pi - α)
        (EuclideanGeometry.angle_nonneg _ _ _) (by linarith [Real.pi_pos]) hhi
      rw [Real.cos_pi_sub] at h
      linarith
    have hinner_u'w' : ⟪u', w'⟫ = ⟪u, w⟫ - ⟪N, u⟫ * ⟪N, w⟫ := by
      have hNsq : ⟪N, N⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hN, one_pow]
      dsimp [u', w', orthoProjVec]
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
        hNsq, real_inner_comm w N, real_inner_comm u N]
      ring
    have habs_u'w' : |⟪u', w'⟫| ≤ Real.cos α + Real.sin θ ^ 2 := by
      have hpq : |⟪N, u⟫ * ⟪N, w⟫| ≤ Real.sin θ ^ 2 := by
        rw [abs_mul, sq]
        exact mul_le_mul hu_b.1 hw_b.1 (abs_nonneg _)
          (Real.sin_nonneg_of_mem_Icc ⟨hθ0, by linarith [Real.pi_pos]⟩)
      calc
        |⟪u', w'⟫| = |⟪u, w⟫ - ⟪N, u⟫ * ⟪N, w⟫| := by rw [hinner_u'w']
        _ ≤ |⟪u, w⟫| + |⟪N, u⟫ * ⟪N, w⟫| := abs_sub _ _
        _ ≤ Real.cos α + Real.sin θ ^ 2 := add_le_add habs_uw hpq
    have hcos_H3 : Real.cos (polygonInteriorAngle H3 i) = ⟪u', w'⟫ / (‖u'‖ * ‖w'‖) := by
      change Real.cos (InnerProductGeometry.angle
        (H3 ((finRotate 6).symm i) -ᵥ H3 i) (H3 (finRotate 6 i) -ᵥ H3 i)) = _
      rw [InnerProductGeometry.cos_angle]
      have hA3 : H3 ((finRotate 6).symm i) -ᵥ H3 i =
          (‖A - B‖) • u' := by
        rw [vsub_eq_sub]
        have hprojA : H3 ((finRotate 6).symm i) - H3 i = orthoProjVec N (A - B) := by
          simp only [H3, H2, A, B, Polygon.map_apply, liftPlane2Affine_apply,
            orthoProj2Affine_apply, AffineIsometry.coe_toAffineMap]
          rw [liftPlane2_orthoProj2 he₁ he₂ hN h12 h1N h2N,
            liftPlane2_orthoProj2 he₁ he₂ hN h12 h1N h2N]
          dsimp [orthoProjVec]
          rw [inner_sub_right, sub_smul]
          abel
        rw [hprojA]
        dsimp [u', orthoProjVec, u]
        rw [rayDir_def, real_inner_smul_right, smul_sub, smul_smul,
          mul_inv_cancel₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hBA)).ne', one_smul, smul_smul,
          ← mul_assoc, mul_inv_cancel₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hBA)).ne', one_mul]
      have hC3 : H3 (finRotate 6 i) -ᵥ H3 i =
          (‖C - B‖) • w' := by
        rw [vsub_eq_sub]
        have hprojC : H3 (finRotate 6 i) - H3 i = orthoProjVec N (C - B) := by
          simp only [H3, H2, C, B, Polygon.map_apply, liftPlane2Affine_apply,
            orthoProj2Affine_apply, AffineIsometry.coe_toAffineMap]
          rw [liftPlane2_orthoProj2 he₁ he₂ hN h12 h1N h2N,
            liftPlane2_orthoProj2 he₁ he₂ hN h12 h1N h2N]
          dsimp [orthoProjVec]
          rw [inner_sub_right, sub_smul]
          abel
        rw [hprojC]
        dsimp [w', orthoProjVec, w]
        rw [rayDir_def, real_inner_smul_right, smul_sub, smul_smul,
          mul_inv_cancel₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hBC)).ne', one_smul, smul_smul,
          ← mul_assoc, mul_inv_cancel₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hBC)).ne', one_mul]
      rw [hA3, hC3, real_inner_smul_left, real_inner_smul_right, norm_smul, norm_smul,
        Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hBA)),
        abs_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hBC))]
      field_simp [(norm_pos_iff.mpr (sub_ne_zero.mpr hBA)).ne',
        (norm_pos_iff.mpr (sub_ne_zero.mpr hBC)).ne', hu'_pos.ne', hw'_pos.ne']
    have habs_div : |Real.cos (polygonInteriorAngle H3 i)| ≤
        (Real.cos α + Real.sin θ ^ 2) / Real.cos θ ^ 2 := by
      rw [hcos_H3, abs_div, abs_mul, abs_of_pos hu'_pos, abs_of_pos hw'_pos]
      have hnonneg : 0 ≤ Real.cos α + Real.sin θ ^ 2 :=
        add_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hαpi.le⟩) (sq_nonneg _)
      exact div_le_div₀ hnonneg habs_u'w' (sq_pos_of_pos hcos_pos)
        (by nlinarith [hu_b.2.1, hw_b.2.1])
    have harccos := arccos_bound_of_abs_cos_le habs_div
    rw [polygonInteriorAngle_def, Real.arccos_cos (EuclideanGeometry.angle_nonneg _ _ _)
      (EuclideanGeometry.angle_le_pi _ _ _)] at harccos
    exact harccos
  -- Strict convexity of `H2` or `H2.reverse`:
  rcases hH.1 with ⟨ι, Q, hHeq, hQ⟩
  let L : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (orthoProj2Affine e₁ e₂).comp ι.toAffineMap
  have hH2_eq : H2 = Q.map L := by
    ext i
    simp [H2, L, hHeq, Polygon.map_apply]
  have hL_inj : Function.Injective L := by
    intro u v huv
    have hdiff : orthoProjVec N (ι u - ι v) = 0 := by
      rw [← liftPlane2_orthoProj2 he₁ he₂ hN h12 h1N h2N]
      have h0 : orthoProj2 e₁ e₂ (ι u) = orthoProj2 e₁ e₂ (ι v) := huv
      have hlin : orthoProj2 e₁ e₂ (ι u - ι v) = 0 := by
        change orthoProj2Linear e₁ e₂ (ι u - ι v) = 0
        rw [map_sub]
        exact sub_eq_zero.mpr h0
      rw [hlin]
      simp [liftPlane2]
    have horth : ⟪n_H, ι u - ι v⟫ = 0 := by
      have hspan : ∀ w : EuclideanSpace ℝ (Fin 2),
          ⟪n_H, ι w - ι 0⟫ = 0 := by
        intro w
        have h_all : ∀ a b : ℝ, ⟪n_H, a • (H 1 - H 0) + b • (H 2 - H 0)⟫ = 0 := by
          intro a b
          rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
            hn_ortho 1 0, hn_ortho 2 0, mul_zero, mul_zero, add_zero]
        have harea : stdPlaneOrientation.areaForm (Q 1 -ᵥ Q 0) (Q 2 -ᵥ Q 0) ≠ 0 :=
          (Polygon.mem_openEdgeHalfPlane_iff.mp
            (hQ.vertex_mem_openEdgeHalfPlane 0 2 (by decide) (by decide))).ne'
        let d₁ := Q 1 -ᵥ Q 0
        let d₂ := Q 2 -ᵥ Q 0
        let Δ := stdPlaneOrientation.areaForm d₁ d₂
        let α₁ := stdPlaneOrientation.areaForm (w -ᵥ 0) d₂ / Δ
        let α₂ := stdPlaneOrientation.areaForm d₁ (w -ᵥ 0) / Δ
        have hw_comb : w -ᵥ 0 = α₁ • d₁ + α₂ • d₂ := by
          have h1m := stdPlaneOrientation_areaForm_apply d₁ d₂
          have h2m := stdPlaneOrientation_areaForm_apply (w -ᵥ 0) d₂
          have h3m := stdPlaneOrientation_areaForm_apply d₁ (w -ᵥ 0)
          have harea' : d₁ 0 * d₂ 1 - d₁ 1 * d₂ 0 ≠ 0 := by rwa [h1m] at harea
          have harea'' : d₂ 1 * d₁ 0 - d₂ 0 * d₁ 1 ≠ 0 := by
            intro h0; apply harea'; linarith
          have hc0 : (w -ᵥ 0) 0 = (α₁ • d₁ + α₂ • d₂) 0 := by
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, α₁, α₂, Δ]
            rw [h1m, h2m, h3m]
            simp only [vsub_eq_sub, sub_zero]
            field_simp [harea', harea'']
            ring
          have hc1 : (w -ᵥ 0) 1 = (α₁ • d₁ + α₂ • d₂) 1 := by
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, α₁, α₂, Δ]
            rw [h1m, h2m, h3m]
            simp only [vsub_eq_sub, sub_zero]
            field_simp [harea', harea'']
            ring
          ext m
          fin_cases m
          · exact hc0
          · exact hc1
        have hiw : ι w - ι 0 = α₁ • (H 1 - H 0) + α₂ • (H 2 - H 0) := by
          calc
            ι w - ι 0 = ι.linearIsometry (w -ᵥ 0) := (AffineIsometry.map_vsub ι w 0).symm
            _ = α₁ • ι.linearIsometry d₁ + α₂ • ι.linearIsometry d₂ := by
              rw [hw_comb, map_add, map_smul, map_smul]
            _ = α₁ • (H 1 - H 0) + α₂ • (H 2 - H 0) := by
              dsimp [d₁, d₂]
              rw [← vsub_eq_sub (Q 1) (Q 0), ← vsub_eq_sub (Q 2) (Q 0),
                AffineIsometry.map_vsub, AffineIsometry.map_vsub]
              simp [hHeq, Polygon.map_apply, vsub_eq_sub]
        rw [hiw]
        exact h_all α₁ α₂
      calc
        ⟪n_H, ι u - ι v⟫ = ⟪n_H, (ι u - ι 0) - (ι v - ι 0)⟫ := by congr 1; abel
        _ = ⟪n_H, ι u - ι 0⟫ - ⟪n_H, ι v - ι 0⟫ := inner_sub_right _ _ _
        _ = 0 := by rw [hspan u, hspan v, sub_zero]
    have hb := orthoProjVec_plane_bounds hN hn horth hθ0 hθpi hcos
    rw [hdiff, norm_zero] at hb
    have hnorm0 : ‖ι u - ι v‖ = 0 := by nlinarith [norm_nonneg (ι u - ι v)]
    exact ι.injective (sub_eq_zero.mp (norm_eq_zero.mp hnorm0))
  have hdet_ne : stdPlaneOrientation.areaForm (L.linear !₂[1, 0]) (L.linear !₂[0, 1]) ≠ 0 := by
    intro h0
    have h1m := stdPlaneOrientation_areaForm_apply (L.linear !₂[1, 0]) (L.linear !₂[0, 1])
    rw [h0] at h1m
    let a := (L.linear !₂[1, 0]) 0
    let b := (L.linear !₂[1, 0]) 1
    let c := (L.linear !₂[0, 1]) 0
    let d := (L.linear !₂[0, 1]) 1
    have had : a * d = b * c := by linarith
    by_cases hab : a = 0 ∧ b = 0
    · have hL0 : L.linear !₂[1, 0] = 0 := by
        ext m; fin_cases m <;> simp [a, b] at hab ⊢ <;> tauto
      have : L !₂[1, 0] = L 0 := by
        rw [← vsub_eq_zero_iff_eq, ← AffineMap.linear_apply_vsub, vsub_eq_sub, sub_zero, hL0]
      have := hL_inj this
      have h00 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) this
      simp at h00
    · have hcomb : L.linear ((-c) • !₂[1, 0] + a • !₂[0, 1]) = 0 := by
        rw [map_add, map_smul, map_smul]
        ext m; fin_cases m <;> simp [a, c] <;> linarith
      have hcomb2 : L.linear ((-d) • !₂[1, 0] + b • !₂[0, 1]) = 0 := by
        rw [map_add, map_smul, map_smul]
        ext m; fin_cases m <;> simp [b, d] <;> linarith
      have hinj_lin : Function.Injective L.linear := by
        intro u v huv
        have : L u = L v := by
          rw [← vsub_eq_zero_iff_eq, ← AffineMap.linear_apply_vsub, vsub_eq_sub, map_sub,
            sub_eq_zero]
          exact huv
        exact hL_inj this
      have hca : (-c) • !₂[(1 : ℝ), 0] + a • !₂[0, 1] = 0 :=
        hinj_lin (hcomb.trans (map_zero _).symm)
      have hdb : (-d) • !₂[(1 : ℝ), 0] + b • !₂[0, 1] = 0 :=
        hinj_lin (hcomb2.trans (map_zero _).symm)
      have ha0 : a = 0 := by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hca
      have hb0 : b = 0 := by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hdb
      exact hab ⟨ha0, hb0⟩
  have hlin_area : ∀ u v : EuclideanSpace ℝ (Fin 2),
      stdPlaneOrientation.areaForm (L.linear u) (L.linear v) =
        stdPlaneOrientation.areaForm (L.linear !₂[1, 0]) (L.linear !₂[0, 1]) *
          stdPlaneOrientation.areaForm u v := by
    intro u v
    have hu : u = (u 0) • !₂[(1 : ℝ), 0] + (u 1) • !₂[0, 1] := by
      ext m; fin_cases m <;> simp
    have hv : v = (v 0) • !₂[(1 : ℝ), 0] + (v 1) • !₂[0, 1] := by
      ext m; fin_cases m <;> simp
    have hstd1 : stdPlaneOrientation.areaForm !₂[1, 0] !₂[0, 1] = 1 := by
      simp [stdPlaneOrientation_areaForm_apply]
    rw [hu, hv, map_add, map_smul, map_smul, map_add, map_smul, map_smul]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      stdPlaneOrientation.areaForm_apply_self,
      stdPlaneOrientation.areaForm_swap !₂[0, 1] !₂[1, 0],
      stdPlaneOrientation.areaForm_swap (L.linear !₂[0, 1]) (L.linear !₂[1, 0]), hstd1]
    ring
  have hL_vert : ∀ m : Fin 6, (Q.map L).vertices m = L (Q m) := fun m ↦ Polygon.map_apply L Q m
  have hconv_cases : Polygon.IsStrictlyPosConvex stdPlaneOrientation H2 ∨
      Polygon.IsStrictlyPosConvex stdPlaneOrientation H2.reverse := by
    rcases lt_or_gt_of_ne hdet_ne with hneg | hpos
    · refine Or.inr ?_
      have hneg_conv : Polygon.IsStrictlyPosConvex (-stdPlaneOrientation) H2 := by
        rw [hH2_eq, Polygon.isStrictlyPosConvex_iff]
        refine ⟨by decide, fun i j hij hjr ↦ ?_⟩
        rw [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def]
        have hposQ := Polygon.mem_openEdgeHalfPlane_iff.mp
          (hQ.vertex_mem_openEdgeHalfPlane i j hij hjr)
        rw [Polygon.edgeVec_def] at hposQ
        rw [hL_vert, hL_vert, hL_vert, ← AffineMap.linear_apply_vsub,
          ← AffineMap.linear_apply_vsub, Orientation.areaForm_neg_orientation,
          LinearMap.neg_apply, LinearMap.neg_apply, hlin_area]
        nlinarith
      have hrev := (Polygon.isStrictlyPosConvex_reverse_neg_orientation_iff
        (-stdPlaneOrientation) H2).mpr hneg_conv
      rwa [neg_neg] at hrev
    · refine Or.inl ?_
      rw [hH2_eq, Polygon.isStrictlyPosConvex_iff]
      refine ⟨by decide, fun i j hij hjr ↦ ?_⟩
      rw [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def]
      have hposQ := Polygon.mem_openEdgeHalfPlane_iff.mp
        (hQ.vertex_mem_openEdgeHalfPlane i j hij hjr)
      rw [Polygon.edgeVec_def] at hposQ
      rw [hL_vert, hL_vert, hL_vert, ← AffineMap.linear_apply_vsub,
        ← AffineMap.linear_apply_vsub, hlin_area]
      exact mul_pos hpos hposQ
  have hconv3 : IsConvexPlanarPolygon H3 := by
    rcases hconv_cases with hpos2 | hneg2
    · exact ⟨liftPlane2Affine he₁ he₂ h12, H2, rfl, hpos2⟩
    · rw [← isConvexPlanarPolygon_reverse_iff]
      refine ⟨liftPlane2Affine he₁ he₂ h12, H2.reverse, ?_, hneg2⟩
      ext i
      simp [H3, Polygon.map_apply, Polygon.reverse_apply]
  rcases hH.2.2 with ⟨s, hscard, hsadj, hsang⟩
  exact ⟨⟨hconv3, hrat', s, hscard, hsadj, fun i hi ↦ hang' i (hsang i hi)⟩, hconv_cases⟩

private lemma norm_rot_sub_lt {N₀ w : EuclideanSpace ℝ (Fin 3)}
    (hN₀ : ‖N₀‖ = 1) (hw : ‖w‖ = 1) (hN₀w : ⟪N₀, w⟫ = 0)
    {s : ℝ} (hs0 : 0 < s) (hspi : s < Real.pi / 2) :
    ‖(Real.cos s • N₀ + Real.sin s • w) - N₀‖ < s := by
  have hdiff_eq : (Real.cos s • N₀ + Real.sin s • w) - N₀ =
      (Real.cos s - 1) • N₀ + Real.sin s • w := by
    module
  have hN₀sq : ⟪N₀, N₀⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hN₀, one_pow]
  have hwsq : ⟪w, w⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hw, one_pow]
  have hwN₀ : ⟪w, N₀⟫ = 0 := by rw [real_inner_comm]; exact hN₀w
  have hsq : ‖(Real.cos s • N₀ + Real.sin s • w) - N₀‖ ^ 2 = 2 * (1 - Real.cos s) := by
    rw [← real_inner_self_eq_norm_sq, hdiff_eq]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hN₀sq, hwsq, hN₀w, hwN₀]
    have hsc := Real.sin_sq_add_cos_sq s
    linarith
  have hcos2 : Real.cos s = 1 - 2 * Real.sin (s / 2) ^ 2 := by
    have h := Real.cos_two_mul (s / 2)
    have h2 : 2 * (s / 2) = s := by ring
    rw [h2] at h
    have hsc := Real.sin_sq_add_cos_sq (s / 2)
    linarith
  have hhalf0 : 0 < s / 2 := half_pos hs0
  have hsin_lt : Real.sin (s / 2) < s / 2 := Real.sin_lt hhalf0
  have hsin_nn : 0 ≤ Real.sin (s / 2) :=
    Real.sin_nonneg_of_mem_Icc ⟨hhalf0.le, by linarith [Real.pi_pos]⟩
  have h1cos : 2 * (1 - Real.cos s) < s ^ 2 := by
    nlinarith
  nlinarith [norm_nonneg ((Real.cos s • N₀ + Real.sin s • w) - N₀)]

private noncomputable def cross3 (u v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

private lemma cross3_self (u : EuclideanSpace ℝ (Fin 3)) : cross3 u u = 0 := by
  ext i; fin_cases i <;> simp [cross3] <;> ring

private lemma cross3_add_right (u v w : EuclideanSpace ℝ (Fin 3)) :
    cross3 u (v + w) = cross3 u v + cross3 u w := by
  ext i; fin_cases i <;> simp [cross3] <;> ring

private lemma cross3_smul_right (u v : EuclideanSpace ℝ (Fin 3)) (c : ℝ) :
    cross3 u (c • v) = c • cross3 u v := by
  ext i; fin_cases i <;> simp [cross3] <;> ring

private lemma inner_self_cross3_left (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, cross3 u v⟫ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [cross3]
  ring

private lemma inner_self_cross3_right (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪v, cross3 u v⟫ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [cross3]
  ring

private lemma collinear_of_cross3_eq_zero {P Q R : EuclideanSpace ℝ (Fin 3)}
    (hcross : cross3 (Q - P) (R - P) = 0) :
    Collinear ℝ ({P, Q, R} : Set (EuclideanSpace ℝ (Fin 3))) := by
  rcases eq_or_ne P Q with rfl | hPQ
  · have hset : ({P, P, R} : Set (EuclideanSpace ℝ (Fin 3))) = {P, R} := by ext x; simp
    rw [hset]
    exact collinear_pair ℝ P R
  · let u := Q - P
    let v := R - P
    have hu_ne : u ≠ 0 := sub_ne_zero.mpr hPQ.symm
    have hu_sq : ⟪u, u⟫ ≠ 0 := inner_self_ne_zero.mpr hu_ne
    have h0 : u 1 * v 2 = u 2 * v 1 :=
      sub_eq_zero.mp (congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 0) hcross)
    have h1 : u 2 * v 0 = u 0 * v 2 :=
      sub_eq_zero.mp (congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 1) hcross)
    have h2 : u 0 * v 1 = u 1 * v 0 :=
      sub_eq_zero.mp (congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 2) hcross)
    let c : ℝ := ⟪u, v⟫ / ⟪u, u⟫
    have hv_eq : v = c • u := by
      ext i
      have hu_sum : ⟪u, u⟫ = u 0 * u 0 + u 1 * u 1 + u 2 * u 2 := by
        rw [PiLp.inner_apply, Fin.sum_univ_three]
        simp
        ring
      have huv_sum : ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
        rw [PiLp.inner_apply, Fin.sum_univ_three]
        simp
        ring
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, PiLp.smul_apply, smul_eq_mul, c]
        rw [div_mul_eq_mul_div, eq_div_iff hu_sq, hu_sum, huv_sum]
        linear_combination -(u 1 * h2 - u 2 * h1)
      · simp only [Fin.mk_one, Fin.isValue, PiLp.smul_apply, smul_eq_mul, c]
        rw [div_mul_eq_mul_div, eq_div_iff hu_sq, hu_sum, huv_sum]
        linear_combination -(u 2 * h0 - u 0 * h2)
      · simp only [Fin.reduceFinMk, Fin.isValue, PiLp.smul_apply, smul_eq_mul, c]
        rw [div_mul_eq_mul_div, eq_div_iff hu_sq, hu_sum, huv_sum]
        linear_combination -(u 0 * h1 - u 1 * h0)
    have hR : R = AffineMap.lineMap P Q c := by
      rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
      calc
        R = v + P := by dsimp [v]; abel
        _ = c • u + P := by rw [hv_eq]
    have hmem : R ∈ line[ℝ, P, Q] := hR ▸ AffineMap.lineMap_mem_affineSpan_pair c P Q
    have hperm : ({P, Q, R} : Set (EuclideanSpace ℝ (Fin 3))) = insert R {P, Q} := by
      ext x; simp; tauto
    rw [hperm, collinear_insert_iff_of_mem_affineSpan hmem]
    exact collinear_pair ℝ P Q

private lemma exists_perturbation_avoiding
    {N₀ : EuclideanSpace ℝ (Fin 3)} (hN₀_norm : ‖N₀‖ = 1)
    {r : ℝ} (hr_pos : 0 < r)
    (diffs : Finset (EuclideanSpace ℝ (Fin 3)))
    (hdiffs_ne : ∀ d ∈ diffs, d ≠ 0)
    (normals : Finset (EuclideanSpace ℝ (Fin 3)))
    (hnormals_ne : ∀ v ∈ normals, v ≠ 0) :
    ∃ N : EuclideanSpace ℝ (Fin 3),
      ‖N‖ = 1 ∧ ‖N - N₀‖ < r ∧
      (∀ d ∈ diffs, ∀ c : ℝ, d ≠ c • N) ∧
      (∀ v ∈ normals, ⟪N, v⟫ ≠ 0) := by
  classical
  obtain ⟨u₁, u₂, hu₁, hu₂, h12, h1N₀, h2N₀⟩ := exists_orthonormal_with_third hN₀_norm
  have hN₀sq : ⟪N₀, N₀⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hN₀_norm, one_pow]
  have hu₁sq : ⟪u₁, u₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu₁, one_pow]
  have hu₂sq : ⟪u₂, u₂⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu₂, one_pow]
  have hu₂₁ : ⟪u₂, u₁⟫ = 0 := by rw [real_inner_comm]; exact h12
  have hN₀u₁ : ⟪N₀, u₁⟫ = 0 := by rw [real_inner_comm]; exact h1N₀
  have hN₀u₂ : ⟪N₀, u₂⟫ = 0 := by rw [real_inner_comm]; exact h2N₀
  -- Pick `w` in the unit circle of `N₀⊥` not orthogonal to any `v ∈ normals` with `⟪N₀, v⟫ = 0`.
  let badT : Finset ℝ :=
    (normals.filter fun v ↦ ⟪u₂, v⟫ ≠ 0).image fun v ↦ Real.arctan (-⟪u₁, v⟫ / ⟪u₂, v⟫)
  obtain ⟨t, ht_mem, ht_not_bad⟩ :=
    ((Ioo_infinite (half_pos Real.pi_pos)).sdiff badT.finite_toSet).nonempty
  let w : EuclideanSpace ℝ (Fin 3) := Real.cos t • u₁ + Real.sin t • u₂
  have hw_norm : ‖w‖ = 1 := by
    have hsq : ‖w‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      dsimp [w]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        hu₁sq, hu₂sq, h12, hu₂₁]
      have hsc := Real.sin_sq_add_cos_sq t
      linarith
    nlinarith [norm_nonneg w]
  have hN₀w : ⟪N₀, w⟫ = 0 := by
    dsimp [w]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hN₀u₁, hN₀u₂,
      mul_zero, mul_zero, add_zero]
  have hwsq : ⟪w, w⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hw_norm, one_pow]
  have hwN₀ : ⟪w, N₀⟫ = 0 := by rw [real_inner_comm]; exact hN₀w
  have hv_nonzero_pair : ∀ v ∈ normals, ⟪N₀, v⟫ ≠ 0 ∨ ⟪w, v⟫ ≠ 0 := by
    intro v hv
    by_cases hN₀v : ⟪N₀, v⟫ ≠ 0
    · exact Or.inl hN₀v
    · push Not at hN₀v
      refine Or.inr fun hwv ↦ ?_
      have hcos_t : 0 < Real.cos t :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, ht_mem.1], ht_mem.2⟩
      have hsin_t : 0 < Real.sin t :=
        Real.sin_pos_of_mem_Ioo ⟨ht_mem.1, by linarith [Real.pi_pos, ht_mem.2]⟩
      have hwv_exp : Real.cos t * ⟪u₁, v⟫ + Real.sin t * ⟪u₂, v⟫ = 0 := by
        dsimp [w] at hwv
        rw [inner_add_left, real_inner_smul_left, real_inner_smul_left] at hwv
        exact hwv
      by_cases hu₂v : ⟪u₂, v⟫ = 0
      · have hu₁v : ⟪u₁, v⟫ = 0 := by
          rw [hu₂v, mul_zero, add_zero] at hwv_exp
          exact (mul_eq_zero.mp hwv_exp).resolve_left hcos_t.ne'
        have hv0 : v = 0 := by
          have hpyth := norm_sq_orthoProjVec_add_inner_sq (v := v) hN₀_norm
          rw [← norm_orthoProj2_eq hu₁ hu₂ hN₀_norm h12 h1N₀ h2N₀ v,
            EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at hpyth
          simp only [orthoProj2, Matrix.cons_val_zero, Matrix.cons_val_one, hu₁v, hu₂v, hN₀v,
            ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at hpyth
          exact norm_eq_zero.mp (sq_eq_zero_iff.mp hpyth.symm)
        exact hnormals_ne v hv hv0
      · refine ht_not_bad (Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, hu₂v⟩, ?_⟩)
        have htan : Real.tan t = -⟪u₁, v⟫ / ⟪u₂, v⟫ := by
          rw [Real.tan_eq_sin_div_cos, div_eq_div_iff hcos_t.ne' hu₂v]
          linarith
        rw [← htan, Real.arctan_tan (by linarith [Real.pi_pos, ht_mem.1]) ht_mem.2]
  let badS₁ : Finset ℝ :=
    (diffs.filter fun d ↦ ⟪N₀, d⟫ ≠ 0).image fun d ↦ Real.arctan (⟪w, d⟫ / ⟪N₀, d⟫)
  let badS₂ : Finset ℝ :=
    (normals.filter fun v ↦ ⟪w, v⟫ ≠ 0).image fun v ↦ Real.arctan (-⟪N₀, v⟫ / ⟪w, v⟫)
  let badS : Finset ℝ := badS₁ ∪ badS₂
  have hmin_pos : 0 < min (Real.pi / 2) r := lt_min (half_pos Real.pi_pos) hr_pos
  have hinf_Ioo : (Ioo (0 : ℝ) (min (Real.pi / 2) r)).Infinite := Ioo_infinite hmin_pos
  obtain ⟨s, hs_mem, hs_not_bad⟩ := (hinf_Ioo.sdiff badS.finite_toSet).nonempty
  let N : EuclideanSpace ℝ (Fin 3) := Real.cos s • N₀ + Real.sin s • w
  have hs_lt_pi2 : s < Real.pi / 2 := lt_of_lt_of_le hs_mem.2 (min_le_left _ _)
  have hcos_s : 0 < Real.cos s :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hs_mem.1], hs_lt_pi2⟩
  have hsin_s : 0 < Real.sin s :=
    Real.sin_pos_of_mem_Ioo ⟨hs_mem.1, by linarith [Real.pi_pos, hs_lt_pi2]⟩
  refine ⟨N, ?_, ?_, ?_, ?_⟩
  · have hsq : ‖N‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      dsimp [N]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        hN₀sq, hwsq, hN₀w, hwN₀]
      have hsc := Real.sin_sq_add_cos_sq s
      linarith
    nlinarith [norm_nonneg N]
  · exact lt_of_lt_of_le
      (norm_rot_sub_lt hN₀_norm hw_norm hN₀w hs_mem.1
        (lt_of_lt_of_le hs_mem.2 (min_le_left _ _)))
      (lt_of_lt_of_le hs_mem.2 (min_le_right _ _)).le
  · intro d hd c hd_eq
    have hc_ne : c ≠ 0 := by
      intro hc0
      apply hdiffs_ne d hd
      rw [hd_eq, hc0, zero_smul]
    have hN₀d : ⟪N₀, d⟫ = c * Real.cos s := by
      rw [hd_eq]
      dsimp [N]
      rw [real_inner_smul_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        hN₀sq, hN₀w]
      ring
    have hwd : ⟪w, d⟫ = c * Real.sin s := by
      rw [hd_eq]
      dsimp [N]
      rw [real_inner_smul_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        hwN₀, hwsq]
      ring
    have hd0 : ⟪N₀, d⟫ ≠ 0 := by
      rw [hN₀d]
      exact mul_ne_zero hc_ne hcos_s.ne'
    refine hs_not_bad (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨d, Finset.mem_filter.mpr ⟨hd, hd0⟩, ?_⟩))
    have htan : Real.tan s = ⟪w, d⟫ / ⟪N₀, d⟫ := by
      rw [Real.tan_eq_sin_div_cos, hwd, hN₀d,
        div_eq_div_iff hcos_s.ne' (mul_ne_zero hc_ne hcos_s.ne')]
      ring
    rw [← htan, Real.arctan_tan (by linarith [Real.pi_pos, hs_mem.1]) hs_lt_pi2]
  · intro v hv hNv
    have hNv_exp : Real.cos s * ⟪N₀, v⟫ + Real.sin s * ⟪w, v⟫ = 0 := by
      dsimp [N] at hNv
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left] at hNv
      exact hNv
    by_cases hwv : ⟪w, v⟫ = 0
    · have hN₀v : ⟪N₀, v⟫ = 0 := by
        rw [hwv, mul_zero, add_zero] at hNv_exp
        exact (mul_eq_zero.mp hNv_exp).resolve_left hcos_s.ne'
      rcases hv_nonzero_pair v hv with h1 | h2
      · exact h1 hN₀v
      · exact h2 hwv
    · refine hs_not_bad (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, hwv⟩, ?_⟩))
      have htan : Real.tan s = -⟪N₀, v⟫ / ⟪w, v⟫ := by
        rw [Real.tan_eq_sin_div_cos, div_eq_div_iff hcos_s.ne' hwv]
        linarith
      rw [← htan, Real.arctan_tan (by linarith [Real.pi_pos, hs_mem.1]) hs_lt_pi2]

/-- Given `1 ≤ c` and `0 < α < π / 2`, there exist `θ ∈ (0, π / 2)` and a covering constant
`M ≥ 1` (depending only on `c, α`) such that for any finite point set `S ⊆ ℝ³` and any finite
family `F` of `(c, α)`-fat hexagons on `S`, there exist an orthonormal frame `(e₁, e₂, N)` and a
sub-family `F' ⊆ F` with `F.card ≤ M * F'.card`, `InjOn (orthoProj2 e₁ e₂) S`, collinearity
preservation on `S`, and every `H ∈ F'` having `(c', α')`-fat projection on `span {e₁, e₂}`
(with `c' = projectedFatRatio c θ ≥ 1` and `0 < α' = projectedFatAngle α θ < π / 2`). -/
theorem exists_good_planar_projection {c α : ℝ}
    (hc : 1 ≤ c) (hα0 : 0 < α) (hαpi : α < Real.pi / 2) :
    ∃ (θ : ℝ) (M : ℕ),
      0 < θ ∧ θ < Real.pi / 2 ∧
      Real.sin θ ^ 2 ≤ (1 - Real.cos α) / 4 ∧
      1 ≤ projectedFatRatio c θ ∧
      0 < projectedFatAngle α θ ∧ projectedFatAngle α θ < Real.pi / 2 ∧
      1 ≤ M ∧
      ∀ (S : Finset (EuclideanSpace ℝ (Fin 3)))
        (F : Finset (Polygon (EuclideanSpace ℝ (Fin 3)) 6)),
        (∀ H ∈ F, IsFatHexagon c α H ∧ H.vertexSet ⊆ (S : Set (EuclideanSpace ℝ (Fin 3)))) →
        ∃ (e₁ e₂ N : EuclideanSpace ℝ (Fin 3))
          (F' : Finset (Polygon (EuclideanSpace ℝ (Fin 3)) 6))
          (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h12 : ⟪e₁, e₂⟫ = 0),
          ‖N‖ = 1 ∧ ⟪e₁, N⟫ = 0 ∧ ⟪e₂, N⟫ = 0 ∧
          F' ⊆ F ∧ F.card ≤ M * F'.card ∧
          InjOn (orthoProj2 e₁ e₂) (S : Set (EuclideanSpace ℝ (Fin 3))) ∧
          (∀ P ∈ S, ∀ Q ∈ S, ∀ R ∈ S,
            stdPlaneOrientation.areaForm
              (orthoProj2 e₁ e₂ Q - orthoProj2 e₁ e₂ P)
              (orthoProj2 e₁ e₂ R - orthoProj2 e₁ e₂ P) = 0 →
            Collinear ℝ ({P, Q, R} : Set (EuclideanSpace ℝ (Fin 3)))) ∧
          ∀ H ∈ F',
            let H2 : Polygon (EuclideanSpace ℝ (Fin 2)) 6 := H.map (orthoProj2Affine e₁ e₂)
            let H3 : Polygon (EuclideanSpace ℝ (Fin 3)) 6 :=
              H2.map (liftPlane2Affine he₁ he₂ h12).toAffineMap
            IsFatHexagon (projectedFatRatio c θ) (projectedFatAngle α θ) H3 ∧
              (Polygon.IsStrictlyPosConvex stdPlaneOrientation H2 ∨
                Polygon.IsStrictlyPosConvex stdPlaneOrientation H2.reverse) := by
  classical
  have hcos_α_pos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hαpi⟩
  have hcos_α_lt1 : Real.cos α < 1 := by
    have hlt := Real.cos_lt_one_div_sqrt_sq_add_one
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) hα0.ne'
    have h1lt : (1 : ℝ) < Real.sqrt (α ^ 2 + 1) := by
      rw [Real.lt_sqrt zero_le_one]
      nlinarith
    have hdiv : 1 / Real.sqrt (α ^ 2 + 1) < 1 := by
      rw [div_lt_one (by linarith)]
      exact h1lt
    linarith
  let q : ℝ := Real.sqrt ((1 - Real.cos α) / 4)
  have hq_pos : 0 < q := Real.sqrt_pos.mpr (by linarith)
  have hq_lt1 : q < 1 := by
    rw [Real.sqrt_lt' zero_lt_one]
    linarith
  let θ : ℝ := Real.arcsin q
  have hθ0 : 0 < θ := Real.arcsin_pos.mpr hq_pos
  have hθpi : θ < Real.pi / 2 := Real.arcsin_lt_pi_div_two.mpr hq_lt1
  have hsin_θ : Real.sin θ = q := Real.sin_arcsin (by linarith) hq_lt1.le
  have hθsmall : Real.sin θ ^ 2 ≤ (1 - Real.cos α) / 4 := by
    rw [hsin_θ]
    exact (Real.sq_sqrt (by linarith)).le
  have hcos_θ_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθpi⟩
  have hcos_θ_le1 : Real.cos θ ≤ 1 := Real.cos_le_one θ
  have hc' : 1 ≤ projectedFatRatio c θ := by
    dsimp [projectedFatRatio]
    rw [le_div_iff₀ hcos_θ_pos]
    linarith
  have harg_pos : 0 < (Real.cos α + Real.sin θ ^ 2) / Real.cos θ ^ 2 := by positivity
  have harg_lt1 : (Real.cos α + Real.sin θ ^ 2) / Real.cos θ ^ 2 < 1 := by
    rw [div_lt_one (sq_pos_of_pos hcos_θ_pos)]
    have hsc := Real.sin_sq_add_cos_sq θ
    linarith
  have hα'0 : 0 < projectedFatAngle α θ := Real.arccos_pos.mpr harg_lt1
  have hα'pi : projectedFatAngle α θ < Real.pi / 2 := Real.arccos_lt_pi_div_two.mpr harg_pos
  have hhalf_pos : 0 < θ / 2 := half_pos hθ0
  have hhalf_lt : θ / 2 < θ := half_lt_self hθ0
  have hcos_gap : 0 < Real.cos (θ / 2) - Real.cos θ := by
    have hlt := Real.cos_lt_cos_of_nonneg_of_le_pi hhalf_pos.le (by linarith) hhalf_lt
    linarith
  let r : ℝ := (Real.cos (θ / 2) - Real.cos θ) / 2
  have hr_pos : 0 < r := half_pos hcos_gap
  have hcomp : IsCompact (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isCompact_sphere 0 1
  obtain ⟨NetsSet, hNets_sub, hNets_fin, hNets_cov⟩ :=
    finite_cover_balls_of_compact hcomp hr_pos
  let Nets : Finset (EuclideanSpace ℝ (Fin 3)) := hNets_fin.toFinset
  let e₀ : EuclideanSpace ℝ (Fin 3) := !₂[1, 0, 0]
  have he₀ : e₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    simp [e₀, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  let Nets' : Finset (EuclideanSpace ℝ (Fin 3)) := insert e₀ Nets
  have hNets'_sub : ∀ u ∈ Nets', ‖u‖ = 1 := by
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu'
    · simpa using he₀
    · simpa using hNets_sub (hNets_fin.mem_toFinset.mp hu')
  have hNets'_cov : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ⊆
      ⋃ u ∈ Nets', Metric.ball u r := by
    intro x hx
    rcases mem_iUnion₂.mp (hNets_cov hx) with ⟨u, hu, hxu⟩
    exact mem_iUnion₂.mpr ⟨u, Finset.mem_insert_of_mem (hNets_fin.mem_toFinset.mpr hu), hxu⟩
  refine ⟨θ, Nets'.card, hθ0, hθpi, hθsmall, hc', hα'0, hα'pi,
    Finset.one_le_card.mpr ⟨e₀, Finset.mem_insert_self _ _⟩, ?_⟩
  intro S F hF
  have hconv_ex : ∀ H ∈ F, ∃ (ι : EuclideanSpace ℝ (Fin 2) →ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3))
      (Q : Polygon (EuclideanSpace ℝ (Fin 2)) 6),
      H = Q.map ι.toAffineMap ∧ Polygon.IsStrictlyPosConvex stdPlaneOrientation Q :=
    fun H hH ↦ (isConvexPlanarPolygon_def H).mp ((isFatHexagon_def c α H).mp (hF H hH).1).1
  let normOf : ∀ H ∈ F, EuclideanSpace ℝ (Fin 3) := fun H hH ↦
    planarPolygonNormal (Classical.choose (hconv_ex H hH))
  have hnormOf_spec : ∀ H (hH : H ∈ F),
      ‖normOf H hH‖ = 1 ∧ ∀ i j : Fin 6, ⟪normOf H hH, H i - H j⟫ = 0 := by
    intro H hH
    rcases Classical.choose_spec (hconv_ex H hH) with ⟨Q, hHeq, _⟩
    have hsp := planarPolygonNormal_spec (Classical.choose (hconv_ex H hH)) Q
    refine ⟨hsp.1, fun i j ↦ ?_⟩
    have h1 := hsp.2 i j
    rwa [← hHeq] at h1
  -- Every `H ∈ F` has `|⟪u, normOf H hH⟫| ≥ Real.cos (θ / 2)` for some `u ∈ Nets'`
  have hcov_H : ∀ H (hH : H ∈ F), ∃ u ∈ Nets', Real.cos (θ / 2) ≤ |⟪u, normOf H hH⟫| := by
    intro H hH
    have hn_mem : normOf H hH ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
      simp [(hnormOf_spec H hH).1]
    rcases mem_iUnion₂.mp (hNets'_cov hn_mem) with ⟨u, hu, hdist⟩
    refine ⟨u, hu, ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hdist
    have hu_norm : ‖u‖ = 1 := hNets'_sub u hu
    have hn_norm : ‖normOf H hH‖ = 1 := (hnormOf_spec H hH).1
    have hdiff_inner : ⟪u, normOf H hH⟫ = 1 - ‖normOf H hH - u‖ ^ 2 / 2 := by
      have hsq := norm_sub_sq_real (normOf H hH) u
      rw [hn_norm, hu_norm, real_inner_comm] at hsq
      linarith
    have hr_lt : r ^ 2 / 2 ≤ 1 - Real.cos (θ / 2) := by
      have hcos2 : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
        have h := Real.cos_two_mul (θ / 2)
        have h2 : 2 * (θ / 2) = θ := by ring
        rwa [h2] at h
      have hcos_half_ge : 1 / 2 ≤ Real.cos (θ / 2) := by
        have hle := Real.cos_le_cos_of_nonneg_of_le_pi (x := θ / 2) (y := Real.pi / 3)
          hhalf_pos.le (by linarith [Real.pi_pos]) (by linarith [hθpi])
        rwa [Real.cos_pi_div_three] at hle
      have hcos_half_le1 : Real.cos (θ / 2) ≤ 1 := Real.cos_le_one (θ / 2)
      have hr_le : r ≤ 3 * (1 - Real.cos (θ / 2)) / 2 := by
        dsimp [r]
        nlinarith
      have hr_nn : 0 ≤ r := hr_pos.le
      nlinarith
    have hge : Real.cos (θ / 2) ≤ ⟪u, normOf H hH⟫ := by
      nlinarith [sq_nonneg ‖normOf H hH - u‖, norm_nonneg (normOf H hH - u)]
    exact le_trans hge (le_abs_self _)
  -- Pigeonhole over `u ∈ Nets'`
  let capSet : EuclideanSpace ℝ (Fin 3) → Finset (Polygon (EuclideanSpace ℝ (Fin 3)) 6) :=
    fun u ↦ F.attach.filter (fun p ↦ Real.cos (θ / 2) ≤ |⟪u, normOf p.1 p.2⟫|) |>.image Subtype.val
  have hsum_ge : F.card ≤ ∑ u ∈ Nets', (capSet u).card := by
    calc
      F.card = F.attach.card := (Finset.card_attach).symm
      _ ≤ (Nets'.biUnion fun u ↦
            F.attach.filter (fun p ↦ Real.cos (θ / 2) ≤ |⟪u, normOf p.1 p.2⟫|)).card := by
          refine Finset.card_le_card fun p _ ↦ ?_
          obtain ⟨u, hu, hcap⟩ := hcov_H p.1 p.2
          exact Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hcap⟩⟩
      _ ≤ ∑ u ∈ Nets',
            (F.attach.filter (fun p ↦ Real.cos (θ / 2) ≤ |⟪u, normOf p.1 p.2⟫|)).card :=
          Finset.card_biUnion_le
      _ = ∑ u ∈ Nets', (capSet u).card := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          exact (Finset.card_image_of_injective _ Subtype.val_injective).symm
  obtain ⟨N₀, hN₀_mem, hN₀_max⟩ :
      ∃ u ∈ Nets', F.card ≤ Nets'.card * (capSet u).card := by
    by_contra! hall
    have hlt : ∑ u ∈ Nets', (capSet u).card < F.card := by
      have hne : Nets'.Nonempty := ⟨e₀, Finset.mem_insert_self _ _⟩
      have hsum_lt : ∑ u ∈ Nets', (Nets'.card * (capSet u).card) <
          ∑ _u ∈ Nets', F.card :=
        Finset.sum_lt_sum_of_nonempty hne fun u hu ↦ hall u hu
      rw [← Finset.mul_sum, Finset.sum_const, smul_eq_mul] at hsum_lt
      have hpos_card : 0 < Nets'.card := Finset.card_pos.mpr hne
      exact Nat.lt_of_mul_lt_mul_left hsum_lt
    linarith
  have hN₀_norm : ‖N₀‖ = 1 := hNets'_sub N₀ hN₀_mem
  let diffs : Finset (EuclideanSpace ℝ (Fin 3)) :=
    (S.offDiag).image fun p ↦ p.1 - p.2
  have hdiffs_ne : ∀ d ∈ diffs, d ≠ 0 := by
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨p, hp, rfl⟩
    exact sub_ne_zero.mpr (Finset.mem_offDiag.mp hp).2.2
  let normals : Finset (EuclideanSpace ℝ (Fin 3)) :=
    ((S ×ˢ (S ×ˢ S)).image fun t ↦ cross3 (t.2.1 - t.1) (t.2.2 - t.1)).filter fun v ↦ v ≠ 0
  have hnormals_ne : ∀ v ∈ normals, v ≠ 0 := fun _ hv ↦ (Finset.mem_filter.mp hv).2
  obtain ⟨N, hN_norm, hN_dist, hN_avoid, hN_orth_avoid⟩ :=
    exists_perturbation_avoiding hN₀_norm hr_pos diffs hdiffs_ne normals hnormals_ne
  obtain ⟨e₁, e₂, he₁, he₂, h12, h1N, h2N⟩ := exists_orthonormal_with_third hN_norm
  refine ⟨e₁, e₂, N, capSet N₀, he₁, he₂, h12, hN_norm, h1N, h2N, ?_, hN₀_max, ?_, ?_, ?_⟩
  · intro H hH
    rcases Finset.mem_image.mp hH with ⟨p, _, rfl⟩
    exact p.2
  · intro P hP Q hQ hproj_eq
    by_contra hne
    have hd_mem : P - Q ∈ diffs :=
      Finset.mem_image.mpr ⟨(P, Q), Finset.mem_offDiag.mpr ⟨hP, hQ, hne⟩, rfl⟩
    have hproj0 : orthoProjVec N (P - Q) = 0 := by
      rw [← liftPlane2_orthoProj2 he₁ he₂ hN_norm h12 h1N h2N]
      have hlin : orthoProj2 e₁ e₂ (P - Q) = 0 := by
        change orthoProj2Linear e₁ e₂ (P - Q) = 0
        rw [map_sub]
        exact sub_eq_zero.mpr hproj_eq
      rw [hlin]
      simp [liftPlane2]
    have hsub : P - Q = ⟪N, P - Q⟫ • N := by
      dsimp [orthoProjVec] at hproj0
      exact sub_eq_zero.mp hproj0
    exact hN_avoid (P - Q) hd_mem ⟪N, P - Q⟫ hsub
  · intro P hP Q hQ R hR harea0
    by_cases hcross : cross3 (Q - P) (R - P) = 0
    · exact collinear_of_cross3_eq_zero hcross
    · exfalso
      have hv_mem : cross3 (Q - P) (R - P) ∈ normals :=
        Finset.mem_filter.mpr
          ⟨Finset.mem_image.mpr ⟨(P, (Q, R)),
            Finset.mem_product.mpr ⟨hP, Finset.mem_product.mpr ⟨hQ, hR⟩⟩, rfl⟩, hcross⟩
      have hNv_ne : ⟪N, cross3 (Q - P) (R - P)⟫ ≠ 0 := hN_orth_avoid _ hv_mem
      let u := Q - P
      let v := R - P
      let u₂ := orthoProj2 e₁ e₂ u
      let v₂ := orthoProj2 e₁ e₂ v
      have hu₂_eq : u₂ = orthoProj2 e₁ e₂ Q - orthoProj2 e₁ e₂ P := by
        change orthoProj2Linear e₁ e₂ (Q - P) = _
        rw [map_sub]
        rfl
      have hv₂_eq : v₂ = orthoProj2 e₁ e₂ R - orthoProj2 e₁ e₂ P := by
        change orthoProj2Linear e₁ e₂ (R - P) = _
        rw [map_sub]
        rfl
      have hdet0 : u₂ 0 * v₂ 1 - u₂ 1 * v₂ 0 = 0 := by
        rw [← hu₂_eq, ← hv₂_eq, stdPlaneOrientation_areaForm_apply] at harea0
        exact harea0
      by_cases hu₂0 : u₂ = 0
      · have hu₂0' : orthoProj2 e₁ e₂ u = 0 := hu₂0
        have hproj0 : orthoProjVec N u = 0 := by
          rw [← liftPlane2_orthoProj2 he₁ he₂ hN_norm h12 h1N h2N, hu₂0']
          simp [liftPlane2]
        have huN : u = ⟪N, u⟫ • N := sub_eq_zero.mp hproj0
        have hcrossN : cross3 (⟪N, u⟫ • N) v = ⟪N, u⟫ • cross3 N v := by
          ext i; fin_cases i <;> simp [cross3] <;> ring
        have hinner0 : ⟪N, cross3 u v⟫ = 0 := by
          rw [huN, hcrossN, real_inner_smul_right, inner_self_cross3_left, mul_zero]
        exact hNv_ne hinner0
      · have hu₂_sq : ⟪u₂, u₂⟫ ≠ 0 := inner_self_ne_zero.mpr hu₂0
        let c : ℝ := ⟪u₂, v₂⟫ / ⟪u₂, u₂⟫
        have hv₂_rel : v₂ = c • u₂ := by
          ext i
          have hu₂_sum : ⟪u₂, u₂⟫ = u₂ 0 * u₂ 0 + u₂ 1 * u₂ 1 := by
            rw [PiLp.inner_apply, Fin.sum_univ_two]; simp; ring
          have huv₂_sum : ⟪u₂, v₂⟫ = u₂ 0 * v₂ 0 + u₂ 1 * v₂ 1 := by
            rw [PiLp.inner_apply, Fin.sum_univ_two]; simp; ring
          fin_cases i
          · simp only [Fin.zero_eta, Fin.isValue, PiLp.smul_apply, smul_eq_mul, c]
            rw [div_mul_eq_mul_div, eq_div_iff hu₂_sq, hu₂_sum, huv₂_sum]
            linear_combination -u₂ 1 * hdet0
          · simp only [Fin.mk_one, Fin.isValue, PiLp.smul_apply, smul_eq_mul, c]
            rw [div_mul_eq_mul_div, eq_div_iff hu₂_sq, hu₂_sum, huv₂_sum]
            linear_combination u₂ 0 * hdet0
        have hproj_diff0 : orthoProjVec N (v - c • u) = 0 := by
          rw [← liftPlane2_orthoProj2 he₁ he₂ hN_norm h12 h1N h2N]
          have hlin : orthoProj2 e₁ e₂ (v - c • u) = 0 := by
            change orthoProj2Linear e₁ e₂ (v - c • u) = 0
            rw [map_sub, map_smul]
            exact sub_eq_zero.mpr hv₂_rel
          rw [hlin]
          simp [liftPlane2]
        let d : ℝ := ⟪N, v - c • u⟫
        have hv_decomp : v = c • u + d • N := by
          have h1 : (v - c • u) - d • N = 0 := hproj_diff0
          calc
            v = ((v - c • u) - d • N) + (c • u + d • N) := by abel
            _ = c • u + d • N := by rw [h1, zero_add]
        have hcross_eq : cross3 u v = d • cross3 u N := by
          rw [hv_decomp, cross3_add_right, cross3_smul_right, cross3_smul_right,
            cross3_self, smul_zero, zero_add]
        have hinner0 : ⟪N, cross3 u v⟫ = 0 := by
          rw [hcross_eq, real_inner_smul_right, inner_self_cross3_right, mul_zero]
        exact hNv_ne hinner0
  · intro H hH
    rcases Finset.mem_image.mp hH with ⟨p, hp, rfl⟩
    have hcap0 : Real.cos (θ / 2) ≤ |⟪N₀, normOf p.1 p.2⟫| :=
      (Finset.mem_filter.mp hp).2
    have hn_norm : ‖normOf p.1 p.2‖ = 1 := (hnormOf_spec p.1 p.2).1
    have hcos_N : Real.cos θ ≤ |⟪N, normOf p.1 p.2⟫| := by
      have hcs : |⟪N - N₀, normOf p.1 p.2⟫| ≤ r := by
        calc
          |⟪N - N₀, normOf p.1 p.2⟫| ≤ ‖N - N₀‖ * ‖normOf p.1 p.2‖ :=
            abs_real_inner_le_norm _ _
          _ = ‖N - N₀‖ := by rw [hn_norm, mul_one]
          _ ≤ r := hN_dist.le
      have htri : |⟪N₀, normOf p.1 p.2⟫| ≤
          |⟪N, normOf p.1 p.2⟫| + |⟪N - N₀, normOf p.1 p.2⟫| := by
        have hsum : ⟪N₀, normOf p.1 p.2⟫ =
            ⟪N, normOf p.1 p.2⟫ - ⟪N - N₀, normOf p.1 p.2⟫ := by
          rw [inner_sub_left]; ring
        rw [hsum]
        exact abs_sub _ _
      dsimp [r] at hcs
      linarith
    exact isFatHexagon_orthoProj hc hα0 hαpi hθ0.le hθpi (hF p.1 p.2).1
      he₁ he₂ hN_norm h12 h1N h2N (normOf p.1 p.2) hn_norm (hnormOf_spec p.1 p.2).2 hcos_N

end Papers.arxiv_1705_01272
