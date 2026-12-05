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

public import Papers.arxiv_1705_01272.SimilarSlopeRemoval

import PaperLib.Geometry.Polygon.Convex.FanDissection
import PaperLib.Geometry.Polygon.SignedArea
import Mathlib.Geometry.Euclidean.Triangle

/-!
# Planar Cone Geometry and Inscribed Triangle Angles for Fat Hexagons

This module provides the two-dimensional wedge, ray-crossing, and corner-angle bounds needed for
the unprojection argument in Section 3 of József Solymosi and Ching Wong,
*Intersecting hexagons in 3-space* (`arXiv:1705.01272v3`, `Hexagons.tex`, lines 217–221):

1. **Inscribed triangle angle bound (`inscribedAngleLowerBound`,
   `corner_and_inscribed_angles_at_zero`)**: in any strictly positively convex `(c', α')`-fat
   hexagon `Q` in `ℝ²` with odd-index angles at `{1, 3, 5}`, the corner angles
   `∠ (Q 1) (Q 0) (Q 2)` and `∠ (Q 5) (Q 0) (Q 4)` are at least
   `planarCornerAngleLowerBound c' α'`, and the inscribed angle `∠ (Q 2) (Q 0) (Q 4)` is at
   least `inscribedAngleLowerBound c' α' = planarCornerAngleLowerBound (1 + 3 * c') (α' / 2)`.
2. **Planar wedge stability and ray crossing (`angle_add_of_areaForm_pos`,
   `areaForm_pos_of_angle_close`, `areaForm_pos_of_angle_close_left`,
   `ray_meets_openSegment_of_areaForm`, `ray_mem_interior_hull_of_cone`)**: small angular
   perturbations preserve positive `areaForm` orientation, and rays inside a corner cone meet
   opposite chords and enter `interior (Q.hull ℝ)`.

## References

* J. Solymosi and C. Wong, *Intersecting hexagons in 3-space*, `arXiv:1705.01272v3`, Section 3.
-/

public section

open Set Finset EuclideanGeometry
open scoped RealInnerProductSpace EuclideanGeometry

namespace Papers.arxiv_1705_01272

/-- Lower bound `arctan (sin (α' / 2) / (1 + 3 * c' + cos (α' / 2)))` on the interior angles
of the inscribed odd-vertex triangle `△ (Q 0) (Q 2) (Q 4)` of a planar `(c', α')`-fat hexagon. -/
noncomputable def inscribedAngleLowerBound (c' α' : ℝ) : ℝ :=
  planarCornerAngleLowerBound (1 + 3 * c') (α' / 2)

theorem inscribedAngleLowerBound_pos {c' α' : ℝ}
    (hc' : 1 ≤ c') (hα'0 : 0 < α') (hα'pi : α' < Real.pi / 2) :
    0 < inscribedAngleLowerBound c' α' :=
  planarCornerAngleLowerBound_pos (by linarith) (half_pos hα'0) (by linarith)

theorem inscribedAngleLowerBound_lt_pi_div_two (c' α' : ℝ) :
    inscribedAngleLowerBound c' α' < Real.pi / 2 :=
  planarCornerAngleLowerBound_lt_pi_div_two _ _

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
    w = ⟪u, w⟫ • u + ⟪rot2 u, w⟫ • rot2 u ∧
      ⟪u, w⟫ ^ 2 + ⟪rot2 u, w⟫ ^ 2 = ‖w‖ ^ 2 := by
  have hu_sq : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    have h := congrArg (· ^ 2) hu
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at h
    linarith
  have hdecomp : w = ⟪u, w⟫ • u + ⟪rot2 u, w⟫ • rot2 u := by
    ext m
    fin_cases m
    · simp [PiLp.inner_apply, Fin.sum_univ_two, rot2, RCLike.inner_apply]
      linear_combination -(w 0) * hu_sq
    · simp [PiLp.inner_apply, Fin.sum_univ_two, rot2, RCLike.inner_apply]
      linear_combination -(w 1) * hu_sq
  refine ⟨hdecomp, ?_⟩
  have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) hdecomp
  have horth : ⟪⟪u, w⟫ • u, ⟪rot2 u, w⟫ • rot2 u⟫ = 0 := by
    rw [real_inner_smul_left, real_inner_smul_right, inner_self_rot2_zero, mul_zero, mul_zero]
  rw [norm_add_sq_real, horth, norm_smul, norm_smul, hu, norm_rot2_eq, hu,
    Real.norm_eq_abs, Real.norm_eq_abs] at h1
  nlinarith [sq_abs ⟪u, w⟫, sq_abs ⟪rot2 u, w⟫]

/-- Additivity of unoriented planar angles for positively oriented triples `(u, v, w)` with
`areaForm u v > 0`, `areaForm v w > 0`, and `areaForm u w > 0`. -/
theorem angle_add_of_areaForm_pos {u v w : EuclideanSpace ℝ (Fin 2)}
    (huv : 0 < stdPlaneOrientation.areaForm u v)
    (hvw : 0 < stdPlaneOrientation.areaForm v w)
    (huw : 0 < stdPlaneOrientation.areaForm u w) :
    InnerProductGeometry.angle u v + InnerProductGeometry.angle v w =
      InnerProductGeometry.angle u w := by
  have hu : u ≠ 0 := by rintro rfl; simp at huv
  have hv : v ≠ 0 := by rintro rfl; simp at huv
  have hw : w ≠ 0 := by rintro rfl; simp at hvw
  have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw
  let u₁ := (‖u‖)⁻¹ • u
  let v₁ := (‖v‖)⁻¹ • v
  let w₁ := (‖w‖)⁻¹ • w
  have hu₁ : ‖u₁‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hun), inv_mul_cancel₀ hun.ne']
  have hv₁ : ‖v₁‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hvn), inv_mul_cancel₀ hvn.ne']
  have hw₁ : ‖w₁‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hwn), inv_mul_cancel₀ hwn.ne']
  let α₁ := InnerProductGeometry.angle u v
  let α₂ := InnerProductGeometry.angle v w
  let α₃ := InnerProductGeometry.angle u w
  have hα₁_nn : 0 ≤ α₁ := InnerProductGeometry.angle_nonneg u v
  have hα₁_pi : α₁ ≤ Real.pi := InnerProductGeometry.angle_le_pi u v
  have hα₂_nn : 0 ≤ α₂ := InnerProductGeometry.angle_nonneg v w
  have hα₂_pi : α₂ ≤ Real.pi := InnerProductGeometry.angle_le_pi v w
  have hα₃_nn : 0 ≤ α₃ := InnerProductGeometry.angle_nonneg u w
  have hα₃_pi : α₃ ≤ Real.pi := InnerProductGeometry.angle_le_pi u w
  have hcos₁ : ⟪v₁, u₁⟫ = Real.cos α₁ := by
    have hc : Real.cos α₁ = ⟪u, v⟫ / (‖u‖ * ‖v‖) := InnerProductGeometry.cos_angle u v
    dsimp [u₁, v₁]
    rw [real_inner_smul_left, real_inner_smul_right, hc, real_inner_comm u v]
    field_simp [hun.ne', hvn.ne']
  have hcos₂ : ⟪v₁, w₁⟫ = Real.cos α₂ := by
    have hc : Real.cos α₂ = ⟪v, w⟫ / (‖v‖ * ‖w‖) := InnerProductGeometry.cos_angle v w
    dsimp [v₁, w₁]
    rw [real_inner_smul_left, real_inner_smul_right, hc]
    field_simp [hvn.ne', hwn.ne']
  have hcos₃ : ⟪u₁, w₁⟫ = Real.cos α₃ := by
    have hc : Real.cos α₃ = ⟪u, w⟫ / (‖u‖ * ‖w‖) := InnerProductGeometry.cos_angle u w
    dsimp [u₁, w₁]
    rw [real_inner_smul_left, real_inner_smul_right, hc]
    field_simp [hun.ne', hwn.ne']
  have hsin₁_neg : ⟪rot2 v₁, u₁⟫ < 0 := by
    have h1 : 0 < stdPlaneOrientation.areaForm u₁ v₁ := by
      dsimp [u₁, v₁]
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      exact mul_pos (inv_pos.mpr hvn) (mul_pos (inv_pos.mpr hun) huv)
    rw [stdPlaneOrientation.areaForm_swap, areaForm_eq_inner_rot2] at h1
    linarith
  have hsin₂_pos : 0 < ⟪rot2 v₁, w₁⟫ := by
    have h1 : 0 < stdPlaneOrientation.areaForm v₁ w₁ := by
      dsimp [v₁, w₁]
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      exact mul_pos (inv_pos.mpr hwn) (mul_pos (inv_pos.mpr hvn) hvw)
    rwa [areaForm_eq_inner_rot2] at h1
  have hsin₃_pos : 0 < ⟪rot2 u₁, w₁⟫ := by
    have h1 : 0 < stdPlaneOrientation.areaForm u₁ w₁ := by
      dsimp [u₁, w₁]
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      exact mul_pos (inv_pos.mpr hwn) (mul_pos (inv_pos.mpr hun) huw)
    rwa [areaForm_eq_inner_rot2] at h1
  have hsin₁ : ⟪rot2 v₁, u₁⟫ = -Real.sin α₁ := by
    have hsq : ⟪rot2 v₁, u₁⟫ ^ 2 = Real.sin α₁ ^ 2 := by
      have h1 := (decomp_rot2 hv₁ u₁).2
      rw [hu₁, one_pow, hcos₁] at h1
      have hsc := Real.sin_sq_add_cos_sq α₁
      linarith
    have hsin_nn : 0 ≤ Real.sin α₁ := Real.sin_nonneg_of_mem_Icc ⟨hα₁_nn, hα₁_pi⟩
    have hneg : -⟪rot2 v₁, u₁⟫ = Real.sin α₁ :=
      (sq_eq_sq₀ (by linarith) hsin_nn).mp (by linarith)
    linarith
  have hsin₂ : ⟪rot2 v₁, w₁⟫ = Real.sin α₂ := by
    have hsq : ⟪rot2 v₁, w₁⟫ ^ 2 = Real.sin α₂ ^ 2 := by
      have h1 := (decomp_rot2 hv₁ w₁).2
      rw [hw₁, one_pow, hcos₂] at h1
      have hsc := Real.sin_sq_add_cos_sq α₂
      linarith
    have hsin_nn : 0 ≤ Real.sin α₂ := Real.sin_nonneg_of_mem_Icc ⟨hα₂_nn, hα₂_pi⟩
    exact (sq_eq_sq₀ hsin₂_pos.le hsin_nn).mp hsq
  obtain ⟨hu_dec, _⟩ := decomp_rot2 hv₁ u₁
  obtain ⟨hw_dec, _⟩ := decomp_rot2 hv₁ w₁
  have hv₁sq : ⟪v₁, v₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hv₁, one_pow]
  have hrv₁sq : ⟪rot2 v₁, rot2 v₁⟫ = 1 := by rw [inner_rot2_rot2, hv₁sq]
  have horth1 : ⟪v₁, rot2 v₁⟫ = 0 := inner_self_rot2_zero v₁
  have horth2 : ⟪rot2 v₁, v₁⟫ = 0 := by rw [real_inner_comm]; exact horth1
  have hsin₁' : Real.sin α₁ = -⟪rot2 v₁, u₁⟫ := by linarith
  have hcos_sum : Real.cos (α₁ + α₂) = Real.cos α₃ := by
    rw [Real.cos_add, ← hcos₁, ← hcos₂, hsin₁', ← hsin₂, ← hcos₃]
    calc
      ⟪v₁, u₁⟫ * ⟪v₁, w₁⟫ - (-⟪rot2 v₁, u₁⟫) * ⟪rot2 v₁, w₁⟫
          = ⟪⟪v₁, u₁⟫ • v₁ + ⟪rot2 v₁, u₁⟫ • rot2 v₁,
              ⟪v₁, w₁⟫ • v₁ + ⟪rot2 v₁, w₁⟫ • rot2 v₁⟫ := by
            simp only [inner_add_left, inner_add_right, real_inner_smul_left,
              real_inner_smul_right, hv₁sq, hrv₁sq, horth1, horth2]
            ring
      _ = ⟪u₁, w₁⟫ := by rw [← hu_dec, ← hw_dec]
  have hsin_sum : 0 < Real.sin (α₁ + α₂) := by
    rw [Real.sin_add, ← hcos₁, ← hcos₂, hsin₁', ← hsin₂]
    have hv₁_sq : v₁ 0 ^ 2 + v₁ 1 ^ 2 = 1 := by
      have h := congrArg (· ^ 2) hv₁
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at h
      linarith
    have hrot_u : rot2 u₁ = ⟪v₁, u₁⟫ • rot2 v₁ - ⟪rot2 v₁, u₁⟫ • v₁ := by
      ext m
      fin_cases m
      · simp [rot2, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply]
        linear_combination (u₁ 1) * hv₁_sq
      · simp [rot2, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply]
        linear_combination -(u₁ 0) * hv₁_sq
    have hexp : ⟪rot2 u₁, w₁⟫ =
        (-⟪rot2 v₁, u₁⟫) * ⟪v₁, w₁⟫ + ⟪v₁, u₁⟫ * ⟪rot2 v₁, w₁⟫ := by
      rw [hrot_u]
      conv_lhs => rhs; rw [hw_dec]
      simp only [inner_sub_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        hv₁sq, hrv₁sq, horth1, horth2]
      ring
    linarith
  have hsum_pos : 0 < α₁ + α₂ := by
    by_contra hle
    have h0 : α₁ = 0 ∧ α₂ = 0 := ⟨by linarith, by linarith⟩
    rw [h0.1, h0.2, add_zero, Real.sin_zero] at hsin_sum
    exact lt_irrefl 0 hsin_sum
  have hsum_lt_pi : α₁ + α₂ < Real.pi := by
    by_contra hge
    push Not at hge
    have hsub_nn : 0 ≤ Real.sin (α₁ + α₂ - Real.pi) :=
      Real.sin_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
    rw [Real.sin_sub_pi] at hsub_nn
    linarith
  exact Real.injOn_cos ⟨hsum_pos.le, hsum_lt_pi.le⟩ ⟨hα₃_nn, hα₃_pi⟩ hcos_sum

/-- Perturbing the second argument `w` of a positively oriented pair `(u, w)` (`areaForm u w > 0`)
by an angle `≤ φ` preserves `areaForm u v > 0` whenever `InnerProductGeometry.angle u w` lies in
`[2 * φ, π - 2 * φ]`. -/
theorem areaForm_pos_of_angle_close {u w v : EuclideanSpace ℝ (Fin 2)} {φ : ℝ}
    (hφ0 : 0 < φ) (hφpi : φ < Real.pi / 4)
    (huw_pos : 0 < stdPlaneOrientation.areaForm u w)
    (hlo : 2 * φ ≤ InnerProductGeometry.angle u w)
    (hhi : InnerProductGeometry.angle u w ≤ Real.pi - 2 * φ)
    (hv : v ≠ 0) (hclose : InnerProductGeometry.angle w v ≤ φ) :
    0 < stdPlaneOrientation.areaForm u v := by
  have hu : u ≠ 0 := by rintro rfl; simp at huw_pos
  have hw : w ≠ 0 := by rintro rfl; simp at huw_pos
  have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let u₁ := (‖u‖)⁻¹ • u
  let w₁ := (‖w‖)⁻¹ • w
  let v₁ := (‖v‖)⁻¹ • v
  have hu₁ : ‖u₁‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hun), inv_mul_cancel₀ hun.ne']
  have hw₁ : ‖w₁‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hwn), inv_mul_cancel₀ hwn.ne']
  have hv₁ : ‖v₁‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hvn), inv_mul_cancel₀ hvn.ne']
  let β := InnerProductGeometry.angle u w
  have hβ_pos : 0 < β := by linarith
  have hβ_lt_pi : β < Real.pi := by linarith
  have hcos_uw : ⟪u₁, w₁⟫ = Real.cos β := by
    have hc : Real.cos β = ⟪u, w⟫ / (‖u‖ * ‖w‖) := InnerProductGeometry.cos_angle u w
    dsimp [u₁, w₁]
    rw [real_inner_smul_left, real_inner_smul_right, hc]
    field_simp [hun.ne', hwn.ne']
  have hsin_uw_pos : 0 < ⟪rot2 u₁, w₁⟫ := by
    rw [← areaForm_eq_inner_rot2]
    dsimp [u₁, w₁]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    exact mul_pos (inv_pos.mpr hwn) (mul_pos (inv_pos.mpr hun) huw_pos)
  have hsin_uw : ⟪rot2 u₁, w₁⟫ = Real.sin β := by
    have hsq : ⟪rot2 u₁, w₁⟫ ^ 2 = Real.sin β ^ 2 := by
      have h1 := (decomp_rot2 hu₁ w₁).2
      rw [hw₁, one_pow, hcos_uw] at h1
      have hsc := Real.sin_sq_add_cos_sq β
      linarith
    have hsin_nn : 0 ≤ Real.sin β := Real.sin_nonneg_of_mem_Icc ⟨hβ_pos.le, hβ_lt_pi.le⟩
    exact (sq_eq_sq₀ hsin_uw_pos.le hsin_nn).mp hsq
  have hcos_wv : Real.cos φ ≤ ⟪w₁, v₁⟫ := by
    have hc : Real.cos (InnerProductGeometry.angle w v) = ⟪w₁, v₁⟫ := by
      rw [InnerProductGeometry.cos_angle]
      dsimp [w₁, v₁]
      rw [real_inner_smul_left, real_inner_smul_right]
      field_simp [hwn.ne', hvn.ne']
    rw [← hc]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (InnerProductGeometry.angle_nonneg _ _)
      (by linarith [Real.pi_pos]) hclose
  obtain ⟨hv_dec, hv_par⟩ := decomp_rot2 hw₁ v₁
  rw [hv₁, one_pow] at hv_par
  have hsin_φ_nn : 0 ≤ Real.sin φ := Real.sin_nonneg_of_mem_Icc ⟨hφ0.le, by linarith [Real.pi_pos]⟩
  have hcos_φ_pos : 0 < Real.cos φ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hperp_sq : ⟪rot2 w₁, v₁⟫ ^ 2 ≤ Real.sin φ ^ 2 := by
    have hsc := Real.sin_sq_add_cos_sq φ
    have h1 : Real.cos φ ^ 2 ≤ ⟪w₁, v₁⟫ ^ 2 := by
      simpa only [sq] using mul_self_le_mul_self hcos_φ_pos.le hcos_wv
    linarith
  have habs_perp : |⟪rot2 w₁, v₁⟫| ≤ Real.sin φ := by
    nlinarith [abs_nonneg ⟪rot2 w₁, v₁⟫, sq_abs ⟪rot2 w₁, v₁⟫]
  have hrot_inner : ⟪rot2 u₁, rot2 w₁⟫ = Real.cos β := by
    rw [inner_rot2_rot2, hcos_uw]
  have hexp : ⟪rot2 u₁, v₁⟫ =
      ⟪w₁, v₁⟫ * Real.sin β + ⟪rot2 w₁, v₁⟫ * Real.cos β := by
    calc
      ⟪rot2 u₁, v₁⟫ = ⟪rot2 u₁, ⟪w₁, v₁⟫ • w₁ + ⟪rot2 w₁, v₁⟫ • rot2 w₁⟫ := by
          conv_lhs => rw [hv_dec]
      _ = ⟪w₁, v₁⟫ * ⟪rot2 u₁, w₁⟫ + ⟪rot2 w₁, v₁⟫ * ⟪rot2 u₁, rot2 w₁⟫ := by
          simp only [inner_add_right, real_inner_smul_right]
      _ = ⟪w₁, v₁⟫ * Real.sin β + ⟪rot2 w₁, v₁⟫ * Real.cos β := by
          rw [hsin_uw, hrot_inner]
  have hsin_β_pos : 0 < Real.sin β := Real.sin_pos_of_mem_Ioo ⟨hβ_pos, hβ_lt_pi⟩
  have h1_pos : 0 < ⟪rot2 u₁, v₁⟫ := by
    by_cases hcos_β_nn : 0 ≤ Real.cos β
    · have h1 : Real.cos φ * Real.sin β ≤ ⟪w₁, v₁⟫ * Real.sin β :=
        mul_le_mul_of_nonneg_right hcos_wv hsin_β_pos.le
      have h2 : -Real.sin φ * Real.cos β ≤ ⟪rot2 w₁, v₁⟫ * Real.cos β := by
        have hlo' := (abs_le.mp habs_perp).1
        nlinarith
      have hsin_sub : 0 < Real.sin (β - φ) :=
        Real.sin_pos_of_mem_Ioo ⟨by linarith, by linarith [Real.pi_pos]⟩
      rw [Real.sin_sub] at hsin_sub
      linarith
    · push Not at hcos_β_nn
      have h1 : Real.cos φ * Real.sin β ≤ ⟪w₁, v₁⟫ * Real.sin β :=
        mul_le_mul_of_nonneg_right hcos_wv hsin_β_pos.le
      have h2 : Real.sin φ * Real.cos β ≤ ⟪rot2 w₁, v₁⟫ * Real.cos β := by
        have hhi' := (abs_le.mp habs_perp).2
        nlinarith
      have hsin_add : 0 < Real.sin (β + φ) :=
        Real.sin_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
      rw [Real.sin_add] at hsin_add
      linarith
  have harea1 : 0 < stdPlaneOrientation.areaForm u₁ v₁ := by
    rwa [areaForm_eq_inner_rot2]
  have hu_eq : u = ‖u‖ • u₁ := by
    dsimp [u₁]
    rw [smul_smul, mul_inv_cancel₀ hun.ne', one_smul]
  have hv_eq : v = ‖v‖ • v₁ := by
    dsimp [v₁]
    rw [smul_smul, mul_inv_cancel₀ hvn.ne', one_smul]
  rw [hu_eq, hv_eq]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  exact mul_pos hvn (mul_pos hun harea1)

/-- Symmetric version of `areaForm_pos_of_angle_close` perturbing the first argument `u`. -/
theorem areaForm_pos_of_angle_close_left {u w v : EuclideanSpace ℝ (Fin 2)} {φ : ℝ}
    (hφ0 : 0 < φ) (hφpi : φ < Real.pi / 4)
    (huw_pos : 0 < stdPlaneOrientation.areaForm u w)
    (hlo : 2 * φ ≤ InnerProductGeometry.angle u w)
    (hhi : InnerProductGeometry.angle u w ≤ Real.pi - 2 * φ)
    (hv : v ≠ 0) (hclose : InnerProductGeometry.angle u v ≤ φ) :
    0 < stdPlaneOrientation.areaForm v w := by
  have hneg_uw : 0 < stdPlaneOrientation.areaForm w (-u) := by
    rw [map_neg, stdPlaneOrientation.areaForm_swap, neg_neg]
    exact huw_pos
  have hang_neg : InnerProductGeometry.angle w (-u) = Real.pi - InnerProductGeometry.angle u w := by
    rw [InnerProductGeometry.angle_neg_right, InnerProductGeometry.angle_comm]
  have hclose_neg : InnerProductGeometry.angle (-u) (-v) ≤ φ := by
    rwa [InnerProductGeometry.angle_neg_neg]
  have hres := areaForm_pos_of_angle_close hφ0 hφpi hneg_uw
    (by linarith) (by linarith) (neg_ne_zero.mpr hv) hclose_neg
  rwa [map_neg, stdPlaneOrientation.areaForm_swap, neg_neg] at hres

/-- If `v` lies strictly inside the open cone spanned by `(B - A, C - A)` (`areaForm (B - A) v > 0`
and `areaForm v (C - A) > 0` with `areaForm (B - A) (C - A) > 0`), then the open ray
`A + ℝ_{>0} • v` intersects `openSegment ℝ B C`. -/
theorem ray_meets_openSegment_of_areaForm {A B C v : EuclideanSpace ℝ (Fin 2)}
    (hBC : 0 < stdPlaneOrientation.areaForm (B - A) (C - A))
    (hBv : 0 < stdPlaneOrientation.areaForm (B - A) v)
    (hvC : 0 < stdPlaneOrientation.areaForm v (C - A)) :
    ∃ (s : ℝ), 0 < s ∧ A + s • v ∈ openSegment ℝ B C := by
  let u := B - A
  let w := C - A
  let Δ := stdPlaneOrientation.areaForm u w
  let a := stdPlaneOrientation.areaForm v w / Δ
  let b := stdPlaneOrientation.areaForm u v / Δ
  have ha : 0 < a := div_pos hvC hBC
  have hb : 0 < b := div_pos hBv hBC
  have hv_comb : v = a • u + b • w := by
    have h1m := stdPlaneOrientation_areaForm_apply u w
    have h2m := stdPlaneOrientation_areaForm_apply v w
    have h3m := stdPlaneOrientation_areaForm_apply u v
    have hΔ' : u 0 * w 1 - u 1 * w 0 ≠ 0 := by linarith
    have hΔ'' : w 1 * u 0 - w 0 * u 1 ≠ 0 := by
      intro h0; apply hΔ'; linarith
    ext m
    fin_cases m
    · simp only [Fin.zero_eta, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, a, b, Δ]
      rw [h1m, h2m, h3m]
      field_simp [hΔ', hΔ'']
      ring
    · simp only [Fin.mk_one, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, a, b, Δ]
      rw [h1m, h2m, h3m]
      field_simp [hΔ', hΔ'']
      ring
  have hab : 0 < a + b := add_pos ha hb
  let s := (a + b)⁻¹
  refine ⟨s, inv_pos.mpr hab, a / (a + b), b / (a + b), div_pos ha hab, div_pos hb hab, ?_, ?_⟩
  · field_simp [hab.ne']
  · calc
      (a / (a + b)) • B + (b / (a + b)) • C
          = (a / (a + b) + b / (a + b)) • A +
              (a / (a + b)) • u + (b / (a + b)) • w := by
            dsimp [u, w]
            module
      _ = (1 : ℝ) • A + s • (a • u + b • w) := by
            have h1 : a / (a + b) + b / (a + b) = 1 := by field_simp [hab.ne']
            rw [h1]
            dsimp [s]
            module
      _ = A + s • v := by rw [one_smul, ← hv_comb]

private noncomputable def edgeHalfPlaneAffineMap {E P : Type*} {n : ℕ}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (Module.finrank ℝ E = 2)] [AddTorsor E P]
    (o : Orientation ℝ E (Fin 2)) (poly : Polygon P n) (i : Fin n) : P →ᵃ[ℝ] ℝ :=
  AffineMap.mk' (fun x ↦ o.areaForm (poly.edgeVec i) (x -ᵥ poly i))
    (o.areaForm (poly.edgeVec i)) (poly i) fun x ↦ by simp

/-- If `v` lies strictly inside the open corner cone of a strictly positively convex hexagon `Q` at
`Q 0` (`areaForm (Q 1 - Q 0) v > 0` and `areaForm v (Q 5 - Q 0) > 0`), then `Q 0 + u • v` lies in
`interior (Q.hull ℝ)` for all sufficiently small `u > 0`. -/
theorem ray_mem_interior_hull_of_cone {Q : Polygon (EuclideanSpace ℝ (Fin 2)) 6}
    (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation)
    {v : EuclideanSpace ℝ (Fin 2)}
    (h1v : 0 < stdPlaneOrientation.areaForm (Q 1 - Q 0) v)
    (hv5 : 0 < stdPlaneOrientation.areaForm v (Q 5 - Q 0)) :
    ∃ u₀ : ℝ, 0 < u₀ ∧ ∀ u ∈ Ioo (0 : ℝ) u₀, Q 0 + u • v ∈ interior (Q.hull ℝ) := by
  let f : Fin 6 → ℝ → ℝ := fun i u ↦
    edgeHalfPlaneAffineMap stdPlaneOrientation Q i (Q 0 + u • v)
  have hf_cont : ∀ i : Fin 6, Continuous (f i) := fun i ↦
    (edgeHalfPlaneAffineMap stdPlaneOrientation Q i).continuous_of_finiteDimensional.comp
      (continuous_const.add (continuous_id.smul continuous_const))
  have hf_mid : ∀ i : Fin 6, i ≠ 0 → i ≠ 5 → 0 < f i 0 := by
    intro i hi0 hi5
    have hrot : finRotate 6 i ≠ 0 := by fin_cases i <;> simp_all
    have hmem := Polygon.mem_openEdgeHalfPlane_iff.mp
      (hQ.vertex_mem_openEdgeHalfPlane i 0 hi0.symm hrot.symm)
    simpa [f, edgeHalfPlaneAffineMap] using hmem
  have hex_i : ∀ i : Fin 6, ∃ δ : ℝ, 0 < δ ∧ ∀ u ∈ Ioo (0 : ℝ) δ, 0 < f i u := by
    intro i
    by_cases hi0 : i = 0
    · subst hi0
      refine ⟨1, zero_lt_one, fun u hu ↦ ?_⟩
      have hrot : finRotate 6 0 = 1 := by decide
      have hev : Q.edgeVec 0 = Q 1 - Q 0 := by
        rw [Polygon.edgeVec_def, hrot, vsub_eq_sub]
      change 0 < stdPlaneOrientation.areaForm (Q.edgeVec 0) ((Q 0 + u • v) -ᵥ Q 0)
      rw [hev, vsub_eq_sub, add_sub_cancel_left, map_smul, smul_eq_mul]
      exact mul_pos hu.1 h1v
    · by_cases hi5 : i = 5
      · subst hi5
        refine ⟨1, zero_lt_one, fun u hu ↦ ?_⟩
        have hrot : finRotate 6 5 = 0 := by decide
        have hev : Q.edgeVec 5 = Q 0 - Q 5 := by
          rw [Polygon.edgeVec_def, hrot, vsub_eq_sub]
        change 0 < stdPlaneOrientation.areaForm (Q.edgeVec 5) ((Q 0 + u • v) -ᵥ Q 5)
        have hdiff : (Q 0 + u • v) -ᵥ Q 5 = (Q 0 - Q 5) + u • v := by
          rw [vsub_eq_sub]; abel
        rw [hev, hdiff, map_add, stdPlaneOrientation.areaForm_apply_self, zero_add,
          map_smul, smul_eq_mul]
        have hswap : stdPlaneOrientation.areaForm (Q 0 - Q 5) v =
            stdPlaneOrientation.areaForm v (Q 5 - Q 0) := by
          have hneg : Q 0 - Q 5 = -(Q 5 - Q 0) := by abel
          rw [hneg, map_neg, LinearMap.neg_apply, stdPlaneOrientation.areaForm_swap]
          ring
        rw [hswap]
        exact mul_pos hu.1 hv5
      · obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
          ((isOpen_lt continuous_const (hf_cont i)).mem_nhds (hf_mid i hi0 hi5))
        refine ⟨δ, hδ, fun u hu ↦ hball ?_⟩
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hu.1]
        exact hu.2
  choose δ hδ_pos hδ_prop using hex_i
  let u₀ := min (min (min (δ 0) (δ 1)) (min (δ 2) (δ 3))) (min (δ 4) (δ 5))
  have hu₀_pos : 0 < u₀ := by
    dsimp [u₀]
    exact lt_min (lt_min (lt_min (hδ_pos 0) (hδ_pos 1)) (lt_min (hδ_pos 2) (hδ_pos 3)))
      (lt_min (hδ_pos 4) (hδ_pos 5))
  refine ⟨u₀, hu₀_pos, fun u hu ↦ ?_⟩
  rw [hQ.interior_hull_eq_iInter_openEdgeHalfPlane, mem_iInter]
  intro i
  rw [Polygon.mem_openEdgeHalfPlane_iff]
  have hu_lt : u < δ i := by
    have h1 := hu.2
    simp only [u₀, lt_min_iff] at h1
    rcases h1 with ⟨⟨⟨h0, h1⟩, ⟨h2, h3⟩⟩, ⟨h4, h5⟩⟩
    fin_cases i <;> assumption
  exact hδ_prop i u ⟨hu.1, hu_lt⟩

theorem rotate_two_posConvex {Q : Polygon (EuclideanSpace ℝ (Fin 2)) 6}
    (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation) :
    Q.rotate.rotate.IsStrictlyPosConvex stdPlaneOrientation :=
  (Polygon.isStrictlyPosConvex_rotate_iff _ Q.rotate).mpr
    ((Polygon.isStrictlyPosConvex_rotate_iff _ Q).mpr hQ)

theorem rotate_two_edgeRatios {c' : ℝ} {Q : Polygon (EuclideanSpace ℝ (Fin 2)) 6}
    (hrat : ∀ i j : Fin 6, 1 / c' ≤ Q.edgeLength i / Q.edgeLength j ∧
      Q.edgeLength i / Q.edgeLength j ≤ c') :
    ∀ i j : Fin 6, 1 / c' ≤ Q.rotate.rotate.edgeLength i / Q.rotate.rotate.edgeLength j ∧
      Q.rotate.rotate.edgeLength i / Q.rotate.rotate.edgeLength j ≤ c' := by
  intro i j
  simpa only [Polygon.edgeLength_rotate] using
    hrat (finRotate 6 (finRotate 6 i)) (finRotate 6 (finRotate 6 j))

theorem rotate_two_oddAngles {α' : ℝ} {Q : Polygon (EuclideanSpace ℝ (Fin 2)) 6}
    (hang : ∀ i ∈ ({1, 3, 5} : Finset (Fin 6)),
      α' ≤ EuclideanGeometry.angle (Q ((finRotate 6).symm i)) (Q i) (Q (finRotate 6 i)) ∧
        EuclideanGeometry.angle (Q ((finRotate 6).symm i)) (Q i) (Q (finRotate 6 i)) ≤
          Real.pi - α') :
    ∀ i ∈ ({1, 3, 5} : Finset (Fin 6)),
      α' ≤ EuclideanGeometry.angle
          (Q.rotate.rotate ((finRotate 6).symm i)) (Q.rotate.rotate i)
          (Q.rotate.rotate (finRotate 6 i)) ∧
        EuclideanGeometry.angle
          (Q.rotate.rotate ((finRotate 6).symm i)) (Q.rotate.rotate i)
          (Q.rotate.rotate (finRotate 6 i)) ≤ Real.pi - α' := by
  intro i hi
  simp only [Polygon.rotate_apply, (finRotate 6).apply_symm_apply]
  have hmem : finRotate 6 (finRotate 6 i) ∈ ({1, 3, 5} : Finset (Fin 6)) := by
    fin_cases i <;> simp_all
  have h1 := hang (finRotate 6 (finRotate 6 i)) hmem
  rwa [(finRotate 6).symm_apply_apply] at h1

/-- For a planar `(c', α')`-fat hexagon `Q` with odd-index angles at `{1, 3, 5}`, the corner
angles `∠ (Q 1) (Q 0) (Q 2)` and `∠ (Q 5) (Q 0) (Q 4)` are at least
`planarCornerAngleLowerBound c' α'`, and the inscribed triangle angle `∠ (Q 2) (Q 0) (Q 4)`
is at least `inscribedAngleLowerBound c' α'`. -/
theorem corner_and_inscribed_angles_at_zero {c' α' : ℝ}
    (hc' : 1 ≤ c') (hα'0 : 0 < α') (hα'pi : α' < Real.pi / 2)
    {Q : Polygon (EuclideanSpace ℝ (Fin 2)) 6}
    (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation)
    (hrat : ∀ i j : Fin 6, 1 / c' ≤ Q.edgeLength i / Q.edgeLength j ∧
      Q.edgeLength i / Q.edgeLength j ≤ c')
    (hang : ∀ i ∈ ({1, 3, 5} : Finset (Fin 6)),
      α' ≤ EuclideanGeometry.angle (Q ((finRotate 6).symm i)) (Q i) (Q (finRotate 6 i)) ∧
        EuclideanGeometry.angle (Q ((finRotate 6).symm i)) (Q i) (Q (finRotate 6 i)) ≤
          Real.pi - α') :
    planarCornerAngleLowerBound c' α' ≤ EuclideanGeometry.angle (Q 1) (Q 0) (Q 2) ∧
      planarCornerAngleLowerBound c' α' ≤ EuclideanGeometry.angle (Q 5) (Q 0) (Q 4) ∧
      inscribedAngleLowerBound c' α' ≤ EuclideanGeometry.angle (Q 2) (Q 0) (Q 4) := by
  have hlen_pos : ∀ i : Fin 6, 0 < Q.edgeLength i := fun i ↦
    (Q.hasNondegenerateEdges_iff_edgeLength_pos.mp hQ.isWeaklyPosConvex.hasNondegenerateEdges) i
  have hle_mul : ∀ i j : Fin 6, Q.edgeLength i ≤ c' * Q.edgeLength j := fun i j ↦
    (div_le_iff₀ (hlen_pos j)).mp (hrat i j).2
  have h01 : Q 1 ≠ Q 0 := hQ.injective.ne (by decide)
  have h12 : Q 2 ≠ Q 1 := hQ.injective.ne (by decide)
  have h05 : Q 5 ≠ Q 0 := hQ.injective.ne (by decide)
  have h54 : Q 4 ≠ Q 5 := hQ.injective.ne (by decide)
  have h23 : Q 3 ≠ Q 2 := hQ.injective.ne (by decide)
  have h34 : Q 4 ≠ Q 3 := hQ.injective.ne (by decide)
  have h03 : Q 3 ≠ Q 0 := hQ.injective.ne (by decide)
  have hc1 : planarCornerAngleLowerBound c' α' ≤ EuclideanGeometry.angle (Q 1) (Q 0) (Q 2) := by
    refine triangle_corner_angle_ge hc' hα'0 hα'pi h01 h12 ?_ (hang 1 (by decide)).1
      (hang 1 (by decide)).2
    have h0 : dist (Q 1) (Q 0) = Q.edgeLength 0 := by rw [dist_comm]; rfl
    have h1 : dist (Q 1) (Q 2) = Q.edgeLength 1 := rfl
    rw [h0, h1]
    exact hle_mul 0 1
  have hc2 : planarCornerAngleLowerBound c' α' ≤ EuclideanGeometry.angle (Q 5) (Q 0) (Q 4) := by
    have hang5 := hang 5 (by decide)
    have hrot5_symm : (finRotate 6).symm 5 = 4 := by decide
    have hrot5 : finRotate 6 5 = 0 := by decide
    rw [hrot5_symm, hrot5, EuclideanGeometry.angle_comm] at hang5
    refine triangle_corner_angle_ge hc' hα'0 hα'pi h05 h54 ?_ hang5.1 hang5.2
    have h5 : dist (Q 5) (Q 0) = Q.edgeLength 5 := rfl
    have h4 : dist (Q 4) (Q 5) = Q.edgeLength 4 := rfl
    rw [dist_comm (Q 5) (Q 4), h5, h4]
    exact hle_mul 5 4
  refine ⟨hc1, hc2, ?_⟩
  have hang3 := hang 3 (by decide)
  have hrot3_symm : (finRotate 6).symm 3 = 2 := by decide
  have hrot3 : finRotate 6 3 = 4 := by decide
  rw [hrot3_symm, hrot3] at hang3
  have ha40 : 0 < stdPlaneOrientation.areaForm (Q 4 -ᵥ Q 3) (Q 0 -ᵥ Q 3) := by
    have hmem := Polygon.mem_openEdgeHalfPlane_iff.mp
      (hQ.vertex_mem_openEdgeHalfPlane 3 0 (by decide) (by decide))
    rwa [Polygon.edgeVec_def, hrot3] at hmem
  have ha42 : 0 < stdPlaneOrientation.areaForm (Q 4 -ᵥ Q 3) (Q 2 -ᵥ Q 3) := by
    have hmem := Polygon.mem_openEdgeHalfPlane_iff.mp
      (hQ.vertex_mem_openEdgeHalfPlane 3 2 (by decide) (by decide))
    rwa [Polygon.edgeVec_def, hrot3] at hmem
  have ha02 : 0 < stdPlaneOrientation.areaForm (Q 0 -ᵥ Q 3) (Q 2 -ᵥ Q 3) := by
    have h23_pos : 0 < stdPlaneOrientation.areaForm (Q 2 -ᵥ Q 0) (Q 3 -ᵥ Q 0) :=
      hQ.areaForm_vsub_zero_pos (by decide) (by decide)
    have hid : stdPlaneOrientation.areaForm (Q 0 -ᵥ Q 3) (Q 2 -ᵥ Q 3) =
        stdPlaneOrientation.areaForm (Q 2 -ᵥ Q 0) (Q 3 -ᵥ Q 0) := by
      have h1 : Q 0 -ᵥ Q 3 = -(Q 3 -ᵥ Q 0) := by simp [vsub_eq_sub]
      have h2 : Q 2 -ᵥ Q 3 = (Q 2 -ᵥ Q 0) - (Q 3 -ᵥ Q 0) := by simp [vsub_eq_sub]
      rw [h1, h2, map_neg, LinearMap.neg_apply, map_sub, stdPlaneOrientation.areaForm_apply_self,
        sub_zero, stdPlaneOrientation.areaForm_swap]
      ring
    rwa [hid]
  have h3_split : EuclideanGeometry.angle (Q 4) (Q 3) (Q 0) +
      EuclideanGeometry.angle (Q 0) (Q 3) (Q 2) =
      EuclideanGeometry.angle (Q 2) (Q 3) (Q 4) := by
    rw [EuclideanGeometry.angle_comm (Q 2) (Q 3) (Q 4)]
    exact angle_add_of_areaForm_pos ha40 ha02 ha42
  have h0_split : EuclideanGeometry.angle (Q 2) (Q 0) (Q 3) +
      EuclideanGeometry.angle (Q 3) (Q 0) (Q 4) =
      EuclideanGeometry.angle (Q 2) (Q 0) (Q 4) :=
    angle_add_of_areaForm_pos
      (hQ.areaForm_vsub_zero_pos (by decide) (by decide))
      (hQ.areaForm_vsub_zero_pos (by decide) (by decide))
      (hQ.areaForm_vsub_zero_pos (by decide) (by decide))
  have h0_nn1 : 0 ≤ EuclideanGeometry.angle (Q 2) (Q 0) (Q 3) :=
    EuclideanGeometry.angle_nonneg _ _ _
  have h0_nn2 : 0 ≤ EuclideanGeometry.angle (Q 3) (Q 0) (Q 4) :=
    EuclideanGeometry.angle_nonneg _ _ _
  have h3_nn1 : 0 ≤ EuclideanGeometry.angle (Q 4) (Q 3) (Q 0) :=
    EuclideanGeometry.angle_nonneg _ _ _
  have h3_nn2 : 0 ≤ EuclideanGeometry.angle (Q 0) (Q 3) (Q 2) :=
    EuclideanGeometry.angle_nonneg _ _ _
  have hdist30 : dist (Q 3) (Q 0) ≤ (1 + 3 * c') * dist (Q 3) (Q 2) ∧
      dist (Q 3) (Q 0) ≤ (1 + 3 * c') * dist (Q 3) (Q 4) := by
    have hd01 : dist (Q 0) (Q 1) = Q.edgeLength 0 := rfl
    have hd12 : dist (Q 1) (Q 2) = Q.edgeLength 1 := rfl
    have hd23 : dist (Q 3) (Q 2) = Q.edgeLength 2 := by rw [dist_comm]; rfl
    have hd34 : dist (Q 3) (Q 4) = Q.edgeLength 3 := rfl
    have htri : dist (Q 3) (Q 0) ≤ dist (Q 3) (Q 2) + dist (Q 2) (Q 1) + dist (Q 1) (Q 0) := by
      calc
        dist (Q 3) (Q 0) ≤ dist (Q 3) (Q 2) + dist (Q 2) (Q 0) := dist_triangle _ _ _
        _ ≤ dist (Q 3) (Q 2) + (dist (Q 2) (Q 1) + dist (Q 1) (Q 0)) := by
            linarith [dist_triangle (Q 2) (Q 1) (Q 0)]
        _ = dist (Q 3) (Q 2) + dist (Q 2) (Q 1) + dist (Q 1) (Q 0) := by ring
    rw [dist_comm (Q 2) (Q 1), dist_comm (Q 1) (Q 0), hd01, hd12, hd23] at htri
    have hle12 : Q.edgeLength 1 ≤ c' * Q.edgeLength 2 := hle_mul 1 2
    have hle02 : Q.edgeLength 0 ≤ c' * Q.edgeLength 2 := hle_mul 0 2
    have hle23 : Q.edgeLength 2 ≤ c' * Q.edgeLength 3 := hle_mul 2 3
    have hle13 : Q.edgeLength 1 ≤ c' * Q.edgeLength 3 := hle_mul 1 3
    have hle03 : Q.edgeLength 0 ≤ c' * Q.edgeLength 3 := hle_mul 0 3
    refine ⟨?_, ?_⟩
    · rw [hd23]
      nlinarith [(hlen_pos 2).le]
    · rw [hd34]
      nlinarith [(hlen_pos 3).le]
  by_cases hhalf : α' / 2 ≤ EuclideanGeometry.angle (Q 0) (Q 3) (Q 2)
  · have hb := triangle_corner_angle_ge (c' := 1 + 3 * c') (α' := α' / 2)
      (by linarith) (half_pos hα'0) (by linarith) h03 h23.symm hdist30.1 hhalf (by linarith)
    rw [EuclideanGeometry.angle_comm] at hb
    dsimp [inscribedAngleLowerBound]
    linarith
  · push Not at hhalf
    have hhalf' : α' / 2 ≤ EuclideanGeometry.angle (Q 0) (Q 3) (Q 4) := by
      rw [EuclideanGeometry.angle_comm]
      linarith
    have hhi' : EuclideanGeometry.angle (Q 0) (Q 3) (Q 4) ≤ Real.pi - α' / 2 := by
      rw [EuclideanGeometry.angle_comm]
      linarith
    have hb := triangle_corner_angle_ge (c' := 1 + 3 * c') (α' := α' / 2)
      (by linarith) (half_pos hα'0) (by linarith) h03 h34 hdist30.2 hhalf' hhi'
    dsimp [inscribedAngleLowerBound]
    linarith

end Papers.arxiv_1705_01272
