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

public import Papers.arxiv_1705_01272.Constructions

import Mathlib.Data.Finset.Sort

/-!
# Spherical Geodesic Arcs, Interior Rays, Subdivision, and Stereographic Projection

This module provides the spherical geometry and stereographic projection primitives used in
Section 2 of József Solymosi and Ching Wong, *Intersecting hexagons in 3-space*
(`arXiv:1705.01272v3`, `Hexagons.tex`):

1. Unit ray directions `rayDir P Q` and normalized minor spherical geodesic arcs `sphereArc u v t`
   between linearly independent unit vectors, including injectivity, sub-arc reparameterization,
   and containment of initial open rays inside `intrinsicInterior ℝ (T.hull ℝ)`.
2. Ordered subdivision parameter sequences `subdivParam M` inserting intermediate vertices along a
   spherical geodesic arc.
3. Existence of a unit north pole `N` avoiding finitely many great circles via the moment curve
   `t ↦ !₂[1, t, t ^ 2]` and stereographic projection `stereoProj e₁ e₂ N : ℝ³ → ℂ` injective on
   `S² \ {N}`.

## Main declarations

* `Papers.arxiv_1705_01272.rayDir`, `Papers.arxiv_1705_01272.sphereArc`,
  `Papers.arxiv_1705_01272.subdivParam`, `Papers.arxiv_1705_01272.stereoProj`: ray projection,
  spherical geodesic arcs, subdivision parameters, and stereographic projection into `ℂ`.

## Source correspondence

* Section 2 (`Hexagons.tex`, lines 171–174): spherical projection of incident triangles
  and subdivision along intermediate vertices.
-/

public section

open Set EuclideanGeometry
open scoped RealInnerProductSpace EuclideanGeometry

namespace Papers.arxiv_1705_01272

/-- Unit ray direction `(‖Q - P‖)⁻¹ • (Q - P)` from `P` toward `Q` in `3`-space. -/
noncomputable def rayDir (P Q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (‖Q - P‖)⁻¹ • (Q - P)

theorem rayDir_def (P Q : EuclideanSpace ℝ (Fin 3)) :
    rayDir P Q = (‖Q - P‖)⁻¹ • (Q - P) := by rfl

theorem norm_rayDir {P Q : EuclideanSpace ℝ (Fin 3)} (hQP : Q ≠ P) :
    ‖rayDir P Q‖ = 1 := by
  have hn : 0 < ‖Q - P‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hQP)
  rw [rayDir, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']

/-- Normalized spherical geodesic arc `t ↦ normalize((1 - t) • u + t • v)` on the unit sphere. -/
noncomputable def sphereArc (u v : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  ‖(1 - t) • u + t • v‖⁻¹ • ((1 - t) • u + t • v)

theorem sphereArc_def (u v : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    sphereArc u v t = ‖(1 - t) • u + t • v‖⁻¹ • ((1 - t) • u + t • v) := by rfl

theorem linIndep_combination_ne_zero {u v : EuclideanSpace ℝ (Fin 3)}
    (hind : ∀ a b : ℝ, a • u + b • v = 0 → a = 0 ∧ b = 0) {a b : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) :
    a • u + b • v ≠ 0 := by
  intro h0
  rcases hind a b h0 with ⟨ha, hb⟩
  rcases hab with ha' | hb'
  · exact ha' ha
  · exact hb' hb

theorem sphereArc_lin_ne_zero {u v : EuclideanSpace ℝ (Fin 3)}
    (hind : ∀ a b : ℝ, a • u + b • v = 0 → a = 0 ∧ b = 0) (t : ℝ) :
    (1 - t) • u + t • v ≠ 0 := by
  refine linIndep_combination_ne_zero hind ?_
  by_cases ht : t = 0
  · exact Or.inl (by linarith)
  · exact Or.inr ht

theorem norm_sphereArc {u v : EuclideanSpace ℝ (Fin 3)}
    (hind : ∀ a b : ℝ, a • u + b • v = 0 → a = 0 ∧ b = 0) (t : ℝ) :
    ‖sphereArc u v t‖ = 1 := by
  have hn : 0 < ‖(1 - t) • u + t • v‖ := norm_pos_iff.mpr (sphereArc_lin_ne_zero hind t)
  rw [sphereArc, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']

theorem continuous_sphereArc {u v : EuclideanSpace ℝ (Fin 3)}
    (hind : ∀ a b : ℝ, a • u + b • v = 0 → a = 0 ∧ b = 0) :
    Continuous (sphereArc u v) := by
  have hlin : Continuous fun t : ℝ ↦ (1 - t) • u + t • v :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  exact (hlin.norm.inv₀ fun t ↦ norm_ne_zero_iff.mpr (sphereArc_lin_ne_zero hind t)).smul hlin

theorem sphereArc_zero {u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1)
    (v : EuclideanSpace ℝ (Fin 3)) :
    sphereArc u v 0 = u := by
  simp [sphereArc, hu]

theorem sphereArc_one (u : EuclideanSpace ℝ (Fin 3)) {v : EuclideanSpace ℝ (Fin 3)}
    (hv : ‖v‖ = 1) :
    sphereArc u v 1 = v := by
  simp [sphereArc, hv]

theorem sphereArc_symm (u v : EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    sphereArc u v (1 - s) = sphereArc v u s := by
  have hcomb : (1 - (1 - s)) • u + (1 - s) • v = (1 - s) • v + s • u := by
    rw [sub_sub_cancel, add_comm]
  simp only [sphereArc, hcomb]

theorem sphereArc_injective {u v : EuclideanSpace ℝ (Fin 3)}
    (hind : ∀ a b : ℝ, a • u + b • v = 0 → a = 0 ∧ b = 0) :
    Function.Injective (sphereArc u v) := by
  intro t₁ t₂ h
  set c₁ : ℝ := ‖(1 - t₁) • u + t₁ • v‖⁻¹
  set c₂ : ℝ := ‖(1 - t₂) • u + t₂ • v‖⁻¹
  have hc₁ : 0 < c₁ := inv_pos.mpr (norm_pos_iff.mpr (sphereArc_lin_ne_zero hind t₁))
  have hzero : (c₁ * (1 - t₁) - c₂ * (1 - t₂)) • u + (c₁ * t₁ - c₂ * t₂) • v = 0 := by
    have h1 : c₁ • ((1 - t₁) • u + t₁ • v) - c₂ • ((1 - t₂) • u + t₂ • v) = 0 := sub_eq_zero.mpr h
    calc
      (c₁ * (1 - t₁) - c₂ * (1 - t₂)) • u + (c₁ * t₁ - c₂ * t₂) • v
          = c₁ • ((1 - t₁) • u + t₁ • v) - c₂ • ((1 - t₂) • u + t₂ • v) := by
            simp only [sub_smul, mul_smul, smul_add]
            abel
      _ = 0 := h1
  obtain ⟨ha, hb⟩ := hind _ _ hzero
  have hc_eq : c₁ = c₂ := by linarith
  rw [← hc_eq] at hb
  exact mul_left_cancel₀ hc₁.ne' (sub_eq_zero.mp hb)

theorem sphereArc_subarc_image_Ioo {u v : EuclideanSpace ℝ (Fin 3)}
    (hind : ∀ a b : ℝ, a • u + b • v = 0 → a = 0 ∧ b = 0)
    {a b : ℝ} (hab : a < b) :
    sphereArc (sphereArc u v a) (sphereArc u v b) '' Ioo (0 : ℝ) 1 =
      sphereArc u v '' Ioo a b := by
  set c₀ : ℝ := ‖(1 - a) • u + a • v‖
  set c₁ : ℝ := ‖(1 - b) • u + b • v‖
  have hc₀ : 0 < c₀ := norm_pos_iff.mpr (sphereArc_lin_ne_zero hind a)
  have hc₁ : 0 < c₁ := norm_pos_iff.mpr (sphereArc_lin_ne_zero hind b)
  ext w
  refine ⟨?_, ?_⟩
  · rintro ⟨s, ⟨hs0, hs1⟩, rfl⟩
    set α : ℝ := (1 - s) * (1 - a) / c₀ + s * (1 - b) / c₁
    set β : ℝ := (1 - s) * a / c₀ + s * b / c₁
    have hsum_pos : 0 < α + β := by
      have h1 : α + β = (1 - s) / c₀ + s / c₁ := by dsimp [α, β]; ring
      rw [h1]
      positivity
    set t' : ℝ := β / (α + β)
    have ht'_a : a < t' := by
      rw [lt_div_iff₀ hsum_pos]
      have hid : β - a * (α + β) = s * (b - a) / c₁ := by dsimp [α, β]; ring
      have hpos : 0 < s * (b - a) / c₁ := div_pos (mul_pos hs0 (sub_pos.mpr hab)) hc₁
      linarith
    have ht'_b : t' < b := by
      rw [div_lt_iff₀ hsum_pos]
      have hid : b * (α + β) - β = (1 - s) * (b - a) / c₀ := by dsimp [α, β]; ring
      have hpos : 0 < (1 - s) * (b - a) / c₀ :=
        div_pos (mul_pos (sub_pos.mpr hs1) (sub_pos.mpr hab)) hc₀
      linarith
    refine ⟨t', ⟨ht'_a, ht'_b⟩, ?_⟩
    have hcomb : (1 - s) • sphereArc u v a + s • sphereArc u v b =
        (α + β) • ((1 - t') • u + t' • v) := by
      have h1t : (α + β) * (1 - t') = α := by
        dsimp [t']
        field_simp [hsum_pos.ne']
        ring
      have ht : (α + β) * t' = β := mul_div_cancel₀ β hsum_pos.ne'
      have hleft : (1 - s) • sphereArc u v a + s • sphereArc u v b = α • u + β • v := by
        simp only [sphereArc, smul_add, smul_smul]
        have hα : (1 - s) * (c₀⁻¹ * (1 - a)) + s * (c₁⁻¹ * (1 - b)) = α := by
          dsimp [α]; ring
        have hβ : (1 - s) * (c₀⁻¹ * a) + s * (c₁⁻¹ * b) = β := by
          dsimp [β]; ring
        change ((1 - s) * (c₀⁻¹ * (1 - a))) • u + ((1 - s) * (c₀⁻¹ * a)) • v +
          (((s * (c₁⁻¹ * (1 - b))) • u + (s * (c₁⁻¹ * b)) • v)) = α • u + β • v
        rw [← hα, ← hβ, add_smul, add_smul]
        abel
      rw [hleft, smul_add, smul_smul, smul_smul, h1t, ht]
    change ‖(1 - t') • u + t' • v‖⁻¹ • ((1 - t') • u + t' • v) =
      ‖(1 - s) • sphereArc u v a + s • sphereArc u v b‖⁻¹ •
        ((1 - s) • sphereArc u v a + s • sphereArc u v b)
    rw [hcomb, norm_smul, Real.norm_eq_abs, abs_of_pos hsum_pos, mul_inv, smul_smul]
    congr 1
    field_simp [hsum_pos.ne']
  · rintro ⟨t', ⟨ht'_a, ht'_b⟩, rfl⟩
    set D : ℝ := (t' - a) * c₁ + (b - t') * c₀
    have hD : 0 < D := by
      have : 0 < t' - a := sub_pos.mpr ht'_a
      have : 0 < b - t' := sub_pos.mpr ht'_b
      positivity
    set s : ℝ := (t' - a) * c₁ / D
    have hs0 : 0 < s := div_pos (mul_pos (sub_pos.mpr ht'_a) hc₁) hD
    have hs1 : s < 1 := by
      rw [div_lt_one hD]
      dsimp [D]
      nlinarith [sub_pos.mpr ht'_b]
    refine ⟨s, ⟨hs0, hs1⟩, ?_⟩
    set k : ℝ := (b - a) / D
    have hk : 0 < k := div_pos (sub_pos.mpr hab) hD
    have hcomb : (1 - s) • sphereArc u v a + s • sphereArc u v b =
        k • ((1 - t') • u + t' • v) := by
      have h1s : 1 - s = (b - t') * c₀ / D := by
        dsimp [s, D]
        field_simp [hD.ne']
        ring
      simp only [sphereArc, smul_add, smul_smul]
      have hα : (1 - s) * (c₀⁻¹ * (1 - a)) + s * (c₁⁻¹ * (1 - b)) = k * (1 - t') := by
        rw [h1s]; dsimp [s, k]; field_simp [hD.ne', hc₀.ne', hc₁.ne']; ring
      have hβ : (1 - s) * (c₀⁻¹ * a) + s * (c₁⁻¹ * b) = k * t' := by
        rw [h1s]; dsimp [s, k]; field_simp [hD.ne', hc₀.ne', hc₁.ne']; ring
      have hsplit : ((1 - s) * (‖(1 - a) • u + a • v‖⁻¹ * (1 - a))) • u +
          ((1 - s) * (‖(1 - a) • u + a • v‖⁻¹ * a)) • v +
          (((s * (‖(1 - b) • u + b • v‖⁻¹ * (1 - b))) • u) +
            ((s * (‖(1 - b) • u + b • v‖⁻¹ * b)) • v)) =
          ((1 - s) * (c₀⁻¹ * (1 - a)) + s * (c₁⁻¹ * (1 - b))) • u +
            ((1 - s) * (c₀⁻¹ * a) + s * (c₁⁻¹ * b)) • v := by
        dsimp [c₀, c₁]
        simp only [add_smul]
        abel
      rw [hsplit, hα, hβ]
    change ‖(1 - s) • sphereArc u v a + s • sphereArc u v b‖⁻¹ •
        ((1 - s) • sphereArc u v a + s • sphereArc u v b) =
      ‖(1 - t') • u + t' • v‖⁻¹ • ((1 - t') • u + t' • v)
    rw [hcomb, norm_smul, Real.norm_eq_abs, abs_of_pos hk, mul_inv, smul_smul]
    congr 1
    field_simp [hk.ne']

theorem sphereArc_subarc_linIndep {u v : EuclideanSpace ℝ (Fin 3)}
    (hind : ∀ a b : ℝ, a • u + b • v = 0 → a = 0 ∧ b = 0)
    {a b : ℝ} (hab : a ≠ b) :
    ∀ p q : ℝ, p • sphereArc u v a + q • sphereArc u v b = 0 → p = 0 ∧ q = 0 := by
  intro p q h0
  set c₀ : ℝ := ‖(1 - a) • u + a • v‖⁻¹
  set c₁ : ℝ := ‖(1 - b) • u + b • v‖⁻¹
  have hc₀ : 0 < c₀ := inv_pos.mpr (norm_pos_iff.mpr (sphereArc_lin_ne_zero hind a))
  have hc₁ : 0 < c₁ := inv_pos.mpr (norm_pos_iff.mpr (sphereArc_lin_ne_zero hind b))
  have hcomb : (p * c₀ * (1 - a) + q * c₁ * (1 - b)) • u +
      (p * c₀ * a + q * c₁ * b) • v = 0 := by
    calc
      (p * c₀ * (1 - a) + q * c₁ * (1 - b)) • u + (p * c₀ * a + q * c₁ * b) • v
          = p • sphereArc u v a + q • sphereArc u v b := by
            simp only [sphereArc, c₀, c₁, add_smul, mul_smul, smul_add]
            abel
      _ = 0 := h0
  obtain ⟨h1, h2⟩ := hind _ _ hcomb
  have hsum : p * c₀ + q * c₁ = 0 := by linarith
  have hdet : q * c₁ * (b - a) = 0 := by
    calc
      q * c₁ * (b - a) = (p * c₀ * a + q * c₁ * b) - (p * c₀ + q * c₁) * a := by ring
      _ = 0 - 0 * a := by rw [h2, hsum]
      _ = 0 := by ring
  have hq : q = 0 := by
    rcases mul_eq_zero.mp hdet with hqc | hba
    · exact (mul_eq_zero.mp hqc).resolve_right hc₁.ne'
    · exact (sub_ne_zero.mpr (Ne.symm hab) hba).elim
  have hp : p = 0 := by
    rw [hq, zero_mul, add_zero] at hsum
    exact (mul_eq_zero.mp hsum).resolve_right hc₀.ne'
  exact ⟨hp, hq⟩

private lemma fin3_rot_cases {i₀ i₁ i₂ : Fin 3} (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂)
    (h12 : i₁ ≠ i₂) :
    (i₁ = finRotate 3 i₀ ∧ i₂ = finRotate 3 (finRotate 3 i₀)) ∨
      (i₂ = finRotate 3 i₀ ∧ i₁ = finRotate 3 (finRotate 3 i₀)) := by
  fin_cases i₀ <;> fin_cases i₁ <;> fin_cases i₂ <;> simp_all

private lemma triangle_edges_linIndep {T : Polygon (EuclideanSpace ℝ (Fin 3)) 3}
    (hT : IsConvexPlanarPolygon T) {i₀ i₁ i₂ : Fin 3}
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂) :
    ∀ a b : ℝ, a • (T i₁ - T i₀) + b • (T i₂ - T i₀) = 0 → a = 0 ∧ b = 0 := by
  rcases hT with ⟨ι, Q, rfl, hQ⟩
  intro a b h0
  have hmap : ι.linearIsometry (a • (Q i₁ -ᵥ Q i₀) + b • (Q i₂ -ᵥ Q i₀)) = 0 := by
    rw [map_add, map_smul, map_smul, AffineIsometry.map_vsub, AffineIsometry.map_vsub]
    simp only [Polygon.map_apply, AffineIsometry.coe_toAffineMap] at h0
    exact h0
  have h2d : a • (Q i₁ -ᵥ Q i₀) + b • (Q i₂ -ᵥ Q i₀) = 0 :=
    ι.linearIsometry.injective (hmap.trans (map_zero _).symm)
  have harea : stdPlaneOrientation.areaForm (Q i₁ -ᵥ Q i₀) (Q i₂ -ᵥ Q i₀) ≠ 0 := by
    rcases fin3_rot_cases h01 h02 h12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (Polygon.mem_openEdgeHalfPlane_iff.mp
        (hQ.vertex_mem_openEdgeHalfPlane i₀ _ h02.symm h12.symm)).ne'
    · have hpos := Polygon.mem_openEdgeHalfPlane_iff.mp
        (hQ.vertex_mem_openEdgeHalfPlane i₀ _ h01.symm h12)
      rw [Polygon.edgeVec_def] at hpos
      have hswap := stdPlaneOrientation.areaForm_swap
        (Q (finRotate 3 i₀) -ᵥ Q i₀) (Q (finRotate 3 (finRotate 3 i₀)) -ᵥ Q i₀)
      linarith
  have hb_eq : b * stdPlaneOrientation.areaForm (Q i₁ -ᵥ Q i₀) (Q i₂ -ᵥ Q i₀) = 0 := by
    have h1 := congrArg (stdPlaneOrientation.areaForm (Q i₁ -ᵥ Q i₀)) h2d
    rw [map_add, map_smul, map_smul, stdPlaneOrientation.areaForm_apply_self, smul_zero, zero_add,
      smul_eq_mul, map_zero] at h1
    exact h1
  have hb : b = 0 := (mul_eq_zero.mp hb_eq).resolve_right harea
  have ha_eq : a * stdPlaneOrientation.areaForm (Q i₁ -ᵥ Q i₀) (Q i₂ -ᵥ Q i₀) = 0 := by
    have h1 := congrArg (fun v ↦ stdPlaneOrientation.areaForm v (Q i₂ -ᵥ Q i₀)) h2d
    rw [map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, stdPlaneOrientation.areaForm_apply_self, smul_zero, add_zero,
      smul_eq_mul, map_zero, LinearMap.zero_apply] at h1
    exact h1
  have ha : a = 0 := (mul_eq_zero.mp ha_eq).resolve_right harea
  exact ⟨ha, hb⟩

theorem triangle_rayDirs_linIndep {T : Polygon (EuclideanSpace ℝ (Fin 3)) 3}
    (hT : IsConvexPlanarPolygon T) {i₀ i₁ i₂ : Fin 3}
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂) :
    ∀ a b : ℝ, a • rayDir (T i₀) (T i₁) + b • rayDir (T i₀) (T i₂) = 0 → a = 0 ∧ b = 0 := by
  intro a b h0
  have hn1 : 0 < ‖T i₁ - T i₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hT.injective.ne h01.symm))
  have hn2 : 0 < ‖T i₂ - T i₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hT.injective.ne h02.symm))
  have hcomb : (a * ‖T i₁ - T i₀‖⁻¹) • (T i₁ - T i₀) +
      (b * ‖T i₂ - T i₀‖⁻¹) • (T i₂ - T i₀) = 0 := by
    simpa only [rayDir, mul_smul] using h0
  obtain ⟨ha, hb⟩ := triangle_edges_linIndep hT h01 h02 h12 _ _ hcomb
  exact ⟨(mul_eq_zero.mp ha).resolve_right (inv_ne_zero hn1.ne'),
    (mul_eq_zero.mp hb).resolve_right (inv_ne_zero hn2.ne')⟩

theorem triangle_ray_mem_intrinsicInterior {T : Polygon (EuclideanSpace ℝ (Fin 3)) 3}
    (hT : IsConvexPlanarPolygon T) {i₀ i₁ i₂ : Fin 3}
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ r : ℝ, 0 < r → r < ρ →
      T i₀ + r • sphereArc (rayDir (T i₀) (T i₁)) (rayDir (T i₀) (T i₂)) t ∈
        intrinsicInterior ℝ (T.hull ℝ) := by
  have hn1 : 0 < ‖T i₁ - T i₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hT.injective.ne h01.symm))
  have hn2 : 0 < ‖T i₂ - T i₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hT.injective.ne h02.symm))
  set a : ℝ := (1 - t) / ‖T i₁ - T i₀‖
  set b : ℝ := t / ‖T i₂ - T i₀‖
  have ha : 0 < a := div_pos (sub_pos.mpr ht1) hn1
  have hb : 0 < b := div_pos ht0 hn2
  set c : ℝ := ‖(1 - t) • rayDir (T i₀) (T i₁) + t • rayDir (T i₀) (T i₂)‖
  have hc : 0 < c := norm_pos_iff.mpr (sphereArc_lin_ne_zero
    (triangle_rayDirs_linIndep hT h01 h02 h12) t)
  refine ⟨c / (a + b), div_pos hc (add_pos ha hb), fun r hr0 hrρ ↦ ?_⟩
  set w₀ : ℝ := 1 - r * (a + b) / c
  set w₁ : ℝ := r * a / c
  set w₂ : ℝ := r * b / c
  have hw₀ : 0 < w₀ := by
    have hlt : r * (a + b) / c < 1 := by
      rw [div_lt_one hc]
      exact (lt_div_iff₀ (add_pos ha hb)).mp hrρ
    linarith
  have hw₁ : 0 < w₁ := div_pos (mul_pos hr0 ha) hc
  have hw₂ : 0 < w₂ := div_pos (mul_pos hr0 hb) hc
  have hwsum : w₀ + w₁ + w₂ = 1 := by
    dsimp [w₀, w₁, w₂]; field_simp [hc.ne']; ring
  have hpt : T i₀ + r • sphereArc (rayDir (T i₀) (T i₁)) (rayDir (T i₀) (T i₂)) t =
      w₀ • T i₀ + w₁ • T i₁ + w₂ • T i₂ := by
    have h1 : w₀ • T i₀ + w₁ • T i₁ + w₂ • T i₂ =
        (w₀ + w₁ + w₂) • T i₀ + w₁ • (T i₁ - T i₀) + w₂ • (T i₂ - T i₀) := by
      simp only [add_smul, smul_sub]; abel
    rw [h1, hwsum, one_smul, add_assoc]
    congr 1
    change r • (c⁻¹ • ((1 - t) • rayDir (T i₀) (T i₁) + t • rayDir (T i₀) (T i₂))) =
      w₁ • (T i₁ - T i₀) + w₂ • (T i₂ - T i₀)
    simp only [rayDir, w₁, w₂, a, b, smul_add, smul_smul]
    congr 1 <;> congr 1 <;> ring
  rcases hT with ⟨ι, Q, hTeq, hQ⟩
  rw [IsConvexPlanarPolygon.intrinsicInterior_hull_eq hTeq hQ]
  refine ⟨w₀ • Q i₀ + w₁ • Q i₁ + w₂ • Q i₂, ?_, ?_⟩
  · rw [hQ.interior_hull_eq_iInter_openEdgeHalfPlane, mem_iInter]
    intro m
    let φ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ :=
      AffineMap.mk' (fun x ↦ stdPlaneOrientation.areaForm (Q.edgeVec m) (x -ᵥ Q m))
        (stdPlaneOrientation.areaForm (Q.edgeVec m)) (Q m) fun x ↦ by simp
    have hnn : ∀ j : Fin 3, 0 ≤ φ (Q j) := fun j ↦
      Polygon.mem_closedEdgeHalfPlane_iff.mp
        (hQ.isWeaklyPosConvex.vertex_mem_closedEdgeHalfPlane m j)
    have hex : ∃ j : Fin 3, j ≠ m ∧ j ≠ finRotate 3 m := by
      fin_cases m <;> [exact ⟨2, by decide, by decide⟩; exact ⟨0, by decide, by decide⟩;
        exact ⟨1, by decide, by decide⟩]
    have hcombQ : Finset.univ.affineCombination ℝ ![Q i₀, Q i₁, Q i₂] ![w₀, w₁, w₂] =
        w₀ • Q i₀ + w₁ • Q i₁ + w₂ • Q i₂ := by
      have hw : ∑ j : Fin 3, (![w₀, w₁, w₂] : Fin 3 → ℝ) j = 1 := by
        rw [Fin.sum_univ_three]; simp [hwsum]
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hw, Fin.sum_univ_three]
      simp [add_assoc]
    have hval : φ (w₀ • Q i₀ + w₁ • Q i₁ + w₂ • Q i₂) =
        w₀ * φ (Q i₀) + w₁ * φ (Q i₁) + w₂ * φ (Q i₂) := by
      have hw : ∑ j : Fin 3, (![w₀, w₁, w₂] : Fin 3 → ℝ) j = 1 := by
        rw [Fin.sum_univ_three]; simp [hwsum]
      rw [← hcombQ, Finset.map_affineCombination _ _ _ hw,
        Finset.affineCombination_eq_linear_combination _ _ _ hw, Fin.sum_univ_three]
      simp [smul_eq_mul, add_assoc]
    rw [Polygon.mem_openEdgeHalfPlane_iff]
    change 0 < φ (w₀ • Q i₀ + w₁ • Q i₁ + w₂ • Q i₂)
    rw [hval]
    rcases hex with ⟨j, hjm, hjr⟩
    have hj_pos : 0 < φ (Q j) :=
      Polygon.mem_openEdgeHalfPlane_iff.mp (hQ.vertex_mem_openEdgeHalfPlane m j hjm hjr)
    have hj_eq : j = i₀ ∨ j = i₁ ∨ j = i₂ := by
      fin_cases i₀ <;> fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j <;> simp_all
    have h0 := hnn i₀; have h1 := hnn i₁; have h2 := hnn i₂
    rcases hj_eq with rfl | rfl | rfl <;> nlinarith
  · rw [hpt]
    have hw : ∑ j : Fin 3, (![w₀, w₁, w₂] : Fin 3 → ℝ) j = 1 := by
      rw [Fin.sum_univ_three]; simp [hwsum]
    have hcombQ : Finset.univ.affineCombination ℝ ![Q i₀, Q i₁, Q i₂] ![w₀, w₁, w₂] =
        w₀ • Q i₀ + w₁ • Q i₁ + w₂ • Q i₂ := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hw, Fin.sum_univ_three]
      simp [add_assoc]
    have hcombT : Finset.univ.affineCombination ℝ ![T i₀, T i₁, T i₂] ![w₀, w₁, w₂] =
        w₀ • T i₀ + w₁ • T i₁ + w₂ • T i₂ := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hw, Fin.sum_univ_three]
      simp [add_assoc]
    have hmap :=
      Finset.univ.map_affineCombination ![Q i₀, Q i₁, Q i₂] ![w₀, w₁, w₂] hw ι.toAffineMap
    have hpts : ι.toAffineMap ∘ ![Q i₀, Q i₁, Q i₂] = ![T i₀, T i₁, T i₂] := by
      ext j; fin_cases j <;> simp [hTeq]
    calc
      ι (w₀ • Q i₀ + w₁ • Q i₁ + w₂ • Q i₂)
          = ι.toAffineMap
              (Finset.univ.affineCombination ℝ ![Q i₀, Q i₁, Q i₂] ![w₀, w₁, w₂]) := by
            rw [← hcombQ]; rfl
      _ = Finset.univ.affineCombination ℝ ![T i₀, T i₁, T i₂] ![w₀, w₁, w₂] := by rw [hmap, hpts]
      _ = w₀ • T i₀ + w₁ • T i₁ + w₂ • T i₂ := hcombT

/-- Ordered subdivision parameter sequence `0 = t₀ < t₁ < ... < t_m < t_{m+1} = 1` inserting the
sorted elements of `M ⊆ (0, 1)`. -/
noncomputable def subdivParam (M : Finset ℝ) (i : ℕ) : ℝ :=
  if hi : i = 0 then 0
  else if h : i ≤ M.card then (M.orderEmbOfFin rfl) ⟨i - 1, by omega⟩
  else 1

private lemma subdivParam_of_pos_le {M : Finset ℝ} {i : ℕ} (hi0 : 1 ≤ i) (hicard : i ≤ M.card) :
    subdivParam M i = (M.orderEmbOfFin rfl) ⟨i - 1, by omega⟩ := by
  simp [subdivParam, show i ≠ 0 by omega, hicard]

private lemma subdivParam_of_gt {M : Finset ℝ} {i : ℕ} (hicard : M.card < i) :
    subdivParam M i = 1 := by
  simp [subdivParam, show i ≠ 0 by omega, show ¬ i ≤ M.card by omega]

theorem subdivParam_zero (M : Finset ℝ) : subdivParam M 0 = 0 := by
  simp [subdivParam]

theorem subdivParam_last (M : Finset ℝ) : subdivParam M (M.card + 1) = 1 := by
  simp [subdivParam]

theorem subdivParam_mem {M : Finset ℝ} {i : ℕ} (hi0 : 1 ≤ i) (hicard : i ≤ M.card) :
    subdivParam M i ∈ M := by
  rw [subdivParam_of_pos_le hi0 hicard]
  exact Finset.orderEmbOfFin_mem M rfl _

theorem subdivParam_mem_Icc {M : Finset ℝ} (hM : ∀ t ∈ M, t ∈ Ioo (0 : ℝ) 1) (i : ℕ) :
    subdivParam M i ∈ Icc (0 : ℝ) 1 := by
  by_cases hi0 : i = 0
  · rw [hi0, subdivParam_zero]; exact left_mem_Icc.mpr zero_le_one
  · by_cases hicard : i ≤ M.card
    · exact Ioo_subset_Icc_self (hM _ (subdivParam_mem (by omega) hicard))
    · rw [subdivParam_of_gt (by omega)]
      exact right_mem_Icc.mpr zero_le_one

theorem subdivParam_strictMonoOn {M : Finset ℝ} (hM : ∀ t ∈ M, t ∈ Ioo (0 : ℝ) 1) :
    StrictMonoOn (subdivParam M) {i : ℕ | i ≤ M.card + 1} := by
  intro i hi j hj hij
  change i ≤ M.card + 1 at hi
  change j ≤ M.card + 1 at hj
  by_cases hi0 : i = 0
  · subst hi0
    rw [subdivParam_zero]
    by_cases hjlast : j = M.card + 1
    · rw [hjlast, subdivParam_last]; exact zero_lt_one
    · exact (hM _ (subdivParam_mem (by omega) (by omega))).1
  · by_cases hjlast : j = M.card + 1
    · rw [hjlast, subdivParam_last]
      exact (hM _ (subdivParam_mem (by omega) (by omega))).2
    · rw [subdivParam_of_pos_le (by omega) (by omega),
        subdivParam_of_pos_le (by omega) (by omega)]
      exact (M.orderEmbOfFin rfl).strictMono (Nat.sub_lt_sub_right (by omega) hij)

theorem subdivParam_no_mem_between {M : Finset ℝ} (hM : ∀ t ∈ M, t ∈ Ioo (0 : ℝ) 1)
    {r : ℕ} (hr : r ≤ M.card) {t : ℝ} (htM : t ∈ M) :
    ¬ (subdivParam M r < t ∧ t < subdivParam M (r + 1)) := by
  rintro ⟨hlo, hhi⟩
  have hrange : t ∈ range (M.orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]; exact htM
  rcases hrange with ⟨k, rfl⟩
  have hk_le : k.val + 1 ≤ M.card := k.isLt
  have hidx_eq : subdivParam M (k.val + 1) = (M.orderEmbOfFin rfl) k := by
    rw [subdivParam_of_pos_le (by omega) hk_le]
    rfl
  rw [← hidx_eq] at hlo hhi
  have hmono := subdivParam_strictMonoOn hM
  have h1 := (hmono.lt_iff_lt (by change r ≤ M.card + 1; omega)
    (by change k.val + 1 ≤ M.card + 1; omega)).mp hlo
  have h2 := (hmono.lt_iff_lt (by change k.val + 1 ≤ M.card + 1; omega)
    (by change r + 1 ≤ M.card + 1; omega)).mp hhi
  omega

private noncomputable def momentVec (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[1, t, t ^ 2]

private lemma vandermonde_three_ne_zero {t₁ t₂ t₃ : ℝ} (h12 : t₁ ≠ t₂) (h13 : t₁ ≠ t₃)
    (h23 : t₂ ≠ t₃) :
    ∀ a b c : ℝ, a • momentVec t₁ + b • momentVec t₂ + c • momentVec t₃ = 0 →
      a = 0 ∧ b = 0 ∧ c = 0 := by
  intro a b c h0
  have e0 : a + b + c = 0 := by
    simpa [momentVec] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h0
  have e1 : a * t₁ + b * t₂ + c * t₃ = 0 := by
    simpa [momentVec] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) h0
  have e2 : a * t₁ ^ 2 + b * t₂ ^ 2 + c * t₃ ^ 2 = 0 := by
    simpa [momentVec] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h0
  have hdiff12 : t₂ - t₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm h12)
  have hdiff13 : t₃ - t₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm h13)
  have hdiff23 : t₃ - t₂ ≠ 0 := sub_ne_zero.mpr (Ne.symm h23)
  have f1 : b * (t₂ - t₁) + c * (t₃ - t₁) = 0 := by linear_combination e1 - t₁ * e0
  have f2 : b * (t₂ - t₁) * (t₂ + t₁) + c * (t₃ - t₁) * (t₃ + t₁) = 0 := by
    linear_combination e2 - t₁ ^ 2 * e0
  have f3 : c * (t₃ - t₁) * (t₃ - t₂) = 0 := by
    linear_combination f2 - (t₂ + t₁) * f1
  have hc : c = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp f3).resolve_right hdiff23)).resolve_right hdiff13
  have hb : b = 0 := by
    rw [hc, zero_mul, add_zero] at f1
    exact (mul_eq_zero.mp f1).resolve_right hdiff12
  have ha : a = 0 := by linarith
  exact ⟨ha, hb, hc⟩

/-- Given finitely many pairs `(u, v)` in `ℝ³`, there exists a unit vector `N` outside every
plane `span {u, v}`. -/
theorem exists_pole_avoiding_planes
    (planes : Finset (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))) :
    ∃ N : EuclideanSpace ℝ (Fin 3), ‖N‖ = 1 ∧
      ∀ p ∈ planes, ∀ a b : ℝ, N ≠ a • p.1 + b • p.2 := by
  classical
  have hfin : ∀ p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3),
      {t : ℝ | ∃ a b : ℝ, momentVec t = a • p.1 + b • p.2}.Finite := by
    intro p
    by_contra hinf
    have hinf' : Set.Infinite {t : ℝ | ∃ a b : ℝ, momentVec t = a • p.1 + b • p.2} := hinf
    obtain ⟨t₁, ht₁⟩ := hinf'.nonempty
    obtain ⟨t₂, ht₂, ht2_not⟩ := hinf'.exists_notMem_finset {t₁}
    obtain ⟨t₃, ht₃, ht3_not⟩ := hinf'.exists_notMem_finset {t₁, t₂}
    have h12 : t₁ ≠ t₂ := fun h ↦ ht2_not (by simp [h])
    have h13 : t₁ ≠ t₃ := fun h ↦ ht3_not (by simp [h])
    have h23 : t₂ ≠ t₃ := fun h ↦ ht3_not (by simp [h])
    rcases ht₁ with ⟨a₁, b₁, he₁⟩
    rcases ht₂ with ⟨a₂, b₂, he₂⟩
    rcases ht₃ with ⟨a₃, b₃, he₃⟩
    let c₁ : ℝ := a₂ * b₃ - a₃ * b₂
    let c₂ : ℝ := a₃ * b₁ - a₁ * b₃
    let c₃ : ℝ := a₁ * b₂ - a₂ * b₁
    have hcomb : c₁ • momentVec t₁ + c₂ • momentVec t₂ + c₃ • momentVec t₃ = 0 := by
      rw [he₁, he₂, he₃]
      simp only [c₁, c₂, c₃, smul_add, smul_smul]
      have hα : (a₂ * b₃ - a₃ * b₂) * a₁ + (a₃ * b₁ - a₁ * b₃) * a₂ +
          (a₁ * b₂ - a₂ * b₁) * a₃ = 0 := by ring
      have hβ : (a₂ * b₃ - a₃ * b₂) * b₁ + (a₃ * b₁ - a₁ * b₃) * b₂ +
          (a₁ * b₂ - a₂ * b₁) * b₃ = 0 := by ring
      calc
        ((a₂ * b₃ - a₃ * b₂) * a₁) • p.1 + ((a₂ * b₃ - a₃ * b₂) * b₁) • p.2 +
            (((a₃ * b₁ - a₁ * b₃) * a₂) • p.1 + ((a₃ * b₁ - a₁ * b₃) * b₂) • p.2) +
            (((a₁ * b₂ - a₂ * b₁) * a₃) • p.1 + ((a₁ * b₂ - a₂ * b₁) * b₃) • p.2)
            = ((a₂ * b₃ - a₃ * b₂) * a₁ + (a₃ * b₁ - a₁ * b₃) * a₂ +
                (a₁ * b₂ - a₂ * b₁) * a₃) • p.1 +
              ((a₂ * b₃ - a₃ * b₂) * b₁ + (a₃ * b₁ - a₁ * b₃) * b₂ +
                (a₁ * b₂ - a₂ * b₁) * b₃) • p.2 := by
              simp only [add_smul]; abel
        _ = 0 := by rw [hα, hβ, zero_smul, zero_smul, add_zero]
    obtain ⟨hc1, hc2, hc3⟩ := vandermonde_three_ne_zero h12 h13 h23 c₁ c₂ c₃ hcomb
    by_cases h1_zero : a₁ = 0 ∧ b₁ = 0
    · have : momentVec t₁ = 0 := by rw [he₁, h1_zero.1, h1_zero.2, zero_smul, zero_smul, add_zero]
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) this
      simp [momentVec] at h0
    · rcases not_and_or.mp h1_zero with ha1 | hb1
      · have hb2 : b₂ = b₁ * (a₂ / a₁) := by
          have : a₁ * b₂ = a₂ * b₁ := sub_eq_zero.mp hc3
          field_simp [ha1]; linarith
        have hlin12 :
            (a₂ / a₁) • momentVec t₁ + (-1 : ℝ) • momentVec t₂ + (0 : ℝ) • momentVec t₃ = 0 := by
          rw [he₁, he₂, hb2]
          simp only [smul_add, smul_smul, zero_smul, add_zero, div_mul_cancel₀ _ ha1]
          module
        obtain ⟨_, hd2, _⟩ := vandermonde_three_ne_zero h12 h13 h23 (a₂ / a₁) (-1) 0 hlin12
        norm_num at hd2
      · have ha2 : a₂ = a₁ * (b₂ / b₁) := by
          have : a₁ * b₂ = a₂ * b₁ := sub_eq_zero.mp hc3
          field_simp [hb1]; linarith
        have hlin12 :
            (b₂ / b₁) • momentVec t₁ + (-1 : ℝ) • momentVec t₂ + (0 : ℝ) • momentVec t₃ = 0 := by
          rw [he₁, he₂, ha2]
          simp only [smul_add, smul_smul, zero_smul, add_zero, div_mul_cancel₀ _ hb1]
          module
        obtain ⟨_, hd2, _⟩ := vandermonde_three_ne_zero h12 h13 h23 (b₂ / b₁) (-1) 0 hlin12
        norm_num at hd2
  have hunion : (⋃ p ∈ planes, {t : ℝ | ∃ a b : ℝ, momentVec t = a • p.1 + b • p.2}).Finite :=
    planes.finite_toSet.biUnion fun p _ ↦ hfin p
  obtain ⟨t₀, ht₀⟩ := (Set.infinite_univ.sdiff hunion).nonempty
  have hm_ne : momentVec t₀ ≠ 0 := by
    intro h0
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h0
    simp [momentVec] at this
  have hnorm_pos : 0 < ‖momentVec t₀‖ := norm_pos_iff.mpr hm_ne
  refine ⟨‖momentVec t₀‖⁻¹ • momentVec t₀, ?_, fun p hp a b heq ↦ ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm_pos),
      inv_mul_cancel₀ hnorm_pos.ne']
  · refine ht₀.2 (mem_iUnion.mpr ⟨p, mem_iUnion.mpr ⟨hp,
      ⟨‖momentVec t₀‖ * a, ‖momentVec t₀‖ * b, ?_⟩⟩⟩)
    calc
      momentVec t₀ = ‖momentVec t₀‖ • (‖momentVec t₀‖⁻¹ • momentVec t₀) := by
        rw [smul_smul, mul_inv_cancel₀ hnorm_pos.ne', one_smul]
      _ = ‖momentVec t₀‖ • (a • p.1 + b • p.2) := congrArg (‖momentVec t₀‖ • ·) heq
      _ = (‖momentVec t₀‖ * a) • p.1 + (‖momentVec t₀‖ * b) • p.2 := by
        simp only [smul_add, smul_smul]

private noncomputable def cross3 (u v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

private lemma inner_cross3_left (u v : EuclideanSpace ℝ (Fin 3)) : ⟪u, cross3 u v⟫ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [cross3, RCLike.inner_apply]
  ring

private lemma inner_cross3_right (u v : EuclideanSpace ℝ (Fin 3)) : ⟪v, cross3 u v⟫ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [cross3, RCLike.inner_apply]
  ring

private lemma norm_sq_cross3_of_orthonormal {u v : EuclideanSpace ℝ (Fin 3)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0) :
    ‖cross3 u v‖ ^ 2 = 1 := by
  have hu2 : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
    have h := congrArg (· ^ 2) hu
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] at h
    linarith
  have hv2 : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 := by
    have h := congrArg (· ^ 2) hv
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] at h
    linarith
  have huv' : v 0 * u 0 + v 1 * u 1 + v 2 * u 2 = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_three] at huv
    simpa [RCLike.inner_apply] using huv
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp only [cross3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  nlinarith [sq_nonneg (v 0 * u 0 + v 1 * u 1 + v 2 * u 2)]

/-- Any unit vector `N` in `ℝ³` extends to an orthonormal triple `(e₁, e₂, N)`. -/
theorem exists_orthonormal_with_third {N : EuclideanSpace ℝ (Fin 3)} (hN : ‖N‖ = 1) :
    ∃ e₁ e₂ : EuclideanSpace ℝ (Fin 3),
      ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ ⟪e₁, e₂⟫ = 0 ∧ ⟪e₁, N⟫ = 0 ∧ ⟪e₂, N⟫ = 0 := by
  have hnot_all : ∃ a : EuclideanSpace ℝ (Fin 3), a - ⟪N, a⟫ • N ≠ 0 := by
    by_contra! hall
    have h0 := hall !₂[1, 0, 0]
    have h1 := hall !₂[0, 1, 0]
    have c0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) h0
    have c00 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h0
    have c11 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) h1
    simp only [PiLp.inner_apply, Fin.sum_univ_three, PiLp.sub_apply, PiLp.smul_apply,
      PiLp.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      RCLike.inner_apply, conj_trivial, smul_eq_mul] at c0 c00 c11
    have hprod : N 0 * N 1 = 0 := by linarith
    rcases mul_eq_zero.mp hprod with hN0 | hN1
    · nlinarith
    · nlinarith
  rcases hnot_all with ⟨a, ha⟩
  let w : EuclideanSpace ℝ (Fin 3) := a - ⟪N, a⟫ • N
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr ha
  let e₁ : EuclideanSpace ℝ (Fin 3) := ‖w‖⁻¹ • w
  have he₁_norm : ‖e₁‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw_pos), inv_mul_cancel₀ hw_pos.ne']
  have he₁_N : ⟪e₁, N⟫ = 0 := by
    have hNsq : ⟪N, N⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, hN, one_pow]
    dsimp [e₁, w]
    rw [real_inner_smul_left, inner_sub_left, real_inner_smul_left, hNsq, mul_one,
      real_inner_comm, sub_self, mul_zero]
  let e₂ : EuclideanSpace ℝ (Fin 3) := cross3 N e₁
  have he₂_norm : ‖e₂‖ = 1 := by
    have hsq := norm_sq_cross3_of_orthonormal hN he₁_norm (by rw [real_inner_comm]; exact he₁_N)
    nlinarith [norm_nonneg e₂]
  exact ⟨e₁, e₂, he₁_norm, he₂_norm,
    inner_cross3_right N e₁,
    he₁_N, by rw [real_inner_comm]; exact inner_cross3_left N e₁⟩

/-- Stereographic projection from pole `N` in orthonormal frame `(e₁, e₂, N)` onto `ℂ`. -/
noncomputable def stereoProj (e₁ e₂ N x : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ((⟪e₁, x⟫ / (1 - ⟪N, x⟫) : ℝ) : ℂ) + ((⟪e₂, x⟫ / (1 - ⟪N, x⟫) : ℝ) : ℂ) * Complex.I

private lemma inner_lt_one_of_unit_ne {N x : EuclideanSpace ℝ (Fin 3)}
    (hN : ‖N‖ = 1) (hx : ‖x‖ = 1) (hxN : x ≠ N) :
    ⟪N, x⟫ < 1 := by
  have hle : ⟪N, x⟫ ≤ 1 := by
    have hcs := abs_real_inner_le_norm N x
    rw [hN, hx, mul_one] at hcs
    exact (abs_le.mp hcs).2
  refine lt_of_le_of_ne hle fun heq ↦ hxN ?_
  have hnsq : ‖x - N‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, real_inner_comm, hN, hx, heq]
    ring
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnsq))

theorem continuousOn_stereoProj {e₁ e₂ N : EuclideanSpace ℝ (Fin 3)} (hN : ‖N‖ = 1) :
    ContinuousOn (stereoProj e₁ e₂ N) {x : EuclideanSpace ℝ (Fin 3) | ‖x‖ = 1 ∧ x ≠ N} := by
  intro x hx
  have hden : 1 - ⟪N, x⟫ ≠ 0 := sub_ne_zero.mpr (inner_lt_one_of_unit_ne hN hx.1 hx.2).ne'
  have hre : Continuous fun y : EuclideanSpace ℝ (Fin 3) ↦ ⟪e₁, y⟫ :=
    continuous_const.inner continuous_id
  have him : Continuous fun y : EuclideanSpace ℝ (Fin 3) ↦ ⟪e₂, y⟫ :=
    continuous_const.inner continuous_id
  have hbot : Continuous fun y : EuclideanSpace ℝ (Fin 3) ↦ 1 - ⟪N, y⟫ :=
    continuous_const.sub (continuous_const.inner continuous_id)
  have h1 :
      ContinuousAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ ((⟪e₁, y⟫ / (1 - ⟪N, y⟫) : ℝ) : ℂ)) x :=
    Complex.continuous_ofReal.continuousAt.comp (hre.continuousAt.div hbot.continuousAt hden)
  have h2 :
      ContinuousAt
        (fun y : EuclideanSpace ℝ (Fin 3) ↦ ((⟪e₂, y⟫ / (1 - ⟪N, y⟫) : ℝ) : ℂ) * Complex.I) x :=
    (Complex.continuous_ofReal.continuousAt.comp (him.continuousAt.div hbot.continuousAt hden)).mul
      continuousAt_const
  exact (h1.add h2).continuousWithinAt

theorem injOn_stereoProj {e₁ e₂ N : EuclideanSpace ℝ (Fin 3)}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (hN : ‖N‖ = 1)
    (h12 : ⟪e₁, e₂⟫ = 0) (h1N : ⟪e₁, N⟫ = 0) (h2N : ⟪e₂, N⟫ = 0) :
    InjOn (stereoProj e₁ e₂ N) {x : EuclideanSpace ℝ (Fin 3) | ‖x‖ = 1 ∧ x ≠ N} := by
  have he21 : ⟪e₂, e₁⟫ = 0 := by rw [real_inner_comm]; exact h12
  have hNe1 : ⟪N, e₁⟫ = 0 := by rw [real_inner_comm]; exact h1N
  have hNe2 : ⟪N, e₂⟫ = 0 := by rw [real_inner_comm]; exact h2N
  have hrecon : ∀ x : EuclideanSpace ℝ (Fin 3),
      x = ⟪e₁, x⟫ • e₁ + ⟪e₂, x⟫ • e₂ + ⟪N, x⟫ • N := by
    intro x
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
  have hparseval : ∀ x : EuclideanSpace ℝ (Fin 3),
      ⟪e₁, x⟫ ^ 2 + ⟪e₂, x⟫ ^ 2 + ⟪N, x⟫ ^ 2 = ‖x‖ ^ 2 := by
    intro x
    have hx_eq := hrecon x
    calc
      ⟪e₁, x⟫ ^ 2 + ⟪e₂, x⟫ ^ 2 + ⟪N, x⟫ ^ 2
          = ⟪e₁, x⟫ * ⟪e₁, x⟫ + ⟪e₂, x⟫ * ⟪e₂, x⟫ + ⟪N, x⟫ * ⟪N, x⟫ := by ring
      _ = ⟪⟪e₁, x⟫ • e₁ + ⟪e₂, x⟫ • e₂ + ⟪N, x⟫ • N, x⟫ := by
          rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
            real_inner_smul_left]
      _ = ⟪x, x⟫ := by rw [← hx_eq]
      _ = ‖x‖ ^ 2 := real_inner_self_eq_norm_sq x
  intro x hx y hy hxy
  have hsx : 0 < 1 - ⟪N, x⟫ := sub_pos.mpr (inner_lt_one_of_unit_ne hN hx.1 hx.2)
  have hsy : 0 < 1 - ⟪N, y⟫ := sub_pos.mpr (inner_lt_one_of_unit_ne hN hy.1 hy.2)
  have hre : ⟪e₁, x⟫ / (1 - ⟪N, x⟫) = ⟪e₁, y⟫ / (1 - ⟪N, y⟫) := by
    have h := congrArg Complex.re hxy
    simp only [stereoProj, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero] at h
    linarith
  have him : ⟪e₂, x⟫ / (1 - ⟪N, x⟫) = ⟪e₂, y⟫ / (1 - ⟪N, y⟫) := by
    have h := congrArg Complex.im hxy
    simp only [stereoProj, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.ofReal_re, Complex.I_re, Complex.I_im, mul_zero, mul_one] at h
    linarith
  set u : ℝ := ⟪e₁, x⟫ / (1 - ⟪N, x⟫)
  set v : ℝ := ⟪e₂, x⟫ / (1 - ⟪N, x⟫)
  set sx : ℝ := 1 - ⟪N, x⟫
  set sy : ℝ := 1 - ⟪N, y⟫
  have hx1 : ⟪e₁, x⟫ = u * sx := (div_eq_iff hsx.ne').mp rfl
  have hx2 : ⟪e₂, x⟫ = v * sx := (div_eq_iff hsx.ne').mp rfl
  have hy1 : ⟪e₁, y⟫ = u * sy := (div_eq_iff hsy.ne').mp hre.symm
  have hy2 : ⟪e₂, y⟫ = v * sy := (div_eq_iff hsy.ne').mp him.symm
  have hpx := hparseval x
  have hpy := hparseval y
  rw [hx.1, one_pow, hx1, hx2, show ⟪N, x⟫ = 1 - sx by dsimp [sx]; ring] at hpx
  rw [hy.1, one_pow, hy1, hy2, show ⟪N, y⟫ = 1 - sy by dsimp [sy]; ring] at hpy
  have hden_pos : 0 < u ^ 2 + v ^ 2 + 1 := by positivity
  have hsx_eq : (u ^ 2 + v ^ 2 + 1) * sx = 2 := by
    have : sx * ((u ^ 2 + v ^ 2 + 1) * sx - 2) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hsx.ne')
  have hsy_eq : (u ^ 2 + v ^ 2 + 1) * sy = 2 := by
    have : sy * ((u ^ 2 + v ^ 2 + 1) * sy - 2) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hsy.ne')
  have hs_eq : sx = sy := mul_left_cancel₀ hden_pos.ne' (hsx_eq.trans hsy_eq.symm)
  have hN_eq : ⟪N, x⟫ = ⟪N, y⟫ := by dsimp [sx, sy] at hs_eq; linarith
  rw [hrecon x, hrecon y, hx1, hx2, hy1, hy2, hs_eq, hN_eq]

end Papers.arxiv_1705_01272
