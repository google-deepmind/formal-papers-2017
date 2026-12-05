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

public import Papers.arxiv_1705_01272.PlanarProjection
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal

/-!
# Planar Corner-Angle Lower Bound, Similar-Slope Bucketing, and Triangle Removal

This module formalizes the combinatorial and trigonometric core of Section 3 of József Solymosi
and Ching Wong, *Intersecting hexagons in 3-space* (`arXiv:1705.01272v3`, `Hexagons.tex`,
lines 207–221):

1. **Planar corner-angle lower bound (`triangle_corner_angle_ge`)**: in any planar triangle
   `△ A B C` with side ratio `dist B A / dist B C ≤ c'` and angle `∠ A B C ∈ [α', π - α']`,
   the angle at `A` satisfies
   `∠ B A C ≥ arctan (sin α' / (c' + cos α'))`.
2. **Similar-slope pigeonhole bucketing (`exists_similar_slope_subfamily`)**: by covering the
   unit circle in `ℝ²` with finitely many small balls, any family of `(c', α')`-fat hexagons
   admits a linear-sized subfamily whose inscribed odd-vertex triangles `(A_i, C_i, E_i)`
   pairwise agree in all three edge directions up to a prescribed angular tolerance `φ > 0`.
3. **Rainbow triangle extraction (`exists_rainbow_triangle_of_edge_disjoint`)**: applying
   `SimpleGraph.triangle_removal` (`Mathlib.Combinatorics.SimpleGraph.Triangle.Removal`) to the
   union of pairwise edge-disjoint inscribed triangles on `n` vertices produces, for all
   sufficiently large `n`, a triangle `T` whose three edges come from three distinct hexagons.

## References

* J. Solymosi and C. Wong, *Intersecting hexagons in 3-space*, `arXiv:1705.01272v3`, Section 3.
* I. Z. Ruzsa and E. Szemerédi, *Triple systems with no six points carrying three triangles*,
  Colloq. Math. Soc. János Bolyai 18 (1978), 939–945.
-/

public section

open Set Finset EuclideanGeometry
open scoped RealInnerProductSpace EuclideanGeometry

namespace Papers.arxiv_1705_01272

/-- Lower bound `arctan (sin α' / (c' + cos α'))` on the corner angles `∠ B_i A_i C_i` of a
`(c', α')`-fat hexagon in the plane (Section 3 of `arXiv:1705.01272v3`). -/
noncomputable def planarCornerAngleLowerBound (c' α' : ℝ) : ℝ :=
  Real.arctan (Real.sin α' / (c' + Real.cos α'))

theorem planarCornerAngleLowerBound_pos {c' α' : ℝ}
    (hc' : 1 ≤ c') (hα'0 : 0 < α') (hα'pi : α' < Real.pi / 2) :
    0 < planarCornerAngleLowerBound c' α' := by
  have hsin : 0 < Real.sin α' := Real.sin_pos_of_mem_Ioo ⟨hα'0, by linarith [Real.pi_pos]⟩
  have hcos : 0 < Real.cos α' := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hα'pi⟩
  exact Real.arctan_pos.mpr (div_pos hsin (by linarith))

theorem planarCornerAngleLowerBound_lt_pi_div_two (c' α' : ℝ) :
    planarCornerAngleLowerBound c' α' < Real.pi / 2 :=
  Real.arctan_lt_pi_div_two _

/-- Unit direction `(‖Q - P‖)⁻¹ • (Q - P)` from `P` to `Q` in `ℝ²`. -/
noncomputable def unitDir2 (P Q : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (‖Q - P‖)⁻¹ • (Q - P)

theorem norm_unitDir2 {P Q : EuclideanSpace ℝ (Fin 2)} (hQP : Q ≠ P) :
    ‖unitDir2 P Q‖ = 1 := by
  have hn : 0 < ‖Q - P‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hQP)
  rw [unitDir2, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']

/-- Counterclockwise `90°` rotation `(-v₁, v₀)` in `ℝ²`. -/
noncomputable def rot90 (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[-v 1, v 0]

private lemma norm_rot90 (v : EuclideanSpace ℝ (Fin 2)) : ‖rot90 v‖ = ‖v‖ := by
  have hsq : ‖rot90 v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp [rot90]
    ring
  nlinarith [norm_nonneg (rot90 v), norm_nonneg v]

private lemma inner_self_rot90 (v : EuclideanSpace ℝ (Fin 2)) : ⟪v, rot90 v⟫ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [rot90, RCLike.inner_apply]
  ring

private lemma parseval_rot90 {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1)
    (w : EuclideanSpace ℝ (Fin 2)) :
    w = ⟪u, w⟫ • u + ⟪rot90 u, w⟫ • rot90 u ∧
      ⟪u, w⟫ ^ 2 + ⟪rot90 u, w⟫ ^ 2 = ‖w‖ ^ 2 := by
  have hu_sq : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    have h := congrArg (· ^ 2) hu
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at h
    linarith
  have hdecomp : w = ⟪u, w⟫ • u + ⟪rot90 u, w⟫ • rot90 u := by
    ext m
    fin_cases m
    · simp [PiLp.inner_apply, Fin.sum_univ_two, rot90, RCLike.inner_apply]
      linear_combination -(w 0) * hu_sq
    · simp [PiLp.inner_apply, Fin.sum_univ_two, rot90, RCLike.inner_apply]
      linear_combination -(w 1) * hu_sq
  refine ⟨hdecomp, ?_⟩
  have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) hdecomp
  have horth : ⟪⟪u, w⟫ • u, ⟪rot90 u, w⟫ • rot90 u⟫ = 0 := by
    rw [real_inner_smul_left, real_inner_smul_right, inner_self_rot90, mul_zero, mul_zero]
  rw [norm_add_sq_real, horth, norm_smul, norm_smul, hu, norm_rot90, hu,
    Real.norm_eq_abs, Real.norm_eq_abs] at h1
  nlinarith [sq_abs ⟪u, w⟫, sq_abs ⟪rot90 u, w⟫]

/-- Corner angle lower bound in a planar triangle `△ A B C`: if `dist B A ≤ c' * dist B C` and
`∠ A B C ∈ [α', π - α']`, then `∠ B A C ≥ arctan (sin α' / (c' + cos α'))`. -/
theorem triangle_corner_angle_ge {c' α' : ℝ}
    (hc' : 1 ≤ c') (hα'0 : 0 < α') (hα'pi : α' < Real.pi / 2)
    {A B C : EuclideanSpace ℝ (Fin 2)} (hBA : B ≠ A) (hCB : C ≠ B)
    (hrat : dist B A ≤ c' * dist B C)
    (hlo : α' ≤ EuclideanGeometry.angle A B C)
    (hhi : EuclideanGeometry.angle A B C ≤ Real.pi - α') :
    planarCornerAngleLowerBound c' α' ≤ EuclideanGeometry.angle B A C := by
  have hCA : C ≠ A := by
    rintro rfl
    rw [EuclideanGeometry.angle, InnerProductGeometry.angle_self (vsub_ne_zero.mpr hCB)] at hlo
    linarith
  let c₀ := ‖B - A‖
  let a := ‖C - B‖
  have hc₀ : 0 < c₀ := norm_pos_iff.mpr (sub_ne_zero.mpr hBA)
  have ha : 0 < a := norm_pos_iff.mpr (sub_ne_zero.mpr hCB)
  have hrat' : c₀ ≤ c' * a := by
    rw [dist_eq_norm, dist_eq_norm, norm_sub_rev B C] at hrat
    exact hrat
  let u := unitDir2 A B
  let w := unitDir2 B C
  have hu : ‖u‖ = 1 := norm_unitDir2 hBA
  have hw : ‖w‖ = 1 := norm_unitDir2 hCB
  have hBA_eq : B - A = c₀ • u := by
    dsimp [u, unitDir2, c₀]
    rw [smul_smul, mul_inv_cancel₀ hc₀.ne', one_smul]
  have hCB_eq : C - B = a • w := by
    dsimp [w, unitDir2, a]
    rw [smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
  let β := EuclideanGeometry.angle A B C
  have hcos_uw : ⟪u, w⟫ = -Real.cos β := by
    have h1 : Real.cos β = Real.cos (InnerProductGeometry.angle (A -ᵥ B) (C -ᵥ B)) := rfl
    rw [InnerProductGeometry.cos_angle] at h1
    have hAB_eq : A -ᵥ B = (-c₀) • u := by
      rw [vsub_eq_sub, neg_smul, ← hBA_eq]
      abel
    have hCB_v : C -ᵥ B = a • w := by rw [vsub_eq_sub]; exact hCB_eq
    rw [hAB_eq, hCB_v, real_inner_smul_left, real_inner_smul_right, norm_smul, norm_smul,
      hu, hw, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, abs_of_pos hc₀, abs_of_pos ha] at h1
    have h1' : Real.cos β = -⟪u, w⟫ := by
      calc
        Real.cos β = -c₀ * (a * ⟪u, w⟫) / (c₀ * 1 * (a * 1)) := h1
        _ = -⟪u, w⟫ := by field_simp [hc₀.ne', ha.ne']
    linarith
  have hsin_α' : 0 < Real.sin α' := Real.sin_pos_of_mem_Ioo ⟨hα'0, by linarith [Real.pi_pos]⟩
  have hcos_α' : 0 < Real.cos α' := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hα'pi⟩
  have habs_uw : |⟪u, w⟫| ≤ Real.cos α' := by
    rw [hcos_uw, abs_neg, abs_le]
    refine ⟨?_, Real.cos_le_cos_of_nonneg_of_le_pi hα'0.le (by linarith) hlo⟩
    have h := Real.cos_le_cos_of_nonneg_of_le_pi
      (x := β) (y := Real.pi - α')
      (EuclideanGeometry.angle_nonneg _ _ _) (by linarith [Real.pi_pos]) hhi
    rw [Real.cos_pi_sub] at h
    linarith
  obtain ⟨hw_decomp, hw_par⟩ := parseval_rot90 hu w
  rw [hw, one_pow] at hw_par
  have hperp_sq : Real.sin α' ^ 2 ≤ ⟪rot90 u, w⟫ ^ 2 := by
    have hsc_α' := Real.sin_sq_add_cos_sq α'
    have huw_sq : ⟪u, w⟫ ^ 2 ≤ Real.cos α' ^ 2 := by
      have := mul_self_le_mul_self (abs_nonneg ⟪u, w⟫) habs_uw
      simpa [sq, abs_mul_abs_self] using this
    linarith
  have habs_perp : Real.sin α' ≤ |⟪rot90 u, w⟫| := by
    nlinarith [abs_nonneg ⟪rot90 u, w⟫, sq_abs ⟪rot90 u, w⟫]
  have hCA_eq : C - A = (c₀ + a * ⟪u, w⟫) • u + (a * ⟪rot90 u, w⟫) • rot90 u := by
    calc
      C - A = (B - A) + (C - B) := by abel
      _ = c₀ • u + a • (⟪u, w⟫ • u + ⟪rot90 u, w⟫ • rot90 u) := by
          rw [hBA_eq, hCB_eq, ← hw_decomp]
      _ = (c₀ + a * ⟪u, w⟫) • u + (a * ⟪rot90 u, w⟫) • rot90 u := by
          rw [smul_add, smul_smul, smul_smul, add_smul]
          abel
  let γ := EuclideanGeometry.angle B A C
  have hγ_nonneg : 0 ≤ γ := EuclideanGeometry.angle_nonneg _ _ _
  have hγ_le_pi : γ ≤ Real.pi := EuclideanGeometry.angle_le_pi _ _ _
  have hinner_BAC : ⟪B -ᵥ A, C -ᵥ A⟫ = c₀ * (c₀ + a * ⟪u, w⟫) := by
    rw [vsub_eq_sub, vsub_eq_sub, hBA_eq, hCA_eq, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hu, inner_self_rot90]
    ring
  by_cases hnonpos : c₀ + a * ⟪u, w⟫ ≤ 0
  · have hcos_γ_nonpos : Real.cos γ ≤ 0 := by
      change Real.cos (InnerProductGeometry.angle (B -ᵥ A) (C -ᵥ A)) ≤ 0
      rw [InnerProductGeometry.cos_angle, hinner_BAC]
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hc₀.le hnonpos) (by positivity)
    have hpi2 : Real.pi / 2 ≤ γ := by
      by_contra hlt
      push Not at hlt
      have hpos := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hlt⟩
      linarith
    exact (planarCornerAngleLowerBound_lt_pi_div_two c' α').le.trans hpi2
  · push Not at hnonpos
    have hcos_γ_pos : 0 < Real.cos γ := by
      change 0 < Real.cos (InnerProductGeometry.angle (B -ᵥ A) (C -ᵥ A))
      rw [InnerProductGeometry.cos_angle, hinner_BAC]
      have hden : 0 < ‖B -ᵥ A‖ * ‖C -ᵥ A‖ := by
        rw [vsub_eq_sub, vsub_eq_sub]
        exact mul_pos hc₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hCA))
      exact div_pos (mul_pos hc₀ hnonpos) hden
    have hγ_lt_pi2 : γ < Real.pi / 2 := by
      by_contra hge
      push Not at hge
      have hle := Real.cos_nonpos_of_pi_div_two_le_of_le hge (by linarith [Real.pi_pos])
      linarith
    have hCA_sq : ‖C - A‖ ^ 2 = (c₀ + a * ⟪u, w⟫) ^ 2 + (a * ⟪rot90 u, w⟫) ^ 2 := by
      have horth : ⟪(c₀ + a * ⟪u, w⟫) • u, (a * ⟪rot90 u, w⟫) • rot90 u⟫ = 0 := by
        rw [real_inner_smul_left, real_inner_smul_right, inner_self_rot90, mul_zero, mul_zero]
      rw [hCA_eq, norm_add_sq_real, horth, norm_smul, norm_smul, hu, norm_rot90, hu,
        Real.norm_eq_abs, Real.norm_eq_abs]
      nlinarith [sq_abs (c₀ + a * ⟪u, w⟫), sq_abs (a * ⟪rot90 u, w⟫)]
    have hcos_γ : Real.cos γ = (c₀ + a * ⟪u, w⟫) / ‖C - A‖ := by
      change Real.cos (InnerProductGeometry.angle (B -ᵥ A) (C -ᵥ A)) = _
      rw [InnerProductGeometry.cos_angle, hinner_BAC, vsub_eq_sub, vsub_eq_sub]
      change c₀ * (c₀ + a * ⟪u, w⟫) / (c₀ * ‖C - A‖) = _
      field_simp [hc₀.ne']
    have hsin_γ_nonneg : 0 ≤ Real.sin γ :=
      Real.sin_nonneg_of_mem_Icc ⟨hγ_nonneg, hγ_le_pi⟩
    have hsin_γ : Real.sin γ = (a * |⟪rot90 u, w⟫|) / ‖C - A‖ := by
      have hCA_pos : 0 < ‖C - A‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hCA)
      have hsq : Real.sin γ ^ 2 = ((a * |⟪rot90 u, w⟫|) / ‖C - A‖) ^ 2 := by
        have hsc := Real.sin_sq_add_cos_sq γ
        rw [hcos_γ, div_pow] at hsc
        rw [eq_sub_iff_add_eq.mpr hsc, div_pow, one_sub_div (sq_pos_of_pos hCA_pos).ne', hCA_sq]
        congr 1
        have habs2 : |⟪rot90 u, w⟫| ^ 2 = ⟪rot90 u, w⟫ ^ 2 := sq_abs _
        rw [mul_pow, mul_pow, habs2]
        ring
      exact (sq_eq_sq₀ hsin_γ_nonneg (by positivity)).mp hsq
    have htan_γ : Real.tan γ = (a * |⟪rot90 u, w⟫|) / (c₀ + a * ⟪u, w⟫) := by
      rw [Real.tan_eq_sin_div_cos, hsin_γ, hcos_γ]
      have hCA_pos : 0 < ‖C - A‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hCA)
      field_simp [hCA_pos.ne', hnonpos.ne']
    have huw_le : ⟪u, w⟫ ≤ Real.cos α' := (abs_le.mp habs_uw).2
    have hden_ub : c₀ + a * ⟪u, w⟫ ≤ a * (c' + Real.cos α') := by
      have h1 : a * ⟪u, w⟫ ≤ a * Real.cos α' := mul_le_mul_of_nonneg_left huw_le ha.le
      linarith
    have hnum_lb : a * Real.sin α' ≤ a * |⟪rot90 u, w⟫| :=
      mul_le_mul_of_nonneg_left habs_perp ha.le
    have htan_ge : Real.sin α' / (c' + Real.cos α') ≤ Real.tan γ := by
      rw [htan_γ, div_le_div_iff₀ (by linarith) hnonpos]
      calc
        Real.sin α' * (c₀ + a * ⟪u, w⟫) ≤ Real.sin α' * (a * (c' + Real.cos α')) :=
          mul_le_mul_of_nonneg_left hden_ub hsin_α'.le
        _ = (a * Real.sin α') * (c' + Real.cos α') := by ring
        _ ≤ (a * |⟪rot90 u, w⟫|) * (c' + Real.cos α') :=
          mul_le_mul_of_nonneg_right hnum_lb (by linarith)
    calc
      planarCornerAngleLowerBound c' α'
          = Real.arctan (Real.sin α' / (c' + Real.cos α')) := rfl
      _ ≤ Real.arctan (Real.tan γ) := Real.arctan_mono htan_ge
      _ = γ := Real.arctan_tan (by linarith [Real.pi_pos]) hγ_lt_pi2

/-- Two unit vectors `u, v ∈ ℝ²` within Euclidean distance `√(2 (1 - cos φ))` satisfy
`InnerProductGeometry.angle u v ≤ φ`. -/
private lemma angle_le_of_norm_sub_le {φ : ℝ} (hφ0 : 0 < φ) (hφpi : φ < Real.pi / 2)
    {u v : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hdist : ‖u - v‖ ≤ Real.sqrt (2 * (1 - Real.cos φ))) :
    InnerProductGeometry.angle u v ≤ φ := by
  have hcos_φ_lt1 : Real.cos φ < 1 := by
    have hlt := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.pi_pos]) hφ0
    rwa [Real.cos_zero] at hlt
  have hsq : ‖u - v‖ ^ 2 ≤ 2 * (1 - Real.cos φ) := by
    calc
      ‖u - v‖ ^ 2 ≤ Real.sqrt (2 * (1 - Real.cos φ)) ^ 2 :=
        sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)])
      _ = 2 * (1 - Real.cos φ) := Real.sq_sqrt (by linarith)
  have hnorm_sq := norm_sub_sq_real u v
  rw [hu, hv] at hnorm_sq
  have hcos_ge : Real.cos φ ≤ Real.cos (InnerProductGeometry.angle u v) := by
    rw [InnerProductGeometry.cos_angle, hu, hv, mul_one, div_one]
    linarith
  by_contra hgt
  push Not at hgt
  have hlt := Real.cos_lt_cos_of_nonneg_of_le_pi hφ0.le
    (InnerProductGeometry.angle_le_pi u v) hgt
  linarith

/-- Similar-slope bucketing: for any `φ ∈ (0, π / 2)`, there exists a finite bucket count
`B ≥ 1` such that any finite family `F` of planar hexagons with distinct vertices `0, 2, 4`
admits a subfamily `F' ⊆ F` with `F.card ≤ B * F'.card` where every pair `Q₁, Q₂ ∈ F'`
agrees within angle `φ` on all three inscribed diagonal directions `(0 → 2)`, `(2 → 4)`,
and `(4 → 0)`. -/
theorem exists_similar_slope_subfamily {φ : ℝ} (hφ0 : 0 < φ) (hφpi : φ < Real.pi / 2) :
    ∃ B : ℕ, 1 ≤ B ∧
      ∀ (F : Finset (Polygon (EuclideanSpace ℝ (Fin 2)) 6)),
        (∀ Q ∈ F, Function.Injective Q) →
        ∃ F' ⊆ F, F.card ≤ B * F'.card ∧
          ∀ Q₁ ∈ F', ∀ Q₂ ∈ F',
            InnerProductGeometry.angle (Q₁ 2 - Q₁ 0) (Q₂ 2 - Q₂ 0) ≤ φ ∧
            InnerProductGeometry.angle (Q₁ 4 - Q₁ 2) (Q₂ 4 - Q₂ 2) ≤ φ ∧
            InnerProductGeometry.angle (Q₁ 0 - Q₁ 4) (Q₂ 0 - Q₂ 4) ≤ φ := by
  classical
  have hcos_φ_lt1 : Real.cos φ < 1 := by
    have hlt := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.pi_pos]) hφ0
    rwa [Real.cos_zero] at hlt
  let r : ℝ := Real.sqrt (2 * (1 - Real.cos φ)) / 2
  have hr_pos : 0 < r := half_pos (Real.sqrt_pos.mpr (by linarith))
  have hcomp : IsCompact (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isCompact_sphere 0 1
  obtain ⟨NetsSet, hNets_sub, hNets_fin, hNets_cov⟩ :=
    finite_cover_balls_of_compact hcomp hr_pos
  let e₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  have he₀ : e₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    simp [e₀, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  let Nets : Finset (EuclideanSpace ℝ (Fin 2)) := insert e₀ hNets_fin.toFinset
  have hNets_ne : Nets.Nonempty := ⟨e₀, Finset.mem_insert_self _ _⟩
  have hNets_unit : ∀ u ∈ Nets, ‖u‖ = 1 := by
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu'
    · simpa using he₀
    · simpa using hNets_sub (hNets_fin.mem_toFinset.mp hu')
  have hNets_cov' : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆
      ⋃ u ∈ Nets, Metric.ball u r := by
    intro x hx
    rcases mem_iUnion₂.mp (hNets_cov hx) with ⟨u, hu, hxu⟩
    exact mem_iUnion₂.mpr ⟨u, Finset.mem_insert_of_mem (hNets_fin.mem_toFinset.mpr hu), hxu⟩
  let Triples := Nets ×ˢ (Nets ×ˢ Nets)
  have hTriples_ne : Triples.Nonempty :=
    hNets_ne.product (hNets_ne.product hNets_ne)
  refine ⟨Triples.card, Finset.one_le_card.mpr hTriples_ne, fun F hF ↦ ?_⟩
  have hpick : ∀ x : EuclideanSpace ℝ (Fin 2), ∃ u ∈ Nets,
      ‖x‖ = 1 → dist x u < r := by
    intro x
    by_cases hx : ‖x‖ = 1
    · have hxm : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by simp [hx]
      rcases mem_iUnion₂.mp (hNets_cov' hxm) with ⟨u, hu, hxu⟩
      exact ⟨u, hu, fun _ ↦ Metric.mem_ball.mp hxu⟩
    · exact ⟨e₀, Finset.mem_insert_self _ _, fun h ↦ (hx h).elim⟩
  let bucketOf : Polygon (EuclideanSpace ℝ (Fin 2)) 6 →
      EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
    fun Q ↦
      (Classical.choose (hpick (unitDir2 (Q 0) (Q 2))),
        Classical.choose (hpick (unitDir2 (Q 2) (Q 4))),
        Classical.choose (hpick (unitDir2 (Q 4) (Q 0))))
  have hbucket_mem : ∀ Q : Polygon (EuclideanSpace ℝ (Fin 2)) 6, bucketOf Q ∈ Triples := by
    intro Q
    refine Finset.mem_product.mpr ⟨(Classical.choose_spec (hpick _)).1,
      Finset.mem_product.mpr ⟨(Classical.choose_spec (hpick _)).1,
        (Classical.choose_spec (hpick _)).1⟩⟩
  let fiber : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) →
      Finset (Polygon (EuclideanSpace ℝ (Fin 2)) 6) :=
    fun t ↦ F.filter fun Q ↦ bucketOf Q = t
  have hsum : ∑ t ∈ Triples, (fiber t).card = F.card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext Q
      simp only [Finset.mem_biUnion, fiber, Finset.mem_filter]
      exact ⟨fun ⟨_, _, hQ, _⟩ ↦ hQ, fun hQ ↦ ⟨bucketOf Q, hbucket_mem Q, hQ, rfl⟩⟩
    · intro t₁ _ t₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro Q h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  obtain ⟨t₀, _, ht₀_max⟩ : ∃ t ∈ Triples, F.card ≤ Triples.card * (fiber t).card := by
    by_contra! hall
    have hlt : ∑ t ∈ Triples, (fiber t).card < F.card := by
      have hsum_lt : ∑ t ∈ Triples, (Triples.card * (fiber t).card) <
          ∑ _t ∈ Triples, F.card :=
        Finset.sum_lt_sum_of_nonempty hTriples_ne fun t ht ↦ hall t ht
      rw [← Finset.mul_sum, Finset.sum_const, smul_eq_mul] at hsum_lt
      exact Nat.lt_of_mul_lt_mul_left hsum_lt
    linarith
  refine ⟨fiber t₀, Finset.filter_subset _ _, ht₀_max, fun Q₁ hQ₁ Q₂ hQ₂ ↦ ?_⟩
  rcases Finset.mem_filter.mp hQ₁ with ⟨hQ₁F, hb₁⟩
  rcases Finset.mem_filter.mp hQ₂ with ⟨hQ₂F, hb₂⟩
  have hstep : ∀ (a b : Fin 6), a ≠ b →
      (if a = 0 then t₀.1 else if a = 2 then t₀.2.1 else t₀.2.2) =
        Classical.choose (hpick (unitDir2 (Q₁ a) (Q₁ b))) →
      (if a = 0 then t₀.1 else if a = 2 then t₀.2.1 else t₀.2.2) =
        Classical.choose (hpick (unitDir2 (Q₂ a) (Q₂ b))) →
      InnerProductGeometry.angle (Q₁ b - Q₁ a) (Q₂ b - Q₂ a) ≤ φ := by
    intro a b hab hc₁ hc₂
    have h1_ne : Q₁ b ≠ Q₁ a := (hF Q₁ hQ₁F).ne hab.symm
    have h2_ne : Q₂ b ≠ Q₂ a := (hF Q₂ hQ₂F).ne hab.symm
    have hu₁ : ‖unitDir2 (Q₁ a) (Q₁ b)‖ = 1 := norm_unitDir2 h1_ne
    have hu₂ : ‖unitDir2 (Q₂ a) (Q₂ b)‖ = 1 := norm_unitDir2 h2_ne
    have hd₁ : dist (unitDir2 (Q₁ a) (Q₁ b))
        (if a = 0 then t₀.1 else if a = 2 then t₀.2.1 else t₀.2.2) < r := by
      rw [hc₁]
      exact (Classical.choose_spec (hpick _)).2 hu₁
    have hd₂ : dist (unitDir2 (Q₂ a) (Q₂ b))
        (if a = 0 then t₀.1 else if a = 2 then t₀.2.1 else t₀.2.2) < r := by
      rw [hc₂]
      exact (Classical.choose_spec (hpick _)).2 hu₂
    have htri : ‖unitDir2 (Q₁ a) (Q₁ b) - unitDir2 (Q₂ a) (Q₂ b)‖ ≤
        Real.sqrt (2 * (1 - Real.cos φ)) := by
      have h1 : dist (unitDir2 (Q₁ a) (Q₁ b)) (unitDir2 (Q₂ a) (Q₂ b)) ≤
          dist (unitDir2 (Q₁ a) (Q₁ b))
            (if a = 0 then t₀.1 else if a = 2 then t₀.2.1 else t₀.2.2) +
          dist (unitDir2 (Q₂ a) (Q₂ b))
            (if a = 0 then t₀.1 else if a = 2 then t₀.2.1 else t₀.2.2) :=
        dist_triangle_right _ _ _
      rw [dist_eq_norm] at h1
      dsimp [r] at hd₁ hd₂
      linarith
    have hang := angle_le_of_norm_sub_le hφ0 hφpi hu₁ hu₂ htri
    have hpos₁ : 0 < (‖Q₁ b - Q₁ a‖)⁻¹ := inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr h1_ne))
    have hpos₂ : 0 < (‖Q₂ b - Q₂ a‖)⁻¹ := inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr h2_ne))
    dsimp [unitDir2] at hang
    rwa [InnerProductGeometry.angle_smul_left_of_pos _ _ hpos₁,
      InnerProductGeometry.angle_smul_right_of_pos _ _ hpos₂] at hang
  refine ⟨hstep 0 2 (by decide) ?_ ?_, hstep 2 4 (by decide) ?_ ?_, hstep 4 0 (by decide) ?_ ?_⟩
  · simpa using (congrArg Prod.fst hb₁).symm
  · simpa using (congrArg Prod.fst hb₂).symm
  · simpa using (congrArg (fun p ↦ p.2.1) hb₁).symm
  · simpa using (congrArg (fun p ↦ p.2.1) hb₂).symm
  · simpa using (congrArg (fun p ↦ p.2.2) hb₁).symm
  · simpa using (congrArg (fun p ↦ p.2.2) hb₂).symm

/-- Unordered edge set of a triple `(a, b, c)` in `Sym2 V`. -/
@[expose] def tripleEdges {V : Type*} [DecidableEq V] (t : V × V × V) : Finset (Sym2 V) :=
  {s(t.1, t.2.1), s(t.2.1, t.2.2), s(t.2.2, t.1)}

@[simp] theorem mem_tripleEdges_iff {V : Type*} [DecidableEq V] {e : Sym2 V} {t : V × V × V} :
    e ∈ tripleEdges t ↔ e = s(t.1, t.2.1) ∨ e = s(t.2.1, t.2.2) ∨ e = s(t.2.2, t.1) := by
  simp only [tripleEdges, Finset.mem_insert, Finset.mem_singleton]

/-- **Rainbow triangle extraction via `SimpleGraph.triangle_removal`**: for any `ε' > 0`,
if `n` is sufficiently large and `𝒯` is a collection of at least `ε' * n ^ 2` pairwise
edge-disjoint non-degenerate triangles on an `n`-element vertex set `V`, then there exist
three distinct triangles `t₁, t₂, t₃ ∈ 𝒯` whose edges form a triangle `{X, Y, Z}` in `V`. -/
theorem exists_rainbow_triangle_of_edge_disjoint {ε' : ℝ} (hε' : 0 < ε') :
    ∃ N₀ : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V],
      N₀ ≤ Fintype.card V →
      ∀ (𝒯 : Finset (V × V × V)),
        (∀ t ∈ 𝒯, t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1) →
        (∀ t₁ ∈ 𝒯, ∀ t₂ ∈ 𝒯, t₁ ≠ t₂ → Disjoint (tripleEdges t₁) (tripleEdges t₂)) →
        ε' * (Fintype.card V : ℝ) ^ 2 ≤ (𝒯.card : ℝ) →
        ∃ (X Y Z : V) (t₁ t₂ t₃ : V × V × V),
          X ≠ Y ∧ Y ≠ Z ∧ Z ≠ X ∧
          t₁ ∈ 𝒯 ∧ t₂ ∈ 𝒯 ∧ t₃ ∈ 𝒯 ∧
          t₁ ≠ t₂ ∧ t₂ ≠ t₃ ∧ t₃ ≠ t₁ ∧
          s(X, Y) ∈ tripleEdges t₁ ∧
          s(Y, Z) ∈ tripleEdges t₂ ∧
          s(Z, X) ∈ tripleEdges t₃ := by
  classical
  let δ := ε' / 2
  have hδ : 0 < δ := half_pos hε'
  let b := SimpleGraph.triangleRemovalBound δ
  have hb : 0 < b := SimpleGraph.triangleRemovalBound_pos hδ
  refine ⟨Nat.ceil (1 / b) + 2, fun {V} _ _ hcard 𝒯 hnd hdisj h𝒯card ↦ ?_⟩
  let n := Fintype.card V
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 2 ≤ n := by omega
    exact_mod_cast (by omega : 0 < n)
  let G : SimpleGraph V :=
    { Adj := fun u v ↦ u ≠ v ∧ ∃ t ∈ 𝒯, s(u, v) ∈ tripleEdges t
      symm := ⟨fun _ _ ⟨hne, t, ht, he⟩ ↦ ⟨hne.symm, t, ht, by rwa [Sym2.eq_swap]⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ }
  have howner : ∀ {u v : V}, G.Adj u v →
      ∃! t : V × V × V, t ∈ 𝒯 ∧ s(u, v) ∈ tripleEdges t := by
    intro u v ⟨_, t, ht, he⟩
    refine ⟨t, ⟨ht, he⟩, fun t' ⟨ht', he'⟩ ↦ ?_⟩
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj t ht t' ht' (Ne.symm hne)) he he'
  -- Suppose every triangle in `G` has all three edges owned by the same `t ∈ 𝒯`.
  by_contra hno_rainbow
  push Not at hno_rainbow
  have hmono : ∀ s ∈ G.cliqueFinset 3,
      ∃ t ∈ 𝒯, s = ({t.1, t.2.1, t.2.2} : Finset V) := by
    intro s hs
    rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.is3Clique_iff] at hs
    rcases hs with ⟨X, Y, Z, hXY, hXZ, hYZ, rfl⟩
    obtain ⟨t₁, ⟨ht₁, he₁⟩, _⟩ := howner hXY
    obtain ⟨t₂, ⟨ht₂, he₂⟩, _⟩ := howner hYZ
    obtain ⟨t₃, ⟨ht₃, he₃⟩, _⟩ := howner hXZ.symm
    have h123 : t₁ = t₂ ∨ t₂ = t₃ ∨ t₃ = t₁ := by
      by_contra hdiff
      push Not at hdiff
      exact hno_rainbow X Y Z t₁ t₂ t₃ hXY.1 hYZ.1 hXZ.1.symm
        ht₁ ht₂ ht₃ hdiff.1 hdiff.2.1 hdiff.2.2 he₁ he₂ he₃
    have htwo_edges : ∀ (t : V × V × V) (a b c : V), a ≠ b → b ≠ c → c ≠ a →
        s(a, b) ∈ tripleEdges t → s(b, c) ∈ tripleEdges t →
        ({a, b, c} : Finset V) = {t.1, t.2.1, t.2.2} := by
      intro t a b c hab hbc hca h1 h2
      have hmem_pair : ∀ {p q : V}, s(p, q) ∈ tripleEdges t →
          p ∈ ({t.1, t.2.1, t.2.2} : Finset V) ∧ q ∈ ({t.1, t.2.1, t.2.2} : Finset V) := by
        intro p q hab
        simp only [tripleEdges, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at hab
        rcases hab with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
          (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
      have hsub : ({a, b, c} : Finset V) ⊆ {t.1, t.2.1, t.2.2} := by
        intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl
        · exact (hmem_pair h1).1
        · exact (hmem_pair h1).2
        · exact (hmem_pair h2).2
      have hcard3 : ({a, b, c} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hbc]
        · simp [hab, hca.symm]
      have hcard_t : ({t.1, t.2.1, t.2.2} : Finset V).card ≤ 3 := by
        have h1' : ({t.1, t.2.1, t.2.2} : Finset V).card ≤ ({t.2.1, t.2.2} : Finset V).card + 1 :=
          Finset.card_insert_le _ _
        have h2' : ({t.2.1, t.2.2} : Finset V).card ≤ 2 := Finset.card_le_two
        omega
      exact Finset.eq_of_subset_of_card_le hsub (by omega)
    rcases h123 with h12 | h23 | h31
    · exact ⟨t₁, ht₁, htwo_edges t₁ X Y Z hXY.1 hYZ.1 hXZ.1.symm he₁ (h12 ▸ he₂)⟩
    · have heq := htwo_edges t₂ Y Z X hYZ.1 hXZ.1.symm hXY.1 he₂ (h23 ▸ he₃)
      have hperm : ({X, Y, Z} : Finset V) = {Y, Z, X} := by ext u; simp; tauto
      exact ⟨t₂, ht₂, hperm.trans heq⟩
    · have heq := htwo_edges t₃ Z X Y hXZ.1.symm hXY.1 hYZ.1 he₃ (h31 ▸ he₁)
      have hperm : ({X, Y, Z} : Finset V) = {Z, X, Y} := by ext u; simp; tauto
      exact ⟨t₃, ht₃, hperm.trans heq⟩
  have hcliques_le : (G.cliqueFinset 3).card ≤ 𝒯.card := by
    have hsub : G.cliqueFinset 3 ⊆ 𝒯.image fun t ↦ ({t.1, t.2.1, t.2.2} : Finset V) := by
      intro s hs
      rcases hmono s hs with ⟨t, ht, rfl⟩
      exact Finset.mem_image.mpr ⟨t, ht, rfl⟩
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  -- Bound `𝒯.card ≤ n ^ 2` because the `3 * 𝒯.card` edges are distinct elements of `Sym2 V`.
  have h𝒯_le_sq : (𝒯.card : ℝ) ≤ (n : ℝ) ^ 2 := by
    have hbi_disj : (𝒯 : Set (V × V × V)).PairwiseDisjoint tripleEdges :=
      fun t₁ ht₁ t₂ ht₂ hne ↦ hdisj t₁ ht₁ t₂ ht₂ hne
    have hcard_each : ∀ t ∈ 𝒯, (tripleEdges t).card = 3 := by
      rintro ⟨t1, t2, t3⟩ ht
      rcases hnd (t1, t2, t3) ht with ⟨h12, h23, h31⟩
      dsimp only at h12 h23 h31
      dsimp [tripleEdges]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [h23, h31, h12.symm]
      · simp [h12, h23, h12.symm, h31.symm]
    have hbi := Finset.card_biUnion hbi_disj
    rw [Finset.sum_congr rfl hcard_each, Finset.sum_const, smul_eq_mul, mul_comm] at hbi
    have hsub_all : (𝒯.biUnion tripleEdges).card ≤ (Finset.univ : Finset (Sym2 V)).card :=
      Finset.card_le_univ _
    rw [Finset.card_univ, Sym2.card] at hsub_all
    have h3le : 3 * 𝒯.card ≤ Nat.choose (n + 1) 2 := by linarith
    have hchoose : Nat.choose (n + 1) 2 = (n + 1) * n / 2 := Nat.choose_two_right (n + 1)
    have hnat : 𝒯.card ≤ n ^ 2 := by
      have : 2 * (3 * 𝒯.card) ≤ (n + 1) * n := by omega
      nlinarith
    exact_mod_cast hnat
  have hclique_lt : ((G.cliqueFinset 3).card : ℝ) <
      SimpleGraph.triangleRemovalBound δ * (n : ℝ) ^ 3 := by
    have h1 : ((G.cliqueFinset 3).card : ℝ) ≤ (n : ℝ) ^ 2 :=
      (by exact_mod_cast hcliques_le : ((G.cliqueFinset 3).card : ℝ) ≤ (𝒯.card : ℝ)).trans h𝒯_le_sq
    have hnb : 1 / b ≤ (n : ℝ) := by
      have hceil : (Nat.ceil (1 / b) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil (1 / b) ≤ n)
      exact (Nat.le_ceil (1 / b)).trans hceil
    have h1_lt : (1 : ℝ) < b * (n : ℝ) := by
      have hn_gt : (1 / b : ℝ) < (n : ℝ) := by
        have hceil : (Nat.ceil (1 / b) : ℝ) + 1 ≤ (n : ℝ) := by
          exact_mod_cast (by omega : Nat.ceil (1 / b) + 1 ≤ n)
        linarith [Nat.le_ceil (1 / b)]
      have h1' := (div_lt_iff₀ hb).mp hn_gt
      linarith [mul_comm (n : ℝ) b]
    have hsq_pos : 0 < (n : ℝ) ^ 2 := sq_pos_of_pos hn_pos
    calc
      ((G.cliqueFinset 3).card : ℝ) ≤ (n : ℝ) ^ 2 := h1
      _ = 1 * (n : ℝ) ^ 2 := (one_mul _).symm
      _ < (b * (n : ℝ)) * (n : ℝ) ^ 2 := mul_lt_mul_of_pos_right h1_lt hsq_pos
      _ = SimpleGraph.triangleRemovalBound δ * (n : ℝ) ^ 3 := by ring
  obtain ⟨G', hG'le, _, hG'edges, hG'free⟩ := SimpleGraph.triangle_removal hclique_lt
  -- Every triangle `t ∈ 𝒯` must have at least one edge missing in `G'`.
  have hmiss : ∀ t ∈ 𝒯, ∃ e ∈ tripleEdges t, e ∉ G'.edgeFinset := by
    intro t ht
    by_contra hall
    push Not at hall
    rcases hnd t ht with ⟨h12, h23, h31⟩
    have hadj12 : G'.Adj t.1 t.2.1 :=
      SimpleGraph.mem_edgeFinset.mp (hall s(t.1, t.2.1) (by simp [tripleEdges]))
    have hadj23 : G'.Adj t.2.1 t.2.2 :=
      SimpleGraph.mem_edgeFinset.mp (hall s(t.2.1, t.2.2) (by simp [tripleEdges]))
    have hadj31 : G'.Adj t.2.2 t.1 :=
      SimpleGraph.mem_edgeFinset.mp (hall s(t.2.2, t.1) (by simp [tripleEdges]))
    exact hG'free {t.1, t.2.1, t.2.2} (SimpleGraph.is3Clique_iff.mpr
      ⟨t.1, t.2.1, t.2.2, hadj12, hadj31.symm, hadj23, rfl⟩)
  let pickMiss : V × V × V → Sym2 V := fun t ↦
    if ht : t ∈ 𝒯 then Classical.choose (hmiss t ht) else s(t.1, t.1)
  have hpickMiss_mem : ∀ t ∈ 𝒯, pickMiss t ∈ tripleEdges t ∧ pickMiss t ∉ G'.edgeFinset := by
    intro t ht
    simpa [pickMiss, ht] using Classical.choose_spec (hmiss t ht)
  have hpickMiss_inj : Set.InjOn pickMiss 𝒯 := by
    intro t₁ ht₁ t₂ ht₂ heq
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj t₁ ht₁ t₂ ht₂ hne)
      (hpickMiss_mem t₁ ht₁).1 (heq ▸ (hpickMiss_mem t₂ ht₂).1)
  have hsub_diff : 𝒯.image pickMiss ⊆ G.edgeFinset \ G'.edgeFinset := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨t, ht, rfl⟩
    refine Finset.mem_sdiff.mpr ⟨?_, (hpickMiss_mem t ht).2⟩
    have h1 := (hpickMiss_mem t ht).1
    simp only [tripleEdges, Finset.mem_insert, Finset.mem_singleton] at h1
    rcases hnd t ht with ⟨h12, h23, h31⟩
    rcases h1 with h1 | h1 | h1 <;> rw [h1]
    · exact SimpleGraph.mem_edgeFinset.mpr ⟨h12, t, ht, by simp [tripleEdges]⟩
    · exact SimpleGraph.mem_edgeFinset.mpr ⟨h23, t, ht, by simp [tripleEdges]⟩
    · exact SimpleGraph.mem_edgeFinset.mpr ⟨h31, t, ht, by simp [tripleEdges]⟩
  have hsub_edges : G'.edgeFinset ⊆ G.edgeFinset :=
    SimpleGraph.edgeFinset_mono hG'le
  have hdiff_ge : (𝒯.card : ℝ) ≤ (G.edgeFinset.card : ℝ) - (G'.edgeFinset.card : ℝ) := by
    have hcard_le : 𝒯.card ≤ (G.edgeFinset \ G'.edgeFinset).card := by
      rw [← Finset.card_image_of_injOn hpickMiss_inj]
      exact Finset.card_le_card hsub_diff
    rw [Finset.card_sdiff_of_subset hsub_edges] at hcard_le
    have hle' : (𝒯.card : ℝ) ≤ ((G.edgeFinset.card - G'.edgeFinset.card : ℕ) : ℝ) := by
      exact_mod_cast hcard_le
    rwa [Nat.cast_sub (Finset.card_le_card hsub_edges)] at hle'
  dsimp [δ] at hG'edges
  push_cast at hG'edges
  linarith

end Papers.arxiv_1705_01272
