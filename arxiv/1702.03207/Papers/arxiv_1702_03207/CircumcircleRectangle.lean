module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bikash Chakraborty, "Pythagorean theorem
   from Heron's formula: Another proof", arXiv:1702.03207 (v2),
   https://arxiv.org/abs/1702.03207, DOI: https://doi.org/10.1007/s12045-016-0369-6. Original
   paper copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.TwoDim
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.RightAngle
public import Mathlib.Geometry.Euclidean.Sphere.Basic
public import Mathlib.Geometry.Euclidean.Volume.Def
public import Mathlib.Geometry.Polygon.Basic

import Mathlib.Geometry.Euclidean.Volume.Triangle

/-!
# Circumcircle and Inscribed Rectangle Construction for a Right-Angled Triangle

Formalizes the geometric setup and area decomposition of Section 1 (`Resonance.tex`, lines 72–80,
including Figure 1 `CIRCLE.eps`) of Bikash Chakraborty's *Pythagorean theorem from Heron's
formula: Another proof* (`arXiv:1702.03207v2`).

Given a right-angled triangle $ABC$ with right angle $\angle BAC = \pi / 2$ in a Euclidean affine
space $(V, P)$:
* $O$ is the midpoint of the hypotenuse $\overline{BC}$,
* the circle centered at $O$ with diameter $\overline{BC}$ (radius $r = \overline{BO} =
  \overline{BC}/2$) passes through $A$, $B$, and $C$,
* the point $D$ obtained by reflecting $A$ across $O$ lies on the line through $B$ parallel to
  $AC$ and on the circle centered at $O$, so $ABDC$ is a rectangle inscribed in the circle, and
* the area of rectangle $ABDC$ equals $ab$ and decomposes into twice the sum of the areas of
  the two isosceles triangles $\triangle ABO$ and $\triangle AOC$.

## Main declarations

* `Papers.arxiv_1702_03207.circumcenterRightTriangle`: the midpoint $O$ of $\overline{BC}$.
* `Papers.arxiv_1702_03207.circumcircleRightTriangle`: the circle with diameter $\overline{BC}$.
* `Papers.arxiv_1702_03207.fourthRectangleVertex`: the fourth vertex $D$ completing $ABDC$.
* `Papers.arxiv_1702_03207.inscribedRectangle`: the $4$-gon $ABDC$ inscribed in the circle.
* `Papers.arxiv_1702_03207.mem_circumcircleRightTriangle_left`: $A$ lies on the circumcircle.
* `Papers.arxiv_1702_03207.fourthRectangleVertex_mem_circumcircle`: $D$ lies on the
  circumcircle.
* `Papers.arxiv_1702_03207.fourthRectangleVertex_vsub_left_eq`: $D -_{\mathrm{v}} B =
  C -_{\mathrm{v}} A$ ($BD \parallel AC$).
* `Papers.arxiv_1702_03207.signedArea`: oriented planar shoelace signed area of a nonempty
  polygon in an oriented two-dimensional Euclidean plane.
* `Papers.arxiv_1702_03207.abs_signedArea_toPolygon_eq_volume`: compatibility of
  `|signedArea o t.toPolygon|` with Mathlib's `Affine.Triangle.volume`.
* `Papers.arxiv_1702_03207.abs_signedArea_inscribedRectangle`: $\mathrm{Area}(ABDC) = ab$.
* `Papers.arxiv_1702_03207.area_inscribedRectangle_eq_two_mul_sum`: Equation (1.1) of
  `Resonance.tex`, decomposing $\mathrm{Area}(ABDC)$ into
  $2(\mathrm{Area}(\triangle ABO) + \mathrm{Area}(\triangle AOC))$.

## Source correspondence

* `Resonance.tex` (Section 1, Equation (1.1), lines 72–80, and Figure 1 `CIRCLE.eps`):
  - `circumcenterRightTriangle`, `circumcircleRightTriangle`, `fourthRectangleVertex`,
    `inscribedRectangle` model $O$, the circle on diameter $BC$, $D$, and the rectangle $ABDC$.
  - `mem_circumcircleRightTriangle_left`, `fourthRectangleVertex_mem_circumcircle`,
    `fourthRectangleVertex_vsub_left_eq`, `inscribedRectangle_right_angles` verify that
    $A, B, C, D$ lie on the circle with $BD \parallel AC$ and four right angles.
  - `abs_signedArea_inscribedRectangle` and `area_inscribedRectangle_eq_two_mul_sum` establish
    Equation (1.1) and the identity $ab = 2(\mathrm{Area}(ABO) + \mathrm{Area}(AOC))$.
-/

public section

open EuclideanGeometry InnerProductGeometry Module
open scoped EuclideanGeometry RealInnerProductSpace

namespace Papers.arxiv_1702_03207

section Construction

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

/-- The midpoint $O$ of the hypotenuse $\overline{BC}$ of a right-angled triangle $ABC$. -/
noncomputable def circumcenterRightTriangle (B C : P) : P :=
  midpoint ℝ B C

/-- Definitional unfolding of `circumcenterRightTriangle`. -/
theorem circumcenterRightTriangle_def (B C : P) :
    circumcenterRightTriangle B C = midpoint ℝ B C := by rfl

/-- The circle with diameter $\overline{BC}$ centered at $O = \mathrm{midpoint}\ \mathbb{R}\ B\ C$
with radius $r = \mathrm{dist}(B, C) / 2$. -/
noncomputable def circumcircleRightTriangle (B C : P) : Sphere P :=
  Sphere.ofDiameter B C

/-- Definitional unfolding of `circumcircleRightTriangle`. -/
theorem circumcircleRightTriangle_def (B C : P) :
    circumcircleRightTriangle B C = Sphere.ofDiameter B C := by rfl

/-- The center of `circumcircleRightTriangle B C` is `circumcenterRightTriangle B C`. -/
@[simp, grind =]
theorem circumcircleRightTriangle_center (B C : P) :
    (circumcircleRightTriangle B C).center = circumcenterRightTriangle B C := by rfl

/-- The radius of `circumcircleRightTriangle B C` equals
`dist B (circumcenterRightTriangle B C)`. -/
theorem circumcircleRightTriangle_radius_eq_dist (B C : P) :
    (circumcircleRightTriangle B C).radius = dist B (circumcenterRightTriangle B C) := by
  rw [circumcircleRightTriangle_def, Sphere.ofDiameter, circumcenterRightTriangle_def,
    dist_left_midpoint, Real.norm_ofNat, div_eq_inv_mul]

/-- The vertex $B$ lies on `circumcircleRightTriangle B C`. -/
@[simp]
theorem left_mem_circumcircleRightTriangle (B C : P) :
    B ∈ circumcircleRightTriangle B C :=
  (Sphere.isDiameter_ofDiameter B C).left_mem

/-- The vertex $C$ lies on `circumcircleRightTriangle B C`. -/
@[simp]
theorem right_mem_circumcircleRightTriangle (B C : P) :
    C ∈ circumcircleRightTriangle B C :=
  (Sphere.isDiameter_ofDiameter B C).right_mem

/-- If $\angle BAC = \pi / 2$, then $A$ lies on the circle with diameter $\overline{BC}$. -/
theorem mem_circumcircleRightTriangle_left {A B C : P} (hright : ∠ B A C = Real.pi / 2) :
    A ∈ circumcircleRightTriangle B C := by
  have horth : ⟪B -ᵥ A, C -ᵥ A⟫ = 0 :=
    (inner_eq_zero_iff_angle_eq_pi_div_two (B -ᵥ A) (C -ᵥ A)).2 hright
  have hmid : (circumcircleRightTriangle B C).center = midpoint ℝ B C := rfl
  have hAO : A -ᵥ midpoint ℝ B C = -(2 : ℝ)⁻¹ • ((B -ᵥ A) + (C -ᵥ A)) := by
    rw [← vsub_sub_vsub_cancel_right A (midpoint ℝ B C) B, midpoint_vsub_left, invOf_eq_inv,
      ← neg_vsub_eq_vsub_rev B A,
      show C -ᵥ B = (C -ᵥ A) - (B -ᵥ A) from (vsub_sub_vsub_cancel_right C B A).symm]
    module
  have hBO : B -ᵥ midpoint ℝ B C = (2 : ℝ)⁻¹ • ((B -ᵥ A) - (C -ᵥ A)) := by
    rw [← neg_vsub_eq_vsub_rev (midpoint ℝ B C) B, midpoint_vsub_left, invOf_eq_inv,
      show C -ᵥ B = (C -ᵥ A) - (B -ᵥ A) from (vsub_sub_vsub_cancel_right C B A).symm]
    module
  have hnorm : ‖A -ᵥ midpoint ℝ B C‖ = ‖B -ᵥ midpoint ℝ B C‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), hAO, hBO, norm_smul, norm_smul]
    simp only [Real.norm_eq_abs, abs_neg, mul_pow, norm_add_sq_real, norm_sub_sq_real, horth]
    ring
  rw [mem_sphere, hmid, dist_eq_norm_vsub, hnorm, ← dist_eq_norm_vsub,
    ← circumcenterRightTriangle_def, ← circumcircleRightTriangle_radius_eq_dist]

/-- The fourth vertex $D$ obtained by reflecting $A$ across the midpoint $O$ of $\overline{BC}$,
completing the rectangle $ABDC$ in Figure 1 (`CIRCLE.eps`). -/
noncomputable def fourthRectangleVertex (A B C : P) : P :=
  Equiv.pointReflection (circumcenterRightTriangle B C) A

/-- Definitional unfolding of `fourthRectangleVertex`. -/
theorem fourthRectangleVertex_def (A B C : P) :
    fourthRectangleVertex A B C = Equiv.pointReflection (circumcenterRightTriangle B C) A := by rfl

/-- Displacement formula $D -_{\mathrm{v}} O = -(A -_{\mathrm{v}} O)$. -/
theorem fourthRectangleVertex_vsub_center (A B C : P) :
    fourthRectangleVertex A B C -ᵥ circumcenterRightTriangle B C =
      -(A -ᵥ circumcenterRightTriangle B C) := by
  rw [fourthRectangleVertex_def, Equiv.pointReflection_apply, vadd_vsub, neg_vsub_eq_vsub_rev]

/-- Displacement formula $D -_{\mathrm{v}} B = C -_{\mathrm{v}} A$, showing $BD$ is parallel
to $AC$ and of equal length. -/
theorem fourthRectangleVertex_vsub_left_eq (A B C : P) :
    fourthRectangleVertex A B C -ᵥ B = C -ᵥ A := by
  rw [fourthRectangleVertex_def, Equiv.pointReflection_apply, vadd_vsub_assoc,
    circumcenterRightTriangle_def, ← vsub_sub_vsub_cancel_right (midpoint ℝ B C) A B,
    midpoint_vsub_left, invOf_eq_inv, ← neg_vsub_eq_vsub_rev B A,
    show C -ᵥ B = (C -ᵥ A) - (B -ᵥ A) from (vsub_sub_vsub_cancel_right C B A).symm]
  module

/-- Displacement formula $D -_{\mathrm{v}} C = B -_{\mathrm{v}} A$, showing $CD$ is parallel
to $AB$ and of equal length. -/
theorem fourthRectangleVertex_vsub_right_eq (A B C : P) :
    fourthRectangleVertex A B C -ᵥ C = B -ᵥ A := by
  rw [fourthRectangleVertex_def, Equiv.pointReflection_apply, vadd_vsub_assoc,
    circumcenterRightTriangle_def, ← vsub_sub_vsub_cancel_right (midpoint ℝ B C) A C,
    midpoint_vsub_right, invOf_eq_inv, ← neg_vsub_eq_vsub_rev C A,
    show B -ᵥ C = (B -ᵥ A) - (C -ᵥ A) from (vsub_sub_vsub_cancel_right B C A).symm]
  module

/-- Distance identity $\mathrm{dist}(B, D) = \mathrm{dist}(A, C)$. -/
theorem dist_left_fourthRectangleVertex (A B C : P) :
    dist B (fourthRectangleVertex A B C) = dist A C := by
  rw [dist_comm, dist_eq_norm_vsub, fourthRectangleVertex_vsub_left_eq, dist_comm,
    dist_eq_norm_vsub]

/-- Distance identity $\mathrm{dist}(C, D) = \mathrm{dist}(A, B)$. -/
theorem dist_right_fourthRectangleVertex (A B C : P) :
    dist C (fourthRectangleVertex A B C) = dist A B := by
  rw [dist_comm, dist_eq_norm_vsub, fourthRectangleVertex_vsub_right_eq, dist_comm,
    dist_eq_norm_vsub]

/-- The point $D$ lies on `circumcircleRightTriangle B C` whenever $\angle BAC = \pi / 2$. -/
theorem fourthRectangleVertex_mem_circumcircle {A B C : P} (hright : ∠ B A C = Real.pi / 2) :
    fourthRectangleVertex A B C ∈ circumcircleRightTriangle B C := by
  have hA := mem_circumcircleRightTriangle_left hright
  rw [mem_sphere, dist_eq_norm_vsub, circumcircleRightTriangle_center,
    fourthRectangleVertex_vsub_center, norm_neg, ← dist_eq_norm_vsub]
  exact hA

/-- $A$ and $D$ are endpoints of a diameter of `circumcircleRightTriangle B C`. -/
theorem isDiameter_left_fourthRectangleVertex {A B C : P} (hright : ∠ B A C = Real.pi / 2) :
    (circumcircleRightTriangle B C).IsDiameter A (fourthRectangleVertex A B C) := by
  rw [Sphere.isDiameter_iff_left_mem_and_pointReflection_center_left]
  exact ⟨mem_circumcircleRightTriangle_left hright, rfl⟩

/-- The $4$-gon $ABDC$ with vertices `(A, B, D, C)` in cyclic perimeter order. -/
noncomputable def inscribedRectangle (A B C : P) : Polygon P 4 :=
  ⟨![A, B, fourthRectangleVertex A B C, C]⟩

/-- Definitional unfolding of `inscribedRectangle`. -/
theorem inscribedRectangle_def (A B C : P) :
    inscribedRectangle A B C = ⟨![A, B, fourthRectangleVertex A B C, C]⟩ := by rfl

@[simp]
theorem inscribedRectangle_zero (A B C : P) : inscribedRectangle A B C 0 = A := by rfl

@[simp]
theorem inscribedRectangle_one (A B C : P) : inscribedRectangle A B C 1 = B := by rfl

@[simp]
theorem inscribedRectangle_two (A B C : P) :
    inscribedRectangle A B C 2 = fourthRectangleVertex A B C := by rfl

@[simp]
theorem inscribedRectangle_three (A B C : P) : inscribedRectangle A B C 3 = C := by rfl

/-- All four corners of `inscribedRectangle A B C` are right angles when $\angle BAC = \pi / 2$. -/
theorem inscribedRectangle_right_angles {A B C : P} (hright : ∠ B A C = Real.pi / 2) :
    ∠ B A C = Real.pi / 2 ∧
      ∠ A B (fourthRectangleVertex A B C) = Real.pi / 2 ∧
      ∠ B (fourthRectangleVertex A B C) C = Real.pi / 2 ∧
      ∠ (fourthRectangleVertex A B C) C A = Real.pi / 2 := by
  have horth : ⟪B -ᵥ A, C -ᵥ A⟫ = 0 :=
    (inner_eq_zero_iff_angle_eq_pi_div_two (B -ᵥ A) (C -ᵥ A)).2 hright
  refine ⟨hright, ?_, ?_, ?_⟩
  · rw [EuclideanGeometry.angle, ← inner_eq_zero_iff_angle_eq_pi_div_two,
      ← neg_vsub_eq_vsub_rev B A, fourthRectangleVertex_vsub_left_eq, inner_neg_left,
      horth, neg_zero]
  · rw [EuclideanGeometry.angle, ← inner_eq_zero_iff_angle_eq_pi_div_two,
      ← neg_vsub_eq_vsub_rev _ B, ← neg_vsub_eq_vsub_rev _ C,
      fourthRectangleVertex_vsub_left_eq, fourthRectangleVertex_vsub_right_eq,
      inner_neg_left, inner_neg_right, neg_neg, real_inner_comm, horth]
  · rw [EuclideanGeometry.angle, ← inner_eq_zero_iff_angle_eq_pi_div_two,
      ← neg_vsub_eq_vsub_rev C A, fourthRectangleVertex_vsub_right_eq, inner_neg_right,
      horth, neg_zero]

/-- Positivity of the side lengths $a = \overline{AB}$, $b = \overline{AC}$, and radius
$r = \overline{BO}$ for a non-degenerate triangle $ABC$. -/
theorem side_lengths_and_radius_pos {A B C : P} (hABC : AffineIndependent ℝ ![A, B, C]) :
    0 < dist A B ∧ 0 < dist A C ∧ 0 < (circumcircleRightTriangle B C).radius := by
  have hAB : A ≠ B := hABC.injective.ne (by decide : (0 : Fin 3) ≠ 1)
  have hAC : A ≠ C := hABC.injective.ne (by decide : (0 : Fin 3) ≠ 2)
  have hBC : B ≠ C := hABC.injective.ne (by decide : (1 : Fin 3) ≠ 2)
  refine ⟨dist_pos.mpr hAB, dist_pos.mpr hAC, ?_⟩
  rw [circumcircleRightTriangle_def, Sphere.ofDiameter]
  exact div_pos (dist_pos.mpr hBC) zero_lt_two

end Construction

section PlanarAreaDecomposition

variable {E S : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)]
  [MetricSpace S] [NormedAddTorsor E S]

/-- Oriented planar signed area of a nonempty `(n + 1)`-gon `poly : Polygon S (n + 1)` in an
oriented two-dimensional Euclidean plane `(E, o)`, defined by the shoelace sum
$\frac{1}{2} \sum_{i} \omega_o(p_i -_{\mathrm{v}} p_0, p_{i+1} -_{\mathrm{v}} p_0)$. -/
noncomputable def signedArea {n : ℕ} (o : Orientation ℝ E (Fin 2))
    (poly : Polygon S (n + 1)) : ℝ :=
  2⁻¹ * ∑ i : Fin (n + 1), o.areaForm (poly i -ᵥ poly 0) (poly (finRotate (n + 1) i) -ᵥ poly 0)

/-- Definitional unfolding of `signedArea`. -/
theorem signedArea_def {n : ℕ} (o : Orientation ℝ E (Fin 2)) (poly : Polygon S (n + 1)) :
    signedArea o poly =
      2⁻¹ * ∑ i : Fin (n + 1),
        o.areaForm (poly i -ᵥ poly 0) (poly (finRotate (n + 1) i) -ᵥ poly 0) := by rfl

/-- Closed form of `signedArea` for a $3$-gon:
`signedArea o tri = 2⁻¹ * o.areaForm (tri 1 -ᵥ tri 0) (tri 2 -ᵥ tri 0)`. -/
theorem signedArea_three (o : Orientation ℝ E (Fin 2)) (tri : Polygon S 3) :
    signedArea o tri = 2⁻¹ * o.areaForm (tri 1 -ᵥ tri 0) (tri 2 -ᵥ tri 0) := by
  rw [signedArea_def, Fin.sum_univ_three]
  simp only [finRotate_apply, Fin.reduceAdd, vsub_self, map_zero, LinearMap.zero_apply,
    zero_add, add_zero]

/-- Cyclic vertex permutation preserves `signedArea` on $3$-gons. -/
theorem signedArea_three_cycle (o : Orientation ℝ E (Fin 2)) (A B C : S) :
    signedArea o ⟨![C, A, B]⟩ = signedArea o ⟨![A, B, C]⟩ := by
  rw [signedArea_three, signedArea_three]
  change 2⁻¹ * o.areaForm (A -ᵥ C) (B -ᵥ C) = 2⁻¹ * o.areaForm (B -ᵥ A) (C -ᵥ A)
  have hAC : A -ᵥ C = -(C -ᵥ A) := (neg_vsub_eq_vsub_rev C A).symm
  have hBC : B -ᵥ C = (B -ᵥ A) - (C -ᵥ A) := (vsub_sub_vsub_cancel_right B C A).symm
  rw [hAC, hBC, map_neg, LinearMap.neg_apply, map_sub, o.areaForm_apply_self, sub_zero,
    o.areaForm_swap (C -ᵥ A) (B -ᵥ A), neg_neg]

/-- Varignon diagonal formula for the planar signed area of a $4$-gon:
`signedArea o quad = 2⁻¹ * o.areaForm (quad 2 -ᵥ quad 0) (quad 3 -ᵥ quad 1)`. -/
theorem signedArea_four_eq_diag (o : Orientation ℝ E (Fin 2)) (quad : Polygon S 4) :
    signedArea o quad = 2⁻¹ * o.areaForm (quad 2 -ᵥ quad 0) (quad 3 -ᵥ quad 1) := by
  rw [signedArea_def, Fin.sum_univ_four]
  simp only [finRotate_apply, Fin.reduceAdd, vsub_self, map_zero, LinearMap.zero_apply,
    zero_add, add_zero]
  rw [o.areaForm_swap (quad 1 -ᵥ quad 0) (quad 2 -ᵥ quad 0), ← map_neg, ← map_add,
    add_comm, ← sub_eq_add_neg, vsub_sub_vsub_cancel_right]

/-- Magnitude identity `|o.areaForm x y| = ‖x‖ * ‖y‖ * Real.sin (InnerProductGeometry.angle x y)`
in any oriented two-dimensional real inner product space. -/
theorem abs_areaForm_eq_norm_mul_norm_mul_sin_angle (o : Orientation ℝ E (Fin 2)) (x y : E) :
    |o.areaForm x y| = ‖x‖ * ‖y‖ * Real.sin (InnerProductGeometry.angle x y) := by
  have hsin := InnerProductGeometry.sin_angle_mul_norm_mul_norm x y
  have hpyth := o.inner_sq_add_areaForm_sq x y
  have hsq : ⟪x, x⟫ * ⟪y, y⟫ - ⟪x, y⟫ * ⟪x, y⟫ = o.areaForm x y ^ 2 := by
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    linarith
  rw [hsq, Real.sqrt_sq_eq_abs] at hsin
  linarith

/-- Compatibility with Mathlib's `Affine.Triangle.volume`: for every Euclidean triangle
`t : Affine.Triangle ℝ S` in an oriented Euclidean plane `(E, o)`,
`|signedArea o t.toPolygon| = t.volume`. -/
theorem abs_signedArea_toPolygon_eq_volume (o : Orientation ℝ E (Fin 2))
    (t : Affine.Triangle ℝ S) :
    |signedArea o t.toPolygon| = t.volume := by
  rw [signedArea_three]
  have hpts : t.toPolygon 0 = t.points 0 ∧ t.toPolygon 1 = t.points 1 ∧
      t.toPolygon 2 = t.points 2 := ⟨rfl, rfl, rfl⟩
  have hang : InnerProductGeometry.angle (t.points 1 -ᵥ t.points 0) (t.points 2 -ᵥ t.points 0) =
      ∠ (t.points 1) (t.points 0) (t.points 2) := rfl
  rw [hpts.1, hpts.2.1, hpts.2.2, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2⁻¹),
    abs_areaForm_eq_norm_mul_norm_mul_sin_angle, hang,
    ← dist_eq_norm_vsub E (t.points 1) (t.points 0),
    ← dist_eq_norm_vsub E (t.points 2) (t.points 0), dist_comm (t.points 2) (t.points 0),
    t.volume_eq_mul_sin (i₁ := 1) (i₂ := 0) (i₃ := 2) (by decide) (by decide) (by decide)]
  ring

/-- Signed area of `inscribedRectangle A B C` in an oriented Euclidean plane equals
`-o.areaForm (C -ᵥ A) (B -ᵥ A)`. -/
theorem signedArea_inscribedRectangle (o : Orientation ℝ E (Fin 2)) (A B C : S) :
    signedArea o (inscribedRectangle A B C) = -o.areaForm (C -ᵥ A) (B -ᵥ A) := by
  rw [signedArea_four_eq_diag]
  have hDA : fourthRectangleVertex A B C -ᵥ A = (B -ᵥ A) + (C -ᵥ A) := by
    rw [← vsub_add_vsub_cancel (fourthRectangleVertex A B C) B A,
      fourthRectangleVertex_vsub_left_eq, add_comm]
  have hCB : C -ᵥ B = (C -ᵥ A) - (B -ᵥ A) := (vsub_sub_vsub_cancel_right C B A).symm
  simp only [inscribedRectangle_zero, inscribedRectangle_one, inscribedRectangle_two,
    inscribedRectangle_three, hDA, hCB, map_add, map_sub, LinearMap.add_apply,
    o.areaForm_apply_self, o.areaForm_swap (B -ᵥ A) (C -ᵥ A)]
  ring

/-- The area `|signedArea o (inscribedRectangle A B C)|` of rectangle $ABDC$ equals
$\overline{AB} \cdot \overline{AC}$ when $\angle BAC = \pi / 2$. -/
theorem abs_signedArea_inscribedRectangle (o : Orientation ℝ E (Fin 2)) {A B C : S}
    (hright : ∠ B A C = Real.pi / 2) :
    |signedArea o (inscribedRectangle A B C)| = dist A B * dist A C := by
  rw [signedArea_inscribedRectangle, abs_neg,
    abs_areaForm_eq_norm_mul_norm_mul_sin_angle, InnerProductGeometry.angle_comm]
  change ‖C -ᵥ A‖ * ‖B -ᵥ A‖ * Real.sin (∠ B A C) = dist A B * dist A C
  rw [hright, Real.sin_pi_div_two, mul_one, mul_comm,
    ← dist_eq_norm_vsub', ← dist_eq_norm_vsub']

/-- **Equation (1.1) of `Resonance.tex`** (Section 1, lines 74–75): the area of the inscribed
rectangle $ABDC$ equals twice the sum of the areas of the triangles $\triangle ABO$ and
$\triangle AOC$, and hence $ab = 2(\mathrm{Area}(ABO) + \mathrm{Area}(AOC))$. -/
theorem area_inscribedRectangle_eq_two_mul_sum (o : Orientation ℝ E (Fin 2)) {A B C : S}
    (hright : ∠ B A C = Real.pi / 2) :
    let O := circumcenterRightTriangle B C
    |signedArea o (inscribedRectangle A B C)| =
        2 * (|signedArea o ⟨![A, B, O]⟩| + |signedArea o ⟨![A, O, C]⟩|) ∧
      dist A B * dist A C =
        2 * (|signedArea o ⟨![A, B, O]⟩| + |signedArea o ⟨![A, O, C]⟩|) := by
  intro O
  have hAO : A -ᵥ O = -(2 : ℝ)⁻¹ • ((B -ᵥ A) + (C -ᵥ A)) := by
    rw [show O = midpoint ℝ B C from rfl, ← vsub_sub_vsub_cancel_right A (midpoint ℝ B C) B,
      midpoint_vsub_left, invOf_eq_inv, ← neg_vsub_eq_vsub_rev B A,
      show C -ᵥ B = (C -ᵥ A) - (B -ᵥ A) from (vsub_sub_vsub_cancel_right C B A).symm]
    module
  have h_area_ABO :
      signedArea o ⟨![A, B, O]⟩ = -(4 : ℝ)⁻¹ * o.areaForm (C -ᵥ A) (B -ᵥ A) := by
    rw [signedArea_three]
    change 2⁻¹ * o.areaForm (B -ᵥ A) (O -ᵥ A) = _
    rw [← neg_vsub_eq_vsub_rev A O, hAO, ← neg_smul, neg_neg, map_smul, map_add,
      smul_eq_mul, o.areaForm_apply_self, o.areaForm_swap (B -ᵥ A) (C -ᵥ A)]
    ring
  have h_area_AOC :
      signedArea o ⟨![A, O, C]⟩ = -(4 : ℝ)⁻¹ * o.areaForm (C -ᵥ A) (B -ᵥ A) := by
    rw [signedArea_three]
    change 2⁻¹ * o.areaForm (O -ᵥ A) (C -ᵥ A) = _
    rw [← neg_vsub_eq_vsub_rev A O, hAO, ← neg_smul, neg_neg, map_smul, map_add,
      LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul, o.areaForm_apply_self,
      o.areaForm_swap (B -ᵥ A) (C -ᵥ A)]
    ring
  have h_fan :
      |signedArea o (inscribedRectangle A B C)| =
        2 * (|signedArea o ⟨![A, B, O]⟩| + |signedArea o ⟨![A, O, C]⟩|) := by
    rw [signedArea_inscribedRectangle, h_area_ABO, h_area_AOC, abs_neg, abs_mul, abs_neg,
      abs_of_pos (by norm_num : (0 : ℝ) < (4 : ℝ)⁻¹)]
    ring
  exact ⟨h_fan, (abs_signedArea_inscribedRectangle o hright).symm.trans h_fan⟩

end PlanarAreaDecomposition

end Papers.arxiv_1702_03207
