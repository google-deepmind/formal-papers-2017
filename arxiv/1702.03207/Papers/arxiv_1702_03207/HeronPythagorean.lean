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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Volume.Def
public import Papers.arxiv_1702_03207.CircumcircleRectangle

import Mathlib.Geometry.Euclidean.Volume.Triangle

/-!
# Pythagorean Theorem from Heron's Formula

Formalizes the complete proof of the Pythagorean theorem from Heron's formula in Section 1
(`Resonance.tex`, lines 59 and 76–101) of Bikash Chakraborty's *Pythagorean theorem from Heron's
formula: Another proof* (`arXiv:1702.03207v2`).

Following the paper step by step:
1. Heron's formula is applied to the two isosceles triangles $\triangle ABO$ (sides $a, r, r$) and
   $\triangle AOC$ (sides $b, r, r$), giving
   $\mathrm{Area}(\triangle ABO) = |\frac{a}{2}\sqrt{r^2 - \frac{a^2}{4}}|$ and
   $\mathrm{Area}(\triangle AOC) = |\frac{b}{2}\sqrt{r^2 - \frac{b^2}{4}}|$.
2. Substituting into Equation (1.1) ($ab = 2(\mathrm{Area}(ABO) + \mathrm{Area}(AOC))$)
   yields $ab = |a\sqrt{r^2 - \frac{a^2}{4}}| + |b\sqrt{r^2 - \frac{b^2}{4}}|$.
3. Setting $t = 4r^2 - a^2 - b^2$ transforms this into Equation (1.2):
   $2ab = |a\sqrt{t + b^2}| + |b\sqrt{t + a^2}|$.
4. Squaring twice eliminates the radicals and produces the quadratic equation
   $(a^2 - b^2)^2 t^2 - 8a^2 b^2 (a^2 + b^2) t = 0$.
5. Both Case 1 ($a = b$) and Case 2 ($a \neq b$, where $t \ge 0$ and $t > 0$ violates Equation
   (1.2)) force $t = 0$, i.e., $4r^2 = a^2 + b^2$, and hence
   $\overline{AB}^2 + \overline{AC}^2 = \overline{BC}^2$.

## Main declarations

* `Papers.arxiv_1702_03207.isosceles_heron_radicand_eq`: Heron's radicand identity for a
  triangle with sides $(x, r, r)$.
* `Papers.arxiv_1702_03207.isosceles_triangle_area_eq_heron_radical`: Heron area formula
  $|\frac{x}{2}\sqrt{r^2 - \frac{x^2}{4}}|$ for an isosceles triangle with sides $(x, r, r)$.
* `Papers.arxiv_1702_03207.heron_area_equation_of_right_triangle`: the area equation
  $ab = |a\sqrt{r^2 - \frac{a^2}{4}}| + |b\sqrt{r^2 - \frac{b^2}{4}}|$ (`Resonance.tex`, line 80).
* `Papers.arxiv_1702_03207.pythagoreanDefect`: the substitution parameter $t = 4r^2 - a^2 - b^2$.
* `Papers.arxiv_1702_03207.radical_sum_equation_of_heron`: Equation (1.2),
  $2ab = |a\sqrt{t + b^2}| + |b\sqrt{t + a^2}|$.
* `Papers.arxiv_1702_03207.first_squaring_of_radical_sum`: intermediate radical identity
  $2a^2 b^2 - (a^2 + b^2)t = 2ab |\sqrt{t^2 + (a^2 + b^2)t + a^2 b^2}|$ (`Resonance.tex`, line 84).
* `Papers.arxiv_1702_03207.second_squaring_quadratic_of_radical_sum`: the quadratic equation
  $(a^2 - b^2)^2 t^2 - 8a^2 b^2 (a^2 + b^2) t = 0$ (`Resonance.tex`, line 88).
* `Papers.arxiv_1702_03207.pythagoreanDefect_eq_zero_of_eq`: Case 1 ($a = b \implies t = 0$).
* `Papers.arxiv_1702_03207.pythagoreanDefect_eq_zero_of_ne`: Case 2 ($a \neq b \implies t = 0$).
* `Papers.arxiv_1702_03207.pythagorean_of_angle_eq_pi_div_two`: main theorem
  $\overline{AB}^2 + \overline{AC}^2 = \overline{BC}^2$ for any right-angled triangle $ABC$.
* `Papers.arxiv_1702_03207.triangle_pythagorean_of_angle_eq_pi_div_two`: main theorem
  stated on `Affine.Triangle ℝ P`.
* `Papers.arxiv_1702_03207.pythagorean_three_four_five_witness`: intended-domain non-vacuity
  witness on the $(3, 4, 5)$ right triangle in `EuclideanSpace ℝ (Fin 2)`.

## Source correspondence

* `Resonance.tex` (Section 1, Equation (1.2), lines 59 and 76–101):
  - `isosceles_heron_radicand_eq` and `isosceles_triangle_area_eq_heron_radical` formalize lines
    76–78.
  - `heron_area_equation_of_right_triangle` formalizes lines 79–80.
  - `pythagoreanDefect` and `radical_sum_equation_of_heron` formalize lines 81–82 (Equation (1.2)).
  - `first_squaring_of_radical_sum` and `second_squaring_quadratic_of_radical_sum` formalize
    lines 83–89.
  - `pythagoreanDefect_eq_zero_of_eq`, `pythagoreanDefect_nonneg_of_ne`, `radical_sum_gt_of_pos`,
    and `pythagoreanDefect_eq_zero_of_ne` formalize Case 1 and Case 2 (lines 90–99).
  - `pythagorean_of_angle_eq_pi_div_two` formalizes the main theorem statement (line 59) and
    final deduction (lines 100–101).
-/

public section

open EuclideanGeometry InnerProductGeometry Module
open scoped EuclideanGeometry RealInnerProductSpace

namespace Papers.arxiv_1702_03207

section HeronAlgebra

/-- Algebraic identity for the Heron radicand of an isosceles triangle with sides $(x, r, r)$ and
semiperimeter $s = \frac{x + r + r}{2}$:
$s(s - x)(s - r)(s - r) = \frac{x^2}{4}\left(r^2 - \frac{x^2}{4}\right)$. -/
theorem isosceles_heron_radicand_eq (x r : ℝ) :
    let s := (x + r + r) / 2
    s * (s - x) * (s - r) * (s - r) = (x / 2) ^ 2 * (r ^ 2 - x ^ 2 / 4) := by
  dsimp only
  ring

/-- **Heron's formula for an isosceles triangle (`Resonance.tex`, lines 76–78)**: for a planar
$3$-gon `tri` whose side lengths are $(x, r, r)$,
$|\mathrm{Area}(\mathrm{tri})| = \left|\sqrt{s(s-x)(s-r)(s-r)}\right| =
\left|\frac{x}{2}\sqrt{r^2 - \frac{x^2}{4}}\right|$, where $s = \frac{x + r + r}{2}$. -/
theorem isosceles_triangle_area_eq_heron_radical
    {E S : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)]
    [MetricSpace S] [NormedAddTorsor E S]
    (o : Orientation ℝ E (Fin 2)) (tri : Polygon S 3) {x r : ℝ}
    (he0 : dist (tri 0) (tri 1) = x) (he1 : dist (tri 1) (tri 2) = r)
    (he2 : dist (tri 2) (tri 0) = r) :
    let s := (x + r + r) / 2
    |signedArea o tri| = |Real.sqrt (s * (s - x) * (s - r) * (s - r))| ∧
      |signedArea o tri| = |(x / 2) * Real.sqrt (r ^ 2 - x ^ 2 / 4)| := by
  intro s
  have hheron_raw :=
    EuclideanGeometry.mul_sin_eq_sqrt_mul_sub_mul_sub_mul_sub (tri 1) (tri 0) (tri 2)
  have h10 : dist (tri 1) (tri 0) = x := by rw [dist_comm]; exact he0
  have h02 : dist (tri 0) (tri 2) = r := by rw [dist_comm]; exact he2
  have harea_eq_sin :
      |signedArea o tri| =
        2⁻¹ * dist (tri 1) (tri 0) * dist (tri 0) (tri 2) *
          Real.sin (∠ (tri 1) (tri 0) (tri 2)) := by
    rw [signedArea_three, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2⁻¹),
      abs_areaForm_eq_norm_mul_norm_mul_sin_angle, ← dist_eq_norm_vsub E (tri 1) (tri 0),
      ← dist_eq_norm_vsub E (tri 2) (tri 0), dist_comm (tri 2) (tri 0)]
    change 2⁻¹ * (dist (tri 1) (tri 0) * dist (tri 0) (tri 2) *
        Real.sin (∠ (tri 1) (tri 0) (tri 2))) = _
    ring
  have hheron : |signedArea o tri| = Real.sqrt (s * (s - x) * (s - r) * (s - r)) := by
    rw [harea_eq_sin]
    simpa only [h10, he1, h02, s] using hheron_raw
  have habs_sqrt : |signedArea o tri| = |Real.sqrt (s * (s - x) * (s - r) * (s - r))| := by
    rw [hheron, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hrad_eq :
      Real.sqrt (s * (s - x) * (s - r) * (s - r)) = |x / 2| * Real.sqrt (r ^ 2 - x ^ 2 / 4) := by
    rw [isosceles_heron_radicand_eq x r, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
  have habs_prod :
      |Real.sqrt (s * (s - x) * (s - r) * (s - r))| =
        |(x / 2) * Real.sqrt (r ^ 2 - x ^ 2 / 4)| := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _), hrad_eq, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg (r ^ 2 - x ^ 2 / 4))]
  exact ⟨habs_sqrt, habs_sqrt.trans habs_prod⟩

/-- **Unnumbered area equation (`Resonance.tex`, lines 79–80)**: combining Equation (1.1) with
Heron's formula for $\triangle ABO$ and $\triangle AOC$ yields
$ab = \left|a\sqrt{r^2 - \frac{a^2}{4}}\right| + \left|b\sqrt{r^2 - \frac{b^2}{4}}\right|$. -/
theorem heron_area_equation_of_right_triangle
    {E S : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)]
    [MetricSpace S] [NormedAddTorsor E S]
    (o : Orientation ℝ E (Fin 2)) {A B C : S} (hright : ∠ B A C = Real.pi / 2) :
    let a := dist A B
    let b := dist A C
    let r := (circumcircleRightTriangle B C).radius
    a * b = |a * Real.sqrt (r ^ 2 - a ^ 2 / 4)| + |b * Real.sqrt (r ^ 2 - b ^ 2 / 4)| := by
  intro a b r
  let O := circumcenterRightTriangle B C
  have hA_mem : A ∈ circumcircleRightTriangle B C := mem_circumcircleRightTriangle_left hright
  have hC_mem : C ∈ circumcircleRightTriangle B C := right_mem_circumcircleRightTriangle B C
  have hBO : dist B O = r := (circumcircleRightTriangle_radius_eq_dist B C).symm
  have hAO : dist A O = r := by
    rw [mem_sphere, circumcircleRightTriangle_center] at hA_mem
    exact hA_mem
  have hCO : dist C O = r := by
    rw [mem_sphere, circumcircleRightTriangle_center] at hC_mem
    exact hC_mem
  have hOA : dist O A = r := by rw [dist_comm]; exact hAO
  have hOC : dist O C = r := by rw [dist_comm]; exact hCO
  let triABO : Polygon S 3 := ⟨![A, B, O]⟩
  let triAOC : Polygon S 3 := ⟨![A, O, C]⟩
  let triCOA : Polygon S 3 := ⟨![C, A, O]⟩
  have hABO_e0 : dist (triABO 0) (triABO 1) = a := rfl
  have hABO_e1 : dist (triABO 1) (triABO 2) = r := hBO
  have hABO_e2 : dist (triABO 2) (triABO 0) = r := hOA
  have hCOA_e0 : dist (triCOA 0) (triCOA 1) = b := dist_comm C A
  have hCOA_e1 : dist (triCOA 1) (triCOA 2) = r := hAO
  have hCOA_e2 : dist (triCOA 2) (triCOA 0) = r := hOC
  have h_area_ABO : |signedArea o triABO| = |(a / 2) * Real.sqrt (r ^ 2 - a ^ 2 / 4)| :=
    (isosceles_triangle_area_eq_heron_radical o triABO hABO_e0 hABO_e1 hABO_e2).2
  have h_area_AOC : |signedArea o triAOC| = |(b / 2) * Real.sqrt (r ^ 2 - b ^ 2 / 4)| := by
    have h_area_COA : |signedArea o triCOA| = |(b / 2) * Real.sqrt (r ^ 2 - b ^ 2 / 4)| :=
      (isosceles_triangle_area_eq_heron_radical o triCOA hCOA_e0 hCOA_e1 hCOA_e2).2
    rw [show signedArea o triAOC = signedArea o triCOA from
      (signedArea_three_cycle o A O C).symm]
    exact h_area_COA
  have h_eq1 := (area_inscribedRectangle_eq_two_mul_sum o hright).2
  rw [h_area_ABO, h_area_AOC] at h_eq1
  have h2a :
      2 * |(a / 2) * Real.sqrt (r ^ 2 - a ^ 2 / 4)| = |a * Real.sqrt (r ^ 2 - a ^ 2 / 4)| := by
    rw [← abs_of_pos (by norm_num : (0 : ℝ) < 2), ← abs_mul]
    congr 1
    ring
  have h2b :
      2 * |(b / 2) * Real.sqrt (r ^ 2 - b ^ 2 / 4)| = |b * Real.sqrt (r ^ 2 - b ^ 2 / 4)| := by
    rw [← abs_of_pos (by norm_num : (0 : ℝ) < 2), ← abs_mul]
    congr 1
    ring
  calc
    a * b = 2 * (|(a / 2) * Real.sqrt (r ^ 2 - a ^ 2 / 4)| +
        |(b / 2) * Real.sqrt (r ^ 2 - b ^ 2 / 4)|) := h_eq1
    _ = 2 * |(a / 2) * Real.sqrt (r ^ 2 - a ^ 2 / 4)| +
        2 * |(b / 2) * Real.sqrt (r ^ 2 - b ^ 2 / 4)| := by ring
    _ = |a * Real.sqrt (r ^ 2 - a ^ 2 / 4)| + |b * Real.sqrt (r ^ 2 - b ^ 2 / 4)| := by
      rw [h2a, h2b]

/-- The substitution variable $t = 4r^2 - a^2 - b^2$ introduced at `Resonance.tex`, line 81,
measuring the Pythagorean defect $\overline{BC}^2 - (\overline{AB}^2 + \overline{AC}^2)$. -/
def pythagoreanDefect (a b r : ℝ) : ℝ :=
  4 * r ^ 2 - a ^ 2 - b ^ 2

/-- Definitional unfolding of `pythagoreanDefect`. -/
theorem pythagoreanDefect_def (a b r : ℝ) :
    pythagoreanDefect a b r = 4 * r ^ 2 - a ^ 2 - b ^ 2 := by rfl

/-- **Equation (1.2) of `Resonance.tex`** (Section 1, lines 81–82): substituting
$t = 4r^2 - a^2 - b^2$ into
$ab = |a\sqrt{r^2 - \frac{a^2}{4}}| + |b\sqrt{r^2 - \frac{b^2}{4}}|$ gives
$2ab = |a\sqrt{t + b^2}| + |b\sqrt{t + a^2}|$. -/
theorem radical_sum_equation_of_heron {a b r : ℝ}
    (h : a * b = |a * Real.sqrt (r ^ 2 - a ^ 2 / 4)| + |b * Real.sqrt (r ^ 2 - b ^ 2 / 4)|) :
    let t := pythagoreanDefect a b r
    2 * a * b = |a * Real.sqrt (t + b ^ 2)| + |b * Real.sqrt (t + a ^ 2)| := by
  intro t
  have h1 : r ^ 2 - a ^ 2 / 4 = (t + b ^ 2) / 4 := by
    dsimp only [t, pythagoreanDefect]
    ring
  have h2 : r ^ 2 - b ^ 2 / 4 = (t + a ^ 2) / 4 := by
    dsimp only [t, pythagoreanDefect]
    ring
  have hsq1 : Real.sqrt ((t + b ^ 2) / 4) = Real.sqrt (t + b ^ 2) / 2 := by
    rw [Real.sqrt_div' _ (by norm_num), show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hsq2 : Real.sqrt ((t + a ^ 2) / 4) = Real.sqrt (t + a ^ 2) / 2 := by
    rw [Real.sqrt_div' _ (by norm_num), show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  rw [h1, h2, hsq1, hsq2] at h
  have hmul : 2 * (a * b) =
      2 * (|a * (Real.sqrt (t + b ^ 2) / 2)| + |b * (Real.sqrt (t + a ^ 2) / 2)|) :=
    congrArg (2 * ·) h
  have ha2 : 2 * |a * (Real.sqrt (t + b ^ 2) / 2)| = |a * Real.sqrt (t + b ^ 2)| := by
    rw [← abs_of_pos (by norm_num : (0 : ℝ) < 2), ← abs_mul]
    congr 1
    ring
  have hb2 : 2 * |b * (Real.sqrt (t + a ^ 2) / 2)| = |b * Real.sqrt (t + a ^ 2)| := by
    rw [← abs_of_pos (by norm_num : (0 : ℝ) < 2), ← abs_mul]
    congr 1
    ring
  linarith

/-- **First squaring (`Resonance.tex`, line 84)**: squaring both sides of Equation (1.2) when
$0 \le t + b^2$ and $0 \le t + a^2$ yields
$2a^2 b^2 - (a^2 + b^2)t = 2ab \left|\sqrt{t^2 + (a^2 + b^2)t + a^2 b^2}\right|$. -/
theorem first_squaring_of_radical_sum {a b t : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (htb : 0 ≤ t + b ^ 2) (hta : 0 ≤ t + a ^ 2)
    (heq2 : 2 * a * b = |a * Real.sqrt (t + b ^ 2)| + |b * Real.sqrt (t + a ^ 2)|) :
    2 * a ^ 2 * b ^ 2 - (a ^ 2 + b ^ 2) * t =
      2 * a * b * |Real.sqrt (t ^ 2 + (a ^ 2 + b ^ 2) * t + a ^ 2 * b ^ 2)| := by
  have hsq : (2 * a * b) ^ 2 = (|a * Real.sqrt (t + b ^ 2)| + |b * Real.sqrt (t + a ^ 2)|) ^ 2 :=
    congrArg (· ^ 2) heq2
  rw [add_sq, sq_abs, sq_abs, mul_pow, mul_pow, mul_pow, mul_pow,
    Real.sq_sqrt htb, Real.sq_sqrt hta, abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb,
    abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)] at hsq
  have hprod :
      Real.sqrt (t + b ^ 2) * Real.sqrt (t + a ^ 2) =
        |Real.sqrt (t ^ 2 + (a ^ 2 + b ^ 2) * t + a ^ 2 * b ^ 2)| := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _), ← Real.sqrt_mul htb]
    congr 1
    ring
  have hmid :
      2 * (a * Real.sqrt (t + b ^ 2)) * (b * Real.sqrt (t + a ^ 2)) =
        2 * a * b * |Real.sqrt (t ^ 2 + (a ^ 2 + b ^ 2) * t + a ^ 2 * b ^ 2)| := by
    calc
      2 * (a * Real.sqrt (t + b ^ 2)) * (b * Real.sqrt (t + a ^ 2)) =
          2 * a * b * (Real.sqrt (t + b ^ 2) * Real.sqrt (t + a ^ 2)) := by ring
      _ = 2 * a * b * |Real.sqrt (t ^ 2 + (a ^ 2 + b ^ 2) * t + a ^ 2 * b ^ 2)| := by
        rw [hprod]
  linarith

/-- **Second squaring (`Resonance.tex`, line 88)**: squaring both sides of the first-squaring
identity yields $(a^2 - b^2)^2 t^2 - 8a^2 b^2 (a^2 + b^2) t = 0$. -/
theorem second_squaring_quadratic_of_radical_sum {a b t : ℝ}
    (htb : 0 ≤ t + b ^ 2) (hta : 0 ≤ t + a ^ 2)
    (hfirst : 2 * a ^ 2 * b ^ 2 - (a ^ 2 + b ^ 2) * t =
      2 * a * b * |Real.sqrt (t ^ 2 + (a ^ 2 + b ^ 2) * t + a ^ 2 * b ^ 2)|) :
    (a ^ 2 - b ^ 2) ^ 2 * t ^ 2 - 8 * a ^ 2 * b ^ 2 * (a ^ 2 + b ^ 2) * t = 0 := by
  have hquad_nonneg : 0 ≤ t ^ 2 + (a ^ 2 + b ^ 2) * t + a ^ 2 * b ^ 2 := by
    have hid : t ^ 2 + (a ^ 2 + b ^ 2) * t + a ^ 2 * b ^ 2 = (t + b ^ 2) * (t + a ^ 2) := by ring
    rw [hid]
    exact mul_nonneg htb hta
  have hsq :
      (2 * a ^ 2 * b ^ 2 - (a ^ 2 + b ^ 2) * t) ^ 2 =
        (2 * a * b * |Real.sqrt (t ^ 2 + (a ^ 2 + b ^ 2) * t + a ^ 2 * b ^ 2)|) ^ 2 :=
    congrArg (· ^ 2) hfirst
  rw [mul_pow, sq_abs, Real.sq_sqrt hquad_nonneg] at hsq
  linear_combination hsq

/-- **Case 1 (`Resonance.tex`, lines 91–92)**: if $a = b$ and $a > 0$, then the quadratic
$(a^2 - b^2)^2 t^2 - 8a^2 b^2 (a^2 + b^2) t = 0$ forces $t = 0$. -/
theorem pythagoreanDefect_eq_zero_of_eq {a b t : ℝ} (ha : 0 < a) (hab : a = b)
    (hquad : (a ^ 2 - b ^ 2) ^ 2 * t ^ 2 - 8 * a ^ 2 * b ^ 2 * (a ^ 2 + b ^ 2) * t = 0) :
    t = 0 := by
  subst hab
  have hfact : (-16 * a ^ 6) * t = 0 := by linarith
  rcases mul_eq_zero.mp hfact with h0 | ht
  · exfalso
    have ha6 : 0 < a ^ 6 := pow_pos ha 6
    linarith
  · exact ht

/-- **Case 2, Step 1 (`Resonance.tex`, line 94)**: if $a \neq b$ and $a, b > 0$, then any
real root $t$ of $(a^2 - b^2)^2 t^2 - 8a^2 b^2 (a^2 + b ^ 2) t = 0$ satisfies $t \ge 0$. -/
theorem pythagoreanDefect_nonneg_of_ne {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (hquad : (a ^ 2 - b ^ 2) ^ 2 * t ^ 2 - 8 * a ^ 2 * b ^ 2 * (a ^ 2 + b ^ 2) * t = 0) :
    0 ≤ t := by
  by_contra ht
  push Not at ht
  have ha2b2 : a ^ 2 - b ^ 2 ≠ 0 := by
    intro h0
    have hsq_eq : a ^ 2 = b ^ 2 := sub_eq_zero.mp h0
    exact hab ((sq_eq_sq₀ ha.le hb.le).mp hsq_eq)
  have hc1 : 0 < (a ^ 2 - b ^ 2) ^ 2 * t ^ 2 :=
    mul_pos (sq_pos_of_ne_zero ha2b2) (sq_pos_of_neg ht)
  have hc2 : 0 < 8 * a ^ 2 * b ^ 2 * (a ^ 2 + b ^ 2) := by
    have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha
    have hb2 : 0 < b ^ 2 := sq_pos_of_pos hb
    positivity
  have hneg : 0 < -8 * a ^ 2 * b ^ 2 * (a ^ 2 + b ^ 2) * t := by nlinarith
  linarith

/-- **Case 2, Step 2 (`Resonance.tex`, lines 95–98)**: when $a > 0$, $b > 0$, and $t > 0$, we have
$|a\sqrt{t + b^2}| + |b\sqrt{t + a^2}| > 2ab$, contradicting Equation (1.2). -/
theorem radical_sum_gt_of_pos {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    2 * a * b < |a * Real.sqrt (t + b ^ 2)| + |b * Real.sqrt (t + a ^ 2)| := by
  have hb_lt : b < Real.sqrt (t + b ^ 2) := by
    nth_rw 1 [← Real.sqrt_sq hb.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg b) (by linarith)
  have ha_lt : a < Real.sqrt (t + a ^ 2) := by
    nth_rw 1 [← Real.sqrt_sq ha.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg a) (by linarith)
  rw [abs_mul, abs_mul, abs_of_pos ha, abs_of_pos hb,
    abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
  nlinarith

/-- **Case 2 conclusion (`Resonance.tex`, line 99)**: when $a \neq b$ and $a, b > 0$, combining
$t \ge 0$ with the impossibility of $t > 0$ under Equation (1.2) yields $t = 0$. -/
theorem pythagoreanDefect_eq_zero_of_ne {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (heq2 : 2 * a * b = |a * Real.sqrt (t + b ^ 2)| + |b * Real.sqrt (t + a ^ 2)|)
    (hquad : (a ^ 2 - b ^ 2) ^ 2 * t ^ 2 - 8 * a ^ 2 * b ^ 2 * (a ^ 2 + b ^ 2) * t = 0) :
    t = 0 := by
  have ht_nonneg : 0 ≤ t := pythagoreanDefect_nonneg_of_ne ha hb hab hquad
  rcases lt_or_eq_of_le ht_nonneg with ht_pos | ht_zero
  · exfalso
    have hgt := radical_sum_gt_of_pos ha hb ht_pos
    linarith
  · exact ht_zero.symm

end HeronAlgebra

section MainTheorem

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

/-- **Main Theorem (`Resonance.tex`, Section 1, lines 59 and 100)**: for any right-angled triangle
$ABC$ with right angle $\angle BAC = \pi / 2$ in a Euclidean affine space $(V, P)$,
$\overline{AB}^2 + \overline{AC}^2 = \overline{BC}^2$, proved via Heron's formula on the
inscribed rectangle $ABDC$ in the circle on diameter $\overline{BC}$. -/
theorem pythagorean_of_angle_eq_pi_div_two {A B C : P}
    (hABC : AffineIndependent ℝ ![A, B, C]) (hright : ∠ B A C = Real.pi / 2) :
    dist A B ^ 2 + dist A C ^ 2 = dist B C ^ 2 := by
  let S : AffineSubspace ℝ P := affineSpan ℝ (Set.range ![A, B, C])
  have hA_mem : A ∈ S := subset_affineSpan ℝ _ ⟨0, rfl⟩
  have hB_mem : B ∈ S := subset_affineSpan ℝ _ ⟨1, rfl⟩
  have hC_mem : C ∈ S := subset_affineSpan ℝ _ ⟨2, rfl⟩
  have : Nonempty S := ⟨⟨A, hA_mem⟩⟩
  have hdim : finrank ℝ S.direction = 2 := by
    rw [direction_affineSpan]
    exact hABC.finrank_vectorSpan rfl
  have : Fact (finrank ℝ S.direction = 2) := ⟨hdim⟩
  have : FiniteDimensional ℝ S.direction := .of_fact_finrank_eq_two
  let o : Orientation ℝ S.direction (Fin 2) :=
    ((stdOrthonormalBasis ℝ S.direction).reindex (finCongr Fact.out)).toBasis.orientation
  let A' : S := ⟨A, hA_mem⟩
  let B' : S := ⟨B, hB_mem⟩
  let C' : S := ⟨C, hC_mem⟩
  have hABC' : AffineIndependent ℝ ![A', B', C'] := by
    have hcomp : (S.subtype ∘ ![A', B', C']) = ![A, B, C] := by
      ext i
      fin_cases i <;> rfl
    rw [← hcomp] at hABC
    exact hABC.of_comp S.subtype
  have hright' : ∠ B' A' C' = Real.pi / 2 := hright
  set a : ℝ := dist A' B'
  set b : ℝ := dist A' C'
  set r : ℝ := (circumcircleRightTriangle B' C').radius
  set t : ℝ := pythagoreanDefect a b r
  obtain ⟨ha_pos, hb_pos, _⟩ := side_lengths_and_radius_pos hABC'
  have h_heron :
      a * b = |a * Real.sqrt (r ^ 2 - a ^ 2 / 4)| + |b * Real.sqrt (r ^ 2 - b ^ 2 / 4)| :=
    heron_area_equation_of_right_triangle o hright'
  have h_eq2 : 2 * a * b = |a * Real.sqrt (t + b ^ 2)| + |b * Real.sqrt (t + a ^ 2)| :=
    radical_sum_equation_of_heron h_heron
  have h_rad_a : 0 ≤ r ^ 2 - a ^ 2 / 4 := by
    have hA_circ : A' ∈ circumcircleRightTriangle B' C' :=
      mem_circumcircleRightTriangle_left hright'
    have hB_circ : B' ∈ circumcircleRightTriangle B' C' :=
      left_mem_circumcircleRightTriangle B' C'
    rw [mem_sphere] at hA_circ hB_circ
    have htri : a ≤ 2 * r := by
      calc
        a = dist A' B' := rfl
        _ ≤ dist A' (circumcircleRightTriangle B' C').center +
            dist (circumcircleRightTriangle B' C').center B' := dist_triangle _ _ _
        _ = r + r := by rw [hA_circ, dist_comm, hB_circ]
        _ = 2 * r := by ring
    nlinarith
  have h_rad_b : 0 ≤ r ^ 2 - b ^ 2 / 4 := by
    have hA_circ : A' ∈ circumcircleRightTriangle B' C' :=
      mem_circumcircleRightTriangle_left hright'
    have hC_circ : C' ∈ circumcircleRightTriangle B' C' :=
      right_mem_circumcircleRightTriangle B' C'
    rw [mem_sphere] at hA_circ hC_circ
    have htri : b ≤ 2 * r := by
      calc
        b = dist A' C' := rfl
        _ ≤ dist A' (circumcircleRightTriangle B' C').center +
            dist (circumcircleRightTriangle B' C').center C' := dist_triangle _ _ _
        _ = r + r := by rw [hA_circ, dist_comm, hC_circ]
        _ = 2 * r := by ring
    nlinarith
  have htb : 0 ≤ t + b ^ 2 := by
    have hid : t + b ^ 2 = 4 * (r ^ 2 - a ^ 2 / 4) := by
      dsimp only [t, pythagoreanDefect]
      ring
    linarith
  have hta : 0 ≤ t + a ^ 2 := by
    have hid : t + a ^ 2 = 4 * (r ^ 2 - b ^ 2 / 4) := by
      dsimp only [t, pythagoreanDefect]
      ring
    linarith
  have hfirst :
      2 * a ^ 2 * b ^ 2 - (a ^ 2 + b ^ 2) * t =
        2 * a * b * |Real.sqrt (t ^ 2 + (a ^ 2 + b ^ 2) * t + a ^ 2 * b ^ 2)| :=
    first_squaring_of_radical_sum ha_pos.le hb_pos.le htb hta h_eq2
  have hquad : (a ^ 2 - b ^ 2) ^ 2 * t ^ 2 - 8 * a ^ 2 * b ^ 2 * (a ^ 2 + b ^ 2) * t = 0 :=
    second_squaring_quadratic_of_radical_sum htb hta hfirst
  have ht_zero : t = 0 := by
    by_cases hab : a = b
    · exact pythagoreanDefect_eq_zero_of_eq ha_pos hab hquad
    · exact pythagoreanDefect_eq_zero_of_ne ha_pos hb_pos hab h_eq2 hquad
  have h4r2 : a ^ 2 + b ^ 2 = (2 * r) ^ 2 := by
    dsimp only [t, pythagoreanDefect] at ht_zero
    linarith
  have h2r : 2 * r = dist B' C' := by
    dsimp only [r]
    rw [circumcircleRightTriangle_def, Sphere.ofDiameter]
    ring
  have ha_eq : a = dist A B := rfl
  have hb_eq : b = dist A C := rfl
  have hBC_eq : dist B' C' = dist B C := rfl
  rw [← ha_eq, ← hb_eq, ← hBC_eq, ← h2r, h4r2]

/-- Bundled `Affine.Triangle` formulation of the main theorem (`Resonance.tex`, line 59):
if `tri : _root_.Affine.Triangle ℝ P` has a right angle at vertex `0`, then
`dist (tri.points 0) (tri.points 1) ^ 2 + dist (tri.points 0) (tri.points 2) ^ 2 =
dist (tri.points 1) (tri.points 2) ^ 2`. -/
theorem triangle_pythagorean_of_angle_eq_pi_div_two (tri : _root_.Affine.Triangle ℝ P)
    (hright : ∠ (tri.points 1) (tri.points 0) (tri.points 2) = Real.pi / 2) :
    dist (tri.points 0) (tri.points 1) ^ 2 + dist (tri.points 0) (tri.points 2) ^ 2 =
      dist (tri.points 1) (tri.points 2) ^ 2 := by
  have hpts : ![tri.points 0, tri.points 1, tri.points 2] = tri.points := by
    ext i
    fin_cases i <;> rfl
  have hABC : AffineIndependent ℝ ![tri.points 0, tri.points 1, tri.points 2] := by
    rw [hpts]
    exact tri.independent
  exact pythagorean_of_angle_eq_pi_div_two hABC hright

end MainTheorem

section NonVacuityWitness

/-- Intended-domain non-vacuity sanity check: the $(3, 4, 5)$ right triangle in
`EuclideanSpace ℝ (Fin 2)` satisfies the hypotheses of `pythagorean_of_angle_eq_pi_div_two`
and attains $3^2 + 4^2 = 5^2$. -/
theorem pythagorean_three_four_five_witness :
    let A : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
    let B : EuclideanSpace ℝ (Fin 2) := !₂[3, 0]
    let C : EuclideanSpace ℝ (Fin 2) := !₂[0, 4]
    AffineIndependent ℝ ![A, B, C] ∧ ∠ B A C = Real.pi / 2 ∧
      dist A B = 3 ∧ dist A C = 4 ∧ dist B C = 5 ∧
      dist A B ^ 2 + dist A C ^ 2 = dist B C ^ 2 := by
  intro A B C
  have hright : ∠ B A C = Real.pi / 2 := by
    rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
    simp [A, B, C, EuclideanSpace.inner_eq_star_dotProduct]
  have hdist_AB : dist A B = 3 := by
    rw [dist_eq_norm_vsub', EuclideanSpace.norm_eq]
    simp [A, B, Fin.sum_univ_two]
  have hdist_AC : dist A C = 4 := by
    rw [dist_eq_norm_vsub', EuclideanSpace.norm_eq]
    simp [A, C, Fin.sum_univ_two]
  have hdist_BC : dist B C = 5 := by
    rw [dist_eq_norm_vsub', EuclideanSpace.norm_eq]
    simp only [vsub_eq_sub, Fin.sum_univ_two, PiLp.sub_apply, B, C, Matrix.cons_val_zero,
      Matrix.cons_val_one, Real.norm_eq_abs]
    norm_num
    rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hABC : AffineIndependent ℝ ![A, B, C] := by
    rw [affineIndependent_iff_of_fintype]
    intro w hw hg
    rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hw
      (0 : EuclideanSpace ℝ (Fin 2)), Finset.weightedVSubOfPoint_apply] at hg
    have hg0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hg
    have hg1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hg
    simp only [Fin.sum_univ_three, A, B, C] at hw hg0 hg1
    norm_num at hg0 hg1
    have hw0 : w 0 = 0 := by linarith
    intro i
    fin_cases i
    · exact hw0
    · exact hg0
    · exact hg1
  exact ⟨hABC, hright, hdist_AB, hdist_AC, hdist_BC,
    pythagorean_of_angle_eq_pi_div_two hABC hright⟩

end NonVacuityWitness

end Papers.arxiv_1702_03207
