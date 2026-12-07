# Pythagorean Theorem from Heron's Formula: Another Proof (`arXiv:1702.03207v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Bikash Chakraborty's proof of the Pythagorean theorem from Heron's formula (`arXiv:1702.03207v2`), proved unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *Pythagorean theorem from Heron's formula: Another proof*
- **Author(s)**: Bikash Chakraborty
- **Copyright**: Copyright © 2017 Bikash Chakraborty (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1702.03207 (`arXiv:1702.03207v2`); DOI: https://doi.org/10.1007/s12045-016-0369-6; Resonance, Volume 21, Issue 7, pp 653 to 655 (2016)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Overview

All definitions, intermediate equations, case splits, and the main theorem of Section 1 (`Resonance.tex`, lines 59 and 72–101, including Figure 1 `CIRCLE.eps`) are formalized in any Euclidean affine space `(V, P)` (`[NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]`) under standard Lean axioms:

1. **Circumcircle and inscribed rectangle (`Papers.arxiv_1702_03207.CircumcircleRectangle`)**:
   - Constructs the midpoint $O = \mathrm{midpoint}\ \mathbb{R}\ B\ C$, the circle `circumcircleRightTriangle B C` on diameter $\overline{BC}$ of radius $r = \overline{BO}$, the reflected vertex $D$ (`fourthRectangleVertex A B C`) with $BD \parallel AC$, and the $4$-gon `inscribedRectangle A B C` ($ABDC$).
   - Defines planar oriented polygon area `signedArea` from Mathlib's `Orientation.areaForm` (verified equal in absolute value to `Affine.Triangle.volume` on nondegenerate triangles), proves that $A, B, C, D$ lie on the circle, all four corners of $ABDC$ are right angles, and Equation (1.1) holds:
     $$\mathrm{Area}(ABDC) = ab = 2(\mathrm{Area}(\triangle ABO) + \mathrm{Area}(\triangle AOC)).$$

2. **Heron's formula and radical algebra (`Papers.arxiv_1702_03207.HeronPythagorean`)**:
   - Applies Heron's formula to the isosceles triangles $\triangle ABO$ (sides $a, r, r$) and $\triangle AOC$ (sides $b, r, r$) to obtain
     $$ab = \left|a\sqrt{r^2 - \frac{a^2}{4}}\right| + \left|b\sqrt{r^2 - \frac{b^2}{4}}\right|.$$
   - Introduces $t = 4r^2 - a^2 - b^2$ (`pythagoreanDefect a b r`), derives Equation (1.2)
     $$2ab = \left|a\sqrt{t + b^2}\right| + \left|b\sqrt{t + a^2}\right|,$$
     and squares twice to obtain $(a^2 - b^2)^2 t^2 - 8a^2 b^2 (a^2 + b^2) t = 0$.
   - Resolves Case 1 ($a = b$) and Case 2 ($a \neq b$, showing $t \ge 0$ and ruling out $t > 0$) to conclude $t = 0$ and hence $\overline{AB}^2 + \overline{AC}^2 = \overline{BC}^2$ (`pythagorean_of_angle_eq_pi_div_two` and `triangle_pythagorean_of_angle_eq_pi_div_two`).

## Formalized Items

| Source (`Resonance.tex`) | Lean Declaration (`Papers.arxiv_1702_03207`) | Description |
|:--- |:--- |:--- |
| Section 1, line 72 & Fig. 1 (`CIRCLE.eps`) | `circumcenterRightTriangle`, `circumcircleRightTriangle`, `fourthRectangleVertex`, `inscribedRectangle`, `mem_circumcircleRightTriangle_left`, `fourthRectangleVertex_mem_circumcircle`, `fourthRectangleVertex_vsub_left_eq`, `inscribedRectangle_right_angles`, `side_lengths_and_radius_pos` | Circumcircle on diameter $\overline{BC}$ and inscribed rectangle $ABDC$ |
| Section 1, Equation (1.1) (lines 74–75) | `signedArea`, `abs_signedArea_toPolygon_eq_volume`, `abs_signedArea_inscribedRectangle`, `area_inscribedRectangle_eq_two_mul_sum` | $\mathrm{Area}(ABDC) = ab = 2(\mathrm{Area}(ABO) + \mathrm{Area}(AOC))$ |
| Section 1, lines 76–80 | `isosceles_heron_radicand_eq`, `isosceles_triangle_area_eq_heron_radical`, `heron_area_equation_of_right_triangle` | Heron's formula for $\triangle ABO$ and $\triangle AOC$ and area equation |
| Section 1, Equation (1.2) (lines 81–82) | `pythagoreanDefect`, `radical_sum_equation_of_heron` | Substitution $t = 4r^2 - a^2 - b^2$ and radical sum equation |
| Section 1, lines 83–89 | `first_squaring_of_radical_sum`, `second_squaring_quadratic_of_radical_sum` | Double squaring to $(a^2 - b^2)^2 t^2 - 8a^2 b^2 (a^2 + b^2) t = 0$ |
| Section 1, Cases 1–2 (lines 90–99) | `pythagoreanDefect_eq_zero_of_eq`, `pythagoreanDefect_nonneg_of_ne`, `radical_sum_gt_of_pos`, `pythagoreanDefect_eq_zero_of_ne` | Proof that $t = 0$ when $a = b$ and when $a \neq b$ |
| Section 1, Theorem (lines 59, 100–101) | `pythagorean_of_angle_eq_pi_div_two`, `triangle_pythagorean_of_angle_eq_pi_div_two` | Main theorem: $\overline{AB}^2 + \overline{AC}^2 = \overline{BC}^2$ |

## Building

```bash
lake build
```
