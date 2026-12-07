# Formalization of `arXiv:1702.08500v1`: *On the Diophantine equations $X^3+Y^3+Z^3+aU^k = \sum_{i=0}^n a_i U_i^{t_i}$ ; $k=3,4$*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On the Diophantine equations $X^3+Y^3+Z^3+aU^k = \sum_{i=0}^n a_i U_i^{t_i}$ ; $k=3,4$*
- **Authors**: Farzali Izadi and Mehdi Baghalaghdam
- **Source**: [https://arxiv.org/abs/1702.08500](https://arxiv.org/abs/1702.08500), version `arXiv:1702.08500v1` (submitted 2017-02-15; `main.tex`)
- **Copyright / Public-Domain Dedication**: Dedicated to the public domain by the authors (2017) under the CC0 1.0 Universal Public Domain Dedication.
- **Source Paper License**: Creative Commons CC0 1.0 Universal (`CC0 1.0`), [https://creativecommons.org/publicdomain/zero/1.0/](https://creativecommons.org/publicdomain/zero/1.0/) (legal code: [https://creativecommons.org/publicdomain/zero/1.0/legalcode](https://creativecommons.org/publicdomain/zero/1.0/legalcode)).
- **Disclaimer of Warranties**: The source work is provided "as-is", without warranties or conditions of any kind, as set out in Section 4(b) of the CC0 1.0 Universal legal code.
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_1702_08500.lean` and `Papers/arxiv_1702_08500/*.lean`) and companion documentation (`README.md`) are an AI-generated formalization adapted from `arXiv:1702.08500v1`. No endorsement by or affiliation with the original authors is implied.

## Mathematical Overview & Scope

This directory formalizes `arXiv:1702.08500v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), using no extra axioms and assuming no open conjectures.

Given $n \in \mathbb{N}$, exponents $t_0, \dots, t_n \in \mathbb{N}$, and rational coefficients $a \neq 0$ and $a_0, \dots, a_n \in \mathbb{Q}$, the paper studies the Diophantine equations
$$X^3 + Y^3 + Z^3 + a U^k = \sum_{i=0}^n a_i U_i^{t_i}, \qquad k \in \{3, 4\}.$$
Substituting $X = -Z + t$ and $Y = -Z - t$ cancels the cubic terms to $-Z^3 - 6 Z t^2$, reducing a fixed rational slice $Z = s \neq 0$, $U_i = P_i$ to:
1. a short Weierstrass elliptic curve $Y'^2 = X'^3 + B$ when $k = 3$ (Section 2, Eq. `(2.4)`), and
2. a genus-one quartic curve $t^2 = \frac{a}{6s} U^4 + Q$ when $k = 4$ (Section 3, Eq. `(3.1)`), transformed birationally via Lemma 1.1 into a Weierstrass elliptic curve either directly when $Q = q^2 \neq 0$ (Eq. `(3.6)`) or after shifting a rational basepoint $(u_0, v_0)$ with $v_0 \neq 0$ (Remark 3.2 and Example 9).

Whenever the resulting elliptic curve has positive Mordell–Weil rank (`0 < Module.finrank ℤ E.toAffine.Point`), the Mordell–Weil theorem yields infinitely many rational solutions, and quasi-homogeneous denominator scaling produces infinitely many weighted-projectively distinct integer solutions whenever $t_i > 0$ for every nonzero coefficient $a_i \neq 0$ (see `## Formalization Notes` below for the zero-exponent boundary case $t_i = 0$).

**Scope note on concrete curve ranks**: In Worked Examples 1–9, the authors report exact Mordell–Weil ranks (`Rank = 1` or `Rank = 2`) computed with Sage (`main.tex`, line 571). For every worked example, we prove unconditionally under standard Lean axioms that the curve is nonsingular (`IsElliptic`) and establish `1 ≤ Module.finrank ℤ E.toAffine.Point` (via Nagell–Lutz non-integrality of the stated generator or its small multiples) on all rank-$1$ examples and `2 ≤ Module.finrank ℤ E.toAffine.Point` (together with $\mathbb{Z}$-linear independence of the two stated generators via modulo-$p$ $2$-descent obstructions) on all rank-$2$ examples (Examples 2, 5a, 5b, and 9). These lower bounds are the exact rank inputs needed to prove that each concrete Diophantine equation has infinitely many integer solutions; the computational $2$-Selmer upper bounds (`rank ≤ 1` and `rank ≤ 2`) reported by Sage are omitted.

## Section-to-Module Mapping

| Source (`main.tex`) | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Sec. 1, Eq. `(1.3)` & denominator clearing | `Papers/arxiv_1702_08500/Defs.lean` | `Papers.arxiv_1702_08500.Diophantine.rhsPowerSum`, `Papers.arxiv_1702_08500.Diophantine.IsRatPowerSumSol`, `Papers.arxiv_1702_08500.Diophantine.IsIntPowerSumSol`, `Papers.arxiv_1702_08500.Diophantine.ratPowerSumSolSet`, `Papers.arxiv_1702_08500.Diophantine.intPowerSumSolSet`, `Papers.arxiv_1702_08500.Diophantine.isRatPowerSumSol_neg_add_neg_sub_iff`, `Papers.arxiv_1702_08500.Diophantine.exists_intPowerSumSol_of_isRatPowerSumSol`, `Papers.arxiv_1702_08500.Diophantine.infinite_intPowerSumSolSet_of_infinite_slice` |
| Sec. 1, Lemma 1.1 (lines 138–160) | `PaperLib/AlgebraicGeometry/EllipticCurve/QuarticModel.lean` | `WeierstrassCurve.QuarticEquation`, `WeierstrassCurve.quarticWeierstrass`, `WeierstrassCurve.Δ_quarticWeierstrass`, `WeierstrassCurve.quarticToWeierstrass`, `WeierstrassCurve.weierstrassToQuartic`, `WeierstrassCurve.equation_quarticWeierstrass_of_quarticEquation`, `WeierstrassCurve.quarticEquation_of_equation_quarticWeierstrass`, `WeierstrassCurve.bijOn_quarticToWeierstrass`, `WeierstrassCurve.infinite_quarticEquation_iff_finrank_pos` |
| Mordell–Weil rank-$\ge 1$ and rank-$\ge 2$ certificates | `Papers/arxiv_1702_08500/RankCertificates.lean` | `Papers.arxiv_1702_08500.WeierstrassCurve.finrank_point_pos_iff_exists_not_isOfFinAddOrder`, `Papers.arxiv_1702_08500.WeierstrassCurve.infinite_affine_x_of_finrank_pos`, `Papers.arxiv_1702_08500.WeierstrassCurve.one_le_finrank_of_scale_shortInt_m1`, `Papers.arxiv_1702_08500.WeierstrassCurve.one_le_finrank_of_scale_shortInt_m2`, `Papers.arxiv_1702_08500.WeierstrassCurve.one_le_finrank_of_scale_shortInt_m4`, `Papers.arxiv_1702_08500.WeierstrassCurve.two_le_finrank_of_scale_shortInt`, `Papers.arxiv_1702_08500.WeierstrassCurve.two_le_finrank_of_scale_shortInt_one_two_torsion` |
| Sec. 2, Main Theorem 2.1, Eqs. `(2.1)`–`(2.4)`, Examples 1–7, Remark 2.2 | `Papers/arxiv_1702_08500/CubicCase.lean` | `Papers.arxiv_1702_08500.Diophantine.cubicParamCurve`, `Papers.arxiv_1702_08500.Diophantine.cubicParamSolEquiv`, `Papers.arxiv_1702_08500.Diophantine.infinite_ratPowerSumSolSet_three_of_finrank_pos`, `Papers.arxiv_1702_08500.Diophantine.infinite_intPowerSumSolSet_three_of_finrank_pos`, `Papers.arxiv_1702_08500.Diophantine.infinite_intPowerSumSolSet_three_of_not_isOfFinAddOrder`, `Papers.arxiv_1702_08500.Diophantine.cubic_counterexample_nine_four_zero`, `Papers.arxiv_1702_08500.Diophantine.example1_infinite_intPowerSumSolSet` – `Papers.arxiv_1702_08500.Diophantine.example7_infinite_intPowerSumSolSet` |
| Sec. 3, Main Theorem 3.1, Remark 3.2, Eqs. `(3.1)`–`(3.6)` | `Papers/arxiv_1702_08500/QuarticCase.lean` | `Papers.arxiv_1702_08500.Diophantine.quarticConst`, `Papers.arxiv_1702_08500.Diophantine.biquadSquareCurve`, `Papers.arxiv_1702_08500.Diophantine.biquadShiftedCurve`, `Papers.arxiv_1702_08500.Diophantine.biquadShiftedShortCurve`, `Papers.arxiv_1702_08500.Diophantine.infinite_ratPowerSumSolSet_four_of_finrank_biquadSquareCurve_pos`, `Papers.arxiv_1702_08500.Diophantine.infinite_intPowerSumSolSet_four_of_finrank_biquadSquareCurve_pos`, `Papers.arxiv_1702_08500.Diophantine.infinite_intPowerSumSolSet_four_of_finrank_biquadShiftedCurve_pos`, `Papers.arxiv_1702_08500.Diophantine.biquad_zero_exp_counterexample` |
| Sec. 3.1, Worked Examples 8 & 9 (`\label{71}`–`\label{77}`, `\label{25}`–`\label{31}`) | `Papers/arxiv_1702_08500/QuarticExamples.lean` | `Papers.arxiv_1702_08500.Diophantine.infinite_intPowerSumSolSet_example8`, `Papers.arxiv_1702_08500.Diophantine.infinite_intPowerSumSolSet_example8_sub1`, `Papers.arxiv_1702_08500.Diophantine.infinite_intPowerSumSolSet_example8_sub2`, `Papers.arxiv_1702_08500.Diophantine.infinite_intPowerSumSolSet_example8_sub3`, `Papers.arxiv_1702_08500.Diophantine.ex9LongCurve`, `Papers.arxiv_1702_08500.Diophantine.ex9ShortCurve`, `Papers.arxiv_1702_08500.Diophantine.two_le_finrank_ex9ShortCurve`, `Papers.arxiv_1702_08500.Diophantine.infinite_intThreeCubesEqThreeFifthsSet`, `Papers.arxiv_1702_08500.Diophantine.ex9_int_sol1`, `Papers.arxiv_1702_08500.Diophantine.ex9_int_sol2` |
| Root paper umbrella | `Papers/arxiv_1702_08500.lean` | Re-exports all paper modules (`Papers.arxiv_1702_08500`) |

## Formalization Notes

### 1. Zero-Exponent Constant Terms ($t_i = 0$) in Main Theorem 2.1 and Main Theorem 3.1

- **Source location (`arXiv:1702.08500v1`)**:
  - Section 2, Main Theorem 2.1 and Proof (`main.tex`, lines 162–195).
  - Section 3, Main Theorem 3.1 and Proof (`main.tex`, lines 353–373, 386–415).
- **Statement discrepancy**:
  Both theorems allow $n, t_i \in \mathbb{N} \cup \{0\}$ and arbitrary fixed rational numbers
  $a \neq 0$ and $a_i$, and conclude that whenever the associated elliptic curve has positive
  Mordell–Weil rank for suitable rational parameters $Z = s$ and $U_i = P_i$, the Diophantine
  equation
  $$X^3 + Y^3 + Z^3 + a U^k = \sum_{i=0}^n a_i U_i^{t_i}$$
  has infinitely many *integer* solutions by clearing the denominators of rational solutions.
  However, if $t_i = 0$ for an index $i$ with $a_i \neq 0$, then $a_i U_i^0 = a_i$ is a fixed
  constant term (even restricting to nonzero integers $U_i \neq 0$). Multiplying a rational
  solution by $M^L$ scales $X^3 + Y^3 + Z^3 + a U^k$ by $M^L$, whereas $a_i U_i^0$ remains equal
  to $a_i$ rather than $M^L a_i$. Note that in Example 8 (`main.tex`, lines 421–422 and 451–454),
  the authors themselves distinguish the intermediate equation with a constant term $a_1$ (for
  which they state infinitely many *rational* solutions) from the equation with $a_1 U_1^{t_1}$
  ($t_1 \in \{4, 6, 8\} > 0$, for which denominator scaling produces integer solutions).
- **Lean counterexamples (`CubicCase.lean`, `QuarticCase.lean`, `Defs.lean`)**:
  Consider $n = 0$, $t_0 = 0$, $a = 9 \neq 0$, and $a_0 = 4$, giving the equation
  $$X^3 + Y^3 + Z^3 + 9 U^k = 4 U_0^0 = 4$$
  with integer coefficients:
  1. **Case $k = 3$ (`Papers.arxiv_1702_08500.Diophantine.cubic_counterexample_nine_four_zero`)**: Taking $s = -1$ and
     $P_0 = 1$, the elliptic curve `(2.4)` is $Y'^2 = X'^3 + \frac{9}{8}$, which is nonsingular and
     has positive Mordell–Weil rank (`0 < Module.finrank ℤ ...`, witnessed by the infinite-order
     point $(-\frac{1}{2}, 1)$). This yields infinitely many rational solutions
     (`Papers.arxiv_1702_08500.Diophantine.infinite_ratPowerSumSolSet_three_nine_four_zero`), yet the integer solution set
     is empty (`Papers.arxiv_1702_08500.Diophantine.intPowerSumSolSet_nine_four_zero_eq_empty 3`) because
     $X^3 + Y^3 + Z^3 + 9 U^3 \equiv X^3 + Y^3 + Z^3 \in \{0, 1, 2, 3, 6, 7, 8\} \not\equiv 4 \pmod{9}$
     for all $X, Y, Z, U \in \mathbb{Z}$.
  2. **Case $k = 4$ (`Papers.arxiv_1702_08500.Diophantine.biquad_zero_exp_counterexample`)**: Taking $s = -\frac{6}{7}$ and
     $P_0 = 1$, the quartic constant is the nonzero rational square
     $Q = \left(\frac{17}{21}\right)^2$, and the elliptic curve `(3.6)` is
     $Y'^2 = X'^3 + \frac{289}{63} X'$, which is nonsingular and has positive Mordell–Weil rank
     (`0 < Module.finrank ℤ ...`, witnessed by the infinite-order point
     $(\frac{9}{49}, \frac{316}{343})$). This again yields infinitely many rational solutions
     (`Papers.arxiv_1702_08500.Diophantine.infinite_ratPowerSumSolSet_four_zero_exp_counterexample`), while the integer
     solution set is empty (`Papers.arxiv_1702_08500.Diophantine.intPowerSumSolSet_four_zero_exp_counterexample_eq_empty`)
     by the same congruence modulo $9$.
- **Formalized resolution**:
  - For arbitrary exponents $t_i \in \mathbb{N}$ (including $t_i = 0$), positive Mordell–Weil rank
    unconditionally yields infinitely many *rational* solutions
    (`Papers.arxiv_1702_08500.Diophantine.infinite_ratPowerSumSolSet_three_of_finrank_pos`,
    `Papers.arxiv_1702_08500.Diophantine.infinite_ratPowerSumSolSet_four_of_finrank_biquadSquareCurve_pos`,
    `Papers.arxiv_1702_08500.Diophantine.infinite_ratPowerSumSolSet_four_of_finrank_biquadShiftedCurve_pos`).
  - Under the sharp quasi-homogeneity condition `∀ i, c i ≠ 0 → 0 < t i` (every nonzero right-hand
    term has positive exponent, which holds across all worked examples in the paper), positive
    Mordell–Weil rank yields infinitely many *integer* solutions with pairwise distinct weighted
    projective ratios
    (`Papers.arxiv_1702_08500.Diophantine.infinite_intPowerSumSolSet_three_of_finrank_pos`,
    `Papers.arxiv_1702_08500.Diophantine.infinite_intPowerSumSolSet_four_of_finrank_biquadSquareCurve_pos`,
    `Papers.arxiv_1702_08500.Diophantine.infinite_intPowerSumSolSet_four_of_finrank_biquadShiftedCurve_pos`).
