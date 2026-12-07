# Explicit Linear Pfaffian Representations of Plane Curves up to Degree 5

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of David Oscari's preprint
*"Explicit linear pfaffian representations of plane curves up to degree 5"*
(`arXiv:1712.03600v1`).

## Formalization Notes

The notes below record verified mathematical statement adjustments between the compiled source
`main.tex` (`arXiv:1712.03600v1`) and the Lean 4 formalization, along with factual notes on
routine formalization conventions.

### 1. Sign of the explicit degree-4 matrix $M_f$ (Section 3, eq. (3), lines 467 and 474–520 of `main.tex`, `arXiv:1712.03600v1`)

* **Compiled source statement**: In Section 3, the proof of Theorem 1.1 exhibits the $8 \times 8$
  skew-symmetric matrices $[a_{ij}]$, $[b_{ij}]$, $[c_{ij}]$ in equation (3) with
  $(a_{7,8}, b_{5,7}, c_{2,7}) = (-1, 1, -1)$ (1-indexed), and states in lines 467 and 520 that
  $M_f = x[a_{ij}] + y[b_{ij}] + z[c_{ij}]$ satisfies $\mathrm{Pf}(M_f) = f(x, y, z)$.
* **Note**: Under the paper's recursive first-row Pfaffian expansion (Definition 2.1), the
  exhibited matrix pencil $M_f$ satisfies
  $$\mathrm{Pf}(M_f) = -f(x, y, z)$$
  rather than $+f(x, y, z)$ (proved universally over arbitrary commutative rings in
  `Papers.arxiv_1712_03600.pfaffian_ternaryPencil_rawDegFour` in
  `Papers/arxiv_1712_03600/DegreeFour.lean`). In particular, $\det(M_f) = (-f)^2 = f^2$ holds as
  required in the introduction (Problem `(*)`), whereas the exact equality
  $\mathrm{Pf}(M_f) = f(x, y, z)$ of Definition 2.3 fails whenever $f \neq -f$.
* **Counterexample**: In `Papers/arxiv_1712_03600/DegreeFour.lean`,
  `Papers.arxiv_1712_03600.rawDegFour_not_isLinearPfaffianRepr_counterexample` takes the
  homogeneous degree-$4$ polynomial $f(x_0, x_1, x_2) = x_0^4 \in \mathbb{Z}[x_0, x_1, x_2]$ over
  the commutative ring $\mathbb{Z}$ (with $\Theta_1 = 1$ and $\Theta_k = 0$ for $k \ge 2$),
  verifying that `(linearPencil A_raw).pfaffian = -f ≠ f` and `¬ IsLinearPfaffianRepr f A_raw`
  while `(linearPencil A_raw).det = f ^ 2`.
* **Amended construction**: Conjugating row $7$ and column $7$ (0-indexed index $6$) of $M_f$ by
  $-1$ via the diagonal matrix `diag(1, 1, 1, 1, 1, 1, -1, 1)` of determinant $-1$
  (`Papers.arxiv_1712_03600.degFourFlipMatrix`) replaces
  $(a_{7,8}, b_{5,7}, c_{2,7}) = (-1, 1, -1)$ with $(1, -1, 1)$. This preserves skew-symmetry and
  all nice-representation entry conditions of Definition 3.1
  (`Papers.arxiv_1712_03600.isNiceGlobalPfaffianRepr_degFour`) and yields
  `Papers.arxiv_1712_03600.degFourMatrices` satisfying $\mathrm{Pf}(M_f') = +f(x, y, z)$
  (`Papers.arxiv_1712_03600.pfaffian_ternaryPencil_degFour`,
  `Papers.arxiv_1712_03600.admitsLinearPfaffianRepr_of_deg_four`).

### 2. Formalization Conventions and Typographical Notes

* **Positive-degree domain `1 ≤ d`**: Definition 2.1 defines $\mathrm{Pf}(A)$ recursively for
  $2d \times 2d$ matrices with $d = 1$ and $d \ge 2$, and the paper treats plane curves of
  positive degree ($d \le 5$ in Theorem 1.1 and $d \le 3$ in Remark 2.4). The Lean theorem
  statements make the positive-degree domain `1 ≤ d` explicit; for `d = 0`, an empty $0 \times 0$
  matrix has $\mathrm{Pf} = \det = 1$, so only `f = 1` admits a $0 \times 0$ representation
  (`Papers.arxiv_1712_03600.admitsLinearPfaffianRepr_zero_iff`).
* **Alternating matrices in characteristic 2**: All explicit matrices in the source have zero
  diagonal and $A_{ji} = -A_{ij}$ (`Matrix.IsAlternating`). Formulating representations via
  `Matrix.IsAlternating` ensures Cayley's identity $\det(M) = \mathrm{Pf}(M)^2$ holds over
  every commutative ring including characteristic $2$, and coincides with $A^T = -A$ whenever
  doubling is injective at zero
  (`Papers.arxiv_1712_03600.isLinearPfaffianRepr_iff_transpose_eq_neg`).
* **Minor typographical notes in `main.tex`**: In Example 2.2, equation (1) (line 310), the third
  matrix is printed with the label `[b_{ij}]` rather than `[c_{ij}]`, and in Section 3 (line 525)
  the coefficient `x` before `[\tilde{a}_{ij}]` is omitted in prose (both expressions appear in
  full at lines 284 and 468). Neither affects the matrix entries or formalization.

## Source & Attribution

* **Title**: Explicit linear pfaffian representations of plane curves up to degree 5
* **Author / Creator**: David Oscari
* **Copyright**: Copyright © 2017 David Oscari (retained under the source license)
* **Source**: [arXiv:1712.03600v1](https://arxiv.org/abs/1712.03600v1) (`arXiv:1712.03600v1`,
  submitted 2017-12-10; no DOI supplied)
* **Source License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legal code:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
* **Disclaimer of Warranties**: The source work and this derivative formalization are provided
  without warranty of any kind, as set forth in Section 5 of the CC BY 4.0 license.
* **Adaptation / Modification Notice**: The Lean 4 modules
  (`Papers/arxiv_1712_03600/*.lean`), `README.md`, and `## Formalization Notes` in this
  formalization are an AI-generated derivative work adapted from the source preprint. Adaptations
  for formalization include working with alternating matrices (`Aᵀ = -A` and zero diagonal) over
  arbitrary commutative rings including characteristic `2`, explicitly recording the
  positive-degree domain `1 ≤ d` of Definition 2.1, and applying a determinant-`-1` row/column-7
  sign conjugation to the explicit degree-4 matrix in equation (3) so its Pfaffian matches `+f`
  rather than `-f` (documented in `## Formalization Notes`).
* **Non-Endorsement**: This formalization is an independent derivative work and does not imply
  endorsement by David Oscari or arXiv.

## Mathematical Scope & Verification

All definitions, examples, remarks, and theorems of the compiled preprint `main.tex`
(`arXiv:1712.03600v1`) are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

* **Characteristic-free Pfaffians (`Defs.lean`)**: Formalizes linear matrix pencils
  `Papers.arxiv_1712_03600.linearPencil` and linear Pfaffian representations
  `Papers.arxiv_1712_03600.IsLinearPfaffianRepr` /
  `Papers.arxiv_1712_03600.AdmitsLinearPfaffianRepr` over arbitrary commutative rings `R` (using
  alternating matrices `Matrix.IsAlternating` so Cayley's identity `det(M) = Pf(M)²` and
  base-change naturality hold even in characteristic `2`). Also verifies uniqueness of the
  recursive first-row Laplace expansion (`Papers.arxiv_1712_03600.pfaffian_eq_of_laplace_rec`),
  defines universal ternary homogeneous forms `Papers.arxiv_1712_03600.genericTernaryForm d` over
  `ℤ[Θ_α]`, and formalizes *nice* representations of Definition 3.1
  (`Papers.arxiv_1712_03600.IsNiceGlobalPfaffianRepr`,
  `Papers.arxiv_1712_03600.IsStrictNiceLinearPfaffianRepr`,
  `Papers.arxiv_1712_03600.IsNiceLinearPfaffianRepr`).
* **Positive-degree domain `1 ≤ d`**: Definition 2.1 defines the Pfaffian for `2d × 2d` matrices
  with `d = 1` or `d ≥ 2`. Consistently with this domain (and projective plane curves), the main
  theorems assume `1 ≤ d ≤ 5` (and `1 ≤ d ≤ 3` for Remark 2.4); for `d = 0`,
  `Papers.arxiv_1712_03600.admitsLinearPfaffianRepr_zero_iff` records that an empty `0 × 0` matrix
  has Pfaffian `1`.
* **Degrees 1, 2, and 3 (`LowDegree.lean`)**: Constructs explicit nice global representations for
  `d = 1` (`2 × 2`), `d = 2` (`4 × 4`, Example 2.2, eq. (1)), and `d = 3` (`6 × 6`, Example 2.2,
  eq. (2)), proving `Papers.arxiv_1712_03600.admitsLinearPfaffianRepr_of_le_three`.
* **Degree 4 (`DegreeFour.lean`)**: Verifies that the literal `8 × 8` matrix `M_f` printed in
  equation (3) yields `Pf(M_f) = -f` (with counterexample `f = x₀⁴` over `ℤ`), and repairs the
  sign via row/column-7 conjugation (`Papers.arxiv_1712_03600.degFourFlipMatrix`) to obtain a nice
  global `8 × 8` representation `M_f'` with `Pf(M_f') = +f`.
* **Degree 5 (`DegreeFive.lean`)**: Formalizes the explicit `10 × 10` matrices `M_g` of equations
  (4)–(5), verifies `Pf(M_g) = g`, proves that `M_g` is not nice
  (`Papers.arxiv_1712_03600.not_isNiceGlobalPfaffianRepr_degFive`), and specializes to every
  homogeneous ternary quintic over any commutative ring `R`.
* **Main Theorem & Witnesses (`MainTheorem.lean`)**: Establishes
  `Papers.arxiv_1712_03600.admitsLinearPfaffianRepr_of_le_five`,
  `Papers.arxiv_1712_03600.exists_linearPfaffianRepr_det_sq_of_le_five`,
  `Papers.arxiv_1712_03600.exists_nice_linearPfaffianRepr_of_le_four`, and concrete
  representations for the Fermat quartic, Klein quartic, and the quintic
  `x₀⁵ + x₁⁵ + x₂⁵ + x₀²x₁²x₂` (smooth in characteristic `0` and characteristic `2`, e.g., over
  `ℚ` and `ZMod 2`) over arbitrary commutative rings.

## Source-to-Module Mapping

| Source item (`main.tex`) | Lean module | Main declarations |
|:--- |:--- |:--- |
| Problem `(*)` (Section 1) | `Defs.lean`, `MainTheorem.lean` | `Papers.arxiv_1712_03600.AdmitsLinearPfaffianRepr`, `Papers.arxiv_1712_03600.IsLinearPfaffianRepr.det_eq_sq`, `Papers.arxiv_1712_03600.exists_linearPfaffianRepr_det_sq_of_le_five` |
| Theorem 1.1 | `MainTheorem.lean` | `Papers.arxiv_1712_03600.admitsLinearPfaffianRepr_of_le_five`, `Papers.arxiv_1712_03600.exists_linearPfaffianRepr_det_sq_of_le_five` |
| Definition 2.1 | `Defs.lean` | `Matrix.pfaffian`, `Papers.arxiv_1712_03600.pfaffian_eq_of_laplace_rec` |
| Example 2.2, eqns. (1)–(2) | `LowDegree.lean` | `Papers.arxiv_1712_03600.degTwoMatrices`, `Papers.arxiv_1712_03600.pfaffian_ternaryPencil_degTwo`, `Papers.arxiv_1712_03600.degThreeMatrices`, `Papers.arxiv_1712_03600.pfaffian_ternaryPencil_degThree` |
| Definition 2.3 | `Defs.lean` | `Papers.arxiv_1712_03600.linearPencil`, `Papers.arxiv_1712_03600.IsLinearPfaffianRepr`, `Papers.arxiv_1712_03600.AdmitsLinearPfaffianRepr` |
| Remark 2.4 (`1 ≤ d ≤ 3`) | `LowDegree.lean` | `Papers.arxiv_1712_03600.admitsLinearPfaffianRepr_of_le_three`, `Papers.arxiv_1712_03600.exists_nice_linearPfaffianRepr_of_le_three` |
| Definition 3.1 | `Defs.lean`, `LowDegree.lean`, `DegreeFour.lean`, `DegreeFive.lean`, `MainTheorem.lean` | `Papers.arxiv_1712_03600.IsNiceGlobalPfaffianRepr`, `Papers.arxiv_1712_03600.IsNiceLinearPfaffianRepr`, `Papers.arxiv_1712_03600.exists_nice_linearPfaffianRepr_of_le_four`, `Papers.arxiv_1712_03600.not_isNiceGlobalPfaffianRepr_degFive` |
| Degree-4 matrix, eq. (3) | `DegreeFour.lean` | `Papers.arxiv_1712_03600.rawDegFourMatrices`, `Papers.arxiv_1712_03600.degFourMatrices`, `Papers.arxiv_1712_03600.pfaffian_ternaryPencil_degFour`, `Papers.arxiv_1712_03600.admitsLinearPfaffianRepr_of_deg_four` |
| Degree-5 matrices, eqns. (4)–(5) | `DegreeFive.lean` | `Papers.arxiv_1712_03600.degFiveMatrices`, `Papers.arxiv_1712_03600.pfaffian_ternaryPencil_degFive`, `Papers.arxiv_1712_03600.admitsLinearPfaffianRepr_of_deg_five` |
