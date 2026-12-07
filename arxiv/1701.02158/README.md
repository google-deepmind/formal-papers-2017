# Combinatorial Applications of the Special Numbers and Polynomials

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Yilmaz Simsek, *"Combinatorial applications of the special numbers and polynomials"* (`arXiv:1701.02158v1`). All formal definitions, generating-function identities, analytic Taylor series expansions, three-dimensional triangular rook board enumerations, repaired binomial identities, and counterexamples to misprinted formulas are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Formalization Notes

All references below are to the compiled LaTeX source `main.tex` (`arXiv:1701.02158v1`, 2017-01-09). All Lean declarations below live in `namespace Papers.arxiv_1701_02158`. Each discrepancy below is backed by a compiling Lean counterexample to the literal printed text together with the proved amended identity.

### 1. Lemma 1 (Section 2, lines 343–350)

- **Printed statement**:
  $$\sum_{n=0}^{\infty}\sum_{k=0}^{\infty} A(n,k) = \sum_{n=0}^{\infty}\sum_{k=0}^{[n/2]} A(n, n-2k)$$
  without a joint summability hypothesis.
- **Note**: On the right-hand side, the argument pair $A(n, n - 2k)$ differs from Rainville's rearrangement index pair $A(n - 2k, k)$ (or $A(k, n - 2k)$ when the outer left-hand sum is $\sum_{n=0}^\infty \sum_{k=0}^\infty A(k, n)$), and an unconditional rearrangement requires joint summability of the double family $A$.
- **Counterexample (`Papers/arxiv_1701_02158/Rainville.lean`)**: `not_lemmaRainville_literal` exhibits the finitely supported sequence $A(n, k) = \mathbf{1}_{n = 0 \land k = 1}$, which is jointly summable on $\mathbb{N} \times \mathbb{N}$ with left-hand sum $1$ and literal right-hand sum $0$.
- **Amended formalization**: `tsum_rainville_rearrangement` (and `tsum_rainville_rearrangement_swap`) prove the corrected rearrangement under `Summable (Function.uncurry A)`, with formal power series Cauchy product versions `coeff_mul_of_odd_eq_zero`, `coeff_even_mul_of_odd_eq_zero`, and `coeff_odd_mul_of_both_odd_eq_zero`.

### 2. Theorem 2 (lines 309–341)

- **Printed statement**:
  $$S_{2k}^{2n}(-k) = (2k)!\, 2^{-2n} \sum_{l=0}^{n} \binom{n}{l} T(l, k)\, y_2(n - l, k; 1)$$
  with intermediate Cauchy product display (lines 321–329) mixing index $j$ in $T(j, k)$ with dummy variable $l$ and equating $2n$-th powers of $t$ without rescaling $t \mapsto t^2$ on the left.
- **Note**: From the functional equation $F_A(2t, -k, 2k; 1) = (2k)!\, F_T(t, k)\, F_{y_2}(t, k; 1)$ (`lambdaArraySeries_two_mul_neg_self`), both factors on the right have only even powers of $t$ (`T(l, k) t^{2l}/(2l)!` and `y_2(2(n-l), k; 1) t^{2(n-l)}/(2n-2l)!`). Extracting the coefficient of $t^{2n}/(2n)!$ yields $\binom{2n}{2l}$ and $y_2(2(n - l), k; 1)$ rather than $\binom{n}{l}$ and $y_2(n - l, k; 1)$.
- **Counterexample (`Papers/arxiv_1701_02158/Identities.lean`)**: `not_theorem2_literal` shows that at $n = 2, k = 1$, $S_2^4(-1; 1) = 1$, whereas the printed right-hand side equals $1/4$.
- **Amended formalization (`Papers/arxiv_1701_02158/Identities.lean`)**: `lambdaArrayPoly_two_mul_neg_self` proves the exact identity with $\binom{2n}{2l}$ and $y_2(2(n - l), k; 1)$, alongside `lambdaArrayPoly_two_mul_add_one_neg_self` ($S_{2k}^{2n+1}(-k; 1) = 0$).

### 3. Theorem 3 and preceding functional equation (lines 352–398)

- **Printed statement**:
  $$F_T(t, k) = \frac{k!}{(2k)!} \sum_{l=0}^{k} \frac{(2l)!}{l!} F_T\left(\frac{t}{2}, l\right) F_A\left(-\frac{t}{2}, \frac{l}{2}, k - l; 1\right),$$
  followed by an even-$n$ formula for $T(n, k)$ and an odd-$n$ vanishing assertion.
- **Note**: Both the intermediate functional equation and the resulting even/odd coefficient identities fail as printed. In particular, at $k = 1$, $F_T(t, 1) = \tfrac{1}{2}(e^t + e^{-t} - 2)$ has vanishing linear coefficient, while the printed functional equation right-hand side has $[t^1]$-coefficient $-1/4$ (and the derived Cauchy-product display at lines 361–363 also writes $(t)^n/n!$ instead of $(-t/2)^n/n!$).
- **Counterexamples**:
  - `not_theorem3_fe_literal` (`FunctionalEquations.lean`) refutes the functional equation at $k = 1$ via `[X^1]` (`0 ≠ -1/4`).
  - `not_theorem3_even_literal` (`Identities.lean`) refutes the even-$n$ identity at $n = 2, k = 1$ (`T(2, 1) = 1 ≠ 9`).
  - `not_theorem3_odd_literal` (`Identities.lean`) refutes the odd-$n$ vanishing assertion at $n = 1, k = 1$ (`1 ≠ 0`).
- **Amended companions (`FunctionalEquations.lean`, `Identities.lean`)**: Three valid identities connecting $F_T(t, k)$ to array polynomials, $y_1$, and $F_T(2t, k)$ are proved:
  1. `centralFactorialTSeries_eq_lambdaArraySeries` / `centralFactorialT_eq_lambdaArrayPoly`: $T(n, k) = S_{2k}^{2n}(-k; 1)$ (with odd vanishing `lambdaArrayPoly_two_mul_add_one_eq_zero`).
  2. `centralFactorialTSeries_eq_y1Series_mul_lambdaArraySeries` / `centralFactorialT_eq_sum_y1_lambdaArray`: $T(n, k) = (2k)!\, 2^{-2n} \sum_{l=0}^{2n} \binom{2n}{l} (-1)^l y_1(2n - l, 2k; 1)\, S_{2k}^l(0; 1)$.
  3. `centralFactorialTSeries_rescale_two` / `centralFactorialT_eq_sum_centralFactorialT`: $T(n, k) = \frac{2^{-2n}}{(2k)!} \sum_{l=0}^{k} \binom{k}{l} 4^{k-l} (2k+2l)!\, T(n, k + l)$.

### 4. Theorem 4 and preceding functional equation (lines 400–431)

- **Printed statement**:
  $$F_T(2t, k) = \frac{2^{2k}}{(2k)!} \sum_{j=0}^{k} \binom{k}{j} (-1)^{k-j} F_{E2}(t, -2j), \qquad T(n, k) = \frac{2^{2k - n}}{(2k)!} \sum_{j=0}^{k} \binom{k}{j} (-1)^{k-j} E_n^{*(-2j)}.$$
- **Note**: In the paper's notation Eq. (1.2) ($F_{E2}(t, k) = (2 / (e^t + e^{-t}))^{-k} = \cosh(t)^k$), expanding $(\cosh^2 t - 1)^k$ requires order $+2j$, i.e. $F_{E2}(t, 2j)$, rather than $-2j$; furthermore, equating $[t^{2n}/(2n)!]$ in $F_T(2t, k) = \sum_{n=0}^{\infty} 2^{2n} T(n, k) \frac{t^{2n}}{(2n)!}$ produces $2^{2n}$ and $E_{2n}^{*(-2j)}$ rather than $2^n$ and $E_n^{*(-2j)}$.
- **Counterexamples**:
  - `not_theorem4_fe_literal` (`FunctionalEquations.lean`) shows that at $k = 1$, `[X^2]` of $F_T(2X, 1)$ is $2$, whereas the printed RHS with $F_{E2}(X, -2j)$ has `[X^2]` equal to $-2$.
  - `not_theorem4_literal` (`Identities.lean`) shows that at $n = 1, k = 1$, $T(1, 1) = 1$, whereas the printed right-hand side vanishes ($0$, since $E_1^{*(-2j)} = 0$).
- **Amended formalization**: `centralFactorialTSeries_rescale_two_eq_sum_secondEulerNegSeries` (`FunctionalEquations.lean`) and `centralFactorialT_eq_sum_secondEulerNegNum` (`Identities.lean`) prove $T(n, k) = \frac{2^{2k - 2n}}{(2k)!} \sum_{j=0}^{k} \binom{k}{j} (-1)^{k - j} E_{2n}^{*(-2j)}$.

### 5. Theorem 5 (lines 433–471)

- **Printed statement**: Functional equation $F_{y_2}(t, k; -\lambda) = \frac{k!}{(2k)!} \sum_{j=0}^{k} (-1)^k F_S(t, j; \lambda) F_S(-t, k - j; \lambda^{-1})$ (lines 435–436), followed in lines 440–471 by $y_2(n, k; \lambda)$ instead of $y_2(n, k; -\lambda)$.
- **Note**: The left-hand side of lines 440, 448, and 462 drops the minus sign on $-\lambda$ from the functional equation on line 435.
- **Counterexample (`Papers/arxiv_1701_02158/Y2Identities.lean`)**: `not_theorem5_literal` evaluates $n = 1, k = 1, \lambda = 2$, where $y_2(1, 1; 2) = 3/4$ while the printed right-hand side equals $-3/4$.
- **Amended formalization (`Papers/arxiv_1701_02158/Y2Identities.lean`)**: `y2Series_neg_eq_sum_lambdaStirlingSecondSeries` and `y2Num_neg_eq_sum_lambdaStirlingSecond` prove the identity for $y_2(n, k; -\lambda)$.

### 6. Theorem 6 and proof functional equation (lines 473–510)

- **Printed statement**:
  $$y_2(n, k; \lambda) = \frac{2^n \lambda^{-k}}{(2k)!} \sum_{j=0}^{k} \binom{k}{j} E_n^{(-k)}\!\left(\frac{k}{2}; \lambda^2\right)$$
  derived from $F_{y_2}(t, k; \lambda) = \frac{\lambda^{-k}}{(2k)!} \sum_{j=0}^{k} \binom{k}{j} F_{P1}\!\left(2t, \frac{k}{2}; j, \lambda^2\right)$ (lines 491–496).
- **Note**: The factor $\frac{2^k}{(2k)!}$ combines with $\lambda^{-j} F_{P1}(2t, -j/2; -j, \lambda^2)$ (note negative order $-j$, exponent $-j/2$ in the $t$-shift, $\lambda^{-j}$ inside the sum, and prefactor $2^{n + k} / (2k)!$), whereas the theorem displays constant $\lambda^{-k}$, $2^n$, order $-k$, and shift $+k/2$, and the proof's functional equation uses positive order $+j$, shift $+k/2$, and prefactor $\lambda^{-k} / (2k)!$.
- **Counterexamples (`Papers/arxiv_1701_02158/Y2Identities.lean`)**:
  - `not_theorem6_fe_literal` evaluates the constant term (`[X^0]`) at $k = 1, \lambda = 2$, where $F_{y_2}(0, 1; 2) = 9/4$ while the printed proof functional equation RHS equals $7/20$.
  - `not_theorem6_literal` checks $n = 0, k = 1, \lambda = 2$, giving $y_2(0, 1; 2) = 9/4$ while the printed theorem right-hand side evaluates to $5/4$.
- **Amended formalization (`Papers/arxiv_1701_02158/Y2Identities.lean`)**: Both the direct negative-order formula `y2Series_eq_apostolEulerNegGenSeries` / `y2Num_eq_apostolEulerNegPoly` ($y_2(n, k; \lambda) = \frac{2^{2k}\lambda^{-k}}{(2k)!} E_n^{(-2k)}(-k; \lambda)$) and the repaired binomial $\lambda^2$-expansion `y2Series_eq_sum_apostolEulerNegGenSeries_sq` / `y2Num_eq_sum_apostolEulerNegPoly_sq` ($y_2(n, k; \lambda) = \frac{2^{n+k}}{(2k)!} \sum_{j=0}^{k} \binom{k}{j} \lambda^{-j} E_n^{(-j)}(-j/2; \lambda^2)$) are proved.

## Source & Attribution

- **Title**: Combinatorial applications of the special numbers and polynomials
- **Author**: Yilmaz Simsek (Department of Mathematics, Faculty of Science, University of Akdeniz, Antalya, Turkey)
- **Copyright**: Copyright © 2017 Yilmaz Simsek (retained under the source license)
- **Source**: <https://arxiv.org/abs/1701.02158> (`arXiv:1701.02158v1`, 2017-01-09; published in *Filomat* 32 (2018), no. 20, 6869–6877, DOI `10.2298/FIL1820869S`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0), <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Provided without warranties of any kind (see Section 5 of the CC BY 4.0 legal code at <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: This package (`Papers/arxiv_1701_02158/*.lean` and `README.md`) is an AI-generated Lean 4 formalization adapted from the source preprint, translating and formalizing its mathematical definitions, statements, and proofs in Lean 4 and documenting literal source discrepancies. No endorsement by or affiliation with the original author or copyright holder is implied.

## Scope

- **Covered source text**: Compiled LaTeX body in `main.tex` (lines 57–608, `\begin{document}` through `\end{document}`), corresponding to `arXiv:1701.02158v1` (zero figures).
- **Axioms used**: Standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`), with no external axiom extensions or open-conjecture hypotheses.
- **Discrepancies documented in `## Formalization Notes`**: Literal misprints in Lemma 1 and Theorems 2–6 (including the functional equations preceding Theorems 3, 4, and 6) of `arXiv:1701.02158v1` are each shown not to hold as stated via counterexample and paired with the exact amended identity derived from the generating functions (plus three valid generating-function companions for Theorem 3). In Section 1 (line 163), the display for $S_2(n, v; \lambda)$ writes $S_2(n, v)$ on the left while retaining $\lambda^j$ on the right; the formalization keeps the explicit `; \lambda` argument in `lambdaStirlingSecond`. See `## Formalization Notes`.

## Section-to-Module Mapping

All declarations in `Papers/arxiv_1701_02158/*.lean` live strictly inside `namespace Papers.arxiv_1701_02158`.

| Source section / result | Lean module | Key declarations |
|:--- |:--- |:--- |
| Section 2, Lemma 1: Rainville double-series rearrangement & even-support Cauchy products | [`Papers/arxiv_1701_02158/Rainville.lean`](Papers/arxiv_1701_02158/Rainville.lean) | `rainvilleEquiv`, `hasSum_rainville_rearrangement`, `tsum_rainville_rearrangement`, `tsum_rainville_rearrangement_swap`, `tsum_rainville_geometric_example`, `not_lemmaRainville_literal`, `coeff_mul_of_odd_eq_zero`, `coeff_even_mul_of_odd_eq_zero`, `coeff_odd_mul_of_both_odd_eq_zero` |
| Section 1, Eqs. (1.1)–(1.6), (1.9): Formal generating series | [`Papers/arxiv_1701_02158/GeneratingSeries.lean`](Papers/arxiv_1701_02158/GeneratingSeries.lean) | `isUnit_C_mul_exp_add_one`, `apostolEulerGenSeries`, `apostolEulerNegGenSeries`, `secondEulerNegSeries`, `secondEulerSeries`, `lambdaStirlingSecondSeries`, `lambdaArraySeries`, `centralFactorialTSeries`, `y1Series`, `y2Series` |
| Section 1, Eqs. (1.1)–(1.6), (1.9): Special numbers and polynomials, bridged to `Mathlib` & `PaperLib` carriers | [`Papers/arxiv_1701_02158/SpecialNumbers.lean`](Papers/arxiv_1701_02158/SpecialNumbers.lean) | `apostolEulerPoly`, `apostolEulerNum`, `simsekEulerNum`, `apostolEulerPoly_one_one_eq_aeval_euler`, `simsekEulerNum_eq_euler_eval_zero`, `apostolEulerNegPoly`, `secondEulerNegNum`, `lambdaStirlingSecond`, `lambdaStirlingSecond_one`, `card_finpartition_eq_lambdaStirlingSecond`, `lambdaArrayPoly`, `centralFactorialT`, `y1Num`, `stirlingSecond_eq_y1Num`, `y2Num` |
| Section 1, Eqs. (1.7)–(1.8): Combinatorial sum $B(n, k)$, Spivey values, Boyadzhiev–Spivey formula | [`Papers/arxiv_1701_02158/CombinatorialSum.lean`](Papers/arxiv_1701_02158/CombinatorialSum.lean) | `combinatorialSumB`, `combinatorialSumB_eq_factorial_mul_y1Num`, `combinatorialSumB_zero`, `combinatorialSumB_one`, `combinatorialSumB_two`, `combinatorialSumB_two_rat`, `combinatorialSumB_eq_sum_stirlingSecond` |
| Section 1, Eqs. (1.1)–(1.7), (1.9): Analytic series, real iterated derivative for $B(n,k)$, zero-avoidance disk, convergent Taylor series | [`Papers/arxiv_1701_02158/AnalyticSeries.lean`](Papers/arxiv_1701_02158/AnalyticSeries.lean) | `iteratedDeriv_exp_add_one_pow_zero`, `cexp_mul_add_one_ne_zero_of_norm_lt`, `hasSum_apostolEulerPoly`, `hasSum_apostolEulerPoly_one`, `hasSum_apostolEulerPoly_zero`, `hasSum_secondEulerNegNum`, `hasSum_lambdaStirlingSecond`, `hasSum_lambdaArrayPoly`, `hasSum_centralFactorialT`, `hasSum_y1Num`, `hasSum_y2Num` |
| Section 1, Remark 1: 3D triangular non-attacking rook placements and $T(m+1, m+1-k)$ | [`Papers/arxiv_1701_02158/RookBoard.lean`](Papers/arxiv_1701_02158/RookBoard.lean) | `triBoard3D`, `IsNonAttackingRook3D`, `rook3DPlacements`, `card_rook3DPlacements_eq_centralFactorialT`, `card_rook3DPlacements_two_witness` |
| Section 2 (lines 275–408): Functional equations for Theorems 1–4, Theorem 3 companions, and literal FE counterexamples | [`Papers/arxiv_1701_02158/FunctionalEquations.lean`](Papers/arxiv_1701_02158/FunctionalEquations.lean) | `y1Series_neg_sq`, `lambdaArraySeries_two_mul_neg_self`, `not_theorem3_fe_literal`, `centralFactorialTSeries_eq_lambdaArraySeries`, `centralFactorialTSeries_eq_y1Series_mul_lambdaArraySeries`, `centralFactorialTSeries_rescale_two`, `centralFactorialTSeries_rescale_two_eq_sum_secondEulerNegSeries`, `not_theorem4_fe_literal` |
| Section 2, Theorems 1–4: Binomial/factorial identities, Theorem 3 companions, and literal counterexamples | [`Papers/arxiv_1701_02158/Identities.lean`](Papers/arxiv_1701_02158/Identities.lean) | `y1Num_neg_sq`, `lambdaArrayPoly_two_mul_neg_self`, `not_theorem2_literal`, `centralFactorialT_eq_lambdaArrayPoly`, `centralFactorialT_eq_sum_y1_lambdaArray`, `centralFactorialT_eq_sum_centralFactorialT`, `not_theorem3_even_literal`, `not_theorem3_odd_literal`, `centralFactorialT_eq_sum_secondEulerNegNum`, `not_theorem4_literal` |
| Section 2, Theorems 5–6: Functional equations, identities, and literal counterexamples for $y_2(n, k; \lambda)$ | [`Papers/arxiv_1701_02158/Y2Identities.lean`](Papers/arxiv_1701_02158/Y2Identities.lean) | `y2Series_neg_eq_sum_lambdaStirlingSecondSeries`, `y2Num_neg_eq_sum_lambdaStirlingSecond`, `not_theorem5_literal`, `y2Series_eq_apostolEulerNegGenSeries`, `y2Num_eq_apostolEulerNegPoly`, `y2Series_eq_sum_apostolEulerNegGenSeries_sq`, `y2Num_eq_sum_apostolEulerNegPoly_sq`, `not_theorem6_fe_literal`, `not_theorem6_literal` |
