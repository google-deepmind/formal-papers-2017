# Formalization of *Approximation and bounds for the Wallis ratio*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Xu You, *"Approximation and bounds for the Wallis ratio"* (`arXiv:1712.02107v1`).

## Formalization Notes

All items below concern prose and intermediate proof steps in Section 3 of `main.tex` (Xu You, *"Approximation and bounds for the Wallis ratio"*, `arXiv:1712.02107v1`, submitted 2017-12-06). None of these discrepancies affects the main asymptotic or double-inequality statements (Theorems 1 and 2); restricting the Section 3 convexity/concavity argument from $(0, \infty)$ to $[1, \infty)$ and reversing the two intermediate monotonicity directions completes the proof.

---

### 1. Negative coefficients in $B(x)$ and failure of strict convexity of $G(x)$ on $(0, \infty)$

- **Source location**: `main.tex` (`arXiv:1712.02107v1`), Section 3, lines 191–194 and 202–204.
- **Note**: Line 202 states that the degree-22 numerator polynomial $B(x)$ in $G''(x)$ has all positive coefficients, and line 204 concludes that $G(x)$ is strictly convex on $(0, \infty)$. In fact, $B(x)$ (`polyBList` in `PolyIdentities.lean`, verified by `baseSecondDeriv_sub_cf3SecondDeriv_eq`) has strictly negative coefficients in degrees $4, 5, 6$, and $7$, and takes strictly negative values on part of $(1 / 6, 1) \subset (0, \infty)$—where $g$, $G$, and all logarithmic/rational terms in $G''(x)$ are smooth and nonsingular.
  (Minor typographical slips also appear on line 202: `"22th degree"` and writing `$n^{18}$` in the leading term of $A(x)$.)
- **Lean counterexamples** (on the genuine numerator `polyB` and second derivative `deriv (deriv diffG)`):
  - `Papers.arxiv_1712_02107.polyB_coeff_four_neg`: `polyBList.getD 4 0 < 0`.
  - `Papers.arxiv_1712_02107.polyB_one_fifth_neg`: `polyB (1 / 5 : ℝ) < 0`.
  - `Papers.arxiv_1712_02107.diffG_secondDeriv_one_fifth_neg`: `deriv (deriv diffG) (1 / 5 : ℝ) < 0` (at $1 / 5 \in (1 / 6, \infty)$).
- **Formalized statement**: Shifting to $y = x - 1$ makes every coefficient of $B(y + 1)$ strictly positive, giving $0 < B(x)$ (`polyB_pos_of_one_le`), $0 < G''(x)$ (`diffG_secondDeriv_pos_of_one_le`), and strict convexity of $G(x)$ on $[1, \infty)$ (`strictConvexOn_diffG_Ici_one`), matching the $x > 1$ domain introduced on line 185.

---

### 2. Sign of $G(x)$ on $(0, \infty)$

- **Source location**: `main.tex` (`arXiv:1712.02107v1`), Section 3, lines 204–205.
- **Note**: Line 205 asserts that $F(x) < 0$ and $G(x) > 0$ hold on all of $(0, \infty)$. On $(1 / 6, 1) \subset (0, \infty)$, however, $G(x)$ attains strictly negative values within its smooth domain.
- **Lean counterexample**:
  - `Papers.arxiv_1712_02107.diffG_seventeen_hundredths_neg`: `diffG (17 / 100 : ℝ) < 0` (with $17 / 100 > 1 / 6$).
- **Formalized statement**: Combining `strictConcaveOn_diffF_Ici_one` and `strictConvexOn_diffG_Ici_one` with $\lim_{x \to \infty} F(x) = \lim_{x \to \infty} G(x) = 0$ (`tendsto_diffF_atTop`, `tendsto_diffG_atTop`) yields `diffF_neg_of_one_le` ($F(x) < 0$) and `diffG_pos_of_one_le` ($0 < G(x)$) for all $x \ge 1$.

---

### 3. Monotonicity directions of $f(n)$ and $g(n)$

- **Source location**: `main.tex` (`arXiv:1712.02107v1`), Section 3, lines 205–207.
- **Note**: Having defined $F(n) = f(n + 1) - f(n)$ and $G(n) = g(n + 1) - g(n)$ (line 185) and established $F(n) < 0$ and $G(n) > 0$ for integers $n \ge 1$, lines 205–206 state that "$f(n)$ is strictly increasing and $g(n)$ is strictly decreasing while they both converge to $0$." In fact, $f(n + 1) - f(n) = F(n) < 0$ means $f(n)$ is strictly **decreasing** (`f(n + 1) < f(n)`), and $g(n + 1) - g(n) = G(n) > 0$ means $g(n)$ is strictly **increasing** (`g(n) < g(n + 1)`). (Moreover, strict convergence from above/below to $0$ requires decreasing/increasing signs matching the intended $f(n) > 0$ and $g(n) < 0$.)
- **Lean verification of the corrected directions**:
  - `Papers.arxiv_1712_02107.u2_succ_lt_u2` and `Papers.arxiv_1712_02107.strictAnti_u2_of_one_le`: $u_2(n) = f(n)$ is strictly decreasing on $\{n \in \mathbb{N} \mid 1 \le n\}$.
  - `Papers.arxiv_1712_02107.u3_lt_u3_succ` and `Papers.arxiv_1712_02107.strictMono_u3_of_one_le`: $u_3(n) = g(n)$ is strictly increasing on $\{n \in \mathbb{N} \mid 1 \le n\}$.
- **Amended conclusion**: Together with `tendsto_u2_zero` and `tendsto_u3_zero`, the corrected monotonicities directly imply `u2_pos_of_one_le` ($0 < u_2(n)$), `fCont_pos_of_one_le`, `u3_neg_of_one_le` ($u_3(n) < 0$), and `gCont_neg_of_one_le` for all $n \ge 1$, proving `theorem_2`, `theorem_2_explicit`, and `wallisRatio_bounds_of_one_le`.

## Source & Attribution

- **Title**: *Approximation and bounds for the Wallis ratio*
- **Author(s)**: Xu You
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1712.02107 (`arXiv:1712.02107v1`, submitted 2017-12-06); arXiv math.CA (2017)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalizable mathematical results across Sections 1–4 of `arXiv:1712.02107v1` are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s or external axioms (omitting only the rounded decimal entries of Table 1 in Section 4, whose exact relative-error rates and asymptotic dominance are proved):

- **Section 1 & Background Bounds**: Exact representations of the Wallis ratio $W(n) = \frac{(2n-1)!!}{(2n)!!}$ in terms of double factorials, central binomial coefficients, and the Euler gamma function (`wallisRatio_eq_factorial_ratio`, `wallisRatio_eq_gamma_ratio`), together with proofs of the cited Chen–Qi double inequality (`chen_qi_ineq`, $n \ge 1$) and best-possible constants (`chen_qi_lower_sharp`, `chen_qi_upper_sharp`), the Guo–Xu–Qi double inequality (`guo_xu_qi_ineq`, $n \ge 2$) and best-possible constants (`guo_xu_qi_lower_sharp`, `guo_xu_qi_upper_sharp`), the background asymptotic equivalences, and Mortici's convergence-acceleration lemma in finite (`mortici_tendsto`), extended-real (`mortici_tendsto_ereal`), and asymptotic (`mortici_isBigO_of_diff`) forms.
- **Section 2 & Theorem 1 (Multiple-Correction Asymptotics)**: All four correction steps (`u0` through `u3`), explicit 10th-order expansion of $u_0(n) - u_0(n + 1)$, uniqueness of the optimal continued-fraction parameters $(a_1, b_1, a_2, b_2, a_3, b_3)$ (`u1Param_fastest_iff`, `u2Param_fastest_iff`, `u3Param_fastest_iff`), leading convergence rates ($n^{-3}, n^{-5}, n^{-7}, n^{-9}$), and Theorem 1 (`theorem_1`, with sharp $O(n^{-9})$ relative error).
- **Section 3 & Theorem 2 (Convexity Analysis and Two-Sided Bounds)**: Exact rational second-derivative formulas for $F''(x)$ and $G''(x)$, strict concavity of $F$ and strict convexity of $G$ on $[1, \infty)$, strict negativity of $F$ and strict positivity of $G$ on $[1, \infty)$, repaired strict monotonicity of $f(n)$ and $g(n)$ for $n \ge 1$ (see `## Formalization Notes` above), and Theorem 2 (`theorem_2`, `theorem_2_explicit`, and the $n \ge 1$ generalization `wallisRatio_bounds_of_one_le`).
- **Section 4 (Comparison Asymptotics)**: Exact leading relative-error limits and asymptotic orders for $\alpha(n)$ ($O(n^{-2})$), $\gamma(n)$ ($O(n^{-3})$), $\beta(n)$ ($O(n^{-6})$), and $\sigma(n)$ ($O(n^{-9})$), plus asymptotic dominance (`=o`) of $\sigma(n)$ over $\alpha(n)$, $\gamma(n)$, and $\beta(n)$ (formalizing the theoretical superiority demonstrated numerically in Table 1).

All paper-specific declarations live inside `namespace Papers.arxiv_1712_02107`.

## Modules

| File | Summary | Source correspondence |
|:--- |:--- |:--- |
| [`Papers/arxiv_1712_02107/Defs.lean`](Papers/arxiv_1712_02107/Defs.lean) | $W(n)$, Gamma/factorial bridges, constants `cfA1`–`cfB3`, approximations, remainders `u0`–`u3`, interpolants `fCont`, `gCont`, `diffF`, `diffG` | Sections 1–4 |
| [`Papers/arxiv_1712_02107/MorticiLemma.lean`](Papers/arxiv_1712_02107/MorticiLemma.lean) | Real, `EReal`, and `=O` versions of Mortici's acceleration lemma | Section 1, Lemma 1 |
| [`Papers/arxiv_1712_02107/PolyIdentities.lean`](Papers/arxiv_1712_02107/PolyIdentities.lean) | `List Int` polynomial algebra, rational derivative formulas, sign certificates for `polyA`/`polyB`, `polyB` counterexamples | Section 3 |
| [`Papers/arxiv_1712_02107/Section1And4.lean`](Papers/arxiv_1712_02107/Section1And4.lean) | `chen_qi_ineq`, `guo_xu_qi_ineq`, sharpness theorems, equivalences, `alphaApprox` & `betaApprox` relative errors | Sections 1 & 4 |
| [`Papers/arxiv_1712_02107/Asymptotics.lean`](Papers/arxiv_1712_02107/Asymptotics.lean) | Steps 1–4 expansions, parameter characterizations, `theorem_1`, $O(n^{-9})$ relative error | Section 2 & Theorem 1 |
| [`Papers/arxiv_1712_02107/ConvexityAnalysis.lean`](Papers/arxiv_1712_02107/ConvexityAnalysis.lean) | Derivatives of `diffF`/`diffG`, strict concavity/convexity on $[1, \infty)$, monotonicity of `u2`/`u3`, Section 3 counterexamples | Section 3 |
| [`Papers/arxiv_1712_02107/Inequalities.lean`](Papers/arxiv_1712_02107/Inequalities.lean) | Sign of `u2`/`u3`, `theorem_2`, `theorem_2_explicit`, `gammaApprox`/`sigmaApprox` relative errors, `=o` dominance | Section 3, Theorem 2 & Section 4 |
