# Characterizations of o-polynomials by the Walsh transform

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Characterizations of o-polynomials by the Walsh transform* by Claude
Carlet and Sihem Mesnager (`arXiv:1709.03765v1`), proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Characterizations of o-polynomials by the Walsh transform*
- **Author(s)**: Claude Carlet, Sihem Mesnager
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1709.03765 (`arXiv:1709.03765v1`); arXiv cs.IT (2017)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Content

All results are formalized in full generality over any finite field $F$ of characteristic $2$
with $|F| = 2^n$ (and instantiated on `GaloisField 2 n`) under standard Lean axioms, with zero
additional axioms or `sorry` placeholders:

- **Projective plane $PG(2, \mathbb{F}_{2^n})$, hyperovals, and Hirschfeld's criterion**
  ([`Papers/arxiv_1709_03765/Hyperoval.lean`](Papers/arxiv_1709_03765/Hyperoval.lean)): Models
  $PG(2, F)$ via `Projectivization F (Fin 3 → F)`, defines collinearity, $k$-arcs, ovals,
  hyperovals, the fundamental quadrangle, and $o$-polynomials (`IsOPolynomial`,
  `IsOPolynomialPoly`), proves the upper bound $k \le 2^n + 2$ for $k$-arcs
  (`arc_ncard_le_two_pow_add_two`), proves Hirschfeld's characterization
  (`hirschfeld_oPolynomial_iff`, Theorem 1.1), and proves the equivalence with every equation
  $F(x) + b x = a$ ($b \ne 0$) having $0$ or $2$ solutions
  (`oPolynomial_iff_forall_two_or_zero_solutions`).
- **Finite-field traces, Walsh transform, and moment identities**
  ([`Papers/arxiv_1709_03765/WalshTransform.lean`](Papers/arxiv_1709_03765/WalshTransform.lean)):
  Defines the relative and absolute trace maps (`relTrace`, `absTrace`) and connects them to
  `Algebra.trace (ZMod 2) F`, establishes additive character orthogonality
  (`sum_zmodTwoSign_trace_mul_eq_ite`), defines the vectorial Walsh transform $W_F(u, v)$
  (`walshTransform`), proves Parseval's identity (`sum_walshTransform_sq`), proves the $j$-th
  moment identity for solution counts of $F(x) + b x = a$ (`sum_linearEqSolCount_pow_eq` and
  specializations for $j = 1, 2, 3$), and proves the diagonal Parseval identity
  (`sum_units_sum_walshTransform_diag_sq`).
- **Main Walsh transform characterizations**
  ([`Papers/arxiv_1709_03765/Characterization.lean`](Papers/arxiv_1709_03765/Characterization.lean)):
  Proves the nonnegativity and equality criterion for the cubic polynomial
  $X(X - 2)^2 = X^3 - 4X^2 + 4X$, Theorem 3.1 (equation (1);
  `walshCharacterizationLHS_nonneg`, `walshCharacterizationLHS_eq_zero_iff_isOPolynomial`,
  `walshCharacterizationLHS_eq_zero_iff_isOPolynomialPoly`), Corollary 3.2 (equation (2);
  `sum_all_triple_walshTransform_eq`, `zeroSumTripleLHS_nonneg`,
  `zeroSumTripleLHS_eq_zero_iff_isOPolynomial`, `zeroSumTripleLHS_eq_zero_iff_isOPolynomialPoly`),
  and Remark 3.3 (`sum_walshTransform_diag_sq_eq_sum_diff_card`,
  `sum_walshTransform_diag_sq_eq_of_isOPolynomial`,
  `isOPolynomial_iff_walsh_second_and_third_moments`,
  `isOPolynomialPoly_iff_walsh_second_and_third_moments`), together with explicit evaluations for
  $F(X) = X^2$ and $F(X) = 0$ over `GaloisField 2 2`.

## Module Map

- [`Papers/arxiv_1709_03765/Hyperoval.lean`](Papers/arxiv_1709_03765/Hyperoval.lean): Projective
  plane $PG(2, F)$, arcs, hyperovals, Hirschfeld's criterion (Theorem 1.1), and $0$-or-$2$
  solution counts.
- [`Papers/arxiv_1709_03765/WalshTransform.lean`](Papers/arxiv_1709_03765/WalshTransform.lean):
  Finite-field trace, character orthogonality, Walsh transform, Parseval identities, and
  solution-count moments (Sections 2–3).
- [`Papers/arxiv_1709_03765/Characterization.lean`](Papers/arxiv_1709_03765/Characterization.lean):
  Theorem 3.1, Corollary 3.2, Remark 3.3, and concrete instantiations on $\mathbb{F}_4$.

## Formalization Notes

- **Corollary 3.2 (equation (2)) — absolute trace in the exponent**: In Section 3, Corollary 3.2
  and the preceding displayed identity write the character sum with
  $(-1)^{v_1 F(x_1) + v_2 F(x_2) + (v_1 + v_2) F(x_3)}$, omitting the absolute trace
  $\mathrm{tr}_n$ in the exponent (the LaTeX source also reuses the equation label of equation (1)
  on the display in Corollary 3.2, which compiles as equation (2)). Following the derivation from
  Theorem 3.1, the Lean formalization (`sum_all_triple_walshTransform_eq`, `zeroSumTripleLHS`,
  `zeroSumTripleLHS_nonneg`, `zeroSumTripleLHS_eq_zero_iff_isOPolynomial`, and
  `zeroSumTripleLHS_eq_zero_iff_isOPolynomialPoly`) restores the absolute trace via
  `Algebra.trace (ZMod 2) E (v₁ * F x₁ + v₂ * F x₂ + (v₁ + v₂) * F x₃)`.
- **Remark 3.3 — nonzero hypothesis $b \ne 0$ in the diagonal squared Walsh sum**: In Section 3,
  Remark 3.3 states $\sum_{v \in \mathbb{F}_{2^n}} W_F(bv, v)^2 = 2^{2n + 1}$ for an
  $o$-polynomial $F$ without explicitly restricting $b \in \mathbb{F}_{2^n}^\times$. When
  $b = 0$, any bijective map $F$ satisfies $W_F(0, 0) = 2^n$ and $W_F(0, v) = 0$ for $v \ne 0$,
  so $\sum_{v \in \mathbb{F}_{2^n}} W_F(0, v)^2 = 2^{2n}$ rather than $2^{2n + 1}$ (for example,
  for $F(x) = x^2$ on $\mathbb{F}_4$ with $n = 2$, the sum at $b = 0$ equals
  $16 = 2^4 \ne 32 = 2^5$). The formalization (`sum_walshTransform_diag_sq_eq_of_isOPolynomial`)
  includes the explicit hypothesis `hb : b ≠ 0`, matching the nonzero summation range
  $b \in \mathbb{F}_{2^n}^\times$ used immediately afterward in the moment characterization of
  Remark 3.3 (`isOPolynomial_iff_walsh_second_and_third_moments`).
- **Section 1, Theorem 1.1, Theorem 3.1, Corollary 3.2, and Remark 3.3 — unnormalized
  $o$-polynomial convention**: Section 1 introduces hyperovals containing the fundamental
  quadrangle $\{(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 1)\}$, corresponding to the normalization
  $G(0) = 0$ and $G(1) = 1$ (tracked separately by
  `fundamentalQuadrangle_subset_oPolynomialSet_iff`). Because Theorem 1.1 (Hirschfeld's
  permutation criterion), the Section 3 $0$-or-$2$ solutions criterion, Theorem 3.1, Corollary 3.2,
  and Remark 3.3 hold without requiring $G(0) = 0$ or $G(1) = 1$ (for example, $G(x) = x^2 + 1$
  over $\mathbb{F}_4$ satisfies every characterization while $G(0) = 1 \ne 0$ and
  $G(1) = 0 \ne 1$), the formalization defines `IsOPolynomial n G` as
  `Fintype.card F = 2 ^ n ∧ IsHyperoval n (oPolynomialSet G)`, ensuring that all equivalences in
  the paper hold as exact biconditionals.
