# More on the Annihilator-Ideal Graph of a Commutative Ring (`arXiv:1707.04697v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **M. J. Nikmehr** and **S. M. Hosseini**, *More on the Annihilator-Ideal Graph of a Commutative Ring* (`arXiv:1707.04697v1`).

## Formalization Notes

The notes below record statement discrepancies identified in the compiled LaTeX source of M. J. Nikmehr and S. M. Hosseini, *More on the Annihilator-Ideal Graph of a Commutative Ring* (`arXiv:1707.04697v1`), together with the corresponding genuine-carrier counterexamples and amended statements proved in `namespace Papers.arxiv_1707_04697` under standard Lean axioms.

### 1. Reduced Girth-Four Characterization (Theorem 17)

- **Compiled statement**: For a reduced commutative ring $R$ (that is not an integral domain), condition `(4)` of Theorem 17 states $\lvert\mathrm{Min}(R)\rvert = 2$ as equivalent to $\mathrm{gr}(A_I(R)) = 4$ and to $A_I(R)$ (respectively $\mathbb{AG}(R)$) being isomorphic to $K_{m, n}$ with $m, n \geq 2$.
- **Observation**: When $R \cong F \times D$ for a field $F$ and an integral domain $D$ (addressed immediately afterward in Theorem 19), $R$ is reduced with $\lvert\mathrm{Min}(R)\rvert = 2$, yet $A_I(R) = \mathbb{AG}(R)$ is a star graph ($K_{1, 1}$ when $D$ is a field, or $K_{1, \infty}$ when $D$ is a non-field integral domain) and therefore has infinite girth rather than girth $4$.
- **Lean counterexample & repair** (`Papers/arxiv_1707_04697/ReducedGirth.lean`):
  - Counterexample: `star_condition4_counterexample` proves that $R = \mathbb{Q} \times \mathbb{Q}$ is reduced and not an integral domain with $\lvert\mathrm{Min}(R)\rvert = 2$, while $\mathrm{gr}(A_I(R)) = \infty \neq 4$.
  - Amended theorem: `annihilatorIdealGraph_egirth_eq_four_tfae_of_isReduced` pairs $\lvert\mathrm{Min}(R)\rvert = 2$ with `¬ IsStarGraph (annihilatingIdealGraph R)` in condition `(4)`.

### 2. Reduced Infinite-Girth Characterization (Theorem 19)

- **Compiled statement**: For a reduced commutative ring $R$, conditions `(4)` and `(6)` of Theorem 19 write $A_I(R) \cong K_{1, n}$ and $\mathbb{AG}(R) \cong K_{1, n}$ for some positive integer $n \geq 1$, as equivalent to $\mathrm{gr}(A_I(R)) = \infty$ and $R \cong F \times D$ ($F$ a field, $D$ an integral domain).
- **Observation**: When $D$ is an integral domain that is not a field, $D$ has infinitely many nonzero ideals, so $A_I(R) = \mathbb{AG}(R) \cong K_{1, \infty}$ is an infinite star rather than a finite star $K_{1, n}$ ($n \in \mathbb{N}$). Conversely, no reduced ring realizes a finite star $K_{1, n}$ with $2 \leq n < \infty$.
- **Lean counterexample & repair** (`Papers/arxiv_1707_04697/ReducedInfiniteGirth.lean`):
  - Counterexample: `st123_finite_star_counterexample` proves that $R = \mathbb{Q} \times \mathbb{Z}$ is reduced with $\mathrm{gr}(A_I(R)) = \infty$ and $A_I(R) = \mathbb{AG}(R) \cong K_{1, \infty}$, so `AnnihilatingIdealVertex (ℚ × ℤ)` is infinite and cannot be isomorphic to any finite star $K_{1, n}$.
  - Amended theorems: `annihilatorIdealGraph_egirth_eq_top_tfae_of_isReduced` states conditions `(4)` and `(6)` with `IsStarGraph` (allowing arbitrary index cardinality), and `annihilatorIdealGraph_isStarTwoOrInf_of_isStarGraph` establishes the sharp dichotomy $K_{1, 1} \lor K_{1, \infty}$.

### 3. Converse of the Nilpotent-Clique Lemma (Lemma 23 & Theorem 25)

- **Compiled statement**: Lemma 23 states that if $R$ is a non-reduced ring with $(\mathrm{Nil}(R))^2 = (0)$, then the induced subgraph of $\mathbb{AG}(R)$ on nonzero nilpotent ideals is complete, and adds: *"Moreover, if $R$ is not a principal ideal ring, then the converse is also true."*
- **Observation**: In the proof of the converse of Lemma 23, for $x \in \mathrm{Nil}(R)^*$ of minimal nilpotency index $n \geq 3$, the elements $x$ and $x^{n-1} + x$ are distinct, but $x^{n-1} + x = x(1 + x^{n-2})$ is an associate of $x$ because $1 + x^{n-2}$ is a unit; consequently $Rx = R(x^{n-1} + x)$ is a single vertex rather than two distinct vertices of $\mathbb{AG}(R)$. Taking a direct product of a non-PIR domain with a local special PIR of nilpotency index $3$ produces a non-PIR ring whose nonzero nilpotent ideals still form a clique in $\mathbb{AG}(R)$ while $(\mathrm{Nil}(R))^2 \neq (0)$.
- **Lean counterexample & repair** (`Papers/arxiv_1707_04697/NonReducedNilpotent.lean`):
  - Forward direction: `annihilatingIdealGraph_induce_nilpotent_eq_top_of_nilradical_sq_eq_bot`.
  - Counterexample: `lemma_non1_converse_counterexample` proves that $R = \mathbb{Z}[T] \times \mathbb{Z}/8\mathbb{Z}$ is non-reduced and not a principal ideal ring with $(\mathrm{Nil}(R))^2 \neq (0)$, while its only nonzero nilpotent ideals are $(0) \times (2)$ and $(0) \times (4)$, whose product is $(0)$.
  - Repaired converse & downstream theorem: `nilradical_sq_eq_bot_iff_induce_nilpotent_eq_top_of_eq` proves the converse when $A_I(R) = \mathbb{AG}(R)$, and `annihilatorIdealGraph_ne_and_egirth_eq_three_of_not_isPIR` proves Theorem 25 in full generality without any added hypothesis via `nilradical_principal_of_induce_nilpotent_eq_top_of_sq_ne_bot`.

### 4. Remark on Non-Reduced Principal Ideal Rings (Remark 24)

- **Compiled statement**: Remark 24 (immediately following Lemma 23) states that if $R$ is a non-reduced principal ideal ring, then $(\mathrm{Nil}(R))^n = (0)$ for some positive integer $n$, that $\mathrm{Nil}(R), \ldots, \mathrm{Nil}(R)^{n-1}$ are the only nonzero nilpotent ideals of $R$, and that if $n = 2$ or $3$, the induced subgraph of $\mathbb{AG}(R)$ on nonzero nilpotent ideals is complete.
- **Observation**: While $(\mathrm{Nil}(R))^n = (0)$ holds for every non-reduced commutative principal ideal ring, a general commutative principal ideal ring can be a direct product of local principal ideal rings (Zariski–Samuel, Ch. IV, §15), in which mixed product ideals yield additional nilpotent ideals whose pairwise products need not vanish when $n = 3$. Both properties hold when $R$ is a local (special) principal ideal ring.
- **Lean counterexample & repair** (`Papers/arxiv_1707_04697/NonReducedNilpotent.lean`):
  - General PIR nilpotency: `exists_nilradical_pow_eq_bot_of_isPrincipalIdealRing`.
  - Counterexample: `pir_remark_decomposable_counterexample` proves that $R = \mathbb{Z}/8\mathbb{Z} \times \mathbb{Z}/8\mathbb{Z}$ is a non-reduced principal ideal ring with $(\mathrm{Nil}(R))^2 \neq (0)$ and $(\mathrm{Nil}(R))^3 = (0)$, yet $(2) \times (0)$ is a nonzero nilpotent ideal distinct from $\mathrm{Nil}(R)$ and $\mathrm{Nil}(R)^2$, and the induced subgraph on nonzero nilpotent ideals is not complete (since $((2) \times (0)) \cdot ((2) \times (4)) = (4) \times (0) \neq (0)$).
  - Repaired local-PIR theorems: `nilpotent_ideal_eq_nilradical_pow_of_isLocalRing_of_isPIR` and `annihilatingIdealGraph_induce_nilpotent_eq_top_of_isLocalRing_of_isPIR`.

### 5. Non-Reduced Infinite-Girth Characterization (Theorem 32)

- **Compiled statement**: For a non-reduced commutative ring $R$ with $\lvert\mathbb{A}(R)^*\rvert \geq 2$, condition `(6)` of Theorem 32 states that either $\mathbb{AG}(R) \cong K_{1, 1}$ or $\mathbb{AG}(R) \cong K_{1, \infty}$, as equivalent to $A_I(R)$ being a star graph ($\mathrm{gr}(A_I(R)) = \infty$).
- **Observation**: In the proof of `(6) ⇒ (1)` of Theorem 32, the text invokes part 2 of Theorem 29 to conclude $A_I(R) = \mathbb{AG}(R)$ from $\mathbb{AG}(R) \ncong K_{1, n}$ ($1 < n < \infty$). However, part 2 of Theorem 29 states that when $A_I(R) \neq \mathbb{AG}(R)$ and $\mathbb{AG}(R)$ is a star graph, $A_I(R)$ is *complete* (which can be $K_\infty$ on an infinite vertex set when $Z(R) = \mathrm{Nil}(R)$). Over an infinite field $F$ of characteristic $2$, $R = F[\varepsilon_1, \varepsilon_2]/(\varepsilon_1^2, \varepsilon_2^2)$ is local and non-reduced with every proper ideal nilpotent ($Z(R) = \mathrm{Nil}(R)$), $\mathbb{AG}(R) \cong K_{1, \infty}$ (with center $(\varepsilon_1 \varepsilon_2)$), and $A_I(R) = K_\infty$ of girth $3$.
- **Lean counterexample & repair** (`Papers/arxiv_1707_04697/NonReducedInfiniteExamples.lean`, `Papers/arxiv_1707_04697/NonReducedInfiniteGirth.lean`):
  - Counterexample: `infinity_condition6_counterexample` constructs `InfinityConditionSixCounterexampleRing = DualNumber (DualNumber (FractionRing (Polynomial (ZMod 2))))` and proves that it is non-reduced with $\lvert\mathbb{A}(R)^*\rvert \geq 2$ and $\mathbb{AG}(R) \cong K_{1, \infty}$, while $A_I(R) = \top$ has girth $3$ and is not a star graph.
  - Amended theorem: `annihilatorIdealGraph_egirth_eq_top_tfae_of_not_isReduced` states condition `(6)` as `IsStarTwoGraph (annihilatingIdealGraph R) ∨ (IsStarInfGraph (annihilatingIdealGraph R) ∧ (nilradical R : Set R) ≠ zeroDivisors R)`.

### 6. Star-Center Minimality and Square-Zero Remark (Remark 31)

- **Compiled statement**: Remark 31 asserts that if $\mathbb{AG}(R)$ is a star graph and $I$ is the center of $\mathbb{AG}(R)$, then $I$ is a minimal ideal of $R$ and, if $R$ is non-reduced, $I^2 = (0)$ (adding parenthetically that a non-reduced ring with star $\mathbb{AG}(R)$ is indecomposable).
- **Observation**: When $\mathbb{AG}(R) \cong K_{1, 1}$ ($\lvert\mathbb{A}(R)^*\rvert = 2$), both vertices of $K_{1, 1}$ are graph-theoretic centers (`SimpleGraph.starGraph I`). For $R = \mathbb{Z}/8\mathbb{Z}$, the two vertices are $(2)$ and $(4)$ with $(2) \cdot (4) = (0)$; taking $I = (2)$ gives a graph-theoretic center of $\mathbb{AG}(\mathbb{Z}/8\mathbb{Z})$ that is neither minimal ($(4) \subsetneq (2)$) nor square-zero ($I^2 = (4) \neq (0)$), whereas the other center $(4)$ satisfies both properties. Whenever $\lvert\mathbb{A}(R)^*\rvert \neq 2$ (both $\lvert\mathbb{A}(R)^*\rvert = 1$ and $\lvert\mathbb{A}(R)^*\rvert \geq 3$), the center is unique and satisfies both properties.
- **Lean counterexample & repair** (`Papers/arxiv_1707_04697/NonReducedStar.lean`):
  - Indecomposability: `isIndecomposableRing_of_not_isReduced_of_isStarGraph` proves `IsIndecomposableRing R` without additional hypotheses.
  - Counterexample: `rema123_k11_center_counterexample` proves that $R = \mathbb{Z}/8\mathbb{Z}$ is non-reduced with $\lvert\mathbb{A}(R)^*\rvert = 2$ and star $\mathbb{AG}(R)$, while $I = (2)$ satisfies `annihilatingIdealGraph (ZMod 8) = SimpleGraph.starGraph I`, `¬ IsAtom I.1`, and `I.1 * I.1 ≠ ⊥`.
  - Amended theorems: `starGraph_center_isAtom_of_card_ne_two` (for $\lvert\mathbb{A}(R)^*\rvert \neq 2$, covering `1` and $\geq 3$), `starGraph_center_isAtom_of_three_le_card` (for $\lvert\mathbb{A}(R)^*\rvert \geq 3$), and `exists_starGraph_center_isAtom` (proving for every star graph $\mathbb{AG}(R)$ the existence of a center $I$ with `IsAtom I.1` and $\neg\,\mathrm{IsReduced}(R) \to I^2 = (0)$).

## Source & Attribution

- **Title**: *More on the Annihilator-Ideal Graph of a Commutative Ring*
- **Author(s)**: M. J. Nikmehr, S. M. Hosseini
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1707.04697 (`arXiv:1707.04697v1`); arXiv math.CO (2017)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations live in `namespace Papers.arxiv_1707_04697` and are verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero megatheorems, and zero unproved conjecture hypotheses.

Every compiled definition, lemma, theorem, corollary, remark, and example in `arXiv:1707.04697v1` is formalized on Mathlib's commutative-algebra and simple-graph carriers (`Ideal R`, `Submodule.annihilator`, `nilradical R`, `minimalPrimes R`, `IsReduced`, `IsDomain`, `IsField`, `IsArtinianRing`, `IsPrincipalIdealRing`, `IsLocalRing`, `IsAtom`, `RingEquiv.idealComapOrderIso`, and `SimpleGraph`) together with the package-local definitions `zeroDivisors`, `IsStarGraph`, and `IsIndecomposableRing`. Six statement discrepancies in the compiled source are documented with genuine-carrier counterexamples and amended statements in `## Formalization Notes`. In addition, the paper's own refutation of a previously published four-way girth-four claim (Theorem 27) on $\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/4\mathbb{Z}$ and $\mathbb{Z}/2\mathbb{Z} \times (\mathbb{Z}/2\mathbb{Z})[X]/(X^2)$ is formalized in `NonReducedGirthFour.lean`.

## Module Map

| Module | Contents & Source Correspondence |
|:--- |:--- |
| `Papers/arxiv-1707.04697/Defs.lean` | Definitions of $Z(R)$ (`zeroDivisors`), $\mathbb{A}(R)$, $\mathbb{A}(R)^*$, the annihilating-ideal graph $\mathbb{AG}(R)$, the annihilator-ideal graph $A_I(R)$, graph classes (`IsStarGraph`, `IsStarTwoGraph`, `IsStarInfGraph`, `IsCompleteBipartiteTwoGe`, `IsPathFour`, `IsCycleFour`), ring predicates (`IsIndecomposableRing`, `HasUniqueNonzeroProperIdeal`, `IsZeroDivisorIdeal`), and ring-isomorphism graph equivalences via `RingEquiv.idealComapOrderIso` (Section 1). |
| `Papers/arxiv-1707.04697/GirthFour.lean` | Non-adjacency and path-inclusion criteria in $A_I(R)$ (Lemma 1, Lemma 6), connectedness/diameter and reduced-girth background (Theorem 2, Theorem 3), examples on $\mathbb{Z}/16\mathbb{Z}$ and $F \times S$ / $\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/4\mathbb{Z}$ (Example 4, Example 5), characterization of $\mathrm{gr}(A_I(R)) = 4$ when $A_I(R) \neq \mathbb{AG}(R)$ (Theorem 7), and girth-$3$/$4$ corollaries (Corollary 8, Corollary 9) (Section 2). |
| `Papers/arxiv-1707.04697/ReducedIdentical.lean` | Edge-annihilator-intersection lemma (Lemma 10), counterexample $(\mathbb{Z}/2\mathbb{Z})[X, Y, W]/(X^2, Y^2, XY, XW)$ (Example 11), annihilator-inclusion corollary (Corollary 12), reduced complete-graph characterizations (Lemma 13, Theorem 14), girth $3$ when $3 \leq \lvert\mathrm{Min}(R)\rvert < \infty$ (Theorem 15), and $A_I(R) = \mathbb{AG}(R) \iff \lvert\mathrm{Min}(R)\rvert = 2$ (Theorem 16) (Section 3). |
| `Papers/arxiv-1707.04697/ReducedGirth.lean` | Six-way characterization of $\mathrm{gr}(A_I(R)) = 4$ for reduced rings (Theorem 17, repaired in condition `(4)` alongside counterexample $\mathbb{Q} \times \mathbb{Q}$) and complete-bipartite decomposition of $K[X, Y]/(XY)$ into two infinite parts (Example 18) (Section 3). |
| `Papers/arxiv-1707.04697/ReducedInfiniteGirth.lean` | Six-way characterization of $\mathrm{gr}(A_I(R)) = \infty$ for reduced rings (Theorem 19, repaired to include infinite stars alongside witness $\mathbb{Q} \times \mathbb{Z}$), star-graph $K_{1,1} \lor K_{1,\infty}$ dichotomy, and identical-graph girth dichotomy (Corollary 20) (Section 3). |
| `Papers/arxiv-1707.04697/NonReducedNilpotent.lean` | Non-reduced rings with non-ideal $Z(R)$ (Theorem 21), completeness of nilpotent-ideal subgraphs in $A_I(R)$ (Theorem 22) and $\mathbb{AG}(R)$ (Lemma 23, with counterexample $\mathbb{Z}[T] \times \mathbb{Z}/8\mathbb{Z}$ and repaired converse), nilpotent ideals in local vs. decomposable principal ideal rings (Remark 24, with counterexample $\mathbb{Z}/8\mathbb{Z} \times \mathbb{Z}/8\mathbb{Z}$), non-PIR rings with $(\mathrm{Nil}(R))^2 \neq 0$ (Theorem 25), and minimal-ideal neighborhoods (Lemma 26) (Section 3). |
| `Papers/arxiv-1707.04697/NonReducedGirthFour.lean` | Refutation of the four-way $K_{2,3}$ characterization (Theorem 27) on $\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/4\mathbb{Z}$ and $\mathbb{Z}/2\mathbb{Z} \times (\mathbb{Z}/2\mathbb{Z})[X]/(X^2)$, and five-way characterization of $\mathrm{gr}(A_I(R)) = 4$ for non-reduced rings (Theorem 28) (Section 3). |
| `Papers/arxiv-1707.04697/NonReducedStar.lean` | Indecomposability and completeness of $A_I(R)$ when $A_I(R) \neq \mathbb{AG}(R)$ and $\mathbb{AG}(R)$ is a star graph (Theorem 29), completeness of $A_I(R)$ for Artinian rings with star $\mathbb{AG}(R)$ (Theorem 30), and minimality/square-zero properties of the star center (Remark 31, with $K_{1,1}$ counterexample on $\mathbb{Z}/8\mathbb{Z}$ and repaired characterizations) (Section 3). |
| `Papers/arxiv-1707.04697/NonReducedInfiniteGirth.lean` | Six-way characterization of star annihilator-ideal graphs ($\mathrm{gr}(A_I(R)) = \infty$) for non-reduced rings with $\lvert\mathbb{A}(R)^*\rvert \geq 2$ (Theorem 32, repaired in condition `(6)`) and two-vertex witness $\mathbb{Z}/8\mathbb{Z}$ (Section 3). |
| `Papers/arxiv-1707.04697/NonReducedInfiniteExamples.lean` | Counterexample $\mathrm{Frac}((\mathbb{Z}/2\mathbb{Z})[T])[\varepsilon_1, \varepsilon_2]/(\varepsilon_1^2, \varepsilon_2^2)$ to unqualified condition `(6)` of Theorem 32, and closing example $(\mathbb{Z}/2\mathbb{Z})[X, Y]/(X^2, XY)$ (Example 33) (Section 3). |
