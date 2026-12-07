# Formalization of `arXiv:1701.00519v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mitrofan M. Choban and Vasile Berinde, *Two open problems in the fixed point theory of contractive type mappings on first-countable quasimetric spaces* (`arXiv:1701.00519v1`).

## Formalization Notes

The notes below record four statement discrepancies and three local statement or definition clarifications identified while formalizing Mitrofan M. Choban and Vasile Berinde, *Two open problems in the fixed point theory of contractive type mappings on first-countable quasimetric spaces* (`arXiv:1701.00519v1`, `main.tex`), together with compiling counterexamples and amended formulations in `namespace Papers.arxiv_1701_00519`.

### 1. $T_0$-Separation of $\mathcal{T}(d)$ for General Distance Spaces (`main.tex`, Section 1, line 199)

- **Source statement**: After defining a distance space $(X, d)$ solely by $(i_m)$ $d(x, y) \ge 0$ and $(ii_m)$ $d(x, y) + d(y, x) = 0 \iff x = y$, and defining $\mathcal{T}(d)$ as the family of sets $U \subseteq X$ such that every $x \in U$ admits $r > 0$ with $B(x, d, r) \subseteq U$, the text states: *"The space $(X, \mathcal{T}(d))$ is a $T_0$-space."*
- **Mathematical note**: Without assuming that forward open balls $B(x, d, r)$ are $\mathcal{T}(d)$-neighborhoods of $x$ (which holds for $N$-distances and quasimetrics, but not for arbitrary distances), $\mathcal{T}(d)$ need not be $T_0$. On $X = \{a, b\} \cup \mathbb{N}$ (`Bool ⊕ ℕ`), set $d(x, x) = 0$, $d(a, b) = d(b, a) = 1$, $d(a, n) = d(b, n) = 2^{-n}$, $d(n, a) = d(n, b) = 0$, and $d(m, n) = 1$ for $m \ne n$. Then $(X, d)$ satisfies $(i_m)$ and $(ii_m)$, yet any $\mathcal{T}(d)$-open set containing $a$ contains $n$ for large $n$ and hence contains $b$ (since $d(n, b) = 0$), and symmetrically any $\mathcal{T}(d)$-open set containing $b$ contains $a$. Thus $a \ne b$ are topologically indistinguishable in $(X, \mathcal{T}(d))$.
- **Lean verification**:
  - Counterexample: `not_t0Space_weakMetricTopology_of_isDistance` (`Papers/arxiv_1701_00519/Defs.lean`).
  - Amended statement: `t0Space_weakMetricTopology_of_ball_nhds` (`Papers/arxiv_1701_00519/Defs.lean`), proving that $(X, \mathcal{T}(d))$ is a $T_0$-space whenever every forward open ball $B(x, d, r)$ ($r > 0$) is a $\mathcal{T}(d)$-neighborhood of $x$.

### 2. Convergence of $i(\alpha_n)$ in Example 3.4, Property 2(1) (`main.tex`, Section 3, line 805)

- **Source statement**: Property 2 of Example 3.4 assumes that $\{\alpha_n \in X : n \in \mathbb{N}\}$ is a *convergent* sequence in $(X, d)$ and asserts in item 1: *"In $X(\omega) = \omega \cup \{\omega\}$ there exists the limit $b = \lim_{n \to \infty} i(\alpha_n)$."*
- **Mathematical note**: In Example 3.4, $d(\omega, \alpha) = 2^{-i(\alpha)}$ whenever $l(\alpha) < \omega$. Hence the sequence $\alpha_{2k} = \omega$ (with $i(\alpha_{2k}) = 0$) and $\alpha_{2k+1} = k$ (with $i(\alpha_{2k+1}) = k$) satisfies $\lim_{n \to \infty} d(\omega, \alpha_n) = 0$, so $(\alpha_n)$ is convergent to $\omega$, while $i(\alpha_n)$ alternates between $0$ and $k$ and has no limit in $\omega \cup \{\omega\}$. Notice that Property 2 is invoked in the proof of Property 3 (`main.tex`, line 815) specifically for *Cauchy* sequences, for which $l(\alpha_n)$ is eventually constant and $(2^{-i(\alpha_n)})$ is Cauchy in $\mathbb{R}$, so $\lim_{n \to \infty} i(\alpha_n)$ indeed exists in $\omega \cup \{\omega\}$.
- **Lean verification**:
  - Counterexample: `ex34_property_2_part1_counterexample` (`Papers/arxiv_1701_00519/ExampleFour.lean`).
  - Amended statement: First conjunct of `ex34_property_2` (`Papers/arxiv_1701_00519/ExampleFour.lean`), established for every convergent Cauchy sequence in $(X, d)$.

### 3. Single-Block Sequences in Example 3.4, Property 2(2) (`main.tex`, Section 3, lines 807–808)

- **Source statement**: With $\check{\alpha} = \sup\{l(\alpha_n) : n \in \mathbb{N}\}$ and $\vec{\alpha} = \sup\{l'(\alpha_n) : n \in \mathbb{N}\}$, item 2 of Property 2 states: *"If $\check{\alpha} < \vec{\alpha}$, then $\{\alpha_n : n \in \mathbb{N}\} \setminus O(\check{\alpha}, g)$ is a finite set, $\alpha \in O(\check{\alpha}, g)$ and $b < \omega$."*
- **Mathematical note**: When the sequence stays within a single limit block $O(\check{\alpha}, g)$ and has $i(\alpha_n) \to \infty$ — for instance $\alpha_n = n \in \omega$ — we have $\check{\alpha} = 0 < \omega = \vec{\alpha}$, yet $b = \lim_{n \to \infty} i(\alpha_n) = \omega$ (not $b < \omega$) and the minimum limit point is $\alpha_{\min} = \omega \notin O(0, g)$. Conversely, if $(\alpha_n)$ is a convergent Cauchy sequence with $i(\alpha_n) \to b < \omega$ and no initial term exceeds the tail supremum of $l(\alpha_k)$ (so $\check{\alpha}$ is attained on the constant tail), then $\{n : l(\alpha_n) \ne \check{\alpha}\}$ is finite and the minimum limit point $\alpha_{\min}$ belongs to the $\check{\alpha}$-block ($l(\alpha_{\min}) = \check{\alpha}$).
- **Lean verification**:
  - Counterexample: `ex34_property_2_part2_counterexample` (`Papers/arxiv_1701_00519/ExampleFour.lean`).
  - Amended statement: Second conjunct of `ex34_property_2` (`Papers/arxiv_1701_00519/ExampleFour.lean`).

### 4. Non-Density of $X \setminus X_n$ at Isolated Points in Example 3.4, Property 5 (`main.tex`, Section 3, lines 886–887)

- **Source statement**: For $n \in \omega$ and $X_n = \{\alpha \in X : i(\alpha) \le n\}$, Property 5 asserts that $X_n$ is a closed discrete metrizable subspace with $d(x, y) \ge 2^{-n}$ for distinct $x, y \in X_n$, and concludes: *"and the set $X \setminus X_n$ is open and dense in $X$."*
- **Mathematical note**: While $X \setminus X_n$ is indeed $\mathcal{T}(d)$-open (so $X_n$ is closed) and every limit ordinal $\lambda \ge \omega$ lies in the closure of $X \setminus X_n$, any finite ordinal $k < \omega$ has $l(k) = 0$ minimal among all ordinals. Consequently, $d(k, \beta) = |2^{-k} - 2^{-i(\beta)}| \ge 2^{-(k+1)}$ for all $\beta \in \omega \setminus \{k\}$ and $d(k, \beta) = 1 + 2^{-i(\beta)} > 1$ for all $\beta \ge \omega$, so $B(k, d, 2^{-(k+1)}) = \{k\}$. In particular, $\{0\} \subseteq X_n$ is $\mathcal{T}(d)$-open and disjoint from $X \setminus X_n$, so $X \setminus X_n$ is not dense in $(X, \mathcal{T}(d))$.
- **Lean verification**:
  - Proved properties ($X_n$ closed, discrete, metrizable, $2^{-n}$-separated, and $X \setminus X_n$ open): `ex34_property_5` (`Papers/arxiv_1701_00519/ExampleFour.lean`).
  - Counterexample to density of $X \setminus X_n$: `ex34_property_5_compl_not_dense` (`Papers/arxiv_1701_00519/ExampleFour.lean`).

### 5. Periodic-Point Wording in Theorem 2.2 and Corollary 2.4, Conclusion 2 (`main.tex`, Section 2, lines 324 and 433)

- **Source statement**: Conclusion 2 of Theorem 2.2 (`main.tex`, line 324) states *"The orbit $O(e, \varphi)$ has not periodic points"*, and Corollary 2.4 (`main.tex`, line 433) repeats *"The orbit $O(e, \varphi)$ has no periodic points."*
- **Mathematical note**: If the orbit reaches a fixed point $e_k = e_{k+1}$ (a periodic point of period $1$, explicitly considered in the authors' proof at `main.tex`, line 347), then $e_k$ is periodic; the authors' own proof at `main.tex`, line 345 proves the intended statement *"the Picard orbit of $\varphi$ at the point $e$ has no periodic non-fixed points"*, aligning with Conclusion 3 (*"any periodic point of the mapping $\varphi$ is a fixed point of $\varphi$"*). The formalization likewise resolves the minor notational slips $g$ for $\varphi$ in Theorem 2.2 Conclusion 3 (`main.tex`, line 326) and $\varphi^n(x)$ for $\varphi^n(a)$ in Theorem 2.3 (`main.tex`, line 381).
- **Lean verification**:
  - Clarified Conclusion 2 (`∀ k m : ℕ, 1 ≤ m → φ^[k] e = φ^[k + m] e → Function.IsFixedPt φ (φ^[k] e)`): second conjunct of `thm_2_2`, `thm_2_2_of_accPt`, and `cor_2_4` (`Papers/arxiv_1701_00519/FixedPointTheorems.lean`).

### 6. Disjoint Half-Open Blocks and Restored $\min$ in Example 3.3, `(C3)`–`(C4)` (`main.tex`, Section 3, lines 575 and 589–595)

- **Source statement**: Line 575 defines $I_n = \{m \in \mathbb{N} : i_n \le m \le i_{n+1}\}$ as overlapping closed intervals, so each endpoint $i_{n+1}$ belongs both to the second part of $I_n$ (`(C4)`) and to the first part of $I_{n+1}$ (`(C3)`). In addition, `(C4)` on line 593 writes $d(\mu, m) = \{1, \sum \{i^{-1} : i \in I_n, m < i \le i_{n+1}\}\}$, omitting the leading $\min$ before the braces (whereas `(C3)`, the second clause of `(C4)`, and the bound $0 \le d(x, y) \le 1$ on line 599 all include truncation at $1$).
- **Mathematical note**: At the boundary $m = i_{n+1}$, the empty sum in `(C4)` would yield $d(\mu, i_{n+1}) = 0$ despite $\mu \ne i_{n+1}$, whereas `(C3)` on $I_{n+1}$ yields $d(\mu, i_{n+1}) = i_{n+1}^{-1} > 0$. Partitioning $\mathbb{N}_+$ into disjoint half-open blocks $[i_n, i_{n+1})$ assigns $i_{n+1}$ uniquely to the first part of block $n + 1$ (consistent with Case 13, line 701), and restoring the omitted $\min$ in `(C4)` gives $d(\mu, m) = \min\{1, \sum_{i = m+1}^{i_{n+1}} i^{-1}\}$, satisfying $0 \le d(x, y) \le 1$ and all quasimetric and topological properties of Example 3.3.
- **Lean verification**:
  - Disjoint half-open block index and truncated distance definition: `ex33Block`, `ex33RawMu`, `ex33RawNu`, and `ex33Dist` (`Papers/arxiv_1701_00519/ExampleThree.lean`).

### 7. Saturation-Cap Guard in Example 3.3, Property 3 (`main.tex`, Section 3, line 731)

- **Source statement**: Property 3 of Example 3.3 (`main.tex`, lines 730–731) states: *"The mapping $\varphi$ is continuous, $d(\varphi(x), \varphi(y)) \le 2 \cdot d(x, y)$ for all $x, y \in X$ and $d(\varphi(x), \varphi(y)) < d(x, y)$ for all distinct points $x, y \in \mathbb{N}$."*
- **Mathematical note**: Because $d(n, m) = \min\{1, |f(n) - f(m)|\}$ is truncated at $1$ (`(C2)`, line 587), pairs whose shifted harmonic difference still reaches at least $1$ saturate at the cap $1$. For example, at $x = 1$ and $y = 6$, we have $f(6) - f(1) = \frac{1}{2} + \frac{1}{3} + \frac{1}{4} + \frac{1}{5} + \frac{1}{6} = \frac{29}{20} \ge 1$ and $f(7) - f(2) = \frac{1}{3} + \frac{1}{4} + \frac{1}{5} + \frac{1}{6} + \frac{1}{7} = \frac{153}{140} \ge 1$, so $d(\varphi(1), \varphi(6)) = d(2, 7) = 1 = d(1, 6)$. Whenever $d(\varphi(x), \varphi(y)) < 1$ (below the saturation cap), the shifted harmonic sum strictly decreases and $d(\varphi(x), \varphi(y)) < d(x, y)$ holds; across all distinct $x, y \in \mathbb{N}_+$, nonexpansiveness $d(\varphi(x), \varphi(y)) \le d(x, y)$ holds unconditionally.
- **Lean verification**:
  - Continuity, $2$-Lipschitz bound, unconditional nonexpansiveness on $\mathbb{N}_+$, and strict inequality under $d(\varphi(x), \varphi(y)) < 1$: `ex33_property_3` (`Papers/arxiv_1701_00519/ExampleThreePartTwo.lean`).

## Source & Attribution

- **Title**: *Two open problems in the fixed point theory of contractive type mappings on first-countable quasimetric spaces*
- **Author(s)**: Mitrofan M. Choban, Vasile Berinde
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1701.00519 (`arXiv:1701.00519v1`); arXiv math.GM (2016)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, propositions, theorems, corollaries, lemmas, and examples from `arXiv:1701.00519v1` are formalized inside `namespace Papers.arxiv_1701_00519` on canonical `Mathlib` and `PaperLib` carriers (`QuasiUniformity.IsPremetric`, `QuasiUniformity.forwardOpenBall`, `Metric.IsT0QuasiMetric`, `Metric.weakMetricTopology`, `Metric.sumSymmetrizeDist`, `Metric.sumSymmetrizeMetricSpace`, `Metric.IsQuasiContractionWith`, `ContractingWith`) and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero extra axioms.

Four minor statement discrepancies (with compiling counterexamples and amended formulations) and three local statement/definition clarifications in `main.tex` are documented in `## Formalization Notes`.

## Module Map

- `Papers/arxiv_1701_00519/Defs.lean` — Section 1 & Section 4 definitions, the chain-infimum functional $\bar\rho$ (Equation `(1)`), the ball-generated topology $\mathcal{T}(d)$, $N$/$F$/$H$-distances, Nedev's limit-uniqueness and first-countability characterizations, Lipschitz/contractive self-maps, local $b$-metric spaces, and dislocated convergence/completeness.
- `Papers/arxiv_1701_00519/FixedPointTheorems.lean` — Proposition 2.1, Theorem 2.2, Theorem 2.3, Corollary 2.4, Corollary 2.5, Theorem 2.6, Lemma 4.1, and the Section 4 contraction principle on dislocated complete $T_0$-quasimetric spaces.
- `Papers/arxiv_1701_00519/ExamplesOneTwo.lean` — Example 3.1 and Example 3.2 (Properties 1–5) plus Section 4 non-dislocated-completeness proofs.
- `Papers/arxiv_1701_00519/ExampleThree.lean` — Example 3.3 (Part I: harmonic partial-sum partitions of $\mathbb{N}_+$, quasimetric construction, $H$-distance property, completeness, and quasimetric axioms, Properties 1–2).
- `Papers/arxiv_1701_00519/ExampleThreePartTwo.lean` — Example 3.3 (Part II: continuity/Lipschitz bounds, vanishing step sizes, complete metrizability, closed discrete sequence, accumulation points, and non-convergent Picard orbit, Properties 3–8).
- `Papers/arxiv_1701_00519/ExampleFour.lean` — Example 3.4 (Properties 1–5) on the countable ordinals $\omega_1$, together with counterexamples and adjusted formulations for Properties 2 and 5.
- `## Formalization Notes` — Detailed mathematical notes, local clarifications, and compiling counterexamples for the seven source items noted above.

## Result Correspondence

| Preprint Result (`main.tex`) | Lean Declaration(s) |
|:--- |:--- |
| Section 1, Equation `(1)` | `associateFunctional`, `associateFunctional_eq_of_isT0QuasiMetric`, `exists_isT0QuasiMetric_associateFunctional_not_symm` |
| Section 1, Distance spaces, $\mathcal{T}(d)$, Nedev's Theorems 3–4 | `IsDistance`, `sequentialSpace_weakMetricTopology`, `t0Space_weakMetricTopology_of_ball_nhds`, `not_t0Space_weakMetricTopology_of_isDistance`, `IsNDistance`, `IsFDistance`, `IsHDistance`, `IsNDistance.isHDistance_of_symm`, `isHDistance_iff_unique_limit`, `IsNDistance.firstCountableTopology`, `IsNDistance.t2Space_of_isHDistance` |
| Section 2, Proposition 2.1 | `prop_2_1_lipschitz`, `prop_2_1_continuous_of_isHDistance`, `prop_2_1_continuous` |
| Section 2, Theorem 2.2 | `thm_2_2`, `thm_2_2_of_accPt` |
| Section 2, Theorem 2.3 | `thm_2_3` |
| Section 2, Corollary 2.4 | `cor_2_4` |
| Section 2, Corollary 2.5 | `cor_2_5` |
| Section 2, Theorem 2.6 | `IsLocalBMetric`, `thm_2_4` |
| Section 3, Example 3.1 | `ex31Dist_isT0QuasiMetric`, `ex31Dist_not_isHDistance`, `ex31Dist_isComplete`, `ex31Dist_not_isDislocatedComplete`, `ex31Map_orbit_cauchy_and_converges`, `ex31Map_no_fixedPt` |
| Section 3, Example 3.2 (Properties 1–5) | `ex32Map_no_fixedPt`, `ex32_property_1`, `ex32_property_2`, `ex32_property_3`, `ex32_property_4`, `ex32_property_5`, `ex32Dist_not_isHDistance`, `ex32Dist_not_isDislocatedComplete` |
| Section 3, Example 3.3 (Properties 1–8) | `ex33Map_fixedPt_iff`, `ex33Dist_isHDistance`, `ex33_property_1`, `ex33_property_2`, `ex33_property_3`, `ex33_property_4`, `ex33_property_5`, `ex33_property_6`, `ex33_property_7`, `ex33_property_8` |
| Section 3, Example 3.4 (Properties 1–5) | `ex34Map_no_fixedPt`, `ex34_property_1`, `ex34_property_2`, `ex34_property_2_part3`, `ex34_property_3`, `ex34_property_4`, `ex34_property_5`, `ex34Dist_not_isHDistance`, `ex34_property_2_part1_counterexample`, `ex34_property_2_part2_counterexample`, `ex34_property_5_compl_not_dense` |
| Section 4, Dislocated completeness & contraction principle | `isCauchySeq_sumSymmetrizeDist_iff`, `isDislocatedComplete_iff_isComplete_sumSymmetrizeDist`, `isDislocatedComplete_iff_completeSpace_sumSymmetrize`, `isDislocatedComplete_iff_isComplete_of_symm`, `thm_4_2_contraction_dislocatedComplete` |
| Section 4, Lemma 4.1 | `lemma_4_1` |
