# Faster Coordinate Descent via Adaptive Importance Sampling

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Faster Coordinate Descent via Adaptive Importance Sampling*
(`arXiv:1703.02518v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization Notes

Source: Dmytro Perekrestenko, Volkan Cevher, Martin Jaggi, *Faster Coordinate Descent via Adaptive Importance Sampling*, `arXiv:1703.02518v1`.

All results are formalized faithfully under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`). The following clarifying hypotheses and adjustments are made relative to the
compiled preprint (`arXiv:1703.02518v1`):

- **Remark 3.2, eq. (6) (inherited by Theorem 3.3 and Remark 3.4)**:
  `coherent_descent_remark` adds closedness (`LowerSemicontinuous (P.g i)`) for each regularizer
  and strict positivity `0 < θ`. Lower semicontinuity is required when extending
  $\sum_{i \in I_t} G_i(\alpha^{(t)})$ to $G(\alpha^{(t)}) = \sum_i G_i(\alpha^{(t)})$: showing
  that $\kappa_i^{(t)} = 0$ ($\alpha_i^{(t)} \in \partial g_i^*(-\langle a_i, w(\alpha^{(t)})\rangle)$)
  implies $G_i(\alpha^{(t)}) = 0$ ($-\langle a_i, w(\alpha^{(t)})\rangle \in \partial g_i(\alpha_i^{(t)})$)
  uses Fenchel–Moreau biconjugation $g_i^{**} = g_i$. Without lower semicontinuity, the proper
  convex $1$-bounded-support function $g_0(x) = 0$ on $|x| < 1$, $1$ at $|x| = 1$, $+\infty$
  otherwise has $g_0^*(v) = |v|$, so at $\alpha = (1, 0)$ with $f \equiv 0$, $p = (0, 1)$, and
  $\theta = 1$, we obtain $\kappa_0 = \kappa_1 = 0$ ($F^{(t)} = 0$) yet $G(\alpha) = 1$,
  violating eq. (6) ($1 \not\le 0$). Strict positivity `0 < θ` avoids division by zero in
  $F^{(t)} = \frac{1}{n^2 \beta \theta} \sum_{i \in I_t} \dots$ (at $\theta = 0$ the descent bound
  is trivial). Theorem 3.3 and Remark 3.4 inherit `LowerSemicontinuous (P.g i)` along with routine
  positivity and domain assumptions ($0 \le \varepsilon_A^{(0)}$, $0 < p_{\min} \le 1$, $0 < F^\circ$,
  and $L_i > 0$, $a_i \ne 0$ for fixed importance sampling); all regularizers in Section 4 are
  lower semicontinuous.
- **Theorem 3.3, eq. (10) (Duality Gap Complexity — `main_duality_gap_complexity`)**:
  The formalization makes explicit that $\alpha^\star$ minimizes $\mathcal{O}_A$ on the effective
  domain (`hαStar_opt`, used to bound
  $\mathbb{E}[\mathcal{O}_A(\alpha^{(T_0')}) - \mathcal{O}_A(\alpha^{(T)})] \le \mathbb{E}[\mathcal{O}_A(\alpha^{(T_0')}) - \mathcal{O}_A(\alpha^\star)]$),
  adds the small-$\varepsilon$ regime guard $\frac{2}{p_{\min}} \le \frac{4 F^\circ n^2}{\varepsilon}$
  (`hε_small`, matching the Appendix A step that selects the second branch of
  $\max\{t_0, t_0 + \frac{4 F^\circ n^2}{\varepsilon} - \frac{2}{p_{\min}}\}$; without it, the
  unguarded right-hand side of eq. (10) can be negative, e.g., at $n = 2$, $p_{\min} = 10^{-3}$,
  $F^\circ = 2$, $\varepsilon_A^{(0)} = 10^{-3}$, $\varepsilon = 1/20$, where $t_0 = 0$ and
  $0 + 800 - 1000 = -200 < 0$), and includes $+2$ integer-rounding slack
  ($t_0 + 2 + \frac{5 F^\circ n^2}{\varepsilon} - \frac{1}{p_{\min}} \le T$) for rounding $t_0$ and
  $T_0$ up to integer iteration indices $k_0 = \lceil t_0 \rceil$ and $T_0'$. Following Appendix A,
  the conclusion bounds the expected duality gap $\mathbb{E}[G(\bar{\alpha}, \bar{w})] \le \varepsilon$
  of the averaged primal-dual pair over $[T_0', T)$, and assumes $\mathbb{E}[F^{(k)}] \le F^\circ$
  for all $k < T$ (rather than only $1, \dots, T_0$ as written in the statement prose).
- **Theorem 3.3, eq. (11) and Appendix A, eq. (29) (Burn-In & Suboptimality Threshold —
  `main_phase_suboptimality_bound`, `main_suboptimality_threshold`)**:
  The real-valued phase-transition time
  $t_0 := \max\{0, \frac{1}{p_{\min}} \log(\frac{2 \varepsilon_A^{(0)}}{n^2 p_{\min} F^\circ})\}$ is
  rounded up to the integer step $\lceil t_0 \rceil$ in the denominator of
  `main_phase_suboptimality_bound`, and `main_suboptimality_threshold` restores the explicit lower
  bound $\max\bigl\{\lceil t_0 \rceil,\; \lceil t_0 \rceil + \frac{4 F^\circ n^2}{\varepsilon} - \frac{2}{p_{\min}}\bigr\} \le t$
  used in the Appendix A proof so that $t$ lies past burn-in even when
  $\frac{4 F^\circ n^2}{\varepsilon} < \frac{2}{p_{\min}}$.
- **Section 3.2.1 (Best-Case Regime Comparison — `gapwise_best_case_fGap_le`,
  `gapwise_best_case_bound`, `exists_nonvacuous_gapwise_best_case`)**:
  In Section 3.2.1 (`adaptive-CD-aistats.tex:789-790`), the paper evaluates the best case for
  gap-wise sampling informally via the approximate conditions $\chi(\vec{F}) \approx 1$ and
  $\chi(\vec{G}) \approx \sqrt{n}$. On any non-degenerate feasible iterate with $|\iota| \ge 2$,
  $a_i \ne 0$, and closed regularizers `LowerSemicontinuous (P.g i)`, the strict simultaneous
  equalities $\chi(\vec{F}) = 1$ and $\chi(\vec{G}) = \sqrt{n}$ are jointly incompatible
  ($\chi(\vec{G}) = \sqrt{n}$ forces $G_j = 0$ on at least one coordinate $j$, hence
  $\kappa_j = 0$ and $F_j = 0$, which together with $\chi(\vec{F}) = 1$ forces $F \equiv 0$,
  contradicting $G_i > 0 \implies \kappa_i \ne 0$ and $a_i \ne 0$). The formalization therefore
  expresses the regime quantitatively via $\chi(\vec{F}) \le c_F$ ($c_F \ge 1$) and
  $\chi(\vec{G}) \ge c_G \sqrt{n}$ ($c_G > 0$), proving both the coefficient bound
  `gapwise_best_case_fGap_le`, the resulting $\mathcal{O}(1/t)$ expected suboptimality bound
  `gapwise_best_case_bound` via `theorem_gapwise`, and the non-degenerate 2-coordinate witness
  `exists_nonvacuous_gapwise_best_case` showing these hypotheses are jointly inhabited for every
  $c_F \ge 1$ and $c_G \in (0, 1)$.
- **Section 4.1 and Appendix B, Algorithms 6–8 (Lasso Dual Residual — `lasso_dualResidual_eq`)**:
  From Definition 2.3 and $\bar{g}_i^*(u) = B \max(0, |u| - \lambda)$ ($\lambda > 0$, $B > 0$,
  $|\alpha_i| \le B$), setting $s := \langle a_i, w(\alpha)\rangle$ gives the exact 5-case dual
  residual: $\alpha_i + B$ if $s > \lambda$, $B - \alpha_i$ if $s < -\lambda$, $\max(0, \alpha_i)$
  if $s = \lambda$, $\max(0, -\alpha_i)$ if $s = -\lambda$, and $|\alpha_i|$ if $|s| < \lambda$.
  This corrects sign, scaling, and index discrepancies in the expression
  $|\alpha_j - B \cdot \mathrm{sign}(a_i^\top w^{(t)}) \cdot [|a_j^\top w^{(t)}| - \lambda]_+|$
  printed in Appendix B, Algorithms 6–8 (e.g., at $\lambda = 1$, $B = 2$, $\alpha_0 = 2$, $s = 2$,
  the exact dual residual is $\kappa_0 = 4$ whereas the printed expression evaluates to $0$).
- **Section 4.2, eq. (22) (Hinge-Loss Conjugate Sign Convention — `hingeLossConjugate`, `svmReg`)**:
  For the hinge loss $\phi_i(s) = \max(0, 1 - s y_i)$ ($y_i \in \{-1, +1\}$), the Fenchel conjugate
  is $\phi_i^*(u) = u y_i$ on $u y_i \in [-1, 0]$ (and $+\infty$ outside), so
  $\phi_i^*(-\alpha_i) = -\alpha_i y_i$ on $\alpha_i y_i \in [0, 1]$. This resolves the sign typo in
  the prose immediately following eq. (22) (which writes $\phi_i^*(\alpha_i) = \alpha_i y_i$ for
  $\alpha_i y_i \in [0, 1]$) so that biconjugation recovers $\phi_i$
  (`fenchelConjugate_hingeLossConjugate`) and agrees with eq. (22) and Appendix B, Algorithms 4–5.

## Source & Attribution

- **Title**: *Faster Coordinate Descent via Adaptive Importance Sampling*
- **Author(s)**: Dmytro Perekrestenko, Volkan Cevher, Martin Jaggi
- **Copyright**: Copyright © 2017 Dmytro Perekrestenko, Volkan Cevher, Martin Jaggi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1703.02518 (`arXiv:1703.02518v1`); arXiv cs.LG (2017)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all definitions, lemmas, propositions, theorems, remarks, adaptive and
fixed sampling strategies, and machine learning application specializations in the compiled paper
(`arXiv:1703.02518v1`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
Empirical benchmark plots (Figures 1–4 and Tables 1–3) are outside the theorem scope.

### TeX-to-Lean Correspondence

| Compiled TeX Item | Source Span | Lean 4 Declaration(s) |
|---|---|---|
| Definition 2.1 ($B$-bounded support) | `adaptive-CD-aistats.tex:262-267` | `Papers.arxiv_1703_02518.HasBoundedSupport` |
| Lemma 2.2 (Lipschitz–bounded support duality) | `adaptive-CD-aistats.tex:269-272` | `Papers.arxiv_1703_02518.hasBoundedSupport_iff_lipschitzWith_fenchelConjugate`, `Papers.arxiv_1703_02518.hasBoundedSupport_iff_lipschitzWith_fenchelConjugate_real` |
| Eqs. `(A)`, `(B)`, `(3)` (primal-dual setup & gap) | `adaptive-CD-aistats.tex:288-320` | `Papers.arxiv_1703_02518.primalObj`, `Papers.arxiv_1703_02518.dualObj`, `Papers.arxiv_1703_02518.dualityGap` |
| Eq. `(4)` (gap decomposition) | `adaptive-CD-aistats.tex:346-350` | `Papers.arxiv_1703_02518.primalDualityGap_eq_sum_coordDualityGap` |
| Definition 2.3 (dual residual $\kappa_i$) | `adaptive-CD-aistats.tex:355-358` | `Papers.arxiv_1703_02518.dualResidual` |
| Remark 2.4 (residual attainment) | `adaptive-CD-aistats.tex:360-362` | `Papers.arxiv_1703_02518.nonempty_dualResidualSet`, `Papers.arxiv_1703_02518.exists_dualResidual_attained` |
| Definition 2.5 (coherent distribution) | `adaptive-CD-aistats.tex:364-366` | `Papers.arxiv_1703_02518.IsCoherent` |
| Definition 2.6 ($t$-support set $I_t$) | `adaptive-CD-aistats.tex:368-373` | `Papers.arxiv_1703_02518.supportSet` |
| Lemma 2.7 ($\|\kappa_i\| \le 2 L_i$) | `adaptive-CD-aistats.tex:375-380` | `Papers.arxiv_1703_02518.dualResidual_le_two_mul`, `Papers.arxiv_1703_02518.dualResidual_le_two_mul_of_lipschitzWith` |
| Algorithm 1 (Coordinate Descent) | `adaptive-CD-aistats.tex:391-403` | `Papers.arxiv_1703_02518.IsCoordMinStep`, `Papers.arxiv_1703_02518.IsExactCoordStep`, `Papers.arxiv_1703_02518.CDPolicy`, `Papers.arxiv_1703_02518.CDPolicy.ofMarkov` |
| Lemma 3.1, eq. `(5)` (key descent lemma) | `adaptive-CD-aistats.tex:419-430` | `Papers.arxiv_1703_02518.key_descent_lemma` |
| Appendix A, eq. `(24)` (one-coordinate descent bound) | `adaptive-CD-aistats.tex:1392-1397` | `Papers.arxiv_1703_02518.oneCoord_descent_bound` |
| Remark 3.2, eq. `(6)` (coherent descent) | `adaptive-CD-aistats.tex:433-444` | `Papers.arxiv_1703_02518.coherent_descent_remark`, `Papers.arxiv_1703_02518.fCoeff` |
| Eq. `(8)` ($F^{(t)}$ coefficient) | `adaptive-CD-aistats.tex:593-595` | `Papers.arxiv_1703_02518.fGenconv` |
| Theorem 3.3, eqs. `(9)`–`(11)` (general convex rates) | `adaptive-CD-aistats.tex:599-644` | `Papers.arxiv_1703_02518.main_suboptimality_rate`, `Papers.arxiv_1703_02518.main_duality_gap_complexity`, `Papers.arxiv_1703_02518.main_suboptimality_threshold` |
| Appendix A, eq. `(29)` (phase-transition suboptimality bound) | `adaptive-CD-aistats.tex:1440-1443` | `Papers.arxiv_1703_02518.main_phase_suboptimality_bound` |
| Remark 3.4 (uniform & importance sampling) | `adaptive-CD-aistats.tex:648-650` | `Papers.arxiv_1703_02518.uniform_sampling_rate_corollary`, `Papers.arxiv_1703_02518.importance_sampling_rate_corollary`, `Papers.arxiv_1703_02518.importance_sampling_norm_rate_corollary` |
| Definition 3.5 (nonuniformity $\chi(x)$) | `adaptive-CD-aistats.tex:658-663` | `Papers.arxiv_1703_02518.nonuniformity` |
| Lemma 3.6 ($\ell_2$–$\ell_1$ norm relation) | `adaptive-CD-aistats.tex:664-671` | `Papers.arxiv_1703_02518.norm_two_eq_nonuniformity_mul_norm_one` |
| Theorem 3.7, eqs. `(12)`–`(13)` (gap-wise sampling) | `adaptive-CD-aistats.tex:676-691` | `Papers.arxiv_1703_02518.theorem_gapwise`, `Papers.arxiv_1703_02518.fGap` |
| Appendix A, eq. `(33)` (gap-wise one-step bound) | `adaptive-CD-aistats.tex:1532-1538` | `Papers.arxiv_1703_02518.gapwise_oneStep_bound` |
| Section 3.2.1 (gap-wise best-case & uniform threshold) | `adaptive-CD-aistats.tex:777-791` | `Papers.arxiv_1703_02518.gapwise_best_case_fGap_le`, `Papers.arxiv_1703_02518.gapwise_best_case_bound`, `Papers.arxiv_1703_02518.gapwise_vs_uniform_threshold` |
| Section 3.3, eqs. `(16)`–`(19)` (Strategy II) | `adaptive-CD-aistats.tex:807-843` | `Papers.arxiv_1703_02518.supportSetUniformProb`, `Papers.arxiv_1703_02518.adaptiveResidualProb`, `Papers.arxiv_1703_02518.mixedAdaptiveUniformProb`, `Papers.arxiv_1703_02518.mixed_iteration_complexity` |
| Section 3.4 (importance sampling) | `adaptive-CD-aistats.tex:889-890` | `Papers.arxiv_1703_02518.importanceSamplingProb`, `Papers.arxiv_1703_02518.importanceSampling_F_genconv_le` |
| Section 4.1, eqs. `(20)`–`(21)` (Lasso & sparse logistic regression) | `adaptive-CD-aistats.tex:999-1030` | `Papers.arxiv_1703_02518.lipschitzingReg`, `Papers.arxiv_1703_02518.fenchelConjugate_lipschitzingReg`, `Papers.arxiv_1703_02518.lasso_iterate_coord_bound`, `Papers.arxiv_1703_02518.lasso_coordDualityGap_eq`, `Papers.arxiv_1703_02518.lasso_primalDualityGap_eq`, `Papers.arxiv_1703_02518.lasso_dualResidual_eq` |
| Section 4.2, eq. `(22)` (Hinge-loss SVM) | `adaptive-CD-aistats.tex:1044-1060` | `Papers.arxiv_1703_02518.svmReg`, `Papers.arxiv_1703_02518.fenchelConjugate_svmReg`, `Papers.arxiv_1703_02518.svm_dualObj_eq`, `Papers.arxiv_1703_02518.svm_coordDualityGap_eq` |
| Appendix B (Lasso & SVM coordinate steps) | `adaptive-CD-aistats.tex:1560-1646` | `Papers.arxiv_1703_02518.softThreshold`, `Papers.arxiv_1703_02518.softThreshold_isMinimizer_scaled`, `Papers.arxiv_1703_02518.svm_exactCoordStep` |

### Module Map

All declarations live in `namespace Papers.arxiv_1703_02518`:

- [`Papers/arxiv_1703_02518/Defs.lean`](Papers/arxiv_1703_02518/Defs.lean):
  - Definition 2.1 (`HasBoundedSupport`), properness (`IsProperFun`), and the composite primal-dual optimization setup (`PrimalDualSetup`) for $\mathcal{O}_A(\alpha) = f(A\alpha) + \sum_i g_i(\alpha_i)$ and $\mathcal{O}_B(w) = f^*(w) + \sum_i g_i^*(-\langle a_i, w\rangle)$.
  - Primal-to-dual mapping $w(\alpha) = \nabla f(A\alpha)$ (`dualMap`), duality gaps $G(\alpha, w)$ (`dualityGap`), $G(\alpha)$ (`primalDualityGap`), and coordinate-wise duality gaps $G_i(\alpha)$ (`coordDualityGap`).
  - Definition 2.3 dual residual $\kappa_i(\alpha)$ (`dualResidual`), Definition 2.5 coherent probability distributions (`IsCoherent`), and Definition 2.6 $t$-support set $I_t$ (`supportSet`).
  - Algorithm 1 coordinate descent step (`IsCoordMinStep`, equivalent to `IsExactCoordStep` in `BoundedSupportAndDescent.lean`, which is used by all descent and convergence theorems) and finite-horizon randomized coordinate descent trajectories with arbitrary time- and history-dependent sampling distributions and exact tower-property expectations (`CDPolicy`, `CDPolicy.ofMarkov`, `CDPolicy.trajExpectation`, `CDPolicy.expectation`, `CDPolicy.expectation_succ`).
- [`Papers/arxiv_1703_02518/BoundedSupportAndDescent.lean`](Papers/arxiv_1703_02518/BoundedSupportAndDescent.lean):
  - **Lemma 2.2** (`hasBoundedSupport_iff_lipschitzWith_fenchelConjugate`, `hasBoundedSupport_iff_lipschitzWith_fenchelConjugate_real`): duality between $L$-bounded effective domain support of a proper convex function $g$ and $L$-Lipschitz continuity of $g^*$.
  - **Weak Duality & Gap Decomposition (eq. (4))** (`weak_duality_nonneg`, `suboptimality_le_dualityGap`, `coordDualityGap_nonneg`, `primalDualityGap_eq_sum_coordDualityGap`): $G(\alpha) = \sum_i G_i(\alpha) \ge 0$.
  - **Remark 2.4 & Lemma 2.7** (`isClosed_dualResidualSet`, `nonempty_dualResidualSet`, `exists_dualResidual_attained`, `dualResidual_le_two_mul`, `dualResidual_le_two_mul_of_lipschitzWith`): dual residual attainment and $\kappa_i(\alpha) \le 2 L_i$.
  - **Lemma 3.1 (eq. (5), Appendix A eq. (24)) & Remark 3.2 (eq. (6))** (`IsExactCoordStep`, `oneCoord_descent_bound`, `key_descent_lemma`, `coherent_descent_remark`): one-step expected objective decrease under arbitrary and coherent sampling distributions.
- [`Papers/arxiv_1703_02518/Convergence.lean`](Papers/arxiv_1703_02518/Convergence.lean):
  - **Theorem 3.3 (eqs. (9)–(11), Appendix A eq. (29))** (`oneStep_suboptimality_recurrence`, `main_suboptimality_rate`, `main_phase_suboptimality_bound`, `main_suboptimality_threshold`, `main_duality_gap_complexity`): $\mathcal{O}(1/t)$ suboptimality rate, phase-transition bound, $\varepsilon/2$ suboptimality threshold, and $\varepsilon$-duality-gap iteration complexity for general convex regularizers under arbitrary coherent time- and history-dependent adaptive sampling.
  - **Remark 3.4** (`uniform_sampling_rate_corollary`, `importance_sampling_rate_corollary`, `importance_sampling_norm_rate_corollary`): recovery of uniform ($p_i = 1/n$) and fixed importance sampling ($p_i = L_i / \sum_j L_j$ and $p_i = L_i \|a_i\| / \sum_j L_j \|a_j\|$) convergence bounds.
- [`Papers/arxiv_1703_02518/SamplingStrategies.lean`](Papers/arxiv_1703_02518/SamplingStrategies.lean):
  - **Strategy I — Gap-Wise Sampling** (`nonuniformity`, `norm_two_eq_nonuniformity_mul_norm_one`, `one_le_nonuniformity`, `nonuniformity_le_sqrt_card`, `gapwiseProb`, `theorem_gapwise`, `gapwise_best_case_fGap_le`, `gapwise_best_case_bound`, `exists_nonvacuous_gapwise_best_case`, `gapwise_vs_uniform_threshold`): Definition 3.5 nonuniformity measure $\chi(x)$, Lemma 3.6 norm relation, Theorem 3.7 (eqs. (12)–(13)) convergence bound, quantitative best-case bound and witness, and comparison against uniform sampling ($\chi(\vec{G}) \ge n^{1/6}$).
  - **Strategy II — Adaptive & Uniform Mixture and Variations (Sections 3.3–3.4, eqs. (15)–(19))** (`supportSetUniformProb`, `adaptiveResidualProb`, `mixedAdaptiveUniformProb`, `mixed_isCoherent`, `mixed_F_genconv_le`, `mixed_inv_pMin_le`, `mixed_iteration_complexity`, `importanceSamplingProb`, `importanceSampling_F_genconv_le`).
- [`Papers/arxiv_1703_02518/Applications.lean`](Papers/arxiv_1703_02518/Applications.lean):
  - **Section 4.1 (Lasso & Sparse Logistic Regression, eqs. (20)–(21) & Appendix B)**: Lipschitzing truncation $\bar{g}_i$ (`lipschitzingReg`), lower semicontinuity (`lipschitzingReg_lowerSemicontinuous`), exact Fenchel conjugate $\bar{g}_i^*(u_i) = B[|u_i| - \lambda]_+$ (`fenchelConjugate_lipschitzingReg`), $B$-Lipschitzness (`lipschitzWith_fenchelConjugate_lipschitzingReg`), monotonicity coordinate bound (`lasso_iterate_coord_bound`), coordinate-wise duality gap formula (`lasso_coordDualityGap_eq`), soft-thresholding minimizer (`softThreshold`, `softThreshold_isMinimizer_scaled`), and exact dual residual (`lasso_dualResidual_eq`).
  - **Section 4.2 (Hinge-Loss SVM, eq. (22) & Appendix B)**: hinge loss and conjugate (`hingeLoss`, `hingeLossConjugate`, `fenchelConjugate_hingeLossConjugate`), dual regularizer (`svmReg`), lower semicontinuity (`svmReg_lowerSemicontinuous`), $1$-bounded support (`svmReg_hasBoundedSupport`), conjugate (`fenchelConjugate_svmReg`), dual objective (`svm_dualObj_eq`), coordinate-wise duality gap (`svm_coordDualityGap_eq`), and exact clipped coordinate update (`svm_exactCoordStep`).
  - **Concrete Domain Witness** (`exists_nonvacuous_primalDualSetup`): explicit non-degenerate 2-coordinate instance verifying joint satisfiability of all framework hypotheses.
