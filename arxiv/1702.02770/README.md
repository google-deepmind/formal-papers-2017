# Formalization of `arXiv:1702.02770v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the monotone-iterative technique and linear impulsive theory for initial value problems of nonlinear difference equations with non-instantaneous impulses, verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Formalization Notes

Formalized source: S. Hristova, *Monotone-iterative technique for an initial value problem for difference equations with non--instantaneous impulses*, `arXiv:1702.02770v1` (dated `2017-02-09`), compiled scope `main.tex` lines 1–567 (stopping at `\end{document}`; lines 568–573 contain only trailing blank lines and a duplicate `\end{document}`).

---

### Verified Statement Discrepancies

#### 1. Product Lower Bounds in Lemma 1 (Eq. (3), lines 133–140 of `arXiv:1702.02770v1`)

- **Compiled source statement**: For the linear non-instantaneous impulsive initial value problem Eq. (2), Eq. (3) (line 137) writes
  $$u(n) = N(n)\sum_{j=n_0-1}^{n-1}\left(\prod_{i=j+1}^{n} R(i)\right)\sigma_j\prod_{i=j+1}^{n-1}Q_i + N(n)\sum_{j=n_0}^{n}\left(\prod_{i=j+1}^{n} R(i)\right)\zeta(j)\prod_{i=j}^{n-1}Q_i + \tau(n)$$
  with $R(n_k + d_k + 1) = N(n_k + d_k)$ (Eq. (6), line 159) and $\zeta(n_k + d_k + 1) = \tau(n_k + d_k)$ (Eq. (7), line 167).
- **Note**: At each post-impulse transition index $n = n_k + d_k + 1$ ($k \in \mathbb{Z}[1, p]$), the step recurrence $u(n_k + d_k + 1) = Q_{n_k+d_k}\,u(n_k+d_k) + \sigma_{n_k+d_k}$ gives:
  1. coefficient $1$ (not $R(n_k + d_k + 1) = N(n_k + d_k)$) on $\sigma_{n_k+d_k}$ ($j = n_k + d_k$ in the first sum); and
  2. coefficient $Q_{n_k+d_k}$ (not $1$) on $\zeta(n_k + d_k + 1) = \tau(n_k + d_k)$ ($j = n_k + d_k + 1$ in the second sum).
  The paper's own induction step from lines 198–199 to line 200 matches these two coefficients before compressing the sum bounds into line 200 and Eq. (3).
- **Counterexample (`Papers/arxiv_1702_02770/Linear.lean`)**: `Papers.arxiv_1702_02770.exists_counterexample_source_lemma1` constructs a valid $p = 1$ partition ($n = [0, 3, 6]$, $d = [0, 1]$) with $Q \equiv 2$, $\sigma(4) = 1$ (and $0$ elsewhere), $T \equiv 1$, $\mu \equiv 0$, $M \equiv 0$, $L \equiv 3$ (so $M \ne 1$ and $L \ne 1$), $\gamma \equiv 5$, and $x_0 = 0$. The unique solution satisfies $u(5) = 11$, whereas `Papers.arxiv_1702_02770.sourceLinearSolFormula` evaluates to $8$ at $n = 5 = n_1 + d_1 + 1$.
- **Amended formulation (`Papers/arxiv_1702_02770/Linear.lean`)**: `Papers.arxiv_1702_02770.linearSolFormula` shifts the lower product bounds to $\prod_{i=j+2}^{n} R(i)$ in the first sum and $\prod_{i=j-1}^{n-1} Q_i$ in the second sum. Because $R(n_0) = 1$, $R(j+1) = 1$ for every $j \in \bigcup_{k=0}^p I_k \setminus \{n_1+d_1, \dots, n_p+d_p\}$, and $Q_{n_k - 1} = 1$, all other nonzero summands are unchanged and `Papers.arxiv_1702_02770.isLinearSol_linearSolFormula` / `Papers.arxiv_1702_02770.existsUniqueOn_isLinearSol` hold for every valid impulse partition.

---

#### 2. Missing Terminal Step Interval $I_p$ in $\Omega_2(\alpha, \beta)$ (Section 4, lines 251 and 258–298 of `arXiv:1702.02770v1`)

- **Compiled source statement**: Line 251 defines
  $$\Omega_2(\alpha, \beta) = \left\{ u \in \mathbb{R} : \alpha(n+1) \le u \le \beta(n+1),\ n \in \bigcup_{k=0}^{p-1} I_k \right\},$$
  and Theorem 1 (condition 2, lines 264–269) assumes continuity and the one-sided Lipschitz bound for $f(n, x, y)$ only for $x \in \Omega_1(\alpha, \beta)$ and $y \in \Omega_2(\alpha, \beta)$.
- **Note**: Both Eq. (1) (line 96) and the iteration operator Eq. (9) evaluate $f(n, x(n), x(n+1))$ across all $n \in \bigcup_{k=0}^{p} I_k$, including the final step interval $I_p = \mathbb{Z}[n_p + d_p, n_{p+1} - 1]$. When $n \in I_p$, the value $x(n+1)$ (with $n+1 \in [n_p + d_p + 1, n_{p+1}]$) need not lie in $\bigcup_{k=0}^{p-1} [\alpha(m+1), \beta(m+1)]$. Consequently, continuity and monotonicity hypotheses restricted to the verbatim set $\Omega_2$ (`Papers.arxiv_1702_02770.sourceOmegaTwo`) place no constraint on $f(n, x, y)$ at $(n, x(n), x(n+1))$ for $n \in I_p$, allowing the existence conclusion of Theorem 1 to fail.
- **Counterexamples**:
  - `Papers.arxiv_1702_02770.not_mem_sourceOmegaTwo_twoStep_example` (`Papers/arxiv_1702_02770/Defs.lean`): on the $p = 2$ partition `twoStepN = [0, 3, 7, 10]`, `twoStepD = [0, 2, 1]` with $\alpha(m) = m$ and $\beta(m) = m + 1$, the terminal-interval step $n = 9 \in I_2$ satisfies $\alpha(10) \in \Omega_2^{\text{repaired}}$ while $\alpha(10) \notin \Omega_2^{\text{source}}$.
  - `Papers.arxiv_1702_02770.exists_counterexample_source_theorem1_omegaTwo` (`Papers/arxiv_1702_02770/Examples.lean`): on the same $p = 2$ partition, constructs $(\alpha, \beta, f, F, g, x_0)$ satisfying every hypothesis of Theorem 1 with `sourceOmegaTwo` in place of `omegaTwo` (and with continuous `F`), yet admitting no solution $u \in S(\alpha, \beta)$.
- **Amended formulation (`Papers/arxiv_1702_02770/Defs.lean`, `Papers/arxiv_1702_02770/MonotoneIterative.lean`)**: `Papers.arxiv_1702_02770.omegaTwo` indexes $n$ over the full union `unionI p n d` ($\bigcup_{k=0}^p I_k$). Under `omegaTwo`, Theorem 1 holds unconditionally (`Papers.arxiv_1702_02770.monotone_iterative` and `Papers.arxiv_1702_02770.monotone_iterative_of_continuousOn`).

---

### Minor Typographical and Convention Notes

The following minor typographical and proof-display slips in `main.tex` (`arXiv:1702.02770v1`, dated `2017-02-09`) do not alter the validity of the results once parsed consistently:

1. **Lemma 1 coefficient condition (line 132)**: Line 132 lists $L_n, M_n \ne 1$ on $\bigcup_{k=1}^p J_k$. Only $M_n \ne 1$ is needed for $1 - M_n \ne 0$ in Eqs. (4)–(7), and `Papers.arxiv_1702_02770.existsUniqueOn_isLinearSol` drops any unnecessary restriction on $L_n$.
2. **Lemma 2 index union (line 236)**: Writes $n \in \bigcup_{k=0}^p J_k$ where line 232 uses $\bigcup_{k=1}^p J_k$; since $J_0 = \emptyset$ (`Papers.arxiv_1702_02770.intervalJ_zero`), the two sets coincide (`Papers.arxiv_1702_02770.biUnion_Icc_zero_intervalJ_eq_unionJ`).
3. **Theorem 1 domain and continuity of $F$ (lines 264, 270)**: Condition 2 (line 264) omits the codomain $\to \mathbb{R}$ in the signature of $f$. Condition 3 (line 270) assumes continuity of $F(k, \cdot)$ on all of $\mathbb{R}$ (`Papers.arxiv_1702_02770.monotone_iterative`), though the proof requires only continuity on $\Upsilon(\alpha, \beta)$ (`Papers.arxiv_1702_02770.monotone_iterative_of_continuousOn`).
4. **Proof-display typos (lines 207, 320, 378, 386, 421, 431–467, 503)**:
   - Line 207 writes $T_1 u(n_2-1) + \mu_2$ instead of $T_2 u(n_2-1) + \mu_2$.
   - Line 320 writes $\gamma_n = \xi(n, \eta(n), \eta(n_j))$ without binding the unique block index $j \in \mathbb{Z}[1, p]$ for $n \in J_j$ (formalized cleanly via `Papers.arxiv_1702_02770.activeBlockIdx`).
   - Line 378 writes $T(k, u^{(1)}(n_k-1) - u^{(2)}(n_k-1))$ instead of $T(k)(u^{(1)}(n_k-1) - u^{(2)}(n_k-1))$; line 386 writes $M_(n)$ for $M(n)$; line 421 writes $f(n, \eta(n), \eta(n_k))$ for $g(n, \eta(n), \eta(n_k))$; line 431 cites Lemma 2 instead of Lemma 1; lines 435, 442, and 464 (Eqs. (14), (15), and (17)) repeat the Eq. (3) product indices, drop the leading $N(n)$ on the second sum, and line 435 prints $\alpha^{(s=1)}(j+1)$ for $\alpha^{(s-1)}(j+1)$; and line 503 writes $K(n)\alpha^{(p)}(n_k)$ for $L(n)\alpha^{(p)}(n_k)$. None of these slips affects the Lean proof, which works directly via the linearized characterization `Papers.arxiv_1702_02770.isIterLinearSol_iterOp` and passage to the limit (`Papers.arxiv_1702_02770.isSol_lowerLimit`, `Papers.arxiv_1702_02770.isSol_upperLimit`).

## Source & Attribution

- **Title**: *Monotone-iterative technique for an initial value problem for difference equations with non--instantaneous impulses*
- **Author**: S. Hristova
- **Copyright**: Copyright © 2017 S. Hristova (retained by the author under CC BY 4.0; no explicit copyright line is printed in the LaTeX source)
- **Source**: [https://arxiv.org/abs/1702.02770](https://arxiv.org/abs/1702.02770) (`arXiv:1702.02770v1`, dated `2017-02-09`; Journal metadata: `arXiv math.DS (2017)`; no DOI supplied)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source work and this adaptation are provided as-is without warranties of any kind (see Section 5 of CC BY 4.0 at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_1702_02770/*.lean`) and companion documentation (`README.md`) are an AI-generated adaptation translating and formalizing the mathematical definitions, theorem statements, and proofs of `arXiv:1702.02770v1` into Lean 4, including repairs and explicit counterexamples for two statement discrepancies recorded in `## Formalization Notes`. No endorsement by or affiliation with the original author or copyright holder is implied.

## Scope & Compiled Source

- **Compiled LaTeX scope**: `main.tex` lines 1–567 (stopping strictly at `\end{document}`; lines 568–573 contain only trailing blank lines and a duplicate `\end{document}`).
- **Mathematical scope**: Complete formalization of all definitions, lemmas, and main theorem parts in Sections 2–4:
  - Discrete partition conditions, intervals $I_k$ and $J_k$, nonlinear NIDE initial value problem Eq. (1), and Definitions 1–2 (extremal solutions and lower/upper solutions).
  - Linear NIDE initial value problem Eq. (2), Lemma 1 (repaired closed-form solution representation Eq. (3) and uniqueness), and Lemma 2 (linear impulsive comparison principle Eq. (8)).
  - Order-interval sets, linearized iteration operator $Q$ (Eqs. (9)–(10)), properties (P1)–(P2), order-interval invariance, lower/upper solution preservation (Eqs. (11)–(13)), and Theorem 1 parts (a)–(e) (monotone sequences Eqs. (14)–(16), convergence, minimal and maximal solutions Eq. (17) in $S(\alpha, \beta)$, and uniqueness collapsing $A = u = B$).
- **Repairs and non-vacuity**: Two verified statement discrepancies in `arXiv:1702.02770v1` are documented with Lean counterexamples and amended statements in `## Formalization Notes`. Concrete two-impulse (`p = 2`) witnesses establish joint satisfiability of the full hypothesis bundle both for strictly separated extremal solutions (`A 1 = 0 < 1 ≤ B 1`) and for unique-solution collapse (`A = 0 = B`).

## Module Map

| Module | Source correspondence | Key declarations (`Papers.arxiv_1702_02770.*`) |
|:--- |:--- |:--- |
| [`Papers/arxiv_1702_02770/Defs.lean`](Papers/arxiv_1702_02770/Defs.lean) | Section 2 (Eq. (1)), Section 3 (Defs 1–2), Section 4 ($S, \Omega_1, \Omega_2, \Lambda, \Gamma, \Upsilon$) | `IsImpulsePartition`, `domainGrid`, `intervalI`, `intervalJ`, `domainGrid_rec`, `IsSol`, `IsMinimalSol`, `IsMaximalSol`, `solInterval`, `IsLowerSol`, `IsUpperSol`, `omegaOne`, `omegaTwo`, `sourceOmegaTwo`, `lambdaSet`, `gammaSet`, `upsilonSet`, `twoStepN`, `twoStepD`, `not_mem_sourceOmegaTwo_twoStep_example` |
| [`Papers/arxiv_1702_02770/Linear.lean`](Papers/arxiv_1702_02770/Linear.lean) | Section 3 (Eqs. (2)–(8), Lemmas 1 & 2) | `IsLinearSol`, `sigmaExt`, `qExt`, `nExt`, `tauExt`, `rExt`, `zetaExt`, `linearSolFormula`, `isLinearSol_linearSolFormula`, `existsUniqueOn_isLinearSol`, `sourceLinearSolFormula`, `exists_counterexample_source_lemma1`, `nonpos_of_linear_ineq`, `nonpos_of_linear_ineq_of_nonneg` |
| [`Papers/arxiv_1702_02770/IterationOp.lean`](Papers/arxiv_1702_02770/IterationOp.lean) | Section 4 (Eqs. (9)–(10), (P1)–(P2), Eqs. (11)–(13)) | `activeBlockIdx`, `psiFun`, `upsilonFun`, `xiFun`, `IsIterLinearSol`, `iterOp`, `isIterLinearSol_iterOp`, `isSol_iff_iterOp_eqOn`, `le_iterOp_of_isLowerSol`, `iterOp_le_of_isUpperSol`, `iterOp_monoOn_solInterval`, `iterOp_mem_solInterval`, `isLowerSol_iterOp`, `isUpperSol_iterOp` |
| [`Papers/arxiv_1702_02770/MonotoneIterative.lean`](Papers/arxiv_1702_02770/MonotoneIterative.lean) | Section 4 (Theorem 1 parts a–e, Eqs. (14)–(17)) | `lowerIterSeq`, `upperIterSeq`, `lowerLimit`, `upperLimit`, `iterSeq_invariant`, `lowerIterSeq_monotone_and_upperIterSeq_antitone`, `tendsto_lowerIterSeq_and_upperIterSeq`, `isSol_lowerLimit`, `isSol_upperLimit`, `isMinimalSolOn_lowerLimit`, `isMaximalSolOn_upperLimit`, `monotone_iterative_of_continuousOn`, `monotone_iterative` |
| [`Papers/arxiv_1702_02770/Examples.lean`](Papers/arxiv_1702_02770/Examples.lean) | Section 4 boundary counterexample and nonlinear witnesses | `exists_counterexample_source_theorem1_omegaTwo`, `monotone_iterative_distinct_solutions_witness`, `monotone_iterative_unique_solution_witness` |

## Verification

- Target library: `Papers_arxiv_1702_02770` (`Papers.arxiv_1702_02770.*`)
- Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero warnings and zero `sorry`s.
