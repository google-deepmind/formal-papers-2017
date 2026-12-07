# Continuous Dependence of Solutions of Retarded F.D.E. via Continuous Convergence (`arXiv:1703.10014v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **E. Athanasiadou and C. Papachristodoulos**, *"Remarks and improvement regarding the theorem of continuous dependence of solutions of F.D.E., using some new results for continuous convergences"*, `arXiv:1703.10014v1` (2017-03-29).

---

## Formalization Notes

**Paper**: E. Athanasiadou and C. Papachristodoulos, *"Remarks and improvement regarding the theorem of continuous dependence of solutions of F.D.E., using some new results for continuous convergences"*, `arXiv:1703.10014v1` (2017-03-29).

The notes below record three statement discrepancies in the compiled source `main.tex` (`arXiv:1703.10014v1`), together with machine-checked counterexamples on the paper's canonical retarded functional differential equation state spaces (`Papers/arxiv_1703_10014/Errata.lean` and `Papers/arxiv_1703_10014/RetardedSetup.lean`) and the corresponding amended statements proved under standard Lean axioms.

---

### 1. Closed vs. Strict Zero-Initial Perturbation Ball $A(a, \beta)$

- **Source location (`arXiv:1703.10014v1`)**: `main.tex`, Section 3 preliminaries (line 130) and Fact 3.3 (lines 171–173).
- **Source statement**: Line 130 defines, for $a, \beta > 0$,
  $$
  A(a, \beta) = \{\eta \in C([-r, a], \mathbb{R}^N) : \eta_0 = 0 \text{ and } \|\eta\| < \beta\}
  $$
  and states that $A(a, \beta)$ is a closed, bounded, convex subset of $C_{0, r} = C([-r, a], \mathbb{R}^N)$. Fact 3.3 (lines 171–173, citing J. Hale, *Functional Differential Equations*, Springer-Verlag, 1971, pp. 14–15) states that if $f(\tau, \psi)$ satisfies the Carathéodory condition and Hale's integral operator $T$ satisfies $T(A(a, \beta)) \subseteq A(a, \beta)$, then $T$ has a fixed point in $A(a, \beta)$.
- **Mathematical note**: In Hale (*Functional Differential Equations*, 1971, Chapter 2, §2.1, p. 14), $A(\alpha, \beta)$ is defined with the non-strict supremum-norm bound $\|\eta\| \le \beta$. Under the strict inequality $\|\eta\| < \beta$:
  1. The set is not closed in $C([-r, a], \mathbb{R}^N)$ whenever $r \ge 0$, $a > 0$, $\beta > 0$, and $N > 0$.
  2. Self-mapping invariance $T(A(a, \beta)) \subseteq A(a, \beta)$ on the strict ball does not ensure existence of a fixed point in $A(a, \beta)$. For $r = 0$, $a = 1$, $\beta = 1$, $N = 1$, $\sigma = 0$, $\varphi = 0$, and the globally continuous Carathéodory vector field
     $$
     f(t, \psi) = \min\bigl(1,\, \|\psi(0)\| + 1 - \max(0, t)\bigr)\,e_0
     $$
     on $D = \mathbb{R} \times C([0, 0], \mathbb{R}^1)$, every $\eta \in C([0, 1], \mathbb{R}^1)$ with $\eta(0) = 0$ and $\|\eta\| = c < 1$ satisfies
     $$
     \|T\eta\| \le \int_0^1 \min(1, c + 1 - s)\,\mathrm{d}s = 1 - \frac{(1 - c)^2}{2} < 1,
     $$
     so $T$ maps the strict ball into itself; yet any fixed point satisfies $\eta(t) = t\,e_0$ on $[0, 1]$ by Grönwall's inequality, giving $\|\eta\| = 1 \not< 1$.
- **Lean counterexamples**:
  - `Papers.arxiv_1703_10014.not_isClosed_strictZeroInitBall` (`Papers/arxiv_1703_10014/RetardedSetup.lean`)
  - `Papers.arxiv_1703_10014.strictBallCounterField_counterexample` (`Papers/arxiv_1703_10014/Errata.lean`)
- **Formalized resolution**: Both `Papers.arxiv_1703_10014.strictZeroInitBall` ($\|\eta\| < \beta$) and Hale's closed ball `Papers.arxiv_1703_10014.zeroInitBall` ($\|\eta\| \le \beta$) are defined in `Papers/arxiv_1703_10014/RetardedSetup.lean`. Closedness (`Papers.arxiv_1703_10014.isClosed_zeroInitBall`), Schauder fixed-point existence in Fact 3.3 (`Papers.arxiv_1703_10014.mapsTo_and_exists_fixedPt_fdeOperator_of_dominated`, `Papers.arxiv_1703_10014.exists_mapsTo_and_fixedPt_fdeOperator`), and fixed-point extension in Lemma 3.7 (`Papers.arxiv_1703_10014.exists_fixedPt_and_extension_fdeOperator`) are established on `Papers.arxiv_1703_10014.zeroInitBall` in `Papers/arxiv_1703_10014/RetardedExistence.lean`.

---

### 2. Sub-Horizon Exhaustion of Finite Maximal Endpoints in Theorem 3.8

- **Source location (`arXiv:1703.10014v1`)**: `main.tex`, Section 3, Theorem 3.8 first conclusion item (line 336) and proof step `(1st)` (line 444).
- **Source statement**: Assuming $x^{(0)}$ is the unique solution of $(P_0)$ with maximal domain $[\sigma_0 - r, \sigma_0 + a_0)$, $a_0 > 0$, Theorem 3.8 asserts (line 336) that the maximal domains $[\sigma_k - r, \sigma_k + a_k)$ of $x^{(k)}$ satisfy $a_k \ge a_0$ for $k$ sufficiently large, deduced at line 444 via
  $$
  a_k \ge a',\ k \ge k_0 \implies a_k \ge a_0,\ k \ge k_0.
  $$
- **Mathematical note**: In the proof of Theorem 3.8 (lines 341–441), the index threshold $k_0 = k_0(a')$ is constructed from the neighborhood bound of Proposition 3.5 around the compact graph $W_{a'} = \{(t, x^{(0)}_t) : t \in [\sigma_0, \sigma_0 + a']\}$ for a fixed $a' \in (0, a_0)$, and need not be bounded as $a' \uparrow a_0$. When $a_0 < \infty$, the maximal horizons $a_k$ can approach $a_0$ strictly from below: on $r = 0$, $N = 1$, $D = \mathbb{R} \times C([0, 0], \mathbb{R}^1)$, $\sigma_k = \sigma_0 = 0$, and $\varphi_k = \varphi_0 \equiv 1$, the autonomous Riccati sequence
  $$
  f_k(t, \psi) = \Bigl(1 + \frac{1}{k + 1}\Bigr)\psi(0)_0^2\,e_0 \xrightarrow{\mathrm{cont}} f_0(t, \psi) = \psi(0)_0^2\,e_0
  $$
  satisfies all hypotheses of Theorem 3.8, the unique noncontinuable limit solution $x^{(0)}(t) = (1 - t)^{-1} e_0$ has maximal domain $[0, 1)$ ($a_0 = 1$), and for every $k \in \mathbb{N}$ the noncontinuable solution $x^{(k)}(t) = \bigl(1 - (1 + \frac{1}{k + 1}) t\bigr)^{-1} e_0$ has maximal horizon
  $$
  a_k = \frac{k + 1}{k + 2} < 1 = a_0,
  $$
  so $a_k \ge a_0$ fails for every $k \in \mathbb{N}$ while $a_k \to 1$.
- **Lean counterexample**:
  - `Papers.arxiv_1703_10014.riccatiHorizon_counterexample` (`Papers/arxiv_1703_10014/Errata.lean`) and `Papers.arxiv_1703_10014.tendstoContinuously_riccatiSeqField` (`Papers/arxiv_1703_10014/Witnesses.lean`)
- **Formalized resolution**: `Papers.arxiv_1703_10014.continuous_dependence_retarded_fde` (allowing $b_0 \in (\sigma_0, \infty]$ and $b_k \in (\sigma_k, \infty]$ in `EReal`) and `Papers.arxiv_1703_10014.continuous_dependence_retarded_fde_finite` (`Papers/arxiv_1703_10014/ContinuousDependence.lean`) establish that for every $a' > 0$ with $\sigma_0 + a' < b_0$ (respectively $a' \in (0, a_0)$) one eventually has $\sigma_k + a' < b_k$ (respectively $a' < a_k$, i.e., $\liminf_{k \to \infty} a_k \ge a_0$), together with varying-domain continuous convergence $x^{(k)} \xrightarrow{\mathrm{cont}} x^{(0)}$ and uniform convergence on every common (or eventually common) closed subinterval of the maximal domains.

---

### 3. Uniqueness of the Limit Problem in Applications 3.9

- **Source location (`arXiv:1703.10014v1`)**: `main.tex`, Section 3, Applications 3.9 (lines 453–479).
- **Source statement**: For any continuous $2\pi$-periodic function $f : \mathbb{R} \to \mathbb{R}$ of bounded variation, lines 454–479 note that the trigonometric Fourier partial sums $S_n f$ converge continuously to $f$ and conclude that the solution of the autonomous initial-value problem
  $$
  (P)\ \left\{\begin{array}{l} \dot{x}(t) = f(x(t)) \\ x(0) = c \end{array}\right.
  $$
  is approximated uniformly by the solutions of $(P_n)\ \{\dot{x}(t) = S_n f(x(t)),\ x(0) = c\}$.
- **Mathematical note**: Continuity, $2\pi$-periodicity, and bounded Jordan variation on $[0, 2\pi]$ imply uniform and continuous convergence $S_n f \to f$ on $\mathbb{R}$ (by the Dirichlet–Jordan theorem and Proposition 2.5) and global existence on $[0, \infty)$, and each trigonometric polynomial $S_n f$ is smooth so $(P_n)$ has a unique global solution. However, these hypotheses alone do not imply uniqueness for the limit autonomous ODE $(P)$, which is an explicit hypothesis of Theorem 3.8. Specifically, the $2\pi$-periodic extension $f = \mathrm{peanoPeriodicBV}$ of the bump
  $$
  b(y) = \begin{cases}
    0, & y \le 0 \text{ or } y \ge 1, \\
    2\sqrt{y}, & 0 < y \le 1/2, \\
    2\sqrt{1 - y}, & 1/2 < y < 1
  \end{cases}
  $$
  is continuous on $\mathbb{R}$, $2\pi$-periodic, and of bounded variation on $[0, 2\pi]$ (monotone on $[0, 1/2]$ and on $[1/2, 2\pi]$), yet at $c = 0$ the problem $\dot{x}(t) = f(x(t))$, $x(0) = 0$ admits two distinct global $C^1$ (and noncontinuable Carathéodory) solutions $x_1(t) \equiv 0$ and $x_2(t)$ on $[0, \infty)$ with $x_1(\sqrt{2}) = 0 \ne 1 = x_2(\sqrt{2})$. Consequently, no single approximating sequence can converge at $t = \sqrt{2}$ to every solution of $(P)$.
- **Lean counterexample**:
  - `Papers.arxiv_1703_10014.peanoPeriodicBV_counterexample` (`Papers/arxiv_1703_10014/Errata.lean`)
- **Formalized resolution**: `Papers.arxiv_1703_10014.tendstoContinuously_trigFourierPartialSum_of_boundedVariationOn` (`Papers/arxiv_1703_10014/FourierODEApplication.lean`) proves continuous convergence $S_n f \to f$ on $\mathbb{R}$ unconditionally from continuity, $2\pi$-periodicity, and bounded variation on $[0, 2\pi]$, while `Papers.arxiv_1703_10014.fourier_partial_sum_ode_approximation` and `Papers.arxiv_1703_10014.fourier_partial_sum_scalar_ode_approximation` include uniqueness of the noncontinuable limit solution explicitly (jointly inhabited on non-smooth $2\pi$-periodic bounded-variation vector fields in `Papers/arxiv_1703_10014/Witnesses.lean`).

## Source & Attribution

- **Title**: *Remarks and improvement regarding the theorem of continuous dependence of solutions of F.D.E., using some new results for continuous convergences*
- **Authors**: E. Athanasiadou and C. Papachristodoulos (Department of Mathematics, University of Athens)
- **Copyright**: Copyright © 2017 E. Athanasiadou and C. Papachristodoulos (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/1703.10014 (`arXiv:1703.10014v1`, submitted 2017-03-29)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The source preprint is provided without warranties of any kind, as set forth in Section 5 (Disclaimer of Warranties and Limitation of Liability) of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_1703_10014.lean` and `Papers/arxiv_1703_10014/*.lean`) and companion documentation (`Papers/arxiv_1703_10014/README.md`) are an AI-generated Lean 4 formalization adapted from `arXiv:1703.10014v1`, translating and formalizing the mathematical definitions, theorems, proofs, and statement-discrepancy analyses in Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Mathematical Scope

All declarations in `Papers/arxiv_1703_10014.lean` (and the supporting Fourier summability module `PaperLib/Analysis/Fourier/Summability/DirichletJordan.lean`) are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external `megatheorem` axioms.

The formalization covers Sections 1–3 of compiled `main.tex` (`arXiv:1703.10014v1`, lines 1–531):

1. **Continuous convergence and exhaustiveness on metric spaces (§2)**:
   - Continuous convergence ($\alpha$-convergence), exhaustive sequences, and weakly exhaustive sequences (`Papers.arxiv_1703_10014.TendstoContinuously`, `Papers.arxiv_1703_10014.TendstoContinuouslyOn`, `Papers.arxiv_1703_10014.IsExhaustiveSeq`, `Papers.arxiv_1703_10014.IsWeaklyExhaustiveSeq`), including strict separation between exhaustiveness and weak exhaustiveness.
   - Equivalence of continuous convergence with pointwise convergence plus exhaustiveness (Proposition 2.2), characterization of continuity of pointwise limits via weak exhaustiveness (Proposition 2.3), uniform convergence on compact subsets (Proposition 2.4), sufficiency of local uniform convergence for continuous functions (Proposition 2.5), equivalence with compact-open convergence on locally compact spaces, and Kuratowski's varying-domain continuous convergence with uniform convergence on common compact subsets (Proposition 2.6 and Remark 2.7).
2. **Retarded functional differential equations and maximal Carathéodory continuation (§§1, 3)**:
   - Banach state spaces $C = C([-r, 0], \mathbb{R}^N)$ (`Papers.arxiv_1703_10014.HistorySpace`) and $C_{\sigma, r} = C([\sigma - r, \sigma + a], \mathbb{R}^N)$ (`Papers.arxiv_1703_10014.TrajectorySpace`), history-segment operators $x_t$ (`Papers.arxiv_1703_10014.trajHistorySeg`, `Papers.arxiv_1703_10014.curveHistorySeg`), the three-part local-$L^1$ Carathéodory condition (`Papers.arxiv_1703_10014.IsCaratheodoryOn`), constant extensions $\widetilde{\varphi}$, zero-initial perturbation balls $A(a, \beta)$, and Hale's integral operator $T$ (`Papers.arxiv_1703_10014.fdeOperator`).
   - Perturbation coordinates and derivative/fixed-point correspondence (Facts 3.1–3.2), Schauder fixed-point existence and local Carathéodory solvability (Fact 3.3), $\sigma$-dependence for non-autonomous vector fields and the three-term shift inequality (Fact 3.4 and Remarks 3.6(i)), sub-horizon fixed-point extension when $M a < \beta$ (Lemma 3.7), and Zorn continuation to noncontinuable solutions on half-open maximal intervals $[\sigma - r, b)$ ($b \in (\sigma, \infty]$ in `EReal`) with compact-escape and boundary-limit theorems.
3. **Continuous dependence without uniform boundedness and Fourier ODE approximation (§3)**:
   - Uniform open-neighborhood boundedness of continuously convergent sequences along compact trajectory-segment graphs $W = \{(t, x^{(0)}_t) : t \in [\sigma, \sigma + a]\} \subseteq D$ (Proposition 3.5).
   - Continuous dependence of noncontinuable Carathéodory solutions on $[\sigma_k - r, b_k)$ as $f_k \xrightarrow{\mathrm{cont}} f_0$, $\sigma_k \to \sigma_0$, and $\varphi_k \to \varphi_0$ without assuming uniform boundedness of $(f_k)$ (Theorem 3.8, both for general `EReal` horizons `Papers.arxiv_1703_10014.continuous_dependence_retarded_fde` and finite horizons `Papers.arxiv_1703_10014.continuous_dependence_retarded_fde_finite`).
   - Hardy's uniform Tauberian theorem and the Dirichlet–Jordan uniform convergence theorem (`PaperLib/Analysis/Fourier/Summability/DirichletJordan.lean`), continuous convergence `FourierSeries.realFourierPartialSum (2 * Real.pi) f n → f` on $\mathbb{R}$ for continuous $2\pi$-periodic functions of bounded Jordan variation, and uniform approximation of autonomous scalar ODEs $\dot{x}(t) = f(x(t))$, $x(0) = c$ on compact intervals $[0, T]$ (Applications 3.9).
4. **Source statement discrepancies and intended-domain witnesses**:
   - Three statement discrepancies in `arXiv:1703.10014v1` — (1) strict $\|\eta\| < \beta$ vs. closed $\|\eta\| \le \beta$ in $A(a, \beta)$ and Fact 3.3, (2) sub-horizon exhaustion $\forall a' \in (0, a_0),\ \forall^\infty k,\ a' < a_k$ vs. $a_k \ge a_0$ for finite blow-up horizons in Theorem 3.8, and (3) explicit limit uniqueness in Applications 3.9 — are documented in `## Formalization Notes` with compiling counterexamples in `Papers/arxiv_1703_10014/Errata.lean`.
   - Non-degenerate joint witnesses instantiating all main theorems (including an infinite-dimensional $r = 1$, $N = 2$, time-discontinuous, non-uniformly-bounded retarded FDE family and a non-smooth $2\pi$-periodic bounded-variation Fourier ODE system) are formalized in `Papers/arxiv_1703_10014/Witnesses.lean`.

Note: the closing paragraph of `main.tex` (lines 480–481) poses an open research question asking under what extra hypotheses continuous convergence in the second variable alone suffices for Theorem 3.8; as an informal open question rather than a theorem, it is not formalized as a theorem claim.

---

## Section-to-Module Mapping

| Source section (`arXiv:1703.10014v1`) | Module | Principal declarations |
|:--- |:--- |:--- |
| §2 Continuous convergence (`main.tex` lines 61–115): Defs. 2.1, Props. 2.2–2.6, Rem. 2.7 | `Papers/arxiv_1703_10014/ContinuousConvergence.lean` | `Papers.arxiv_1703_10014.TendstoContinuously`, `Papers.arxiv_1703_10014.TendstoContinuouslyOn`, `Papers.arxiv_1703_10014.IsExhaustiveSeq`, `Papers.arxiv_1703_10014.IsWeaklyExhaustiveSeq`, `Papers.arxiv_1703_10014.tendstoContinuously_iff_pointwise_and_isExhaustiveSeq`, `Papers.arxiv_1703_10014.continuous_iff_isWeaklyExhaustiveSeq_of_tendsto`, `Papers.arxiv_1703_10014.TendstoContinuously.tendstoUniformlyOn_of_isCompact`, `Papers.arxiv_1703_10014.tendstoContinuously_of_locally_tendstoUniformlyOn`, `Papers.arxiv_1703_10014.tendstoContinuously_iff_forall_isCompact_tendstoUniformlyOn`, `Papers.arxiv_1703_10014.TendstoContinuouslyOnDomains`, `Papers.arxiv_1703_10014.TendstoContinuouslyPartial`, `Papers.arxiv_1703_10014.TendstoContinuouslyPartial.tendstoUniformlyOn_of_isCompact_eventually` |
| §1 & §3 Preliminaries (`main.tex` lines 28–52, 122–145): $C$, $C_{\sigma, r}$, $x_t$, Carathéodory condition, $\widetilde{\varphi}$, $A(a, \beta)$, $T$ | `Papers/arxiv_1703_10014/RetardedSetup.lean` | `Papers.arxiv_1703_10014.HistorySpace`, `Papers.arxiv_1703_10014.TrajectorySpace`, `Papers.arxiv_1703_10014.BaseTrajectorySpace`, `Papers.arxiv_1703_10014.trajHistorySeg`, `Papers.arxiv_1703_10014.curveHistorySeg`, `Papers.arxiv_1703_10014.IsCaratheodoryOn`, `Papers.arxiv_1703_10014.tildeExt`, `Papers.arxiv_1703_10014.tildeHistorySeg`, `Papers.arxiv_1703_10014.zeroInitBall`, `Papers.arxiv_1703_10014.strictZeroInitBall`, `Papers.arxiv_1703_10014.not_isClosed_strictZeroInitBall`, `Papers.arxiv_1703_10014.fdeOperator` |
| §1 Problem $(P)$ & §3 Facts 3.1–3.2 (`main.tex` lines 34–52, 148–169) | `Papers/arxiv_1703_10014/RetardedSolutions.lean` | `Papers.arxiv_1703_10014.IsCaratheodoryFDESolCurveOn`, `Papers.arxiv_1703_10014.IsCaratheodoryFDESolOn`, `Papers.arxiv_1703_10014.trajToPerturb`, `Papers.arxiv_1703_10014.perturbToTraj`, `Papers.arxiv_1703_10014.trajHistorySeg_sigma_eq_iff_exists_mem_zeroInitBall`, `Papers.arxiv_1703_10014.hasDerivAt_extendTraj_add_iff`, `Papers.arxiv_1703_10014.isCaratheodoryFDESolOn_iff_fdeOperator_eq` |
| §3 Facts 3.3–3.4, Rem. 3.6(i), Lem. 3.7 (`main.tex` lines 171–180, 225–316) | `Papers/arxiv_1703_10014/RetardedExistence.lean` | `Papers.arxiv_1703_10014.mapsTo_and_exists_fixedPt_fdeOperator_of_dominated`, `Papers.arxiv_1703_10014.exists_mapsTo_and_fixedPt_fdeOperator`, `Papers.arxiv_1703_10014.exists_isCaratheodoryFDESolOn`, `Papers.arxiv_1703_10014.exists_nonautonomous_fixedPt_ne_of_sigma_ne`, `Papers.arxiv_1703_10014.norm_sub_shift_le`, `Papers.arxiv_1703_10014.exists_fixedPt_and_extension_fdeOperator` |
| §3 Rem. 3.6(ii) & Maximal Continuation (`main.tex` lines 271–273, 334–339) | `Papers/arxiv_1703_10014/RetardedContinuation.lean` | `Papers.arxiv_1703_10014.halfOpenTrajDomain`, `Papers.arxiv_1703_10014.IsCaratheodoryFDESolCurveIco`, `Papers.arxiv_1703_10014.IsNoncontinuableFDESolIco`, `Papers.arxiv_1703_10014.exists_isNoncontinuableFDESolIco`, `Papers.arxiv_1703_10014.not_exists_compact_subset_of_isNoncontinuableFDESolIco`, `Papers.arxiv_1703_10014.exists_tendsto_closure_diff_of_bdd_along_of_isNoncontinuableFDESolIco` |
| §3 Proposition 3.5 (`main.tex` lines 183–220) | `Papers/arxiv_1703_10014/UniformNeighborhoodBound.lean` | `Papers.arxiv_1703_10014.exists_open_nhds_uniform_bound_of_tendstoContinuouslyOn`, `Papers.arxiv_1703_10014.exists_open_nhds_uniform_bound_curve_of_tendstoContinuouslyOn`, `Papers.arxiv_1703_10014.exists_nhds_abs_bound_of_tendstoContinuouslyOn` |
| §3 Theorem 3.8 (`main.tex` lines 318–450) | `Papers/arxiv_1703_10014/ContinuousDependence.lean` | `Papers.arxiv_1703_10014.continuous_dependence_on_compact_subhorizon`, `Papers.arxiv_1703_10014.continuous_dependence_retarded_fde`, `Papers.arxiv_1703_10014.continuous_dependence_retarded_fde_finite` |
| Dirichlet–Jordan Fourier Summability (cited in §3 Applications 3.9, `[Z]`) | `PaperLib/Analysis/Fourier/Summability/DirichletJordan.lean` | `AddCircle.tendstoUniformly_circlePartialSum_of_norm_fourierCoeff_le`, `AddCircle.tendstoUniformly_circlePartialSum_of_boundedVariationOn_normedSpace`, `FourierSeries.realFourierPartialSum_eq_re_circlePartialSum`, `FourierSeries.tendstoUniformly_realFourierPartialSum_of_boundedVariationOn` |
| §3 Applications 3.9 (`main.tex` lines 453–479) | `Papers/arxiv_1703_10014/FourierODEApplication.lean` | `Papers.arxiv_1703_10014.realFourierPartialSum_two_pi_eq`, `Papers.arxiv_1703_10014.tendstoContinuously_trigFourierPartialSum_of_boundedVariationOn`, `Papers.arxiv_1703_10014.autonomousScalarField`, `Papers.arxiv_1703_10014.exists_isNoncontinuableFDESolIco_autonomousScalarField_periodic`, `Papers.arxiv_1703_10014.fourier_partial_sum_ode_approximation`, `Papers.arxiv_1703_10014.fourier_partial_sum_scalar_ode_approximation` |
| Source Statement Discrepancy Counterexamples | `Papers/arxiv_1703_10014/Errata.lean` | `Papers.arxiv_1703_10014.strictBallCounterField_counterexample`, `Papers.arxiv_1703_10014.riccatiHorizon_counterexample`, `Papers.arxiv_1703_10014.peanoPeriodicBV_counterexample` |
| Non-Degenerate Intended-Domain Witnesses | `Papers/arxiv_1703_10014/Witnesses.lean` | `Papers.arxiv_1703_10014.tendstoContinuously_riccatiSeqField`, `Papers.arxiv_1703_10014.witness_riccati_finite_horizon_nonvacuous`, `Papers.arxiv_1703_10014.witness_retarded_fde_r1_n2_nonvacuous`, `Papers.arxiv_1703_10014.witness_fourier_ode_absSinHalf_nonvacuous` |
| Paper Umbrella | `Papers/arxiv_1703_10014.lean` | Re-exports all modules of `Papers/arxiv_1703_10014/` |
