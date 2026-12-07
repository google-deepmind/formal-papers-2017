# About Nodal Systems for Lagrange Interpolation on the Circle

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:1705.06802v1` (*About Nodal systems for Lagrange interpolation on the circle*). All declarations live inside `namespace Papers.arxiv_1705_06802` and are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

### 1. Boundary Non-Vanishing Hypothesis in Theorem 3 (and Corollary 1, Theorem 7)

- **Source Location**: `main.tex` (`arXiv:1705.06802v1`), Section 2, Theorem 3 (`main.tex:167-175`), and its downstream uses in Section 2, Corollary 1 (`main.tex:180-186`), Section 3, Corollary 2 (`main.tex:227-236`) and Theorem 5 (`main.tex:262-269`), and Section 4, Theorem 6 (`main.tex:300-306`) and Theorem 7 (`main.tex:316-321`).
- **Statement in Source**: Theorem 3 assumes that $\nu$ is a finite positive Borel measure on $[0, 2\pi]$ in the Szegő class whose Szegő function $D(z)$ has an analytic extension across $\{|z| = 1\}$ (i.e., to a disk $B(0, R)$ with $R > 1$), and concludes that there exist positive constants $A, B_1, B_2, L$ such that for all sufficiently large $n$ and every $z \in \mathbb{T}$,
  - (i) $|\omega_n(z, \tau)| \le A$,
  - (ii) $B_1 \le |\omega_n'(z, \tau)| / n \le B_2$, and
  - (iii) $(|\omega_n(z, \tau)|^2 / n^2) \sum_{j=1}^n |z - z_j|^{-2} \le L$,
  where $\{z_j\}_{j=1}^n$ are the zeros of the para-orthogonal polynomial $\omega_n(z, \tau) = \phi_n(z) + \tau \phi_n^*(z)$ ($|\tau| = 1$).
- **Note**: Analyticity of the extension of $D(z)$ to a neighborhood of $\{|z| \le 1\}$ prevents zeros inside $\{|z| < 1\}$ (since the Szegő function is zero-free on the open unit disk), but does not prevent $D(z)$ from vanishing on the boundary $\mathbb{T} = \{|z| = 1\}$. When $D(z)$ has a zero on $\mathbb{T}$, the uniform bounds in Theorem 3 can fail:
  - Consider the trigonometric weight $w(\theta) = |1 - e^{i\theta}|^2 = 2(1 - \cos\theta) \ge 0$ on $\mathbb{T}$. It satisfies $\int_0^{2\pi} \log w(\theta)\,d\theta = 0 > -\infty$ (so the measure belongs to the Szegő class) and has Szegő function $D(z) = 1 - z$, which extends analytically to all of $\mathbb{C}$ and vanishes at $z = 1 \in \mathbb{T}$.
  - Its monic orthogonal polynomials on $\mathbb{T}$ are $\Phi_n(z) = \sum_{k=0}^n \frac{k+1}{n+1} z^k$.
  - For $\tau = 1$, the para-orthogonal polynomials are
    $$\omega_n(z, 1) = \Phi_n(z) + \Phi_n^*(z) = \frac{n+2}{n+1} \sum_{k=0}^n z^k,$$
    whose zeros are the $n$ nontrivial $(n+1)$-st roots of unity $z_j = e^{2\pi i j / (n+1)}$ ($j = 1, \dots, n$).
  - Evaluating at $z = 1 \in \mathbb{T}$ gives $|\omega_n(1, 1)| = n + 2 \to \infty$ (violating conclusion (i)) and $\sum_{j=1}^n |1 - e^{2\pi i j / (n+1)}|^{-2} = \frac{n(n+2)}{12}$, so
    $$|\omega_n(1, 1)|^2 \sum_{j=1}^n \frac{1}{|1 - z_j|^2} = \frac{n(n+2)^3}{12} \sim \frac{1}{12} n^4,$$
    which grows strictly faster than $L n^2$ for every $L > 0$ (violating conclusion (iii)).
- **Lean Counterexample & Amended Statement**:
  - Counterexample: `Papers.arxiv_1705_06802.theorem_3_szego_boundary_zero_counterexample` in [`Errata.lean`](Papers/arxiv_1705_06802/Errata.lean) formally verifies the exact formulas for $\Phi_n$ and $\omega_n(\cdot, 1)$ on this $D(z) = 1 - z$ witness and proves unboundedness of $|\omega_n(1, 1)| = n + 2$ (violating conclusion (i)).
  - Amended statement: `Papers.arxiv_1705_06802.theorem_3_para_orthogonal_bounds` in [`SzegoBounds.lean`](Papers/arxiv_1705_06802/SzegoBounds.lean) (and its downstream corollaries via `IsSzegoAnalyticNonvanishing`) adds the explicit boundary non-vanishing hypothesis `∀ z : ℂ, ‖z‖ ≤ 1 → D z ≠ 0`, matching the Nevai–Totik (1989) exponential-decay criterion where analyticity of $D(z)^{-1}$ on a neighborhood of $\{|z| \le 1\}$ requires $D(z) \ne 0$ on $\{|z| \le 1\}$. In Section 3 and Theorem 6, the hypothesis $w(x)\sqrt{1 - x^2} > 0$ on $[-1, 1]$ guarantees $D(z) \ne 0$ on $\{|z| \le 1\}$ automatically.

### 2. Pure Absolute Continuity Hypothesis in Theorem 3 (and Corollary 1, Theorem 7)

- **Source Location**: `main.tex` (`arXiv:1705.06802v1`), Section 2, Theorem 3 (`main.tex:167-175`), Section 2, Corollary 1 (`main.tex:180-186`), and Section 4, Theorem 7 (`main.tex:316-321`).
- **Statement in Source**: Theorem 3, Corollary 1, and Theorem 7 assume only that $\nu$ is a finite positive Borel measure on $[0, 2\pi]$ in the Szegő class whose Szegő function $D(z)$ has an analytic extension to $|z| > 1$, without explicitly stating that the singular part $\nu_s$ vanishes.
- **Note**: In the Lebesgue decomposition $d\nu(\theta) = w(\theta)\frac{d\theta}{2\pi} + d\nu_s(\theta)$, the Szegő function $D(z)$ depends only on the absolutely continuous density $w$. Allowing a nontrivial singular component $\nu_s \ne 0$ leaves $D(z)$ unchanged while preventing exponential decay of the Verblunsky coefficients and breaking conclusion (ii) of Theorem 3. For example, for $\nu = \frac{d\theta}{2\pi} + \delta_1$, the density is $w \equiv 1$ with entire non-vanishing Szegő function $D(z) \equiv 1$, yet the monic orthogonal polynomials are $\Phi_n(z) = z^n - \frac{1}{n+1}\sum_{k=0}^{n-1} z^k$ and the para-orthogonal polynomials for $\tau = 1$ satisfy $\omega_n'(1, 1) = \frac{n}{n+1}$, so $|\omega_n'(1, 1)| / n = \frac{1}{n+1} \to 0$, violating the lower bound $B_1 \le |\omega_n'(z, \tau)| / n$ for every $B_1 > 0$.
- **Amended Statement**: `Papers.arxiv_1705_06802.IsSzegoAnalyticNonvanishing` in [`ParaOrthogonal.lean`](Papers/arxiv_1705_06802/ParaOrthogonal.lean) (used in Theorem 3, Corollary 1, and Theorem 7) specifies pure absolute continuity ($\nu_s = 0$) via `μ = TauCeti.circleDensityMeasure (fun z ↦ ‖D z‖ ^ 2)`. In Section 3 and Theorem 6, the Szegő-transformed measure $d\nu(\theta) = \frac{1}{2} w(\cos\theta) |\sin\theta|\,d\theta$ is already purely absolutely continuous.

### 3. Endpoint $2\pi$-Periodicity and Real-Valuedness in Section 4 (Theorems 6 and 7)

- **Source Location**: `main.tex` (`arXiv:1705.06802v1`), Section 4, Theorem 6 (`main.tex:300-306`) and Theorem 7 (`main.tex:316-321`).
- **Statement in Source**: Theorem 6 assumes that $f$ is a real continuous function on $[0, 2\pi]$ with modulus of continuity $\lambda(f, \delta) = o(\delta^{1/2})$, and Theorem 7 assumes that $f$ is a continuous function on $[0, 2\pi]$ with $\lambda(f, \delta) = o(\delta^{1/2})$, without stating endpoint periodicity $f(0) = f(2\pi)$ (and without explicitly repeating real-valuedness in Theorem 7). Both proofs define a continuous function $F(e^{i\theta}) = f(\theta)$ on $\mathbb{T}$ and set $\tau(\theta) = \Re(L_{-p(n), q(n)}(F; e^{i\theta}))$.
- **Note**:
  - Every real trigonometric polynomial $\tau(\theta) = a_0 + \sum_{k=1}^m (a_k \cos(k\theta) + b_k \sin(k\theta))$ satisfies $\tau(0) = \tau(2\pi)$, so uniform convergence on $[0, 2\pi]$ requires $f(0) = f(2\pi)$. Without this hypothesis, $f(\theta) = \theta$ is continuous on $[0, 2\pi]$ with $\lambda(f, \delta) \le \delta = o(\delta^{1/2})$, yet $\sup_{\theta \in [0, 2\pi]} |\tau(\theta) - \theta| \ge \pi$ for every real trigonometric polynomial $\tau$.
  - Taking the real part $\Re(L_{-p(n), q(n)}(F; e^{i\theta}))$ preserves the interpolation conditions $\tau(\theta_j) = f(\theta_j)$ and uniform convergence to $f$ precisely when $f$ is real-valued, matching the proof of Theorem 7.
- **Amended Statements**: `Papers.arxiv_1705_06802.theorem_6_symmetric_trig_interpolation` and `Papers.arxiv_1705_06802.theorem_7_para_orthogonal_trig_interpolation` in [`TrigInterpolation.lean`](Papers/arxiv_1705_06802/TrigInterpolation.lean) take `f : ℝ → ℝ` together with explicit endpoint periodicity `hf_per : f 0 = f (2 * Real.pi)` (and Theorem 7 uses `IsSzegoAnalyticNonvanishing ν` per Notes 1–2).

## Source & Attribution

- **Title**: *About Nodal systems for Lagrange interpolation on the circle*
- **Author(s)**: E. Berriochoa, A. Cachafeiro, J. M. García Amor
- **Copyright**: Copyright © 2017 E. Berriochoa, A. Cachafeiro, J. M. García Amor (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1705.06802 (`arXiv:1705.06802v1`); arXiv math.CA (2017)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Explicit Formalization Hypotheses

Every theorem, corollary, unnumbered orthogonal-polynomial identity, and Remark 1 in Sections 2–4 of `arXiv:1705.06802v1` is formalized and proved unconditionally under standard Lean axioms (the brief illustrative Remarks 2 and 3, which mention special-case Bernstein–Szegő and Chebyshev-family examples from external references without defining those classes in `main.tex`, are intentionally omitted). The explicit formalization hypotheses recorded in `## Formalization Notes` are:

1. **Boundary non-vanishing and pure absolute continuity in Theorem 3, Corollary 1, and Theorem 7**: `IsSzegoAnalyticNonvanishing` requires `μ` to be purely absolutely continuous ($\nu_s = 0$) with an analytic extension $D(z)$ non-vanishing on `{z : ℂ | ‖z‖ ≤ 1}` (see Notes 1–2 and [`Errata.lean`](Papers/arxiv_1705_06802/Errata.lean)).
2. **Endpoint $2\pi$-periodicity and real-valuedness in Theorems 6 and 7**: `f : ℝ → ℝ` is assumed to satisfy `f 0 = f (2 * Real.pi)` on `[0, 2π]` (see Note 3).

## Section-to-Module Mapping

| Source Section & Item (`arXiv:1705.06802v1`) | Lean Module | Key Declarations |
|---|---|---|
| §2: Laurent spans `Λ_{-p,q}`, Eqs. (1)–(3), nodal polynomials `W_n(z)`, Lagrange basis & interpolant `L_{-p,q}(F; z)` | [`Defs.lean`](Papers/arxiv_1705_06802/Defs.lean) | `laurentSpan`, `nodalPoly`, `laurentLagrangeBasis`, `laurentLagrangeInterp`, `circleModulus`, `intervalModulus`, `periodModulus`, `IsLittleOHalf`, `IsBigOPower`, `IsAdmissibleCircleNodes` |
| §2: Jackson approximation, Theorem 2, Remark 1, Theorem 1 | [`CircleConvergence.lean`](Papers/arxiv_1705_06802/CircleConvergence.lean) | `exists_laurentSpan_norm_sub_le`, `theorem_2_laurent_lagrange_convergence`, `remark_1_roots_of_unity_littleO`, `theorem_1_roots_of_unity_convergence` |
| §2: Para-orthogonal polynomials `ω_n(z, τ)`, simple unimodular zeros (Jones–Njåstad–Thron 1989), Nevai–Totik decay (Nevai–Totik 1989) | [`ParaOrthogonal.lean`](Papers/arxiv_1705_06802/ParaOrthogonal.lean) | `paraOrthogPoly`, `paraOrthogPoly_eval_root_norm_eq_one`, `derivative_paraOrthogPoly_eval_root_ne_zero`, `exists_paraOrthogPoly_nodes`, `IsSzegoAnalyticNonvanishing`, `nevai_totik_geometric_decay` |
| §2: Theorem 3 & Corollary 1 | [`SzegoBounds.lean`](Papers/arxiv_1705_06802/SzegoBounds.lean) | `theorem_3_para_orthogonal_bounds`, `isAdmissibleCircleNodes_paraOrthog`, `corollary_1_para_orthogonal_convergence` |
| §2: Boundary-zero counterexample for Theorem 3 | [`Errata.lean`](Papers/arxiv_1705_06802/Errata.lean) | `szegoBoundaryZeroWeight`, `szegoBoundaryZeroMeasure`, `theorem_3_szego_boundary_zero_counterexample` |
| §3: Upper-semicircle nodal lift & Theorem 4 | [`IntervalInterpolation.lean`](Papers/arxiv_1705_06802/IntervalInterpolation.lean) | `polyLagrangeInterp`, `upperCircleLift`, `realPolyToSymmLaurent`, `pairedCircleNodes`, `theorem_4_interval_lagrange_convergence` |
| §3: Szegő transformation & Szegő identity (Szegő 1975, `main.tex:239`, `main.tex:253`) | [`SzegoTransform.lean`](Papers/arxiv_1705_06802/SzegoTransform.lean) | `IsAnalyticPositiveSzegoWeight`, `szegoCircleMeasure`, `intervalWeightInner`, `IsIntervalMOPS`, `isSzegoAnalyticNonvanishing_szegoCircleMeasure`, `isIntervalMOPS_unique`, `szego_identity_mu1` |
| §3: García Amor identities (García Amor 2003, `main.tex:254-255`: `dμ₂`, `dμ₃`) | [`GarciaIdentities.lean`](Papers/arxiv_1705_06802/GarciaIdentities.lean) | `garcia_identity_mu2`, `garcia_identity_mu3` |
| §3: García Amor identity (García Amor 2003, `main.tex:256`: `dμ₄`) | [`GarciaIdentityMu4.lean`](Papers/arxiv_1705_06802/GarciaIdentityMu4.lean) | `garcia_identity_mu4` |
| §3: Corollary 2 & Theorem 5 (Eq. (4), items (i)–(iii)) | [`SzegoInterval.lean`](Papers/arxiv_1705_06802/SzegoInterval.lean) | `corollary_2_szego_interval_convergence`, `theorem_5_modified_szego_interval_convergence_i`, `theorem_5_modified_szego_interval_convergence_ii`, `theorem_5_modified_szego_interval_convergence_iii` |
| §4: Trigonometric interpolation — Theorem 6 & Theorem 7 | [`TrigInterpolation.lean`](Papers/arxiv_1705_06802/TrigInterpolation.lean) | `IsRealTrigPolyOfDegree`, `symmetricTrigNodes`, `theorem_6_symmetric_trig_interpolation`, `theorem_7_para_orthogonal_trig_interpolation` |
