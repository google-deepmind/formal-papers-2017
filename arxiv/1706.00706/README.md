# Existence and nonexistence of solutions to Choquard equations (`arXiv:1706.00706v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Wanwan Wang, *"Existence and nonexistence of solutions to Choquard
equations"* (`arXiv:1706.00706v1`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s and zero extra axioms.

## Formalization Notes

All references below are to the compiled LaTeX source `main.tex`
of Wanwan Wang, *"Existence and nonexistence of solutions to Choquard equations"*,
`arXiv:1706.00706v1` (lines 1–582, ending at `\end{document}`).

### 1. Power-Remainder Brezis–Lieb Exponent (Lemma 2.1, lines 271–275)

- **Source statement (`arXiv:1706.00706v1`, Lemma 2.1, lines 271–275, citing M. Willem, *Minimax Theorems*, Lemma 1.32)**:
  For a bounded sequence $\{w_m\}$ in $L^s(\Omega)$ ($1 < s < \infty$) converging almost everywhere
  on $\Omega$ to $w$, and $1 \le r \le s$, the lemma states
  $$\lim_{m \to \infty} \int_\Omega \bigl|\,|w_m|^r - |w_m - w|^r - |w|^r\,\bigr|^{t/r}\,dx = 0$$
  for an arbitrary exponent $t > 1$.
- **Note**:
  When $t > s$, the integrand $|w|^{t}$ need not even lie in $L^1(\Omega)$, and even when
  $w \in L^\infty(\Omega)$, an $L^s(\Omega)$-bounded sequence converging almost everywhere to $w$
  can concentrate enough mass to prevent the $t/r$-power remainder from vanishing.
- **Lean counterexample**:
  In [`PowerRemainder.lean`](Papers/arxiv_1706_00706/PowerRemainder.lean),
  `Papers.arxiv_1706_00706.exists_counterexample_lemma2_1` constructs, for every dimension
  $N \ge 3$ on the unit ball $\Omega = B_1(0) \subset \mathbb{R}^N$ with $t = 4$, $s = 2$, $r = 2$,
  the sequence $w_m(x) = 1 + (m + 1)^{N/2} \mathbf{1}_{B_{(m+1)^{-1}}(0)}(x)$, which is uniformly
  bounded in $L^2(\Omega)$ and converges almost everywhere on $\Omega$ to $w = 1$, while
  $$\int_\Omega \bigl|\,|w_m|^2 - |w_m - 1|^2 - 1\,\bigr|^{4/2}\,dx = 4\,\mathrm{vol}(B_1(0)) > 0$$
  for every $m$.
- **Amended formalization**:
  Setting $t = s$ matches M. Willem, *Minimax Theorems*, Lemma 1.32, as well as the paper's sole
  application of Lemma 2.1 in Lemma 2.2 (lines 309–321, where
  $t = s = N(p + q)/(N + \alpha)$). This is proved in
  `Papers.arxiv_1706_00706.tendsto_setIntegral_abs_rpow_sub_rpow` and
  `Papers.arxiv_1706_00706.lemma2_1_brezis_lieb_power_domain`.

### 2. Individual Hardy–Littlewood–Sobolev Exponent Bounds in Nonlocal Brezis–Lieb Splitting (Lemma 2.2, lines 279–325)

- **Source statement (`arXiv:1706.00706v1`, Lemma 2.2, lines 279–325)**:
  Under the standing assumptions $N \ge 3$, $0 < \alpha < N$, and $p, q > 0$ (lines 74, 164), for
  $\frac{2(N + \alpha)}{N} < p + q < \frac{2(N + \alpha)}{N - 2}$, the lemma states that any bounded
  sequence $\{w_m\}$ in $L^{\frac{N(p+q)}{N+\alpha}}(\mathbb{R}^N)$ converging weakly in
  $L^{\frac{N(p+q)}{N+\alpha}}(\mathbb{R}^N)$ and almost everywhere on $\mathbb{R}^N$ to $w$
  satisfies
  $$\lim_{m \to \infty} \biggl( \int_{\mathbb{R}^N} (I_\alpha * |w_m|^p)|w_m|^q\,dx - \int_{\mathbb{R}^N} (I_\alpha * |w_m - w|^p)|w_m - w|^q\,dx \biggr) = \int_{\mathbb{R}^N} (I_\alpha * |w|^p)|w|^q\,dx.$$
- **Note**:
  In lines 306–311, the proof applies the Hardy–Littlewood–Sobolev inequality to $I_\alpha * |w_m|^p$
  with exponent $a = s / p$, where $s = \frac{N(p + q)}{N + \alpha}$. The Hardy–Littlewood–Sobolev
  inequality requires $a > 1$ (equivalently $\alpha p < N q$), and the symmetric pairing requires
  $b = s / q > 1$ (equivalently $\alpha q < N p$). When $\alpha p \ge N q$, the sum condition
  $\frac{2(N + \alpha)}{N} < p + q < \frac{2(N + \alpha)}{N - 2}$ can hold while $a \le 1$, and the
  splitting identity can fail.
- **Lean counterexample**:
  In [`NonlocalBrezisLieb.lean`](Papers/arxiv_1706_00706/NonlocalBrezisLieb.lean),
  `Papers.arxiv_1706_00706.exists_counterexample_lemma2_2` establishes that at
  $(N, \alpha, p, q) = (3, 2, 5, 2)$ (where $s = 21/5$ and $\alpha p = 10 > 6 = N q$), there is a
  sequence $\{w_m\}$ uniformly bounded in $L^{21/5}(\mathbb{R}^3)$ converging weakly in
  $L^{21/5}(\mathbb{R}^3)$ and almost everywhere to $w = \mathbf{1}_{B_1(0)}$ whose nonlocal
  Brezis–Lieb difference diverges at rate $(m + 2)^{4/7}$.
- **Amended formalization**:
  Adding the individual Hardy–Littlewood–Sobolev integrability conditions $\alpha p < N q$ and
  $\alpha q < N p$ yields `Papers.arxiv_1706_00706.lemma2_2_nonlocal_brezis_lieb` on
  $L^{\frac{N(p+q)}{N+\alpha}}(\mathbb{R}^N)$, and `Papers.arxiv_1706_00706.tendsto_choquardNonlocalTerm_sub_of_h1_bdd`
  establishes the splitting for bounded sequences in $H^1(\mathbb{R}^N)$ across the full
  admissible regime `IsAdmissibleChoquardExponents N α p q`.

### 3. Individual Exponent Bounds for Ground State Existence and Nonlocal Vanishing (Theorem 1.1 / Eq. (1.3), lines 218–224; Proposition 3.1, lines 339–342; Lemma 3.1, lines 345–366)

- **Source statements (`arXiv:1706.00706v1`, Theorem 1.1, Proposition 3.1, Lemma 3.1)**:
  For $N \ge 3$ and $0 < \alpha < N$, Theorem 1.1 (lines 218–224) and
  Proposition 3.1 (lines 339–342) assume $p, q > 0$ (lines 74, 164, 219) and
  $$\frac{2(N + \alpha)}{N} < p + q < \frac{2(N + \alpha)}{N - 2},$$
  and Lemma 3.1 (lines 345–366) assumes $2 \le s < \frac{2N}{N - 2}$ and
  $\frac{(N + \alpha)s}{N} < p + q < \frac{2(N + \alpha)}{N - 2}$.
- **Note**:
  In Lemma 3.1 (lines 356–360), the Hardy–Littlewood–Sobolev inequality is invoked at
  $l = \frac{p + q}{q}\frac{N}{N + \alpha}$ and $t = \frac{p + q}{p}\frac{N}{N + \alpha}$ (so
  $p t = q l = s = \frac{N(p+q)}{N+\alpha}$), which requires $l > 1$ and $t > 1$, i.e.,
  $\alpha p < N q$ and $\alpha q < N p$. More generally, pairing general Hardy–Littlewood–Sobolev
  exponents $a, b > 1$ ($\frac{1}{a} + \frac{1}{b} = 1 + \frac{\alpha}{N}$) with Sobolev embeddings
  on $H^1(\mathbb{R}^N)$ ($2 \le p a, q b \le \frac{2N}{N - 2}$), Fourier–Motzkin elimination
  (`Papers.arxiv_1706_00706.exists_hls_sobolev_exponents`) shows that controlling
  $\int_{\mathbb{R}^N} (I_\alpha * |u|^p)|u|^q\,dx$ on $H^1(\mathbb{R}^N)$ via
  Hardy–Littlewood–Sobolev and Sobolev embeddings requires the individual bounds
  $$\frac{2\alpha}{N} < p < \frac{2N}{N - 2} \quad \text{and} \quad \frac{2\alpha}{N} < q < \frac{2N}{N - 2}.$$
  Without these individual bounds, the Choquard functional need not be finite or bounded on
  $H^1(\mathbb{R}^N)$, $M_p$ can collapse to $0$ without a minimizer, and positive ground state
  solutions can fail to exist.
- **Lean counterexamples**:
  In [`Vanishing.lean`](Papers/arxiv_1706_00706/Vanishing.lean), at $(N, \alpha, p, q) = (3, 2, 1, 3)$ (where $p, q > 0$
  and $10/3 = 2(N + \alpha)/N < p + q = 4 < 2(N + \alpha)/(N - 2) = 10$, while $p = 1 \le 4/3 = 2\alpha/N$):
  - `Papers.arxiv_1706_00706.exists_counterexample_lemma3_1` constructs a bounded sequence
    $\{v_m\}$ in $H^1(\mathbb{R}^3)$ with $\sup_{z \in \mathbb{R}^3} \int_{B_1(z)} |v_m|^2\,dx \to 0$
    for which $\int_{\mathbb{R}^3} (I_2 * |v_m|)|v_m|^3\,dx \to +\infty$;
  - `Papers.arxiv_1706_00706.choquardMinValue_three_two_one_three_eq_zero` and
    `Papers.arxiv_1706_00706.not_exists_minimizer_three_two_one_three` prove $M_p = 0$ and that no
    minimizer exists;
  - `Papers.arxiv_1706_00706.not_exists_pos_choquardWeakSol_three_two_one_three` and
    `Papers.arxiv_1706_00706.not_exists_pos_choquardGroundState_three_two_one_three` prove that no
    almost-everywhere strictly positive weak solution or ground state solution exists.
- **Amended formalization**:
  Defining `Papers.arxiv_1706_00706.IsAdmissibleChoquardExponents N α p q` to include
  $2\alpha/N < p, q < 2N/(N - 2)$ alongside $2(N + \alpha)/N < p + q < 2(N + \alpha)/(N - 2)$
  yields `Papers.arxiv_1706_00706.lemma3_1_nonlocal_vanishing`,
  `Papers.arxiv_1706_00706.proposition3_1_minimizer_exists`,
  `Papers.arxiv_1706_00706.theorem1_positive_ground_state`, and
  `Papers.arxiv_1706_00706.theorem1_positive_ground_state_of_bounds`.

### 4. Positive Lagrange-Multiplier Scaling vs. Translation in Proposition 3.1 (lines 339–342)

- **Source statement (`arXiv:1706.00706v1`, Proposition 3.1, lines 339–342)**:
  Proposition 3.1 states that the constrained minimization problem $M_p$ (Eq. (1.4) / Eq. (3.1)) is
  achieved by a function $v \in H^1(\mathbb{R}^N)$, "which is a solution of (1.1) up to a
  translation."
- **Note**:
  Because Eq. (1.1) is translation-invariant whereas a minimizer $w$ of $M_p$ satisfies the
  constrained Euler–Lagrange equation
  $-\Delta w + w = \frac{M_p}{p + q}\bigl(q (I_\alpha * |w|^p)|w|^{q-2}w + p (I_\alpha * |w|^q)|w|^{p-2}w\bigr)$
  with multiplier $M_p / (p + q)$ (rather than $1$), obtaining a weak solution of Eq. (1.1) requires
  a positive scalar rescaling rather than a spatial translation.
- **Amended formalization**:
  In [`GroundState.lean`](Papers/arxiv_1706_00706/GroundState.lean),
  `Papers.arxiv_1706_00706.isChoquardWeakSol_and_groundState_of_nonneg_minimizer` proves that for
  any nonnegative minimizer $w$ of $M_p$, the positively rescaled function
  $u = \bigl(M_p / (p + q)\bigr)^{1 / (p + q - 2)} w$ is an almost-everywhere strictly positive weak
  solution and ground state of Eq. (1.1).

### 5. Local Second-Order Regularity Convention and Finite-Scale Annulus Cross Term in Section 4 (Lemma 4.1, Theorem 1.2, and Eq. (4.2), lines 253, 418, 426–441)

- **Local regularity convention (Theorem 1.2, line 253; Lemma 4.1, line 418)**:
  The manuscript states the local regularity hypothesis as $|\nabla u| \in H^1_{\mathrm{loc}}(\mathbb{R}^N)$
  and uses the full weak Hessian when forming $\nabla(\varphi(\lambda x)\, x \cdot \nabla u)$ in the
  proof of Lemma 4.1 (lines 435–440). In [`LocalVirial.lean`](Papers/arxiv_1706_00706/LocalVirial.lean), this is formalized
  as `Papers.arxiv_1706_00706.IsChoquardLocH2 u`, i.e., $u \in H^2_{\mathrm{loc}}(\mathbb{R}^N)$
  (each partial derivative $\partial_j u$ agrees locally with an $H^1(\mathbb{R}^N)$ function whose
  mixed weak derivatives are symmetric).
- **Finite-scale annulus cross term (proof of Lemma 4.1 / Eq. (4.2), line 440)**:
  Testing Eq. (1.1) against $v_\lambda(x) = \varphi(\lambda x)\, x \cdot \nabla u(x)$ (Eq. (4.2)),
  the intermediate display at finite $\lambda > 0$ writes
  $$\int_{\mathbb{R}^N} \nabla u \cdot \nabla(\varphi(\lambda x)\, x \cdot \nabla u)\,dx = \frac{2 - N}{2} \int_{\mathbb{R}^N} |\nabla u|^2 \varphi(\lambda x)\,dx - \frac{\lambda}{2} \int_{\mathbb{R}^N} |\nabla u|^2\, x \cdot \nabla\varphi(\lambda x)\,dx.$$
  Expanding $\nabla(\varphi(\lambda x)\, x \cdot \nabla u)$ by the product rule also produces the
  annulus cross term
  $$\int_{\mathbb{R}^N} (\nabla(\varphi(\lambda x)) \cdot \nabla u)(x \cdot \nabla u)\,dx$$
  supported in $\{1 \le \lambda \|x\| \le 2\}$. Including this term makes the finite-$\lambda$
  identity `Papers.arxiv_1706_00706.choquard_virial_cutoff_identity` in
  [`LocalVirial.lean`](Papers/arxiv_1706_00706/LocalVirial.lean) exact for every $\lambda > 0$, while the cross term
  converges to $0$ as $\lambda \to 0^+$ by dominated convergence (`Papers.arxiv_1706_00706.tendsto_choquard_virial_lhs`),
  leaving the $\lambda \to 0^+$ Pohozaev limit (`Papers.arxiv_1706_00706.lemma4_1_pohozaev_identity`)
  unchanged.

## Source & Attribution

- **Title**: *Existence and nonexistence of solutions to Choquard equations*
- **Author(s)**: Wanwan Wang
- **Copyright**: Copyright © 2017 Wanwan Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1706.00706v1 (`arXiv:1706.00706v1`); arXiv math.AP (2017)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and `README.md` are an AI-generated
  mathematical formalization adapted from the source preprint. No endorsement by or affiliation with
  the original authors or copyright holders is implied.

## Mathematical Scope & Verification Status

All definitions, intermediate lemmas, propositions, and main theorems of `arXiv:1706.00706v1` are
formalized in Lean 4 on whole-space Sobolev spaces $H^1(\mathbb{R}^N)$ (`TauCeti.W1p`) and Riesz
potentials (`TauCeti.rieszPotential`) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Variational setup and ground state existence (Sections 1 & 3)**:
   For $N \ge 3$, $0 < \alpha < N$, and exponents $(p, q)$ in the sharp Hardy–Littlewood–Sobolev
   and Sobolev-subcritical regime `IsAdmissibleChoquardExponents N α p q`
   ($2(N + \alpha)/N < p + q < 2(N + \alpha)/(N - 2)$ and $2\alpha/N < p, q < 2N/(N - 2)$), the
   constrained minimization problem $M_p = \inf \{ \|u\|_{H^1}^2 : \int_{\mathbb{R}^N} (I_\alpha * |u|^p) |u|^q\,dx = 1 \}$
   attains a strictly positive infimum $M_p > 0$ at a nonnegative minimizer (`proposition3_1_minimizer_exists`),
   which is strictly positive almost everywhere (`ae_pos_of_nonneg_minimizer`) and rescales to an
   almost-everywhere strictly positive ground state weak solution (`theorem1_positive_ground_state`,
   `theorem1_positive_ground_state_of_bounds`) of
   $$-\Delta u + u = q (I_\alpha * |u|^p) |u|^{q - 2} u + p (I_\alpha * |u|^q) |u|^{p - 2} u \quad \text{in } \mathbb{R}^N.$$
2. **Brezis–Lieb and concentration-compactness lemmas (Sections 2 & 3)**:
   Power-remainder Brezis–Lieb convergence (`lemma2_1_brezis_lieb_power_domain`), nonlocal
   two-exponent Brezis–Lieb splitting (`lemma2_2_nonlocal_brezis_lieb`,
   `tendsto_choquardNonlocalTerm_sub_of_h1_bdd`), and nonlocal Lions vanishing
   (`lemma3_1_nonlocal_vanishing`), accompanied by explicit sharpness counterexamples
   (`exists_counterexample_lemma2_1`, `exists_counterexample_lemma2_2`,
   `exists_counterexample_lemma3_1`) documented in `## Formalization Notes`.
3. **Nehari identity, Pohozaev identity, and nonexistence (Section 4)**:
   The whole-space Nehari identity (`choquardH1NormSq_eq_mul_nonlocal_of_isChoquardWeakSol`),
   the Pohozaev identity (`lemma4_1_pohozaev_identity`, `lemma4_1_pohozaev_identity_of_memLp`) for
   weak solutions in $H^1(\mathbb{R}^N) \cap H^2_{\mathrm{loc}}(\mathbb{R}^N)$ across all $p, q > 0$
   via regularized Riesz virial multipliers, and nonexistence of nontrivial weak solutions
   (`theorem2_nonexistence`, `theorem2_nonexistence_nonneg`) for all $p, q > 0$ when
   $p + q \ge 2(N + \alpha)/(N - 2)$ or $p + q \le 2(N + \alpha)/N$.

## Source-to-Module Mapping

| Source Location (`main.tex`, `arXiv:1706.00706v1`) | Lean Module | Key Declarations (`Papers.arxiv_1706_00706.*`) |
|:--- |:--- |:--- |
| Sec. 1, Abstract Eqs. (1)–(2), Eq. (1.1) (lines 70–215) | [`Defs.lean`](Papers/arxiv_1706_00706/Defs.lean) | `ChoquardH1`, `rieszNormConst`, `choquardRieszKernel`, `choquardRieszConv`, `choquardNonlocalTerm`, `IsAdmissibleChoquardExponents`, `choquardEnergy`, `IsChoquardWeakSol`, `IsChoquardGroundState` |
| Sec. 1, Theorem 1.1, Eq. (1.3) (lines 218–224) | [`GroundState.lean`](Papers/arxiv_1706_00706/GroundState.lean) | `isChoquardWeakSol_and_groundState_of_nonneg_minimizer`, `theorem1_positive_ground_state`, `theorem1_positive_ground_state_of_bounds` |
| Sec. 1 & 4, Theorem 1.2, Eq. (1.5) (lines 247–255, 473–482) | [`Nonexistence.lean`](Papers/arxiv_1706_00706/Nonexistence.lean) | `theorem2_nonexistence`, `theorem2_nonexistence_nonneg` |
| Sec. 2, Lemma 2.1 (lines 271–275) | [`PowerRemainder.lean`](Papers/arxiv_1706_00706/PowerRemainder.lean) | `tendsto_setIntegral_abs_rpow_sub_rpow`, `lemma2_1_brezis_lieb_power_domain`, `exists_counterexample_lemma2_1`, `tendsto_integral_mul_zero_of_bdd_Lp_ae_zero` |
| Sec. 2, Lemma 2.2 (lines 279–325) | [`NonlocalBrezisLieb.lean`](Papers/arxiv_1706_00706/NonlocalBrezisLieb.lean) | `exists_memLp_choquardRieszConv_of_hls`, `lemma2_2_nonlocal_brezis_lieb`, `tendsto_choquardNonlocalTerm_sub_of_h1_bdd`, `exists_counterexample_lemma2_2` |
| Sec. 1 & 3, Eq. (1.4) / Eq. (3.1), Proposition 3.1 (lines 228–244, 335–342, 371–407) | [`Defs.lean`](Papers/arxiv_1706_00706/Defs.lean), [`GroundStateMin.lean`](Papers/arxiv_1706_00706/GroundStateMin.lean), [`GroundStatePositivity.lean`](Papers/arxiv_1706_00706/GroundStatePositivity.lean) | `choquardMinSet`, `choquardMinValue`, `choquardMinValue_pos`, `proposition3_1_minimizer_exists`, `ae_pos_of_nonneg_minimizer` |
| Sec. 3, Lemma 3.1 (lines 345–366) | [`Vanishing.lean`](Papers/arxiv_1706_00706/Vanishing.lean) | `ballLpSup`, `tendsto_eLpNorm_zero_of_ballLpSup_zero`, `lemma3_1_nonlocal_vanishing`, `exists_counterexample_lemma3_1`, `not_exists_pos_choquardGroundState_three_two_one_three` |
| Sec. 1 & 4, Eq. (1.1) & Nehari identity (lines 161–215, 475–476) | [`NehariIdentity.lean`](Papers/arxiv_1706_00706/NehariIdentity.lean) | `locallyIntegrable_choquardNonlinearity`, `choquardWeakSol_test_bounded_compactSupport`, `integrable_prod_of_isChoquardWeakSol`, `choquardH1NormSq_eq_mul_nonlocal_of_isChoquardWeakSol` |
| Sec. 4, Lemma 4.1, Eq. (4.1), Eq. (4.2) (lines 417–471) | [`LocalVirial.lean`](Papers/arxiv_1706_00706/LocalVirial.lean), [`LocalPowerIntegrability.lean`](Papers/arxiv_1706_00706/LocalPowerIntegrability.lean), [`PohozaevPowerIBP.lean`](Papers/arxiv_1706_00706/PohozaevPowerIBP.lean), [`RegularizedVirialKernel.lean`](Papers/arxiv_1706_00706/RegularizedVirialKernel.lean), [`RegularizedVirial.lean`](Papers/arxiv_1706_00706/RegularizedVirial.lean), [`Nonexistence.lean`](Papers/arxiv_1706_00706/Nonexistence.lean) | `IsChoquardLocH2`, `choquard_virial_cutoff_identity`, `tendsto_choquard_virial_lhs`, `regularized_virial_symm_pair`, `virial_cutoff_rhs_eq_limit_pair`, `lemma4_1_pohozaev_identity`, `lemma4_1_pohozaev_identity_of_memLp` |
