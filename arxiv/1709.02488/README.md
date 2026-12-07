# Stochastic Basis Adaptation and Spatial Domain Decomposition for PDEs with Random Coefficients

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record three formula discrepancies encountered when formalizing the compiled
source `JUQ_StochDD_revision_final.tex` of `arXiv:1709.02488v1`
(Ramakrishna Tipireddy, Panos Stinis, and Alexandre M. Tartakovsky, *Stochastic basis adaptation
and spatial domain decomposition for PDEs with random coefficients*): one regime-wide aliasing
discrepancy in Subsection 3.4, Eq. (28) when applied to Subsection 3.3's zero-padded collocation
estimator for $p \ge 2$ and $r < d$, and two local typographical discrepancies in Subsection 4.1,
Eq. (32) and Subsection 5.3, line 583. Each item cites the exact compiled location in
`arXiv:1709.02488v1` (under `siamonline0516.cls` global equation numbering Eqs. (1)–(58)), explains
the mathematical discrepancy, points to a compiling Lean counterexample on canonical carriers
satisfying the paper's assumptions, and records the corresponding proved statements under standard
Lean axioms.

---

### 1. Zero-Padding Collocation Aliasing vs. Orthogonal Truncation (Subsection 3.4, Eq. (28))

- **Source location**: `JUQ_StochDD_revision_final.tex`, lines 263–270, Subsection 3.4 (Eq. (28)),
  together with Subsection 3.3, lines 241–254 (Eqs. (24) and (26)), in `arXiv:1709.02488v1`.
- **Note**: In Subsection 3.4, Eq. (28) passes from the unaliased orthogonal $L^2(\gamma^d)$
  truncation residual
  $$u(x,\boldsymbol{\xi}) - \Bigl(\tilde{u}^{A_s}_0(x) + \sum_{\mathcal{I}_1} \tilde{u}_{\mathcal{I}_1}(x)\,\psi_{\mathcal{I}_1}(\tilde{\boldsymbol{\eta}}^s)\Bigr) = \sum_{\mathcal{I}_{12}} \tilde{u}_{\mathcal{I}_{12}}\,\psi_{\mathcal{I}_{12}}(\tilde{\boldsymbol{\eta}}^s,\hat{\boldsymbol{\eta}}^s) + \sum_{\mathcal{I}_2} \tilde{u}_{\mathcal{I}_2}\,\psi_{\mathcal{I}_2}(\hat{\boldsymbol{\eta}}^s)$$
  on line 266 (row 2 of Eq. (28)) to $u(x,\boldsymbol{\xi}) - \tilde{u}^{A_s}(x,\tilde{\boldsymbol{\eta}}^s)$
  on line 267 (row 3 of Eq. (28)). When $\tilde{u}^{A_s}$ is computed via the non-intrusive reduced
  collocation rule of Eqs. (24)–(26)
  ($\boldsymbol{\xi}_q^s = [A_s^{-1}]_r \tilde{\boldsymbol{\eta}}_q^s = A_s^T(\tilde{\boldsymbol{\eta}}_q^s, \mathbf{0})$),
  every discarded coordinate $\hat{\boldsymbol{\eta}}^s$ is evaluated at $0$ rather than integrated
  against $\mathcal{N}(0, I_{d-r})$. While $H_k(0) = 0$ for odd $k$, even-order probabilists'
  Hermite polynomials satisfy $H_{2m}(0) \neq 0$ (for example, $\psi_2(0) = H_2(0)/\sqrt{2} = -1/\sqrt{2}$),
  so throughout the intended reduced-order nonlinear regime $r < d$ and $p \ge 2$, discarded modes
  in $\mathcal{I}_{12} \cup \mathcal{I}_2$ with even tail multi-indices alias into lower-order
  reduced collocation coefficients, and rows 3–4 of Eq. (28) do not hold for the zero-padded
  collocation estimator.
- **Lean counterexample**: In `Papers/arxiv_1709_02488/BasisAdaptation.lean`,
  `Papers.arxiv_1709_02488.collocReducedPC_quadraticTail_ne_zero` and
  `Papers.arxiv_1709_02488.collocReducedPC_quadraticTail_error_ne_sum` instantiate $d = 2$,
  $r = 1$, $p = 2$, orthogonal matrix $A_s = I_2$, exact 3-point Gauss–Hermite quadrature
  (`gaussHermite3PiNodes 1`, `gaussHermite3PiWeights 1`, exact up to degree $5 \ge 2p$), and the
  pure tail quadratic mode $u(\boldsymbol{\xi}) = \psi_{(0,2)}(\boldsymbol{\xi}) = (\xi_2^2 - 1)/\sqrt{2}$,
  proving that `orthReducedPC` vanishes while `collocReducedPC` evaluates identically to
  $-1/\sqrt{2} \neq 0$, so `u - collocReducedPC` differs everywhere from the $\mathcal{I}_{12} \cup \mathcal{I}_2$ sum.
- **Formalized statements**:
  - `Papers.arxiv_1709_02488.pcExpansion_sub_orthReducedPC` and
    `Papers.arxiv_1709_02488.l2Error_pcExpansion_sub_orthReducedPC` prove the exact
    $\mathcal{I}_{12} \cup \mathcal{I}_2$ decomposition and Parseval $L^2(\gamma^d)$ error formula
    for the $L^2(\gamma^d)$-orthogonal reduced expansion `orthReducedPC` (rows 1–2 of Eq. (28)).
  - `Papers.arxiv_1709_02488.pcExpansion_sub_collocReducedPC_self` and
    `Papers.arxiv_1709_02488.collocReducedPC_one_eq_orthReducedPC` prove that `collocReducedPC`
    is exact at $r = d$ (Eq. (27)) and coincides with `orthReducedPC` for $p = 1$.
  - `Papers.arxiv_1709_02488.collocReducedPC_eq_orthReducedPC_add_aliasing` derives the exact
    closed-form aliasing correction relating `collocReducedPC` and `orthReducedPC` for general
    $r \le d$ and $p \ge 0$.

---

### 2. Interior Dirichlet Subproblem Right-Hand Side (Subsection 4.1, Eq. (32))

- **Source location**: `JUQ_StochDD_revision_final.tex`, line 326, Subsection 4.1 (Eq. (32)),
  in `arXiv:1709.02488v1`.
- **Note**: In Eq. (32), the interior Dirichlet subproblem `(D_i)` is printed as
  $$K^s_{II} u^{s,n+1/2}_I + K^s_{I\Gamma} u^{s,n+1/2}_\Gamma = f^s_\Gamma \quad \text{in } D_s,$$
  with interface forcing $f^s_\Gamma$ on the right-hand side instead of the interior forcing $f^s_I$
  from the first block row of Eq. (31) (line 319) and Eq. (40) (line 381). Because the Schur
  right-hand side is $g^s_\Gamma = f^s_\Gamma - K^s_{\Gamma I}(K^s_{II})^{-1} f^s_I$ (line 354),
  eliminating $u^{s,n+1/2}_I$ yields the Schur residual identity
  $r_\Gamma = -(g_\Gamma - S_\Gamma u^n_\Gamma)$ (Eq. (36), line 361) only when `(D_i)` uses
  $f^s_I$ (and requires $\dim I_s = \dim \Gamma_s$ even to be dimensionally well-typed otherwise).
- **Lean counterexample**: In `Papers/arxiv_1709_02488/NeumannNeumann.lean`,
  `Papers.arxiv_1709_02488.nnResidual_typo_ne_neg_schurResidual` constructs a single-subdomain
  ($N_D = 1$, $R_0 = I_1$) symmetric positive-definite $2 \times 2$ block stiffness matrix
  $K = \begin{pmatrix} 2 & 1 \\ 1 & 2 \end{pmatrix}$ on `Fin 1 ⊕ Fin 1` with $f_I = 1$,
  $f_\Gamma = 0$, and $u_\Gamma^0 = 0$: `(K 0).PosDef` holds, the printed `(D_i)` equation with
  $f_\Gamma$ gives residual $0$, whereas $-(g_\Gamma - S_\Gamma u_\Gamma^0) = 1/2 \neq 0$.
- **Amended statements**: `Papers.arxiv_1709_02488.nnDirichletSolve` uses the interior forcing
  $f^s_I$, under which `Papers.arxiv_1709_02488.nnResidual_eq_neg_schurResidual`,
  `Papers.arxiv_1709_02488.nnRichardsonStep_eq_precondRichardson`, and
  `Papers.arxiv_1709_02488.norm_nnRichardson_error_le_pow` hold for arbitrary interior and
  interface dimensions.

---

### 3. Log-Normal Gaussian Parameter Formulas (Subsection 5.3, line 583)

- **Source location**: `JUQ_StochDD_revision_final.tex`, line 583, Subsection 5.3 (immediately
  following Eq. (55)), in `arXiv:1709.02488v1`.
- **Note**: For the log-normal diffusion coefficient $a(x,\omega) = \exp[g(x,\omega)]$ with
  prescribed mean $a_0(x) = 5.0$ and standard deviation $\sigma_a = 2.5$ (lines 579–583), the
  underlying Gaussian standard deviation and mean are printed on line 583 as
  $$\sigma_g = \sqrt{\ln\!\left(1 + \frac{\sigma_a}{a_0(x)^2}\right)}, \qquad g_0(x) = \ln\!\left(\frac{a_0(x)}{\sqrt{1 + \frac{\sigma_a}{a_0(x)^2}}}\right),$$
  omitting the square on $\sigma_a$ in both fractions. For $g \sim \mathcal{N}(g_0, \sigma_g^2)$,
  $\mathbb{E}[\exp g] = \exp(g_0 + \sigma_g^2/2) = a_0(x)$ holds, but
  $\mathrm{Var}(\exp g) = a_0(x)^2(\exp(\sigma_g^2) - 1) = \sigma_a$ rather than $\sigma_a^2$
  (giving $\mathrm{Var}(\exp g) = 2.5 \neq 6.25 = 2.5^2$ at the benchmark values $a_0 = 5.0$,
  $\sigma_a = 2.5$).
- **Lean counterexample**: In `Papers/arxiv_1709_02488/SteadyStateDiffusion.lean`,
  `Papers.arxiv_1709_02488.logNormal_printed_formula_erratum` proves on
  `ProbabilityTheory.gaussianReal` that for any $a_0 > 0$ and $\sigma_a \ge 0$, the printed
  parameters (`logNormalPrintedMeanG`, `logNormalPrintedSigmaG`) yield
  $\mathrm{Var}(\exp g) = \sigma_a$, and in particular at $a_0 = 5$, $\sigma_a = 5/2$ give
  $\mathrm{Var}(\exp g) = 5/2 \neq (5/2)^2$.
- **Formalized statement**: `Papers.arxiv_1709_02488.logNormal_corrected_moments` proves that the
  repaired parameters $\sigma_g = \sqrt{\ln(1 + \sigma_a^2 / a_0(x)^2)}$
  (`logNormalCorrectedSigmaG`) and $g_0(x) = \ln(a_0(x) / \sqrt{1 + \sigma_a^2 / a_0(x)^2})$
  (`logNormalCorrectedMeanG`) satisfy both $\mathbb{E}[\exp g] = a_0$ and
  $\mathrm{Var}(\exp g) = \sigma_a^2$ for every $a_0 > 0$ and $\sigma_a \in \mathbb{R}$.

## Source & Attribution

- **Title**: *Stochastic basis adaptation and spatial domain decomposition for PDEs with random coefficients*
- **Author(s)**: Ramakrishna Tipireddy, Panos Stinis, Alexandre Tartakovsky
- **Copyright**: Copyright © 2017 Ramakrishna Tipireddy, Panos Stinis, Alexandre Tartakovsky (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1709.02488 (`arXiv:1709.02488v1`); arXiv math.NA (2017)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) the mathematical constructions, spectral and polynomial-chaos identities, domain
decomposition algorithms, complexity bounds, and elliptic/Richards boundary-value problems in
Sections 2–5 of `arXiv:1709.02488v1` (`JUQ_StochDD_revision_final.tex`),
inside `namespace Papers.arxiv_1709_02488`.

- **Numerical experiments**: Empirical sparse-grid and Monte Carlo floating-point simulation tables
  and plotted curves (Tables 1–2 and Figures 1–18, such as `100,000`-sample Monte Carlo histograms
  and `Q_ξ = 8,761` sparse-grid runs) are numerical illustrations rather than analytical statements;
  the underlying PDE boundary-value problems, constitutive laws, `Q₁` finite-element stiffness
  positivity, Neumann–Neumann Schur coupling, relative `L²` error norms, and flop-count cost-ratio
  bounds (`CR > 1` generally and `CR > 100` on the `d = 10` benchmark configuration) are proved in
  Lean.
- **Point-sink forcing in Subsection 5.3 (Eq. (54))**: In `SteadyStateDiffusion.lean`, the literal
  singleton-supported forcing `centerSinkFn 240 60` (Eq. (54)) represents the zero equivalence class
  in Lebesgue `L²(D)` inside the continuous weak formulation
  `existsUnique_benchmark2DDiffusionSol_centerSink`, whereas the discrete `-1` center sink load at
  `(Lx / 2, Ly / 2)` is preserved nodally in `q1LogNormal_centerSink_nnNonIterative_solves` on
  square `Q₁` subdomain meshes.
- **Statement discrepancies**: Three formula discrepancies identified during formalization of
  `arXiv:1709.02488v1`—a regime-wide zero-padding aliasing discrepancy in Subsection 3.4, Eq. (28)
  for $p \ge 2$ and $r < d$, together with two local printed typos in Subsection 4.1, Eq. (32) and
  Subsection 5.3, line 583—are documented in `## Formalization Notes` with compiling counterexamples
  and corresponding proved theorems.

## Module Structure & Section Mapping

| Source section (`JUQ_StochDD_revision_final.tex`) | Lean module | Mathematical contents |
|:--- |:--- |:--- |
| Section 2 & opening of Section 3 (lines 91–147; Eqs. (1)–(10)) | `Papers/arxiv_1709_02488/ChaosExpansion.lean` | Product standard Gaussian measure `stdGaussianPi`, Fredholm covariance eigenpairs and Mercer kernel expansion, truncated and log-normal Karhunen–Loève fields (`truncatedKLField`, `logNormalKLField`), normalized multivariate probabilists' Hermite chaos (`hermiteChaosPoly`, `pcExpansion`, `variance_pcExpansion`, `span_hermiteChaosMvPoly_pcMultiIndexSet`), exact Gaussian quadrature projection (`IsGaussianExactQuad`, `collocationPCCoeff`, 3-point Gauss–Hermite rule `isGaussianExactQuad_gaussHermite3Pi`), and non-overlapping spatial decompositions (`IsNonOverlappingDecomp`). |
| Subsections 3.1–3.4 (lines 148–271; Eqs. (11)–(28)) | `Papers/arxiv_1709_02488/BasisAdaptation.lean` | Subdomain Gaussian part (`gaussianPartSol`, `subdomainGaussianSol`), Sirovich spatial Gram matrix `subdomainGramMatrix` and Hilbert–Karhunen–Loève eigenbasis (`exists_hilbertKL_eigenbasis`), orthogonal basis-adaptation matrix `basisAdaptMatrix`, Gaussian measure pushforward invariance (`map_adaptedGaussianVec_stdGaussianPi`), rotated chaos expansion (`pcExpansion_eq_rotatedPC`), lifted non-intrusive collocation (`liftedCollocNode`, `reducedCollocPCCoeff`), multi-index partition (`pureReducedIndices`, `mixedIndices`, `pureTailIndices`), exact orthogonal truncation error (`orthReducedPC`, `pcExpansion_sub_orthReducedPC`, `l2Error_pcExpansion_sub_orthReducedPC`), and higher-order zero-padding aliasing (`collocReducedPC_eq_orthReducedPC_add_aliasing`). |
| Subsections 4.1–4.3 (lines 273–458; Eqs. (29)–(43), Algorithms 1–2) | `Papers/arxiv_1709_02488/NeumannNeumann.lean` | Global and local subdomain interfaces (`globalInterface`, `subdomainInterface`), block SPD Schur complements (`subdomainSchur`, `globalSchurMatrix`, `posDef_globalSchurMatrix`), deterministic non-iterative Neumann–Neumann solver (`nnGlobalInterfaceSol`, `nnSubdomainInteriorSol`, `nnNonIterative_solves_all_subdomains`), iterative Neumann–Neumann block elimination, preconditioned Richardson equivalence, and general SPD spectral/Euclidean geometric convergence (`nnSubdomainNeumannSystem_iff`, `nnResidual_eq_neg_schurResidual`, `nnRichardsonStep_eq_precondRichardson`, `norm_nnRichardson_error_le_pow`), local reduced PC surrogates and `s' ≠ s` cross-subdomain quadrature projection (`localSchurPCSurrogate`, `nnCrossBasisMap`, `projectToSubdomainPC`, `stochasticNN_solves_full_dim_system`), and flop-count / cost-ratio analysis (`costRatio_gt_one`, `costRatioWithProj_gt_one`, `costRatioWithProj_benchmark_gt_hundred`). |
| Subsection 5.1 (lines 462–515; Eqs. (44)–(47)) | `Papers/arxiv_1709_02488/LinearRichards.lean` | Gardner–Russo exponential hydraulic conductivity and saturation (`gardnerConductivity`, `gardnerSaturation`), constant unsaturated diffusivity identity (`gardnerDiffusivity_eq`), closed-form existence and uniqueness for the heterogeneous 1D steady-state linear Richards BVP (`linearRichardsSol`, `isClassicalLinearRichardsSol_linearRichardsSol`, `eqOn_linearRichardsSol_of_isClassicalLinearRichardsSol`), and classical two-layer transmission characterization and interface saturation jump (`IsTwoLayerLinearRichardsSol`, `isTwoLayerLinearRichardsSol_iff_exp`, `twoLayerLinearRichards_saturation_jump`, `twoLayerLinearRichards_interface_discontinuity_witness`). |
| Subsection 5.2 (lines 517–550; Eqs. (48)–(51)) | `Papers/arxiv_1709_02488/NonlinearRichards.lean` | van Genuchten–Mualem effective saturation, water content, and relative permeability (`vanGenuchtenSe`, `vanGenuchtenTheta`, `vanGenuchtenRelPerm`), Kirchhoff integral transform (`vgKirchhoff`), exact harmonic-average flux law (`isClassicalNonlinearRichardsSol_flux_eq_harmonicAverage`), nonlinear ODE comparison principle and uniqueness (`nonlinearRichards_comparison_Icc`, `eqOn_of_isClassicalNonlinearRichardsSol`), and solvability under Pan–Wierenga soil parameters (`exists_panWierenga_nonlinearRichardsSol`). |
| Subsection 5.3 (lines 555–619; Eqs. (52)–(58)) | `Papers/arxiv_1709_02488/SteadyStateDiffusion.lean` | 2D open rectangle `rectDomain`, point-sink forcing `centerSinkFn` (`memLp_centerSinkFn`, zero `L²` class in the continuous weak form, `-1` nodal load in the `Q₁` mesh formulation), Bochner positive-semidefiniteness of the anisotropic squared-exponential covariance kernel (`rectGaussCov_posSemidef`), log-normal uniform ellipticity (`uniformlyEllipticOn_logNormalKLField`), mixed Dirichlet–Neumann Sobolev space `rectMixedDirichletSubmodule`, slice-wise Poincaré inequality (`norm_value_le_mul_norm_gradient_rectMixed`), Lax–Milgram existence, uniqueness, stability, and guarded affine boundary lift (`existsUnique_rectMixedSol`, `existsUnique_rectMixedSol_lifted`, `existsUnique_benchmark2DDiffusionSol`, `existsUnique_benchmark2DDiffusionSol_centerSink`), `Q₁` bilinear stiffness positivity and end-to-end Neumann–Neumann subdomain coupling (`posDef_q1VarStiffness2D_exp`, `q1LogNormal_nnNonIterative_solves_all_subdomains`, `q1LogNormal_centerSink_nnNonIterative_solves`), supremum-normalized relative error norms (`relL2MaxError`, `relL2MaxError_eq_div_sqrt`, `spatialStochasticL2Error_orthReducedPC`), and log-normal parameter moment identities (`logNormal_printed_formula_erratum`, `logNormal_corrected_moments`). |
