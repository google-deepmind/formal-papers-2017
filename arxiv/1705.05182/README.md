# Asymptotic Behavior for the Radial Eigenvalues of $p$-Laplacian in Certain Annular Domains

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:1705.05182v1` (`arXiv:1705.05182v1`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

**Paper**: Anderson L. A. de Araujo, *Asymptotic behavior for the radial eigenvalues of p-Laplacian in certain annular domains*, `arXiv:1705.05182v1` (`arXiv:1705.05182v1`, 2017).

None.

## Source & Attribution

- **Title**: *Asymptotic behavior for the radial eigenvalues of p-Laplacian in certain annular domains*
- **Author(s)**: Anderson L. A. de Araujo
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1705.05182 (`arXiv:1705.05182v1` / `arXiv:1705.05182v1`); arXiv math.SP (2017)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, intermediate lemmas, propositions, theorems, and proofs in the compiled source `main.tex` (`arXiv:1705.05182v1`, lines 1–652; excluding the author's `%`-commented draft block at lines 256–316) are formalized inside `namespace Papers.arxiv_1705_05182` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and zero unproved conjecture or preprint hypotheses:

1. **Annular Dirichlet $p$-Laplacian & Radial Reduction (Section 1, Eqs. (1.1)–(1.3))**:
   - The Euclidean annulus $\Omega_{R,\overline{R}} = \{x \in \mathbb{R}^N : R < \lVert x\rVert < \overline{R}\}$ (`annularDomain`), weak Sobolev Dirichlet $p$-Laplacian eigenpairs in $W^{1,p}_0(\Omega_{R,\overline{R}})$ defined via `TauCeti.PDE.pLaplacePairing` and bridged to `TauCeti.PDE.IsWeakPLaplaceDirichletSol` (`IsWeakAnnularPLaplaceEigenpair`, `isWeakAnnularPLaplaceEigenpair_iff_isWeakPLaplaceDirichletSol`), and classical $C^2$ Dirichlet Laplacian eigenpairs when $p = 2$ (`IsClassicalAnnularLaplaceEigenpair`).
   - Bidirectional equivalence between radial weak $W^{1,p}_0(\Omega_{R,\overline{R}})$ eigenpairs and one-dimensional half-linear Dirichlet eigenpairs of $(r^{N-1}\lvert u'(r)\rvert^{p-2}u'(r))' + \lambda r^{N-1}\lvert u(r)\rvert^{p-2}u(r) = 0$ on $[R, \overline{R}]$ (`isWeakAnnularPLaplaceEigenpair_annularRadialW1p0_iff`), yielding the spectral equality $\lambda_k = \lambda_k^{\mathrm{rad}}$ (`radialODEEigenvalue_eq_radialPDEEigenvalue`), unindexed spectral exhaustion (`setOf_exists_isRadialODESolOn_eq`, `setOf_exists_weakAnnularRadial_eq`), and exact nodal count $k - 1$ (`ncard_zeros_of_radialPDEEigenvalue_sol`).
2. **Change of Variables to $(0, 1)$ & Zhang's Eigenvalue Estimate (Section 1, Eqs. (1.4)–(1.8))**:
   - Subcritical ($1 < p < N$) algebraic-power transformation (`subcritT`, `subcritR`, `subcritWeight`) and critical ($p = N$) logarithmic transformation (`critT`, `critR`, `critWeight`), unified via `annularWeight`.
   - Proof that $q_{R,\overline{R}} \in C^1([0, 1])$ is strictly positive and strictly increasing on $[0, 1]$, preserves exact interior zero counts $k - 1$, and identifies $\lambda_k(R, \overline{R})$ across Eqs. (1.1), (1.3), and (1.4) (`annularEigenvalue_eq_radialODEEigenvalue`, `annularEigenvalue_eq_radialPDEEigenvalue`), together with unindexed exhaustion and nodal characterization (`setOf_exists_unitAnnularDirichlet_eq`, `ncard_zeros_of_annularEigenvalue_sol`), $0 < \lambda_1 < \lambda_2 < \dots \to \infty$ (`annularEigenvalue_pos`, `strictMono_annularEigenvalue`, `tendsto_annularEigenvalue_atTop`), and Zhang's two-sided integral estimate in terms of $\pi_p$ (`Real.zhangPiP`, `zhang_bounds_annularEigenvalue`, `zhang_bounds_radialPDEEigenvalue`).
3. **Lin's Lemma & Expanding-Annulus Asymptotics (Sections 1–3, Lemma 1.1, Theorem 1.2, Section 3)**:
   - Lin's Lemma (`lin_lemma`, Lemma 1.1): $\lim_{R \to +\infty} \lambda_{k,j}(R, R + 1) = (j\pi)^2$ for all angular modes $\alpha_k = k(k + N - 2)$ and radial modes $j \ge 1$, plus $k = 0$ consistency with the radial $p = 2$ eigenvalues (`linEigenvalue_zero_eq_annularEigenvalue`, `linEigenvalue_zero_eq_radialPDEEigenvalue`).
   - Theorem 1.2(i) (`theorem_1_2_i_qBar`, `theorem_1_2_i`, Eqs. (1.9)–(1.11)): when $N = p$, $\lim_{R \to +\infty} \bar{q}_\pm(R, R + 1) = 1$ and $\lim_{R \to +\infty} \lambda_k(R, R + 1) = (k\pi_p)^p$ (`Real.zhangPiP`), matching the $k$-th eigenvalue of $(|v'|^{p-2}v')' + \lambda |v|^{p-2}v = 0$ on $(0, 1)$ (Eq. (1.11)).
   - Theorem 1.2(ii) (`theorem_1_2_ii_qBar`, `theorem_1_2_ii`, Eqs. (1.12)–(1.14)): when $p = 2$ and $N \ge 3$, $\lim_{R \to +\infty} \bar{q}_\pm(R, R + 1) = 1$ and $\lim_{R \to +\infty} \lambda_k(R, R + 1) = (k\pi)^2$, matching the $k$-th eigenvalue of $v'' + \lambda v = 0$ on $(0, 1)$ (Eq. (1.14)).
   - Section 3 Additional Results (`section_3_qBar_tendsto`, `section_3_eigenvalue_tendsto`, Eqs. (3.1)–(3.2)): when $p = r + 1$ and $N = 2r + 1$ ($r \ge 1$, matching the standing regime $1 < p \le N$), $\lim_{R \to +\infty} \bar{q}_\pm(R, R + 1) = 1$ and $\lim_{R \to +\infty} \lambda_k(R, R + 1) = (k\pi_p)^p = (\pi_{r+1} k)^{r+1}$.

## Module Map

### Paper Modules (`Papers/arxiv_1705_05182/`)
- `Papers/arxiv_1705_05182/AnnularPDE.lean`: annular domain geometry, weak Sobolev $p$-Laplacian (`TauCeti.PDE.pLaplacePairing`, `TauCeti.PDE.IsWeakPLaplaceDirichletSol`) & classical $p = 2$ Laplacian formulations, and radial PDE–ODE equivalence.
- `Papers/arxiv_1705_05182/ChangeOfVariables.lean`: radial-to-$(0, 1)$ coordinate diffeomorphisms, weight regularity/monotonicity/endpoint formulas, and nodal ODE equivalence.
- `Papers/arxiv_1705_05182/RadialSpectrum.lean`: radial PDE, 1D radial ODE, and unit-interval eigenvalue sequences, unindexed spectral exhaustion, nodal count characterizations, and Zhang's inequality.
- `Papers/arxiv_1705_05182/Asymptotics.lean`: Lin's lemma, Theorem 1.2(i)–(ii), Section 3 odd-dimensional family asymptotics, and concrete joint non-vacuity checks.

### Shared Prerequisite Modules (`PaperLib/Analysis/ODE/`)
- `PaperLib/Analysis/ODE/LinearDirichlet.lean`: 1D linear Dirichlet Sturm–Liouville Prüfer shooting, spectral exhaustion, Liouville transformation, and radial expanding-interval asymptotics.
- `PaperLib/Analysis/ODE/HalfLinearDirichlet/Basic.lean`: divergence-form weighted half-linear ODE predicates, energy integration by parts, quasi-derivative Cauchy uniqueness, and `Real.zhangPiP`.
- `PaperLib/Analysis/ODE/HalfLinearDirichlet/WeightedPrufer.lean`: generalized $p$-Prüfer phase-amplitude shooting, level-crossing barriers, node counting, and strict parameter monotonicity.
- `PaperLib/Analysis/ODE/HalfLinearDirichlet/Spectrum.lean`: backward Prüfer uniqueness, Dirichlet eigenvalue sequence `ODE.halfLinearDirichletEig`, spectral exhaustion & nodal characterization, constant-weight spectrum, and Zhang's two-sided integral bounds.
