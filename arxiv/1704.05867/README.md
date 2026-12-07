# A note on integrating products of linear forms over the unit simplex

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Giuliano Casale, *A note on integrating products of linear forms over the unit simplex* (`arXiv:1704.05867v5`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Scope

Every formalizable compiled definition, identity, recurrence relation, and explicit formula in `7359967.tex` (`arXiv:1704.05867v5`) is formalized in `namespace Papers.arxiv_1704_05867` under standard Lean axioms:

- **Section 1 & Appendix A (`Defs.lean`, `GeneratingFunction.lean`, `SimplexIntegral.lean`)**:
  - Product-form closed queueing network state space $\mathcal{S}$ (using discrete nonnegative integers $\mathbb{N}^{n \times d}$ as required by the factorials in Eqs. 13–14), station loads $k_i$, processing rates $\mu_{ij} = \theta_{ij}^{-1} k_i^{-1}$ with monotonicity, unnormalized state weights, equilibrium probabilities $\mathbb{P}(\boldsymbol{k})$ (Eq. 13), and normalizing constant $G(\boldsymbol{\theta}, \boldsymbol{N})$ (Eq. 14).
  - Unit simplex $\Delta \subset \mathbb{R}^n$, Lebesgue simplex measure $dm$, simplex integral $J(\boldsymbol{\theta}, \boldsymbol{N})$ (Eq. 1), and Dirichlet monomial integration.
  - Generating function $T(z_1, \dots, z_d) = \prod_{i=1}^n (1 - \sum_{j=1}^d z_j \theta_{ij})^{-1}$ (Eq. 2), its formal power series coefficient equality with $G(\boldsymbol{\theta}, \boldsymbol{N})$, and its analytic geometric expansion.
  - Equivalence $J(\boldsymbol{\theta}, \boldsymbol{N}) = \frac{N_1! \cdots N_d!}{(N + n - 1)!} G(\boldsymbol{\theta}, \boldsymbol{N})$ (Eq. 3).
- **Section 2.1 (`Recurrence.lean`)**:
  - Convolution Algorithm recurrence (Eq. 4), termination conditions ($G(\cdot, \boldsymbol{0}) = 1$ and $G(\emptyset, \boldsymbol{N}) = 0$ for $\boldsymbol{N} \neq \boldsymbol{0}$), and Buzen's $d = 1$ specialization.
  - Recurrence by Chain Algorithm (RECAL) identity (Eq. 5).
  - Method of Moments matrix recurrence (Eq. 6), joint Convolution–RECAL basis identities, explicit single-class $(n+1)\times(n+1)$ system, $N$-step uniqueness under invertibility, and duplicated-station row-coincidence degeneracy.
- **Section 2.2.1 (`ExplicitSingleClass.lean`)**:
  - Divided difference characterization $G(\boldsymbol{\theta}, N) = [\theta_1, \dots, \theta_n] x^{N+n-1}$ and Koenigsberg's formula (Eq. 7).
  - Bertozzi–McKenna confluent formula for repeated parameters (Eq. 8) and its reduction to Koenigsberg's formula when all multiplicities equal $1$.
- **Section 2.2.2 (`ExplicitMultiClass.lean`, `ExplicitEulerian.lean`)**:
  - Multivariate polarization identity and explicit multi-class formula (Eq. 9), together with a counterexample showing that per-column distinctness alone does not prevent vanishing weighted-row denominators and the sharp weighted-row distinctness repair.
  - Confluent multi-class formula (Eq. 10), both in fixed-row multiplicity form and in an unconditional per-$\boldsymbol{t}$ form valid for all matrices $\boldsymbol{\theta} \in \mathbb{R}^{n \times d}$ and population vectors $\boldsymbol{N} \in \mathbb{N}^d$.
  - Eulerian-type alternating-sum explicit formula (Eq. 11) for $G(\boldsymbol{\theta}, \boldsymbol{N})$ and the corresponding simplex integral formula for $J(\boldsymbol{\theta}, \boldsymbol{N})$.

Out of scope: the cited general BCMP theorem background in Appendix A Eq. (12) (`7359967.tex:350–355`, summarizing Baskett–Chandy–Muntz–Palacios [BasCMP75] with unspecified discipline-dependent factors $f_i(\boldsymbol{k}_i)$ before specializing to the closed model in Eqs. 13–14), commented-out non-compiled LaTeX (such as the commented RGF section at `7359967.tex:111–122`), and prose-only conclusion remarks. One minor repairable hypothesis refinement for Eq. (9) is documented with a formal counterexample and repairs in [Formalization Notes](#formalization-notes).

## Module Map

| File | Contents | Key Declarations |
| :--- | :--- | :--- |
| `Papers/arxiv_1704_05867/Defs.lean` | Core definitions (Section 1, Appendix A, Eqs. 13–14) | `stateSpace`, `stateWeight`, `normalizingConstant`, `stationaryProb`, `sum_stationaryProb_eq_one`, `unitSimplex`, `simplexMeasure`, `simplexIntegral`, `generatingFunction`, `generatingSeries` |
| `Papers/arxiv_1704_05867/GeneratingFunction.lean` | Generating function expansions (Eq. 2) | `coeff_generatingSeries_eq_normalizingConstant`, `generatingFunction_eq_prod_tsum`, `generatingSeries_mul_last_stationFactor` |
| `Papers/arxiv_1704_05867/SimplexIntegral.lean` | Simplex integration & equivalence (Eqs. 1, 3) | `integral_unitSimplex_prod_pow`, `integral_unitSimplex_one`, `simplexIntegral_eq_normalizingConstant`, `normalizingConstant_eq_simplexIntegral` |
| `Papers/arxiv_1704_05867/Recurrence.lean` | Recurrence algorithms (Eqs. 4–6) | `normalizingConstant_convolution`, `normalizingConstantOne_buzen`, `normalizingConstant_recal`, `mom_basis_convolution_recal`, `momMatrixA1_mulVec_momBasis1`, `mom_unique_of_isUnit_det` |
| `Papers/arxiv_1704_05867/ExplicitSingleClass.lean` | Single-class explicit formulas (Eqs. 7–8) | `normalizingConstantOne_eq_dividedDifference`, `normalizingConstantOne_eq_koenigsberg`, `normalizingConstantOne_eq_bertozziMcKenna`, `bertozziMcKennaRHS_all_one_eq_koenigsberg` |
| `Papers/arxiv_1704_05867/ExplicitMultiClass.lean` | Multi-class explicit formulas (Eqs. 9–10) | `normalizingConstant_eq_polarization`, `normalizingConstant_eq_explicit1`, `eq_explicit1_col_distinct_insufficient`, `normalizingConstant_eq_confluentMultiClass`, `normalizingConstant_eq_confluentMultiClass_unconditional` |
| `Papers/arxiv_1704_05867/ExplicitEulerian.lean` | Eulerian explicit formula (Eq. 11) | `sum_simplexLattice_alternating_prod_pow`, `normalizingConstant_eq_explicit2`, `simplexIntegral_eq_explicit2` |

## Source & Attribution

- **Title**: *A note on integrating products of linear forms over the unit simplex*
- **Author(s)**: Giuliano Casale
- **Copyright**: Copyright © 2017 Giuliano Casale (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1704.05867 (`arXiv:1704.05867v5`); arXiv cs.PF (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

This section records a minor, repairable hypothesis clarification identified in the compiled LaTeX source (`7359967.tex`, `arXiv:1704.05867v5`) of Giuliano Casale, *A note on integrating products of linear forms over the unit simplex*, accompanied by a formal counterexample and sharp repairs proved under standard Lean axioms in `namespace Papers.arxiv_1704_05867`.

### 1. Per-column distinctness hypothesis in Eq. (9)

- **Location**: `7359967.tex:145` (immediately following Eq. 9) in `arXiv:1704.05867v5`.
- **Printed statement**: "This expression holds assuming that $\theta_{ij}$ values for given $j$ are all distinct, otherwise the following generalized expression based on (8) should be used."
- **Clarification**: Distinctness within each column $j$ (i.e., $i \mapsto \theta_{ij}$ injective for every $j$) does not guarantee that the weighted row sums $\tilde{\theta}_i(\boldsymbol{t}) = \sum_{j=1}^d t_j \theta_{ij}$ are pairwise distinct for every nonzero $\boldsymbol{t}$ with $\boldsymbol{0} \le \boldsymbol{t} \le \boldsymbol{N}$. When a collision $\tilde{\theta}_i(\boldsymbol{t}) = \tilde{\theta}_k(\boldsymbol{t})$ ($i \neq k$) occurs at a nonzero $\boldsymbol{t} \le \boldsymbol{N}$, the denominator $\prod_{k \neq i} \sum_{j=1}^d t_j (\theta_{ij} - \theta_{kj})$ vanishes and the single-class Koenigsberg inner sum cannot be applied directly. (Likewise, the $\boldsymbol{t} = \boldsymbol{0}$ summand has vanishing denominator and drops out when $N = \sum_{j=1}^d N_j > 0$ since $G(\boldsymbol{0}, N) = 0$; at $\boldsymbol{N} = \boldsymbol{0}$, $G(\boldsymbol{\theta}, \boldsymbol{0}) = 1$ whereas the totalized Eq. 9 sum evaluates to $0$.)
- **Formal counterexample**:
  - `Papers.arxiv_1704_05867.eq_explicit1_col_distinct_insufficient` (`Papers/arxiv_1704_05867/ExplicitMultiClass.lean`): with $n = 2$, $d = 2$, strictly positive matrix $\boldsymbol{\theta} = \begin{pmatrix} 1 & 2 \\ 2 & 1 \end{pmatrix}$, and $\boldsymbol{N} = (1, 1)$, both columns are strictly distinct, yet at the nonzero vector $\boldsymbol{t} = (1, 1) \le \boldsymbol{N}$ both weighted rows equal $3$, causing the denominator to vanish (yielding $G(\boldsymbol{\theta}, \boldsymbol{N}) = 13$ while the totalized Eq. 9 right-hand side equals $-14$).
- **Repairs**:
  1. For Eq. (9), require $N = \sum_{j=1}^d N_j > 0$ and injectivity of the weighted row map $i \mapsto \sum_{j=1}^d t_j \theta_{ij}$ for every nonzero $\boldsymbol{t}$ with $\boldsymbol{0} \le \boldsymbol{t} \le \boldsymbol{N}$, proved in `Papers.arxiv_1704_05867.normalizingConstant_eq_explicit1_erase_zero`, `Papers.arxiv_1704_05867.normalizingConstant_eq_explicit1`, and `Papers.arxiv_1704_05867.simplexIntegral_eq_explicit1`.
  2. For arbitrary $\boldsymbol{\theta} \in \mathbb{R}^{n \times d}$ and $\boldsymbol{N} \in \mathbb{N}^d$ without any distinctness assumption, group the weighted rows $\tilde{\theta}_i(\boldsymbol{t})$ by their distinct values and multiplicities per $\boldsymbol{t}$ via the Bertozzi–McKenna confluent formula (Eq. 8 / Eq. 10), proved unconditionally in `Papers.arxiv_1704_05867.normalizingConstant_eq_confluentMultiClass_unconditional` and `Papers.arxiv_1704_05867.simplexIntegral_eq_confluentMultiClass_unconditional` (alongside the fixed-row multiplicity version `Papers.arxiv_1704_05867.normalizingConstant_eq_confluentMultiClass`).
