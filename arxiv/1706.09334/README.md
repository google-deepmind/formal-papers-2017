# Qualitative and Quantitative Monitoring of Spatio-Temporal Properties with SSTL

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Qualitative and Quantitative Monitoring of Spatio-Temporal Properties with SSTL* (`arXiv:1706.09334v4`; *LMCS* 14(4:2), 2018), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record two statement discrepancies encountered while formalizing *Qualitative and Quantitative Monitoring of Spatio-Temporal Properties with SSTL* (`arXiv:1706.09334v4`; *LMCS* 14(4:2), 2018), together with compiling Lean counterexamples in [Errata.lean](Papers/arxiv_1706_09334/Errata.lean) and the amended theorems proved in [QuantMonitor.lean](Papers/arxiv_1706_09334/QuantMonitor.lean) and [Semantics.lean](Papers/arxiv_1706_09334/Semantics.lean).

### 1. Iteration bound for the quantitative surrounded fixed-point operator (Proposition 4.7)

- **Source location**: `algo.tex`, Section 4.2 (Proposition 4.7), and `appendix.tex`, Section A.2 (`arXiv:1706.09334v4`).
- **Source statement**: Proposition 4.7 states that the iterative operator $\mathcal{X}(i, \ell)$ (Definition 4.4, formalized as `Papers.arxiv_1706_09334.chi`) reaches its fixed point in at most $d_G + 1$ iterations, where $d_G$ is the diameter of the graph $G$ (and the appendix proof assumes every shortest simple path connecting $\ell$ to its minimizer has length at most $d_G$).
- **Note**: In the presence of a hub vertex $0$ carrying a large boundary penalty $s_2(0)$, any shortest path from $\ell$ to a target vertex that passes through $0$ incurs the high value $s_2(0)$, whereas the minimizing path for $\max_{v \in \text{path}} s_2(v)$ must avoid $0$ and traverse a longer simple path of length up to $|L| - 1$. Consequently, the bound $d_G + 1$ does not hold in general under either reading of graph diameter:
  1. **Combinatorial hop diameter**: On the 6-vertex connected unit-weight graph `Papers.arxiv_1706_09334.sixBarWeightedSpace` (vertex `0` adjacent to `1..5`, plus the path `1-2-3-4-5`), every pair of distinct vertices has hop distance at most $d_G = 2$ (via `0`), yet setting $s_1(5) = 0$ (and $1$ elsewhere) and $s_2(0) = 2$ (and $0$ elsewhere) yields `chi G s₁ s₂ 3 1 = 1 ≠ 0 = surroundVal G s₁ s₂ 1` at $i = d_G + 1 = 3$; stabilization requires $4 = |L| - 2$ iterations (`Papers.arxiv_1706_09334.prop4_7_hopDiameter_counterexample` in [Errata.lean](Papers/arxiv_1706_09334/Errata.lean)).
  2. **Weighted metric diameter**: On the 5-vertex connected weighted graph `Papers.arxiv_1706_09334.fiveWeightedFanSpace` (vertex `0` adjacent to `1..4`, plus path `1-2-3-4`, all edge weights `1/3`), the weighted metric diameter is $d_G = 2/3 < 1$ (so $d_G + 1 = 5/3 < 2$ and $\lceil d_G \rceil + 1 = 2$), yet `chi G s₁ s₂ 2 1 = 1 ≠ 0 = surroundVal G s₁ s₂ 1` (`Papers.arxiv_1706_09334.prop4_7_weightedDiameter_counterexample` in [Errata.lean](Papers/arxiv_1706_09334/Errata.lean)).
- **Amended formalization**: Replacing $d_G + 1$ with `Fintype.card L - 1` yields the true and sharp stabilization bound:
  - `Papers.arxiv_1706_09334.chi_eq_surroundVal_of_ge` in [QuantMonitor.lean](Papers/arxiv_1706_09334/QuantMonitor.lean) proves `chi G s₁ s₂ i ℓ = surroundVal G s₁ s₂ ℓ` for all `i ≥ Fintype.card L - 1` on any finite weighted space `G` (without requiring connectedness).
  - `Papers.arxiv_1706_09334.chi_pathGraph_sharp` in [QuantMonitor.lean](Papers/arxiv_1706_09334/QuantMonitor.lean) exhibits path graphs on `n + 2` vertices where `chi` has not yet stabilized at iteration `n = Fintype.card L - 2`, showing `Fintype.card L - 1` cannot be lowered in general.

### 2. Lipschitz hypothesis in primary-signal perturbation correctness (Remark 3.6)

- **Source location**: `SSTL.tex`, Section 3.5 (Remark 3.6, *Correctness Property*, `arXiv:1706.09334v4`).
- **Source statement**: Remark 3.6 states that for every SSTL formula $\varphi$ and traces $\vec{x}_1, \vec{x}_2$,
  $$(\vec{x}_1, t, \ell) \models \varphi \quad \text{and} \quad \|\vec{x}_1 - \vec{x}_2\|_\infty < \rho(\varphi, \vec{x}_1, t, \ell) \implies (\vec{x}_2, t, \ell) \models \varphi.$$
- **Note**: As noted immediately afterward in Remark 3.7 (`SSTL.tex`, Section 3.5), the quantitative semantics $\rho(\mu, \vec{x}, t, \ell) = f(\vec{x}(t, \ell))$ measures robustness in the space of *secondary signals* $f(\vec{x}(t, \ell))$. When $f$ is not $1$-Lipschitz, a primary-signal perturbation strictly smaller than $\rho$ can still change the sign of $f$. Specifically, for the single-location space `Unit`, atomic map $f(u) = 2u$, and constant traces $x_1 \equiv 1$ and $x_2 \equiv -1/2$, we have $\|x_1 - x_2\|_\infty = 3/2 < 2 = \rho(\mu, x_1, 0, ())$, while $(x_2, 0, ()) \not\models \mu$ (`Papers.arxiv_1706_09334.remark3_6_primary_counterexample` in [Errata.lean](Papers/arxiv_1706_09334/Errata.lean)).
- **Amended formalization**: Both valid forms are proved in [Semantics.lean](Papers/arxiv_1706_09334/Semantics.lean):
  - `Papers.arxiv_1706_09334.boolSat_of_secondarySupDist_lt_quantSat`: the unconditional correctness bound with respect to uniform distance on the secondary atomic signals `secondarySupDist interp x₁ x₂`.
  - `Papers.arxiv_1706_09334.boolSat_of_primarySupDist_lt_quantSat`: the primary-signal correctness bound under the explicit hypothesis that each atomic map `interp a` is `1`-Lipschitz (`LipschitzWith 1 (interp a)`).

## Source & Attribution

- **Title**: *Qualitative and Quantitative Monitoring of Spatio-Temporal Properties with SSTL*
- **Authors**: Laura Nenzi, Luca Bortolussi, Vincenzo Ciancia, Michele Loreti, and Mieke Massink
- **Copyright**: Copyright © 2018 the authors (retained under the Creative Commons Attribution 4.0 International license).
- **Source**: [https://arxiv.org/abs/1706.09334v4](https://arxiv.org/abs/1706.09334v4) (`arXiv:1706.09334v4`; published in *Logical Methods in Computer Science*, Volume 14, Issue 4, paper 2 (2018), `doi:10.23638/LMCS-14(4:2)2018`).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Disclaimer of Warranties**: The original work is licensed without warranties of any kind (see Section 5 of CC BY 4.0 at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)), and this formalization is likewise provided as-is without warranties.
- **Modifications / Adaptation Notice**: All Lean 4 modules in this package (`Papers.arxiv_1706_09334.*`) and `README.md` are an AI-generated formalization adapted from the source article, translating its definitions, theorems, proofs, and case-study specifications into Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized content**:
  - Discrete spatial models (`background.tex`, §§2.1–2.2): weighted undirected graphs (Definitions 2.1–2.2, Remark 2.3), shortest-path extended metric, distance bands $L^\ell_{[d_1, d_2]}$, the quasi-discrete Čech closure operator $\mathcal{C}_E$, and the external boundary $B^+(A) = \mathcal{C}_E(A) \setminus A$ (Definition 2.4).
  - SSTL syntax and semantics (`background.tex` §2.3, `SSTL.tex` §§3.1–3.5): formula AST, derived temporal/spatial modalities ($\mathcal{F}$, $\mathcal{G}$, $\boxbox$), Boolean semantics (Definition 3.1), quantitative semantics (Definition 3.4), soundness (Remark 3.5), perturbation correctness (Remark 3.6, both secondary-signal and 1-Lipschitz primary-signal), and Lipschitz continuity preservation.
  - Boolean monitoring (`algo.tex` §4.1, `appendix.tex` §A.1): interval coverings (Definition 4.1), iterative Boolean surrounded algorithm (Algorithm 1), finite stabilization, and exact correctness (Theorem 4.2).
  - Quantitative monitoring (`algo.tex` §4.2, `appendix.tex` §A.2): time-discretized monitor and discretization error bound (Proposition 4.3), iterative fixed-point operator $\mathcal{X}$ (Definition 4.4), invariance and maximality (Lemmas A.1–A.2), finite convergence (Theorem 4.5), exactness of distance-truncated initialization (Corollary 4.6), and the sharp vertex-count iteration bound `Fintype.card L - 1` repairing Proposition 4.7.
  - Concrete examples (`SSTL.tex` §3.2 Fig. 1, §§3.3–3.5 Eqs. `(3.3)`–`(3.6)`, `caseStudy2.tex` §6.2 Eqs. `(6.1)`–`(6.5)`): exact Manhattan shortest-path distances on rectangular grids, all Figure 1 caption claims, and formal witnesses for the Turing reaction-diffusion and bike-sharing properties.
- **Outside formal scope**: Empirical Matlab/Octave ODE/PDE simulations, statistical model checking runs and plots (`stoch.tex`, `caseStudy2.tex` numerical evaluations), and the Java/`jSSTL` Eclipse plugin description (`implementation.tex`).
- **Statement repairs**: Two statement discrepancies in Proposition 4.7 and Remark 3.6 are documented with compiling Lean counterexamples in `## Formalization Notes` and proved in amended form in `QuantMonitor.lean` and `Semantics.lean`.

## Module Map

| Source section | Lean module | Key declarations |
|:--- |:--- |:--- |
| `background.tex` §§2.1–2.2 | [Space.lean](Papers/arxiv_1706_09334/Space.lean) | `WeightedSpace`, `weightedEDist`, `distBand`, `cechClosureOp`, `externalBoundary` |
| `background.tex` §2.3, `SSTL.tex` §3.2 | [Syntax.lean](Papers/arxiv_1706_09334/Syntax.lean) | `Formula`, `Formula.eventually`, `Formula.always`, `Formula.everywhere`, `Formula.untilCount`, `Formula.GridAligned` |
| `SSTL.tex` §§3.4–3.5 | [Semantics.lean](Papers/arxiv_1706_09334/Semantics.lean) | `boolSat`, `quantSat`, `quantSat_soundness`, `boolSat_of_secondarySupDist_lt_quantSat`, `boolSat_of_primarySupDist_lt_quantSat` |
| `algo.tex` §4.1, `appendix.tex` §A.1 | [BoolMonitor.lean](Papers/arxiv_1706_09334/BoolMonitor.lean) | `IsIntervalCovering`, `positiveCovering`, `negativeCovering`, `boolSurround`, `boolSurround_eq_true_iff` |
| `algo.tex` §4.2, `appendix.tex` §A.2 | [QuantMonitor.lean](Papers/arxiv_1706_09334/QuantMonitor.lean) | `quantMonitor`, `quantMonitor_error`, `chi`, `surroundVal`, `chi_fixedpoint`, `chi_eq_surroundVal_of_ge`, `quantSat_surrounded_eq_surroundVal`, `chi_pathGraph_sharp` |
| `algo.tex` §4.2, `SSTL.tex` §3.5 | [Errata.lean](Papers/arxiv_1706_09334/Errata.lean) | `prop4_7_hopDiameter_counterexample`, `prop4_7_weightedDiameter_counterexample`, `remark3_6_primary_counterexample` |
| `SSTL.tex` §§3.2–3.5, `caseStudy2.tex` §6.2 | [Examples.lean](Papers/arxiv_1706_09334/Examples.lean) | `gridWeightedSpace`, `fig1_*`, `spotFormula`, `spotFormationFormula`, `patternFormula`, `pertFormula`, `turing_*_witness`, `bssPhi1`–`bssPsi3`, `bss_witness` |
