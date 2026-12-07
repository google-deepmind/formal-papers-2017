# Time-Dependent Shortest Paths in Bounded Treewidth Graphs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Glencora Borradaile and Morgan Shirley, *"Time-dependent shortest paths in bounded treewidth graphs"* (`arXiv:1706.01508`).

## Source & Attribution

- **Title**: *Time-dependent shortest paths in bounded treewidth graphs*
- **Author(s)**: Glencora Borradaile, Morgan Shirley
- **Copyright**: \Copyright{Glencora Borradaile and Morgan Shirley}
- **Source**: https://arxiv.org/abs/1706.01508 (`arXiv:1706.01508v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This formalization proves every theorem, lemma, and claim in `main.tex` unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), building on `Mathlib`, `TauCeti.Combinatorics.SimpleGraph.Connectivity.EdgeSide`, `TauCeti.Combinatorics.SimpleGraph.PathGraph`, and `PaperLib.Combinatorics.GraphMinor.Treewidth`. Two minor discrepancies in literal intermediate lemma statements (`lem:k_times_more` and `lem:kplusone_transform`) are documented in [Formalization Notes](#formalization-notes) alongside compiling counterexamples and sharp repairs that support all downstream theorems (`thm:bounds`, `thm:reduction_algorithm`, and `thm:bounds_on_algorithm`).

All declarations live in `namespace Papers.arxiv_1706_01508` and are exported via `Papers/arxiv_1706_01508.lean`.

### Module Layout

| Module | Contents |
| :--- | :--- |
| `ArrivalFunction.lean` | FIFO arrival functions (`ArrivalFn`), semiring laws, and intrinsic derivative-based breakpoints (`IsBreakpoint`, `breakpointCount`). |
| `TDGraph.lean` | Time-dependent graphs and multigraphs (`TDGraph`, `TDMultigraph`), path-length doubling (`walkMinPow`), Lemma `lem:transformations_work`, and the induced-subgraph edge invariant. |
| `PiecewiseLinear.lean` | Continuous piecewise-linear arrival functions on `[0, ∞)`, exact minimal knot sets, composition bounds, and concave lower-envelope bounds. |
| `FHSBounds.lean` | Theorem 4.4 of Foschini–Hershberger–Suri (`thm:n_to_the_log_n`), repeated-squaring walk minimization, and tight-path threshold pullbacks. |
| `FHSLemma.lean` | Lemma 4.2 of Foschini–Hershberger–Suri (`lem:k_times_more`) in sharp piece-count form plus counterexamples to the literal breakpoint phrasing. |
| `BreakpointBound.lean` | Tree-centroid balanced separators, Claim `clm:same`, and Theorem `thm:bounds`. |
| `NiceTreeDecomp.lean` | Adjacent-step nice tree decompositions, leaf pruning (Assumption A2), and Lemma `lem:path`. |
| `TreewidthReduction.lean` | Lemma `lem:kplusone_transform` (with explicit non-terminal hypothesis and counterexample without it) and Theorem `thm:reduction_algorithm`. |
| `PLList.lean` | Sorted piece-list carrier (`PLFun`) and linear-time collinear normalization (`plNormalize`). |
| `PLSweep.lean` | Linear-time two-pointer sweep algorithms for pointwise minimum (`plMin`) and composition (`plComp`). |
| `Algorithm.lean` | Concrete star-mesh reduction execution (`runReductionPL`), Theorem `thm:bounds_on_algorithm`, and a non-degenerate witness on `cycleGraph 4` (`nonvacuity_cycle4_witness`). |

## Claim-by-Claim Mapping

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_1706_01508` | Status |
| :--- | :--- | :--- |
| Lemma `lem:k_times_more` (`main.tex:178-180`) | `lem_k_times_more_repaired`, `lem_k_times_more_explicit`, `lem_k_times_more_twoParallel`; counterexamples `lem_k_times_more_counterexample_edge`, `lem_k_times_more_counterexample_triangle` | Repaired in piece counts (see Formalization Notes) |
| Theorem `thm:n_to_the_log_n` (`main.tex:185-187`) | `thm_n_to_the_log_n`, `thm_n_to_the_log_n_pieces` | Faithful (unconditional proof) |
| Theorem `thm:bounds` (`main.tex:191-193`) | `thm_bounds`, `thm_bounds_pieceCount`, `thm_bounds_linear` | Faithful (`K · n ^ (1000 · (log w)^2)`) |
| Claim `clm:same` (`main.tex:205-207`) | `clm_same`, `clm_same_breakpoints` | Faithful |
| Lemma `lem:transformations_work` (`main.tex:266-268`, Eqs. (2)–(3)) | `TDMultigraph.lem_transformations_work_parallel`, `TDMultigraph.lem_transformations_work_selfLoop`, `lem_transformations_work_starMeshSimple`, `lem_transformations_work_starMesh` | Faithful |
| Theorem `thm:reduction_algorithm` (`main.tex:283-285`) | `thm_reduction_algorithm`, `ReductionSeq` | Faithful (`n - 2` star-mesh, `≤ (n - 2) * (w + 1).choose 2` parallel) |
| Lemma `lem:path` (`main.tex:301-304`) | `lem_path` | Faithful |
| Lemma `lem:kplusone_transform` (`main.tex:310-313`) | `lem_kplusone_transform`; counterexample `lem_kplusone_transform_counterexample_two_terminals` | Repaired with non-terminal hypothesis (see Formalization Notes) |
| Theorem `thm:bounds_on_algorithm` (`main.tex:336-347`) | `thm_bounds_on_algorithm`, `thm_bounds_on_algorithm_rpow`, `thm_bounds_on_algorithm_linear`, `runReductionPL`, `nonvacuity_cycle4_witness` | Faithful (`n ^ (1015 · (log w)^2)` concrete sweep steps) |

## Formalization Notes

1. **Piece-count vs. breakpoint-count formulation of Lemma `lem:k_times_more` (`main.tex:178-180`, `arXiv:1706.01508`).**
   The rewording of Foschini, Hershberger, and Suri's Lemma 4.2 in `main.tex:179` states the multiplicative inequality directly in terms of breakpoint counts: $b^G_{(s,d)} \le K \cdot b^{G'}_{(s,d)}$, where $K$ is the total number of linear pieces across the edges of $G$ and $G'$ has linear edge arrival functions. Literally interpreted in breakpoint counts rather than piece counts (`pieceCount = breakpointCount + 1`), this inequality fails in two regimes:
   - On a single-edge graph $K_2$ where the unique edge has one interior breakpoint, $b^G_{(s,d)} = 1$ whereas every linear edge assignment on $K_2$ has $b^{G'}_{(s,d)} = 0$, giving $1 > K \cdot 0$ (`Papers.arxiv_1706_01508.lem_k_times_more_counterexample_edge`).
   - Even when $b^{G'}_{(s,d)} > 0$, on the triangle $K_3$ every linear assignment on $K_3$ yields at most $1$ interior breakpoint between $s$ and $d$ (at most two simple paths between $s$ and $d$), while a piecewise-linear assignment with $K = 16$ total pieces can produce at least $18 > 16 \cdot 1$ interior breakpoints in $A^G_{(s,d)}$ (`Papers.arxiv_1706_01508.lem_k_times_more_counterexample_triangle`).

   Reformulating the bound in terms of linear pieces (`pieceCount = breakpointCount + 1`, with multiplicative factor `totalEdgeBreakpoints + 1 ≤ K` when the graph has an edge) yields the sharp inequality proved in `Papers.arxiv_1706_01508.lem_k_times_more_repaired` (as well as the explicit and two-parallel variants `Papers.arxiv_1706_01508.lem_k_times_more_explicit` and `Papers.arxiv_1706_01508.lem_k_times_more_twoParallel`). This repaired form is exactly what is needed for the separator recurrence in `Papers.arxiv_1706_01508.thm_bounds`.

2. **Non-terminal existence hypothesis in Lemma `lem:kplusone_transform` (`main.tex:310-313`, `arXiv:1706.01508`).**
   Lemma `lem:kplusone_transform` assumes a nice tree decomposition $(T, \mathcal{X})$ of width $w$ satisfying Assumptions A1–A3 (`main.tex:291-295`, including $|T| > 1$) and concludes that there exists a non-terminal vertex $v$ removable by a $(w + 1)$-star-mesh transformation without increasing treewidth. Without an explicit assumption that $G$ contains at least one non-terminal vertex, the literal statement admits a counterexample: the edgeless two-terminal graph on `Fin 2` ($s = 0$, $d = 1$) equipped with the width-$0$ adjacent-step nice path decomposition $T = P_3$ and bags $X_0 = \{0\}$, $X_1 = \emptyset$, $X_2 = \{1\}$ satisfies A1, A2, and A3 ($|T| = 3 > 1$), yet has no non-terminal vertex (`Papers.arxiv_1706_01508.lem_kplusone_transform_counterexample_two_terminals`).

   Adding the explicit hypothesis `hnonterm : ∃ v : V, v ≠ s ∧ v ≠ d` — which automatically holds at every reduction step in `thm:reduction_algorithm` while $|V| > 2$ — restores the theorem (`Papers.arxiv_1706_01508.lem_kplusone_transform`). In the path-decomposition branch (`main.tex:318-325`), checking both path endpoints for non-terminals before choosing $v \in X_j \setminus X_{j+1}$ ensures that $v$ cannot equal the second terminal $d$.
