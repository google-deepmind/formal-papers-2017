# Local Structure Theorems for Erdős–Rényi Graphs and their Algorithmic Applications (`arXiv:1709.09152v1`)

Lean 4 (`v4.36.0`) formalization of Jan Dreier, Philipp Kuinke, Ba Le Xuan, and Peter Rossmanith,
*"Local Structure Theorems for Erdős–Rényi Graphs and their Algorithmic Applications"*
(`arXiv:1709.09152v1`). All definitions, theorems, constructive counterexample, and algorithms are
verified unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
with zero `sorry`s and zero megatheorem or custom axioms.

## Source & Attribution

- **Title**: *Local Structure Theorems for Erdős–Rényi Graphs and their Algorithmic Applications*
- **Author(s)**: Jan Dreier, Philipp Kuinke, Ba Le Xuan, Peter Rossmanith
- **Copyright**: Copyright © 2017 Jan Dreier, Philipp Kuinke, Ba Le Xuan, Peter Rossmanith (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1709.09152v1 (`arXiv:1709.09152v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalized Results

All 15 compiled definitions, lemmas, theorems, and algorithms from `main.tex` (`arXiv:1709.09152v1`,
plus the nowhere-dense corollary and non-degenerate witnesses) are exported from
`Papers.arxiv_1709_09152`:

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_1709_09152` | Module |
| :--- | :--- | :--- |
| Definition 1 (Shallow topological minor, `L253-267`) | `IsShallowTopologicalMinorModel`, `IsShallowTopologicalMinor`, `shallowCliqueNum` | `Defs.lean` |
| Definition 2 (Topological grad, `L273-281`) | `topGrad`, `topGradClass` | `Defs.lean` |
| Definition 3 (Bounded expansion, `L283-288`) | `HasBoundedExpansion` | `Defs.lean` |
| Definition 4 (Locally bounded treewidth, `L290-294`) | `HasLocallyBoundedTreewidth` | `Defs.lean` |
| Definition 5 (Nowhere dense, `L296-300`) & implication (`L302-303`) | `IsNowhereDense`, `HasLocallyBoundedTreewidth.isNowhereDense` | `Defs.lean` |
| Lemma 1 (`L327-349`) | `HasShortPath`, `lemma_pathr` | `BoundedExpansion.lean` |
| Theorem 1 (`L355-408`) | `HasDenseShallowMinor`, `thm_bounded_exp_prob_ge16`, `thm_bounded_exp_prob_lt16`, `thm_bounded_exp_aas` | `BoundedExpansion.lean` |
| Lemma 2 (`L421-434`) | `numDenseInducedSubgraphs`, `lemma_num_h` | `LocalStructure.lean` |
| Lemma 3 (`L444-474`) — sharp repair & disproof of literal exponent | `neighborhoodEdgeCard`, `lcyclesConst`, `lemma_lcycles`, `log_isSubpolynomial_and_valid`, `lemma_lcycles_literal_eq_counterexample`, `lemma_lcycles_literal_counterexample` | `LocalStructure.lean`, `LCyclesCounterexample.lean` |
| Theorem 2 (`L480-512`) & Nowhere Dense Corollary (`L415-417`) | `treewidth_le_two_of_connected_card_edges_le`, `thm_locally_bounded_treewidth_aas`, `cor_nowhere_dense_aas` | `LocalStructure.lean` |
| Lemma 4 (`L579-591`) | `degCap`, `lemma_nhood_small` | `SubgraphIso.lean` |
| Theorem 3 (`L593-635`) | `IsValidAdjList`, `canonicalAdjList`, `findSubgraphAlg`, `findSubgraphAlg_correct`, `findSubgraphAlg_time_le_one`, `findSubgraphAlg_time_regime1`, `findSubgraphAlg_time_regime2`, `findSubgraphAlg_time_regime3`, `thm_findH_expected_time` | `BitmaskMatch.lean`, `TreeEmbedDP.lean`, `TreeDecomp.lean`, `UnicyclicDP.lean`, `SubgraphAlg.lean`, `SubgraphIso.lean` |
| Definition 6 (Transitive fraternal augmentation, `L661-677`) | `IsOneTransitiveFraternalAugmentation`, `IsTransitiveFraternalAugmentation` | `Defs.lean` |
| Definition 7 ($p$-centered coloring, `L679-685`) | `IsCenteredColoring`, `IsPCenteredColoring`, `isPCenteredColoring_iff_color_subset` | `Defs.lean` |
| Algorithm 1 (`L740-757`) | `symGraph`, `lowDegreeOrient`, `oneTFAStep`, `greedyColoring`, `computePCenteredColoring`, `oneTFAStep_isOneTFA`, `computePCenteredColoring_isPCenteredColoring` | `CenteredColoringAlg.lean` |

## Upstream Declarations Reused

- **`Mathlib`**: `SimpleGraph`, `SimpleGraph.Subgraph`, `SimpleGraph.Walk`, `SimpleGraph.IsTree`,
  `SimpleGraph.edist`, `SimpleGraph.dist`, `SimpleGraph.radius`, `SimpleGraph.eccent`,
  `SimpleGraph.IsContained` (`⊑`), `SimpleGraph.cycleGraph`, `SimpleGraph.pathGraph`, `Digraph`,
  `ProbabilityTheory.binomialRandomGraph` (`G(V, p)`), `MeasureTheory.Measure.real`.
- **`PaperLib`**:
  - `SimpleGraph.treewidth` and `SimpleGraph.HasTreewidthLe` (`PaperLib.Combinatorics.GraphMinor.Treewidth`)
  - `SimpleGraph.closedBallFinset` (`PaperLib.Combinatorics.SimpleGraph.GraphBurning`)
  - `PaperLib.Combinatorics.GraphMinor.Subdivision.Basic` and `PaperLib.Combinatorics.VertexSpan.Metric`
- **`Cslib`**: `Cslib.Algorithms.Lean.TimeM` (explicit tick-cost monad for deterministic runtime bounds).
- **`CslibFrontier`**: `SimpleGraph.card_edist_le_le`, `SimpleGraph.exists_adj_edist_eq_of_edist_eq_add_one`,
  and `SimpleGraph.Adj.edist_le_edist_add_one` (`CslibFrontier.Foundations.Combinatorics.SimpleGraph.Metric`).

## Formalization Notes

### 1. Lemma 3 (`main.tex:444-474`, `arXiv:1709.09152v1`): Root Vertex Count and Sharp Repair

In Lemma 3 (`main.tex:444-449`, `arXiv:1709.09152v1`), the probability that $G(n, d(n)/n)$ contains an
$r$-neighborhood with $m$ more edges than vertices is stated to be bounded by
$f(r, m)\, d(n)^{2r}\,(d(n)^{2r+1}/n)^m$. In the proof at `main.tex:460-462`, the number of vertices
spanned by $m + 1$ edges and their BFS paths to the neighborhood root $v$ is counted as at most
$2r(m + 1)$ rather than $2r(m + 1) + 1$ (omitting the root vertex $v$).

Under the paper's standing assumptions ($d(n) = n^{o(1)}$, verified for $d(n) = \log n$ in
`Papers.arxiv_1709_09152.log_isSubpolynomial_and_valid`), the literal exponent $d(n)^{2r}$ does not
hold at $r = 1, m = 1$: a butterfly graph centered at $v$ has $5 = 2 \cdot 1 \cdot 2 + 1$ vertices
and $6$ edges, and a constructive Paley–Zygmund second-moment argument shows that its occurrence
probability in $G(n, (\log n)/n)$ grows as $\Omega((\log n)^6 / n)$, exceeding
$f(1, 1)\,(\log n)^5 / n$ for every constant $f(1, 1)$ independent of $n$. This is proved
unconditionally under standard Lean axioms in both the exact-equality and at-least forms:

- `Papers.arxiv_1709_09152.lemma_lcycles_literal_eq_counterexample` (`|E(G[N_1(v)])| = |V(G[N_1(v)])| + 1`)
- `Papers.arxiv_1709_09152.lemma_lcycles_literal_counterexample` (`|E(G[N_1(v)])| ≥ |V(G[N_1(v)])| + 1`)

Counting the root vertex yields $k \le 2r(m + 1) + 1$ and the sharp repaired upper bound
`lcyclesConst r m * d ^ (2 * r + 1) * (d ^ (2 * r + 1) / n) ^ m`, proved in
`Papers.arxiv_1709_09152.lemma_lcycles`. All downstream results — Theorem 2
(`Papers.arxiv_1709_09152.thm_locally_bounded_treewidth_aas`), the nowhere-dense corollary
(`Papers.arxiv_1709_09152.cor_nowhere_dense_aas`), and Theorem 3
(`Papers.arxiv_1709_09152.thm_findH_expected_time`) — hold verbatim from the repaired bound.

### 2. Algorithmic and Scope Clarifications

- **Lemma 4 (`lemma_nhood_small`) and Theorem 3 (`thm_findH_expected_time`)**: Lemma 4 records the
  explicit asymptotic threshold $n \ge 404$ (so $\log n > 6$) and $1 \le d \le n$. Theorem 3 is
  proved in the sparse regime $d(n) = n^{o(1)}$ with eventually $1 \le d(n) \le n$ (matching
  `main.tex:575-577`), using the self-contained deterministic tick-accounted algorithm
  `findSubgraphAlg` in `Cslib.Algorithms.Lean.TimeM ℕ` (combining bounded local BFS, bitmask
  bipartite matching DP for trees and unicyclic neighborhoods, and exact backtracking fallback)
  with explicit universal constants $C = 30000$, $c_1 = 6$, $c_2 = 10$.
- **Section 5.2–5.3 (`main.tex:759-827`)**: These subsections report empirical plots and
  experimental observations on Barabási–Albert graphs without formal mathematical theorems; the
  formal definitions (transitive fraternal augmentations and $p$-centered colorings) and
  Algorithm 1 (`computePCenteredColoring`) from Section 5 are formalized and proved in full.

## Module Structure

- `Papers/arxiv_1709_09152/Defs.lean`: Section 2 & 5 definitions and locally bounded treewidth → nowhere dense.
- `Papers/arxiv_1709_09152/FiniteBernoulli.lean`: Bernoulli product equivalence, edge monotonicity, BK inequality, degree Chernoff bound.
- `Papers/arxiv_1709_09152/BoundedExpansion.lean`: Lemma 1 and Theorem 1.
- `Papers/arxiv_1709_09152/LocalStructure.lean`: Lemma 2, sharp repaired Lemma 3, treewidth-2 bound, Theorem 2, and nowhere-dense corollary.
- `Papers/arxiv_1709_09152/LCyclesCounterexample.lean`: constructive butterfly disproof of the literal Lemma 3 exponent.
- `Papers/arxiv_1709_09152/BitmaskMatch.lean`: tick-accounted list combinators and $2^m$ bitmask bipartite matching DP.
- `Papers/arxiv_1709_09152/TreeEmbedDP.lean`: computable BFS and rooted-tree injective homomorphism DP.
- `Papers/arxiv_1709_09152/TreeDecomp.lean`: BFS spanning-tree decomposition, shortest tree paths, and unicyclic cycle-hanging partition.
- `Papers/arxiv_1709_09152/UnicyclicDP.lean`: exact small-excess (`|E(N)| ≤ |V(N)|`) subgraph containment decider and runtime bound.
- `Papers/arxiv_1709_09152/SubgraphAlg.lean`: full deterministic `findSubgraphAlg`, unconditional exactness, and 3-regime runtime bounds.
- `Papers/arxiv_1709_09152/SubgraphIso.lean`: Lemma 4 and Theorem 3.
- `Papers/arxiv_1709_09152/CenteredColoringAlg.lean`: computable Algorithm 1 and $p$-centered coloring soundness proof.
- `Papers/arxiv_1709_09152/Witnesses.lean`: non-degenerate intended-domain witnesses.
- `Papers/arxiv_1709_09152.lean`: root export module.
