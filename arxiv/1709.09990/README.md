# Computing Treewidth on the GPU (`arXiv:1709.09990`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, exact algorithms, optimizations, probabilistic
Bloom-filter bounds, Minor-Min-Width lower bounds, and $(x, y)$-loop-unnesting state machine
equivalence from Tom C. van der Zanden and Hans L. Bodlaender, *"Computing Treewidth on the GPU"*
(`arXiv:1709.09990`).

All formalized results are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms. Empirical GPU/CPU
hardware timing benchmarks reported in Tables 1–6 (Sections 4.1–4.5) are runtime measurements
outside formal proof scope.

## Source & Attribution

- **Title**: *Computing Treewidth on the GPU*
- **Author(s)**: Tom C. van der Zanden, Hans L. Bodlaender
- **Copyright**: \Copyright{Tom C. van der Zanden and Hans L. Bodlaender}
- **Source**: https://arxiv.org/abs/1709.09990 (`arXiv:1709.09990v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Library Reuse

This formalization builds directly on canonical carriers and theorems from `Mathlib`, `TauCeti`,
`CslibFrontier`, and `PaperLib`:

- `PaperLib.Combinatorics.GraphMinor.Treewidth`: `SimpleGraph.treewidth`, `SimpleGraph.HasTreewidthLe`,
  `SimpleGraph.IsTreeDecompositionOfWidthLe`, `treewidth_le_iff_exists_isChordal_supergraph`,
  `treewidth_le_natCard_sub_one`, `treewidth_mono`, `Iso.treewidth_eq`.
- `PaperLib.Combinatorics.GraphMinor.Contraction`: `SimpleGraph.contractEdge`, `SimpleGraph.contractProj`,
  `SimpleGraph.quotientGraph`, `SimpleGraph.IsConnectedSetoid`,
  `IsConnectedSetoid.isMinor_quotientGraph`, `IsMinor.treewidth_le`.
- `PaperLib.Combinatorics.SimpleGraph.Chordal.Elimination`: `SimpleGraph.IsPerfectElimination`,
  `SimpleGraph.IsChordal.exists_isSimplicial`,
  `SimpleGraph.IsChordal.exists_two_not_adj_isSimplicial_of_ne_top`,
  `SimpleGraph.IsChordal.exists_isPerfectElimination`.
- `TauCeti.Combinatorics.SimpleGraph.Paths`: `SimpleGraph.Walk.InternallyDisjoint`.
- `CslibFrontier.DataStructure.DisjointSet.Spec`: `Cslib.DataStructure.DisjointSet.Partition`,
  `Partition.discrete`, `Partition.merge`.
- `CslibFrontier.DataStructure.ApproximateMembership.Spec`:
  `Cslib.DataStructure.ApproximateMembership.Op`, `Label`, `NoFalseNegatives`.

## Module Structure

| Module | Paper Sections | Contents |
| :--- | :--- | :--- |
| `Papers.arxiv_1709_09990.Elimination` | §1–§2 (`main.tex:89–103`) | Elimination orderings, $Q(S,v)$, elimination confluence, eliminated graphs, fill-in chordal graphs, equivalence with `SimpleGraph.treewidth` |
| `Papers.arxiv_1709_09990.Algorithm` | §3.1 (`main.tex:117–158`, Listing 1) | Computable DFS degree subroutine, pop-count bound, BFS wavefront DP, $2^{|V|}$ state-space bound, early termination at $|V|-1-k$, iterative deepening |
| `Papers.arxiv_1709_09990.Optimizations` | §3.1 (`main.tex:156`) | Clique-suffix skipping, `k + 1` internally vertex-disjoint paths safe edge addition, combined optimization exactness |
| `Papers.arxiv_1709_09990.BloomFilter` | §3.2, §4.2 (`main.tex:160–169, 231–233`) | Classical Bloom filter, atomic-OR union, linear double hashing, zero false negatives, exact zero-bit and query FP probabilities, $(m/n \ge 24, k = 17)$ bound $\le 10^{-5}$, Monte Carlo one-sided error and capacity-truncation guarantees |
| `Papers.arxiv_1709_09990.MinorMinWidth` | §3.3, §4.4 (`main.tex:171–179, 394`) | Minimum-degree and second-smallest-degree lower bounds, exact common-neighbor contraction degree updates, disjoint-set MMW, exact MMW state pruning, implicit contraction isomorphism |
| `Papers.arxiv_1709_09990.LoopUnnesting` | §4.5 (`main.tex:402–421`, Table 6) | $(x, y)$-loop unnesting 3-state machine, well-founded termination, exact semantic equivalence with Listing 1 for all budget pairs |
| `Papers.arxiv_1709_09990.Witnesses` | — | Concrete non-degenerate witnesses on $C_4$, diamond graph, $K_{2,3}$, paw graph, Bloom filter true-negatives/collisions, and Table 6 budgets |

## Results Map

| Paper Reference (`main.tex`) | Lean Declaration (`Papers.arxiv_1709_09990.*`) | Summary |
| :--- | :--- | :--- |
| §2 (`main.tex:93–101`) | `elimStepGraph_comm`, `elimFold_eq_of_mem_iff`, `elimGraphUnionIso` | Order-independence (confluence) of vertex elimination |
| §2 (`main.tex:95–103`) | `degree_elimGraph_eq_elimDeg`, `treewidth_le_iff_exists_elimOrdering`, `exists_elimOrdering_eq_treewidth` | Characterization of `SimpleGraph.treewidth` via elimination orderings and $Q(S,v)$ |
| §3.1 Listing 1 (`main.tex:130–142`) | `dfsElimDegAdj_eq_elimDeg`, `dfsElimPopsAdj_le` | Exactness and $\le |S|+1$ pop bound for the stack-based DFS degree routine |
| §3.1 Listing 1 (`main.tex:119, 123–156`) | `mem_wavefront_iff`, `wavefrontAdj_eq_wavefront`, `wavefront_card_le_choose`, `sum_wavefront_card_le_pow` | Exactness and $2^{|V|}$ state-space bound for BFS wavefront DP |
| §3.1 (`main.tex:126, 154–156`) | `wavefront_full_nonempty_iff`, `wavefront_early_nonempty_iff`, `computeTreewidthAdj_eq_treewidth`, `computeTreewidthFin_eq_treewidth` | Early termination after $|V|-1-k$ iterations and iterative deepening exactness |
| §3.1 Opt. 1 (`main.tex:156`) | `exists_elimOrdering_ending_in_clique`, `wavefrontAvoiding_early_nonempty_iff`, `computeTreewidthWithCliqueAdj_eq_treewidth` | Exactness of clique-suffix skipping |
| §3.1 Opt. 2 (`main.tex:156`) | `IsTreeDecompositionOfWidthLe.exists_common_bag_of_disjoint_paths`, `hasTreewidthLe_sup_edge_of_disjoint_paths`, `disjointPathAugment_treewidth_le_iff`, `wavefrontOptimized_nonempty_iff` | Exactness of adding edges between pairs joined by $k+1$ internally vertex-disjoint paths and combined optimizations |
| §3.2 (`main.tex:162–168`) | `BloomFilter.union_ofFinset`, `BloomFilter.mem_insertList_of_mem`, `BloomFilter.not_mem_of_query_false`, `doubleHash_zero`, `bloomTrace_noFalseNegatives` | Atomic-OR union, linear double hashing, and zero false negatives (bridged to `CslibFrontier`) |
| §3.2 (`main.tex:162, 166`) | `zeroBitCount_eq`, `zeroBitProb_eq`, `one_sub_exp_le_one_sub_zeroBitProb`, `queryFalsePositiveProb_eq`, `paper_bloom_fp_bound` | Exact zero-bit/query FP probabilities and $(1 - e^{-17n/m})^{17} \le 10^{-5}$ for $m/n \ge 24$ |
| §3.2, §4.2 (`main.tex:166, 231–233`) | `treewidth_le_of_prunedWavefront_nonempty`, `treewidth_le_of_bloomWavefront_nonempty`, `bloomWavefront_exact_of_surviving_order`, `treewidth_eq_of_exact_below_and_pruned_hit`, `le_treewidth_of_exact_empty_below` | Monte Carlo one-sided error (no underestimation) and capacity-truncation exactness/lower bounds |
| §3.3 (`main.tex:173`) | `minDegree_le_treewidth`, `secondMinDegree_le_treewidth`, `minDegree_le_secondMinDegree` | Minimum-degree and Bodlaender–Koster second-smallest-degree lower bounds |
| §3.3, §4.4 (`main.tex:177, 394`) | `degree_contractEdge_merged`, `degree_contractEdge_other_of_common_neighbor`, `degree_contractEdge_other_of_not_common_neighbor` | Exact common-neighbor degree updates under edge contraction |
| §3.3 (`main.tex:173–179`) | `minorMinWidth_le_treewidth`, `minorMinWidthSecond_le_treewidth`, `wavefrontPruned_early_nonempty_iff`, `implicitContractedGraphIso` | Soundness of disjoint-set MMW, exactness of MMW state pruning, and implicit-vs-explicit contraction equivalence |
| §4.5 (`main.tex:414–421`, Table 6) | `runUnnested_eq_wavefrontStep`, `runUnnested_budget_invariance` | Termination and exact semantic equivalence of the $(x, y)$-loop-unnesting state machine across all budgets |

## Implementation and Modeling Notes

- **Experimental benchmark tables**: Sections 1–3, 4.2, 4.4, and 4.5 contain the paper's
  mathematical definitions, exact algorithms, optimization proofs, probabilistic bounds,
  lower-bound invariants, and state-machine transformations, all of which are formalized above.
  Tables 1–6 in Sections 4.1–4.5 report empirical GPU/CPU runtime measurements on benchmark graph
  instances rather than mathematical theorems.
- **Listing 1 DFS and iterative deepening**: Listing 1 (`main.tex:130–150`) uses standard pseudocode
  shorthands for initializing the starting vertex `v` as visited in the DFS subroutine and returning
  the minimal `k` once the wavefront reaches level $|V| - 1 - k$. `dfsElimDegAdj` initializes
  `visited := {v}` and `computeTreewidthAdj` returns the least feasible `k`, matching the paper's
  mathematical specification `elimDeg G S v = |Q(S, v)|` and `G.treewidth`.
- **Concrete witnesses**: `Witnesses.lean` provides unconditional non-degenerate witnesses on $C_4$
  (`c4Graph`), the diamond graph (`witnessDiamondGraph`), $K_{2,3}$ (`k23Graph`), the paw graph
  (`pawGraph`, strictly separating `minDegree = 1 < 2 = secondMinDegree = treewidth`), a concrete
  Bloom-filter collision and true negative (`bloomFilter_nonvacuity_witness`), and all five Table 6
  loop-unnesting budget pairs (`c4Graph_loopUnnesting_witness`).
