# Almost-linear time decoding algorithm for topological codes (`arXiv:1709.06218`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of the mathematical definitions, decoding algorithms,
correctness theorems, and worst-case complexity bounds from Nicolas Delfosse and Naomi H.
Nickerson, *"Almost-linear time decoding algorithm for topological codes"* (`arXiv:1709.06218`),
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All mathematical definitions, theorems, algorithms, and worst-case complexity bounds in
Sections 1–4 and Appendix A—together with Section 5's Weighted Growth decoder
(`weightedGrowthDecoder`) and its Theorem 1 correctness (`weightedGrowthDecoder_correct`)—are
formalized without `sorry` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), reusing `PaperLib`'s `QuantumCoding.CSSCode` and `QuantumCoding.CSSCode.toricCode2D`
together with `CslibFrontier`'s concrete `Batteries.UnionFind` Tarjan inverse-Ackermann amortized
analysis (`Cslib.DataStructure.DisjointSet.UnionFind.tarjanUniformAmortized`,
`tarjan_run_correct`, and `spanningForestEdges`). The Section 5 prose remark on linear-time
implementation of Weighted Growth (`main.tex:747`) and the empirical Monte Carlo threshold and
C-implementation runtime simulations in Sections 5–6 and Appendix B (`main.tex:748-784, 865-885`)
are outside the formal proof scope.

## Source & Attribution

- **Title**: *Almost-linear time decoding algorithm for topological codes*
- **Author(s)**: Nicolas Delfosse, Naomi H. Nickerson
- **Copyright**: Copyright © 2017 Nicolas Delfosse, Naomi H. Nickerson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1709.06218 (`arXiv:1709.06218v1`); DOI: https://doi.org/10.22331/q-2021-12-02-595
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

All declarations live in `namespace Papers.arxiv_1709_06218`:

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_1709_06218/Ackermann.lean` | Appendix A Tarjan Ackermann function `A(i, j)` (`tarjanAckermann`), inverse Ackermann `α(n)` (`tarjanAlpha`), closed forms (`A(1,j) = 2^j`, `A(2,j) = 2↑↑j`, `A(3,4) = 2↑↑65536`), practical bounds (`α(n) ≤ 3` for `n ≤ 10 ^ 80`), and bridge to `CslibFrontier`'s `Nat.inverseAckermann`. |
| `Papers/arxiv_1709_06218/Defs.lean` | Section 1 graph CSS code carrier `GraphCSSCode` backed by `QuantumCoding.CSSCode`, `edgeIndicator`, `syndromeSet`, `erasureGraph`, half-edge subdivision (`GraphCSSCode.HalfEdge`, `subdivGraph`, `halfEdgeGraph`), and Kitaev's `q × q` 2D toric code (`toricCode2DGraph`, backed by `QuantumCoding.CSSCode.toricCode2D`). |
| `Papers/arxiv_1709_06218/Peeling.lean` | Section 2 **Lemma 1** (`exists_error_subset_syndrome_iff_even_card`, `exists_error_subset_syndrome_iff_allClustersEven`), spanning forest extraction, and the linear-time leaf-peeling erasure decoder (`peelingDecoder`, `peelingDecoderSteps_le`, `peelingDecoder_correct_of_no_logical`). |
| `Papers/arxiv_1709_06218/ClusterGrowth.lean` | Half-edge cluster growth, bounded-forest invariants (`HasBoundedForest`, `BipartiteFrontier`), and **Algorithm 1** (`syncValidate`, `naiveUFDecoder`, `naiveUFDecoder_syndrome`). |
| `Papers/arxiv_1709_06218/Theorem1.lean` | Section 3 **Theorem 1** (`naiveUFDecoder_correct`, `naiveUFDecoder_correct_of_distENat`, `naiveUFDecoder_correct_purePauli`, `naiveUFDecoder_correct_pureErasure`, `naiveUFDecoder_correct_toricCode2D`), Section 5 **Weighted Growth** decoder (`weightedGrowthDecoder`, `weightedGrowthDecoder_correct`), and boundary sharpness (`theorem1_tight_toricCode2D`). |
| `Papers/arxiv_1709_06218/WeightedUnion.lean` | Section 4.1 weighted-union `O(n log n)` relabeling lemma (`WeightedUnionTable.totalRelabels_le`), three-valued edge support table (`SupportState`, `growVerticesSupport`, unconditional equivalence `supportToHalfEdges_growVerticesSupport_eq_syncGrowStep`), `O(1)`-splice boundary lists (`BList`), and Tarjan-accounted `Batteries.UnionFind` wrappers (`ufFind`, `ufUnion`). |
| `Papers/arxiv_1709_06218/UnionFindDecoder.lean` | **Algorithm 2** state (`UFDecoderState`), cluster merging (`ufMergeEdge`), initialization (`ufInit`), root deduplication (`ufDedupeOddRoots`), boundary pruning (`ufPruneOddRoots`), and invariant framework (`CoreInv`, `RoundInv`, `ufInit_roundInv`). |
| `Papers/arxiv_1709_06218/UnionFindComplexity.lean` | **Algorithm 2** while-loop (`ufGrowRound`, `ufValidateAux`, `ufDecoder`), round preservation (`ufGrowRound_roundInv`), functional equivalence with Algorithm 1 (`ufDecoder_eq_naiveUFDecoder`), Theorem 1 inheritance (`ufDecoder_correct`), two-round boundary bound (`ufSyndromeValidate_growCount_le_two`), worst-case `O((|V| + |E|) · α(|V|))` step bounds (`ufDecoderTotalSteps_le_inverseAckermann`, `ufDecoderTotalSteps_le_tarjanAlpha`), and 2D toric code `O(N · α(N))` / practical linear (`≤ 266 * N` for `N ≤ 10 ^ 80`) complexity bounds. |
| `Papers/arxiv_1709_06218/Witnesses.lean` | Intended-domain joint non-vacuity witnesses on Kitaev's `5 × 5` 2D toric code (`[[50, 2, 5]]`) with `t = 2` erasures and `s = 1` non-erased Pauli `Z`-error. |

## Formalization Notes

- **Boundary vertices in Weighted Growth (`Theorem1.lean`, `WeightedUnion.lean`)**: Following the paper's definition of a boundary vertex (`main.tex:579-580`, a vertex incident to at least one edge not yet in the grown erasure), `GraphCSSCode.clusterBoundarySize` counts cluster vertices incident to at least one edge `e ∉ G.fullEdges H`—matching `GraphCSSCode.isBoundaryVertex` on `G.supportToHalfEdges sup` (`clusterBoundarySize_supportToHalfEdges`) so that half-grown odd clusters maintain strictly positive boundary size (`clusterBoundarySize_pos_of_odd`).
- **Union-Find data-structure accounting (`WeightedUnion.lean`, `UnionFindComplexity.lean`)**: Section 4.1's weighted-union-by-size `O(n log n)` relabeling bound is proved on `WeightedUnionTable`, while Algorithm 2's concrete `Batteries.UnionFind` implementation (`ufUnion`) and spanning-forest step trace (`ufSpanningForestSteps`) reuse `CslibFrontier`'s union-by-rank with path compression and `spanningForestEdges` to establish the Tarjan `O(N · α(N))` worst-case bound (`ufDecoderTotalSteps_le_tarjanAlpha`).
- **Inverse Ackermann at `n = 0` (`Ackermann.lean`)**: Appendix A defines `α(n) = min { i | A(i, 4) ≥ log₂ n }` (`main.tex:845`); `tarjanAlpha` uses `Nat.clog 2 n` so `tarjanAlpha 0 = 0` and `tarjanAlpha_le_iff_realLogb` guards `1 ≤ n` to match `Real.logb 2 n ≤ A(i, 4)` cleanly.

## Paper-to-Lean Mapping

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_1709_06218` |
| :--- | :--- |
| Section 1 (`sec:background`, `main.tex:251-299`) | `GraphCSSCode`, `edgeIndicator`, `GraphCSSCode.syndromeSet`, `GraphCSSCode.HalfEdge`, `GraphCSSCode.halfEdgeGraph`, `toricCode2DGraph` |
| Section 2, Lemma 1 (`lemma:erasure_decoding_parity_condition`, `main.tex:337-342`) | `GraphCSSCode.exists_error_subset_syndrome_iff_even_card`, `GraphCSSCode.exists_error_subset_syndrome_iff_allClustersEven` |
| Section 2, Peeling erasure decoder (`main.tex:312-335`) | `GraphCSSCode.peelingDecoder`, `GraphCSSCode.peelingDecoder_subset`, `GraphCSSCode.peelingDecoder_syndrome`, `GraphCSSCode.peelingDecoderSteps_le`, `GraphCSSCode.peelingDecoder_correct_of_no_logical` |
| Section 2, Algorithm 1 (`algo:uf_naive`, `main.tex:372-400`) | `GraphCSSCode.syncGrowStep`, `GraphCSSCode.syncValidate`, `GraphCSSCode.naiveUFDecoder`, `GraphCSSCode.naiveUFDecoder_syndrome` |
| Section 3, Theorem 1 (`theo:UF_perf`, `main.tex:429-459`) | `GraphCSSCode.naiveUFDecoder_correct`, `GraphCSSCode.naiveUFDecoder_correct_of_distENat`, `GraphCSSCode.naiveUFDecoder_correct_purePauli`, `GraphCSSCode.naiveUFDecoder_correct_pureErasure`, `naiveUFDecoder_correct_toricCode2D`, `theorem1_tight_toricCode2D` |
| Section 4.1, Weighted-union `O(n log n)` lemma (`main.tex:502-511`) | `WeightedUnionTable`, `WeightedUnionTable.Valid.relabels_le_log`, `WeightedUnionTable.totalRelabels_le` |
| Section 4.2–4.3, Support table, boundary lists & Algorithm 2 (`algo:uf_linear`, `main.tex:562-727`) | `SupportState`, `GraphCSSCode.growVerticesSupport`, `GraphCSSCode.supportToHalfEdges_growVerticesSupport_eq_syncGrowStep`, `BList`, `UFDecoderState`, `GraphCSSCode.ufSyndromeValidate`, `GraphCSSCode.ufDecoder`, `GraphCSSCode.ufDecoder_eq_naiveUFDecoder`, `GraphCSSCode.ufDecoder_correct` |
| Section 4.3, Two-round bound & worst-case `O(N · α(N))` complexity (`main.tex:648-674`, `main.tex:209-215`) | `GraphCSSCode.ufSyndromeValidate_growCount_le_two`, `GraphCSSCode.ufSyndromeValidate_pruneCount_le_three`, `GraphCSSCode.ufSpanningForestSteps_le`, `GraphCSSCode.ufDecoderTotalSteps_le_inverseAckermann`, `GraphCSSCode.ufDecoderTotalSteps_le_tarjanAlpha`, `ufDecoder_toricCode2D_correct`, `ufDecoder_toricCode2D_complexity`, `ufDecoder_toricCode2D_linear_practical` |
| Section 5, Weighted Growth decoder (`sec:weighted_growth`, `main.tex:730-750`) | `GraphCSSCode.clusterBoundarySize`, `GraphCSSCode.clusterBoundarySize_pos_of_odd`, `GraphCSSCode.weightedGrowthStep`, `GraphCSSCode.weightedGrowthValidate`, `GraphCSSCode.weightedGrowthDecoder`, `GraphCSSCode.weightedGrowthDecoder_correct`, `weightedGrowthDecoder_correct_toricCode2D` |
| Appendix A, Ackermann & inverse Ackermann (`main.tex:817-863`) | `tarjanAckermann`, `tarjanAlpha`, `tarjanAckermann_one_left`, `tarjanAckermann_two_left`, `tarjanAckermann_three_four`, `tarjanAlpha_le_iff`, `tarjanAlpha_le_iff_realLogb`, `tarjanAlpha_le_three_of_le`, `tarjanAlpha_le_three_of_le_ten_pow_eighty`, `inverseAckermann_le_tarjanAlpha_add_three` |
| Section 6 & Appendix B (`main.tex:751-784`, `865-882`) | Empirical Monte Carlo threshold and runtime plots (outside formal proof scope). |
