# The Parameterized Complexity of Happy Colorings (`arXiv:1708.03853v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Neeldhara Misra and I. Vinod Reddy, *The Parameterized Complexity of Happy Colorings* (`arXiv:1708.03853v1`), proving all five theorems and three lemmas of the compiled paper unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *The Parameterized Complexity of Happy Colorings*
- **Author(s)**: Neeldhara Misra, I. Vinod Reddy
- **Copyright**: Copyright © 2017 Neeldhara Misra, I. Vinod Reddy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1708.03853v1 (`arXiv:1708.03853v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalized Results

Every compiled theorem and lemma in `main.tex` is formalized in `namespace Papers.arxiv_1708_03853` and exported from `Papers/arxiv_1708_03853.lean`.

| Paper item (`main.tex`) | Statement summary | Lean declaration(s) | Module |
| :--- | :--- | :--- | :--- |
| Theorem 1 (`main.tex:337-339`) | `MHV` and `MHE` are `FPT` parameterized by `(\ell + w)` (used precolors plus treewidth), and hence also by `(numColors + w)` | `Papers.arxiv_1708_03853.maxHappyVertices_mem_FPT_usedColors_add_treewidth`, `Papers.arxiv_1708_03853.maxHappyEdges_mem_FPT_usedColors_add_treewidth`, `Papers.arxiv_1708_03853.maxHappyVertices_mem_FPT_colors_add_treewidth`, `Papers.arxiv_1708_03853.maxHappyEdges_mem_FPT_colors_add_treewidth` | `TreewidthDPMHV.lean`, `TreewidthDPMHE.lean` |
| Theorem 2 (`main.tex:398-401`) | `MHV` and `MHE` are `FPT` parameterized by vertex cover number | `Papers.arxiv_1708_03853.maxHappyVertices_mem_FPT_vertexCover`, `Papers.arxiv_1708_03853.maxHappyEdges_mem_FPT_vertexCover` | `VertexCoverMHV.lean`, `VertexCoverMHE.lean` |
| Theorem 3 (`main.tex:461-463`) | `MHV` and `MHE` are `FPT` parameterized by clique modulator size (distance to clique) | `Papers.arxiv_1708_03853.maxHappyVertices_mem_FPT_cliqueModulator`, `Papers.arxiv_1708_03853.maxHappyEdges_mem_FPT_cliqueModulator` | `CliqueModulatorMHV.lean`, `CliqueModulatorMHE.lean` |
| Lemma 1 (`main.tex:499-501`) | If `\|C_U\| > d + 1` in a clique `C = G \ X` with `\|X\| = d`, every optimal `MHE` coloring is monochromatic on `C_U` | `Papers.arxiv_1708_03853.cliqueUncolored_monochromatic_of_optimal` | `CliqueModulatorLemma.lean` |
| Lemma 2 (`main.tex:527-529`) | `MHE` is `FPT` parameterized by the standard target `k` | `Papers.arxiv_1708_03853.maxHappyEdges_mem_FPT_target` | `StandardParamMHE.lean` |
| Lemma 3 (`main.tex:547-549`) | `MHV` is `FPT` parameterized by `k + \ell` (proved sharply for `k + numUsedColors` and hence for `k + numColors`) | `Papers.arxiv_1708_03853.maxHappyVertices_mem_FPT_target_add_usedColors`, `Papers.arxiv_1708_03853.maxHappyVertices_mem_FPT_target_add_colors` | `StandardParamMHV.lean` |
| Theorem 4 (`main.tex:595-597`) | `MHV` and `MHE` are `NP`-complete on bipartite graphs and on split graphs | `Papers.arxiv_1708_03853.maxHappyVerticesBipartite_npComplete`, `Papers.arxiv_1708_03853.maxHappyVerticesSplit_npComplete`, `Papers.arxiv_1708_03853.maxHappyEdgesBipartite_npComplete`, `Papers.arxiv_1708_03853.maxHappyEdgesSplit_npComplete` | `NPCompleteness.lean`, `NPCompletenessMHEBipSplit.lean` |
| Theorem 5 (`main.tex:660-662`) | `MHV` is solvable in polynomial time (`P`) on cographs | `Papers.arxiv_1708_03853.maxHappyVerticesCograph_mem_P` | `Cographs.lean` |

Supporting results include `NP` membership of `MaxHappyVertices` and `MaxHappyEdges` (`Defs.lean`), general `NP`-completeness of `MaxHappyEdges` for `3` colors (`NPCompletenessMHE.lean`, proving the cited Zhang–Li 2015 reduction from `IndependentSet` directly under standard Lean axioms), a self-contained polynomial-time `4`-approximation tree decomposition algorithm (`TreewidthCentroid.lean`, `TreewidthSepCore.lean`, `TreewidthSep.lean`, `TreewidthDecompCore.lean`, `TreewidthDecomp.lean`), and non-degenerate YES/NO and joint-hypothesis witnesses (`Witnesses.lean`).

## Module Organization

- `Defs.lean`: Core definitions (`IsHappyVertex`, `IsHappyEdge`, `happyVertexCount`, `happyEdgeCount`, `IsCliqueModulator`, `cliqueModulatorNum`, `HappyColoringInstance`, `MaxHappyVertices`, `MaxHappyEdges`, bipartite/split/cograph restrictions) and `NP` membership.
- `FPTFramework.lean`: Unary-budget `FPT` driver (`mem_FPT_of_polyTime_unaryBudget`), `findVertexCoverInBudget`, bounded-domain enumeration, and palette compression primitives.
- `PartMatching.lean`: Polynomial-time maximum-weight bipartite matching over color classes via the upstream WordRAM Hungarian algorithm (`CslibFrontier.Algorithms.WordRAM.Hungarian`).
- `ModulatorMHE.lean`, `VertexCoverMHE.lean`, `VertexCoverMHVHelpers.lean`, `VertexCoverMHV.lean`: Vertex-cover `FPT` algorithms for `MHE` and `MHV` (Theorem 2).
- `CliqueModulatorLemma.lean`, `CliqueModulatorMHE.lean`, `CliqueModulatorMHVCaseA.lean`, `CliqueModulatorMHV.lean`: Clique-modulator structural lemma (Lemma 1) and `FPT` algorithms for `MHE` and `MHV` (Theorem 3).
- `StandardParamMHE.lean`, `StandardParamMHV.lean`: Polynomial-time `FPT` kernel/Turing-reduction bridges to bounded vertex cover for standard parameterizations (Lemmas 2 and 3).
- `TreewidthCentroid.lean`, `TreewidthSepCore.lean`, `TreewidthSep.lean`, `TreewidthDecompCore.lean`, `TreewidthDecomp.lean`: Constructive `FPT` tree decomposition builder producing width-`≤ 4w + 3` rooted tree decompositions from `SimpleGraph.treewidth ≤ w`.
- `TreewidthDPCommon.lean`, `TreewidthDPMHECore.lean`, `TreewidthDPMHE.lean`, `TreewidthDPMHVCore.lean`, `TreewidthDPMHV.lean`: Palette compression and bottom-up dynamic programming on rooted tree decompositions proving Theorem 1 for `MHE` and `MHV`.
- `NPCompleteness.lean`, `NPCompletenessMHE.lean`, `NPCompletenessMHEBipSplit.lean`: Polynomial-time Karp reductions from `IndependentSet` establishing `NP`-completeness of `MHV` and `MHE` on general, bipartite, and split graphs (Theorem 4).
- `Cographs.lean`: Polynomial-time cograph `MHV` decision procedure via Seinsche's disconnectedness dichotomy on `SimpleGraph.IsCograph` (Theorem 5).
- `Witnesses.lean`: Non-degenerate YES/NO instances on `C₄` (bipartite and cograph), a `4`-vertex split graph, and a `6`-vertex graph witnessing all joint hypotheses of Lemma 1.

## Upstream Dependencies

- **`Mathlib`**: `SimpleGraph.IsBipartite`, `SimpleGraph.IsClique`, `SimpleGraph.IsIndepSet`, `SimpleGraph.IsTree`, `Finset`, `Sym2`.
- **`CslibFrontier`**: `P`, `NP`, `NPComplete`, `FPT`, `FPTReducible`, `FPT_subset_FPT_of_le_comp`, `ComputableInPolyTime`, `Graph`, `Graph.induced`, `Graph.vertexCoverNum`, `VertexCover`, `IndependentSet`, `IndependentSet_npComplete`, and the WordRAM Hungarian maximum-weight bipartite matching algorithm (`CslibFrontier.Algorithms.WordRAM.Hungarian`).
- **`PaperLib`**: `SimpleGraph.treewidth` and `SimpleGraph.TreeDecomposition` (`PaperLib.Combinatorics.GraphMinor.Treewidth`), `SimpleGraph.IsCograph` (`PaperLib.Combinatorics.StructuralDecomposition.Cograph`), and `SimpleGraph.IsSplit` (`PaperLib.Combinatorics.StructuralDecomposition.Split`).
