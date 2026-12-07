# Formalization of `arXiv:1704.08830v5`

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 formalization of Attila Joó's paper *"On partitioning the edges of an infinite digraph into directed cycles"* (`arXiv:1704.08830v5`, submitted 2017-04-28, updated 2021-01-10; *Advances in Combinatorics*, 2021, No. 2, `doi:10.19086/aic.18702`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no additional axioms.

## Formalization Notes

All formalizable statements in `Dicycle_Partition.tex` (`arXiv:1704.08830v5`) hold verbatim as stated. One minor proof-prose slip in the manuscript does not affect any theorem, lemma, proposition, or claim statement:

- **Proposition 6** (`Dicycle_Partition.tex`, lines 300–306): The proof writes "a path $R$ between $x'$ and $y'$ in $G \bbslash F$" citing $\lambda_G(x', y') > |M| \ge |F|$. To ensure the combined walk $P[x, x'], R, P[y', y]$ lies in $(G \bbslash M) \bbslash F$, the path $R$ is chosen in $G \bbslash (F \cup M)$, which is equally valid because $|M| \ge \aleph_0$ implies $|F \cup M| \le |M| < \lambda_G(x', y')$. The Lean proof (`separatesVertices_of_separatesVertices_deleteEdges`) implements this directly.

## Source & Attribution

- **Title**: *On partitioning the edges of an infinite digraph into directed cycles*
- **Author(s)**: Attila Joó
- **Copyright**: Copyright © 2017 Attila Joó (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1704.08830 (`arXiv:1704.08830v5`, submitted 2017-04-28, updated 2021-01-10; *Advances in Combinatorics*, 2021, No. 2, `doi:10.19086/aic.18702`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Main Results

All declarations live in `namespace Papers.arxiv_1704_08830` and are formulated on canonical multigraph (`Graph α β`) and orientation (`G.Orientation`) carriers. Every compiled result in `Dicycle_Partition.tex` (`arXiv:1704.08830v5`) is formalized under standard Lean axioms (with the paper's standing $\Sigma$-elementary submodel condition $|M| \subseteq M$ passed explicitly as `hord : (M.card.ord).toZFSet ⊆ M` alongside the explicit finite formula list `paperSigma`):

- **Theorem 1** (Nash-Williams 1960; `hasCyclePartition_iff_isCutEvenOrInfinite`, `hasCyclePartition_iff_forall_subset_cut_even_or_infinite`): For any undirected multigraph `G`, `E(G)` can be partitioned into edge sets of cycles (`HasCyclePartition G`) if and only if every cut `G.edgeCut X` is either finite of even cardinality or infinite (`IsCutEvenOrInfinite G`).
- **Theorem 2** (`hasDicyclePartition_iff_isCutBalanced`, `hasDicyclePartition_iff_forall_subset_card_eq`): For any directed multigraph `(G, o)`, `E(G)` can be partitioned into edge sets of directed cycles (`HasDicyclePartition o`) if and only if for every vertex subset `X ⊆ V(G)`, the ingoing and outgoing edge sets of `X` have equal cardinality (`#(inEdgeSet o X) = #(outEdgeSet o X)`).
- **Section 3 Elementary Submodels and Basic Facts**:
  - **Proposition 3** (`exists_sigmaElementary_card_eq`): Existence of $\Sigma$-elementary submodels `M ⊇ B` of cardinality `M.card = B.card` for any finite formula list $\Sigma$ and infinite `B`, proved via Levy's Reflection Theorem (`levy_reflection`) and the Downward Löwenheim–Skolem–Tarski Theorem (`downward_lowenheim_skolem_formula`, `downward_lowenheim_skolem`, `downward_lowenheim_skolem_set`).
  - **Proposition 4** (`IsSigmaElementary.subset_of_mem_of_card_le`): If `M` is a `paperSigma`-elementary submodel with `(M.card.ord).toZFSet ⊆ M` and `X ∈ M` satisfies `X.card ≤ M.card`, then `X ⊆ M`.
  - **Proposition 5** (`cardEdgeConn_gt_of_deleteEdges_cardEdgeConn_pos`, `IsSigmaElementary.separatesVertices_of_cardEdgeConn_le`): If `u ≠ v ∈ V(G) ∩ M` satisfy $\lambda_{G \setminus M}(u, v) > 0$, then $\lambda_G(u, v) > |M|$.
  - **Proposition 6** (`separatesVertices_of_separatesVertices_deleteEdges`, Soukup 2011, Lemma 5.3): Any `F` of size `#F ≤ |M|` separating `x` and `y` in the same component of `G \ M` also separates them in `G`.
- **Section 4 Proof of the Main Result**:
  - **Lemma 7** (`exists_elementarySubmodel_hasDicyclePartition`, `exists_elementarySubmodel_hasCyclePartition`): Transfinite induction on `|B|` constructing `M ⊇ B` of size `|M| = |B|` such that `E(D) ∩ M` admits a directed cycle partition (resp. `E(G) ∩ M` admits a cycle partition) for every balanced `D ∈ M` (resp. cut-even/infinite `G ∈ M`).
  - **Claim 8** (`isCutBalanced_deleteEdges_of_mem`, `isCutEvenOrInfinite_deleteEdges_of_mem`): Deleting the edges in `M` from a balanced digraph `D ∈ M` (or cut-even/infinite graph `G ∈ M`) preserves cut-balance (resp. cut-parity).
  - **Proposition 9** (`exists_component_partition_isOverloaded_of_not_isCutBalanced`, `exists_component_partition_odd_edgeCut_of_not_isCutEvenOrInfinite`): Every unbalanced digraph has a weak component partitioned into two nonempty weakly connected induced subgraphs `X` and `Y` with `X` overloaded (`#(outEdgeSet o X) < #(inEdgeSet o X)`), together with the undirected odd-cut counterpart.
- **Non-Vacuity & Sharpness Witnesses**: Connected uncountable bouquet of `2^ℵ₀` directed triangles (`uncountableHubOrientation`, `uncountable_bouquet_main_theorems_witness`) and two-way infinite directed line on `ℤ` balanced on singletons yet overloaded on `{n : ℤ | 0 ≤ n}` (`intLineOrientation`, `intLine_sharpness_witness`).

## Module Overview

- `Papers/arxiv_1704_08830/DirectedCuts.lean`: Directed cuts (`outEdgeSet`, `inEdgeSet`), cut-balance (`IsCutBalanced`), Proposition 9, and undirected cut parity (`IsCutEvenOrInfinite`).
- `Papers/arxiv_1704_08830/CountablePartition.lean`: Directed cycle partitions (`HasDicyclePartition`), strong connectivity of balanced components, dicycle deletion, countable cases of Theorems 1 and 2, and isomorphism invariance.
- `Papers/arxiv_1704_08830/EdgeConnectivity.lean`: Vertex separation (`SeparatesVertices`), cardinal local edge-connectivity `cardEdgeConn` ($\lambda_G(u, v)$), and path decomposition across `M`.
- `Papers/arxiv_1704_08830/ElementarySubmodel.lean`: $\Sigma$-elementary submodels, Levy reflection, Downward Löwenheim–Skolem–Tarski, Proposition 3, directed unions, and ZFC multigraph/digraph encodings.
- `Papers/arxiv_1704_08830/SetFormulas.lean`: Induced submodel subgraph `submodelGraph` (`G(M)`), explicit finite formula list `paperSigma`, and first-order reflection lemmas for cardinal bijections, graph deletion, minimal separating cuts, and directed reachability.
- `Papers/arxiv_1704_08830/SubmodelDeletion.lean`: Proposition 4, Proposition 5, Proposition 6, and Claim 8 (directed and undirected).
- `Papers/arxiv_1704_08830/WalkReflection.lean`: First-order walk reflection (`exists_directedWalk_in_model`, `exists_walk_in_model`, `exists_dirReachSet_mem`) and countable submodel base cases ($|M| = \aleph_0$) of Lemma 7 and Theorem 1.
- `Papers/arxiv_1704_08830/TransfiniteSubmodels.lean`: Transfinite submodel chain construction proving Lemma 7 (`exists_elementarySubmodel_hasDicyclePartition`) and its undirected counterpart (`exists_elementarySubmodel_hasCyclePartition`).
- `Papers/arxiv_1704_08830/InfiniteExamples.lean`: Concrete uncountable bouquet witness (`uncountableHubOrientation`) and singleton-balanced infinite-ray sharpness witness (`intLineOrientation`).
- `Papers/arxiv_1704_08830/CyclePartition.lean`: Main Theorems 1 and 2 via ZFC small-graph isomorphism transfer and joint witness verification.
