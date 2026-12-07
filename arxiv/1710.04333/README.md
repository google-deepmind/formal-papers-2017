# Modular decomposition of transitive graphs and transitively orienting their complements

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Henning Koehler, *Modular decomposition of transitive graphs and transitively orienting their complements* (`arXiv:1710.04333v1`).

## Formalization Notes

- **Author**: Henning Koehler
- **Source**: `arXiv:1710.04333v1` (`md_transitive.tex`)

---

### 1. Theorem 4 (`md_transitive.tex:855-857`): Subgraph Restriction to $\overline{\mathcal{U}(G^*)}$

- **Compiled statement (`md_transitive.tex:855-857`)**:
  > *"Any transitive orientation of $\overline{\mathcal{U}(G)}$ is a transitive orientation of $\overline{\mathcal{U}(G^*)}$."*
- **Mathematical issue under Definition 1(iv) (`md_transitive.tex:103-104`)**:
  Definition 1(iv) defines an orientation of a graph $H = (V, E)$ as a maximal oriented subset $O \subseteq E$ (which for loopless undirected $H$ satisfies $O \subseteq E$ and $\mathcal{U}(O) = \mathcal{U}(H)$). Whenever $G$ has a two-step directed path $a \to b \to c$ whose shortcut $(a, c)$ and reverse $(c, a)$ are absent from $G$, the pair $(a, c)$ belongs to $\overline{\mathcal{U}(G)}$ (`ucmp G`) but not to $\overline{\mathcal{U}(G^*)}$ (`ucc G`). Consequently, an orientation $O$ of $\overline{\mathcal{U}(G)}$ contains either $(a, c)$ or $(c, a)$ and therefore violates $O \subseteq \overline{\mathcal{U}(G^*)}$ unless restricted to the edges of $\overline{\mathcal{U}(G^*)}$ (or unless orientations are represented implicitly via total vertex orders, where restricting to a subgraph is automatic).
- **Counterexample (`Papers/arxiv-1710.04333/ComplementOrientation.lean`)**:
  `Papers.arxiv_1710_04333.erratum_thm4_unrestricted_not_isOrientation` constructs on $V = \mathrm{Fin}\,3$ the loopless acyclic digraph $G = \{(0, 1), (1, 2)\}$, for which $\overline{\mathcal{U}(G)}$ has unique undirected edge $\{0, 2\}$ with transitive orientation $O = \{(0, 2)\} \neq \bot$, whereas $\overline{\mathcal{U}(G^*)} = \bot$, so $\neg\,\mathrm{IsOrientationGraph}\,O\,(\mathrm{ucc}\,G)$.
- **Adjusted formulation (`Papers/arxiv-1710.04333/ComplementOrientation.lean`)**:
  `Papers.arxiv_1710_04333.isTransitiveOrientationGraph_inf_ucc_of_ucmp` proves that for every transitive orientation $O$ of $\overline{\mathcal{U}(G)}$, its edge restriction $O \sqcap \overline{\mathcal{U}(G^*)}$ is a transitive orientation of $\overline{\mathcal{U}(G^*)}$; `Papers.arxiv_1710_04333.isTransitiveOrientationGraph_linearOrder_ucc_of_ucmp` states the corresponding vertex-linear-order formulation.

---

### 2. Proof of Theorem 4 (`md_transitive.tex:859-862`): Forcing Consistency vs. Directed 3-Cycles

- **Compiled proof step (`md_transitive.tex:860`)**:
  > *"An orientation of an undirected graph is a transitive orientation iff all pairs of edges forcing each other are suitably oriented (i.e., according to the forcing relationship)."*
- **Mathematical issue**:
  Under Definition 4 (`md_transitive.tex:764-768`), direct forcing $(a, b) \,\Gamma\, (c, d)$ requires either $a = c$ with $\{b, d\}$ non-adjacent, or $b = d$ with $\{a, c\}$ non-adjacent. Consistency with $\Gamma$ (and with its transitive closure $\Gamma^*$) rules out induced monochromatic 2-paths $a \to b \to c$ with $\{a, c\} \notin E$, which is necessary for transitivity, but it does not forbid directed 3-cycles $a \to b \to c \to a$ inside triangles $\{a, b, c\} \subseteq E$.
- **Counterexample (`Papers/arxiv-1710.04333/ComplementOrientation.lean`)**:
  `Papers.arxiv_1710_04333.erratum_thm4_proof_forcing_consistent_not_transitive` exhibits the complete undirected graph $H = K_3$ on $\mathrm{Fin}\,3$ and the cyclic tournament $O = \{0 \to 1, 1 \to 2, 2 \to 0\}$: every pair in $\Gamma^*$ satisfies $e_1 = e_2$, so $O$ satisfies full $\Gamma^*$-consistency while failing `IsSimpleTransitive O`.
- **Adjusted formulation (`Papers/arxiv-1710.04333/ComplementOrientation.lean`)**:
  In `Papers.arxiv_1710_04333.isTransitiveOrientationGraph_inf_ucc_of_ucmp`, transitivity of $O' = O \sqcap \overline{\mathcal{U}(G^*)}$ is established by combining transitivity of $O$ on $\overline{\mathcal{U}(G)}$ (which already excludes directed 3-cycles on triangles) with Lemma 2 (`forcedClosure_ucmp_of_forced_ucc`, `forcedClosure_ucmp_of_forcedClosure_ucc`): given $(a, b), (b, c) \in O'$ with $a \neq c$, transitivity of $O$ yields $(a, c) \in O$, and if $(a, c) \notin \overline{\mathcal{U}(G^*)}$ then $(a, b) \,\Gamma\, (c, b)$ in $\overline{\mathcal{U}(G^*)}$, hence $(a, b) \,\Gamma^*\, (c, b)$ in $\overline{\mathcal{U}(G)}$ by Lemma 2, forcing $(c, b) \in O$ against antisymmetry of $O$.

## Source & Attribution

- **Title**: *Modular decomposition of transitive graphs and transitively orienting their complements*
- **Author(s)**: Henning Koehler
- **Copyright**: Copyright © 2017 Henning Koehler (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1710.04333 (`arXiv:1710.04333v1`); arXiv cs.DM (2017)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, rules, lemmas, propositions, theorems, corollaries, and worked examples in Sections 1–4 of `md_transitive.tex` (`arXiv:1710.04333v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Scope notes**: Results concerning modular decomposition trees, strong closures, and flow-reduction termination are stated with explicit `[Finite V]` hypotheses (finite graphs, as assumed throughout the paper's modular decomposition and algorithmic sections). Algorithmic runtime bounds (linear or near-linear time complexity for SCC contraction, hash-maintained flow merges, and modified Ordered Vertex Partitioning) are not modeled; the formalization establishes all corresponding structural, rewriting, and order-theoretic theorems, together with the repaired restriction form of Theorem 4 documented in `## Formalization Notes`.

## Module Map

### Directed Modular Decomposition Library

- [`PaperLib/Combinatorics/Digraph/Modular.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Digraph/Modular.lean): Directed graph modules, prime digraphs, weakly partitive closure, overlapping sets, strong and weak modules, directed modular partitions, and modular quotients.
- [`PaperLib/Combinatorics/Digraph/ModularDecomposition.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Digraph/ModularDecomposition.lean): Strong closures, maximal proper child modules, child quotients, weak-module quotient embeddings, and the Gallai–Ehrenfeucht–Rozenberg four-way (`series` / `parallel` / `ordered` / `prime`) quotient classification.

### Paper Modules (`Papers/arxiv-1710.04333/`)

1. **Graph Operations and Linearizations ([`GraphOps.lean`](Papers/arxiv_1710_04333/GraphOps.lean))**:
   - Converse digraph `invGraph`, `IsUndirected`, undirected closure `ucl`, off-diagonal complement `complGraph`, undirected complement `ucmp`, maximal orientations `IsOrientationGraph`, off-diagonal transitivity `IsSimpleTransitive`, transitive closure `tcl`, and complement closure `ucc`, together with bridges to `SimpleGraph`.
   - Two-linear-order intersection representation (`tcl_eq_inf_linearizations`, `exists_linearOrders_tcl_iff`) for acyclic digraphs whose `ucc G` admits a transitive orientation.
2. **Module Types and Flow Reduction Definitions ([`Defs.lean`](Papers/arxiv_1710_04333/Defs.lean))**:
   - Minimal enclosing strong module `parentStrongModule`, child-quotient module predicates (`IsSeriesModule`, `IsParallelModule`, `IsOrderedModule`, `IsPrimeModule`), `NodeLabel`, `ModularTreeData`, and series-to-ordered relabelling.
   - Sequential and parallel flow conditions `seqFlow` and `parFlow`, quotient coarsening `mergeClasses`, `reducedDigraph`, rewrite relations `SeqStep`/`ParStep`/`FlowStep`, prime-free predicates (`IsPrimeFree`, `IsPrimeFreeModule`), and `IsTransitivelyReduced`.
3. **Modular Decomposition of Transitive Acyclic Digraphs ([`TransitiveModular.lean`](Papers/arxiv_1710_04333/TransitiveModular.lean))**:
   - Parent strong-module type equivalence (`parent_module_type_iff`, Proposition 1) and complete bidirected bipartition criterion (`isSeriesModule_of_biclique_partition`, Proposition 2).
   - Equivalence of strong modules between a finite transitive DAG `G` and `ucl G` (`isStrongModule_iff_ucl`, Theorem 1) and modular decomposition tree relabelling (`modularTreeData_eq_relabelSeriesToOrdered`, Corollary 1).
4. **Sequential and Parallel Flow Reduction ([`FlowReduction.lean`](Papers/arxiv_1710_04333/FlowReduction.lean))**:
   - Disjointness of `seqFlow` and `parFlow` (`not_exists_parFlow_of_seqFlow`, Lemma 1), modular soundness for `tcl G`, quotient coherence, and `tcl` commutation along reduction chains.
   - Strong one-step diamond property, confluence, termination on finite graphs, and normal-form uniqueness (`isConfluent_flowStep`, `isTerminating_flowStep`, `flowNormalForm_unique`, Theorem 2).
   - Elimination of all prime-free modules of `tcl G` in flow normal form (`flowNormalForm_eliminates_primeFreeModule`, Theorem 3), including single-vertex reduction for prime-free DAGs and root child-quotient isomorphism when the root is prime with prime-free children.
5. **Transitive Orientation of Complement Graphs ([`ComplementOrientation.lean`](Papers/arxiv_1710_04333/ComplementOrientation.lean))**:
   - Direct and indirect edge forcing (`Forced`, `ForcedClosure`) and lifting from `ucc G` to `ucmp G` (`forcedClosure_ucmp_of_forcedClosure_ucc`, Lemma 2).
   - Adjusted formulation of Theorem 4 (`isTransitiveOrientationGraph_inf_ucc_of_ucmp`, `restrictTransitiveOrientationUcc`, `isTransitiveOrientationGraph_linearOrder_ucc_of_ucmp`) together with formal `Fin 3` counterexamples (`erratum_thm4_unrestricted_not_isOrientation`, `erratum_thm4_proof_forcing_consistent_not_transitive`) documented in `## Formalization Notes`.
   - Transitive orientability transfer and two-linear-order intersection representation (`isTransitivelyOrientable_ucc_of_ucmp`, `exists_linearOrder_inter_tcl_of_isTransitivelyOrientable_ucmp`, Corollary 2), plus a `Fin 5` acyclic graph showing non-reversibility (`exists_isAcyclic_isTransitivelyOrientable_ucc_not_ucmp`, Example 8).
6. **Worked Examples and Sharpness Benchmarks ([`Examples.lean`](Papers/arxiv_1710_04333/Examples.lean))**:
   - Explicit formalizations of all worked finite examples across Sections 1–4 (`Fin 8` prime graph and its `tcl` modular decomposition, `Fin 6` DAG linearizations and five-step flow reduction to a single vertex, `Fin 5`/`Fin 3` non-transitive and cyclic sharpness graphs, forcing chains, and the `Fin 5` complement-orientability separation example).
