# Monomial Ideals of Weighted Oriented Graphs (`arXiv:1710.03785v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Monomial ideals of weighted oriented graphs* by Yuriko Pitones, Enrique
Reyes, and Jonathan Toledo (`arXiv:1710.03785v1`; *Electron. J. Combin.* 26 (2019), no. 3,
Paper 3.44).

## Source & Attribution

- **Title**: *Monomial ideals of weighted oriented graphs*
- **Author(s)**: Yuriko Pitones, Enrique Reyes, Jonathan Toledo
- **Copyright**: Copyright © 2017 Yuriko Pitones, Enrique Reyes, Jonathan Toledo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1710.03785v1 (`arXiv:1710.03785v1`); DOI: https://doi.org/10.37236/8479; Electronic. J. Combin., 26 (2019), no. 3, Paper 3.44
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and accompanying [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers every compiled definition, remark, lemma, proposition, theorem,
corollary, example (including the inline TikZ diagrams in Examples 3.13, 3.14, Figure 1, and
Example 5.8), and Conjecture 5.5 in `arXiv:1710.03785v1`.

- **Open Conjecture**: Conjecture 5.5 is formalized as the explicit `Prop` definition
  `Papers.arxiv_1710_03785.CohenMacaulayConjecture`, together with a proof of the equivalence of
  the paper's two formulations (`cohenMacaulayConjecture_iff_unmixed`).
- **Source Discrepancies**: Two minor missing side-conditions/typos in the source preprint
  (Definition 2.11(3) degree threshold `deg ≥ 1` vs. `deg ≥ 2` affecting Lemmas 2.12–2.13,
  Proposition 2.14, and Theorem 5.7; and missing no-isolated-vertices / `k ≥ 2` assumptions in
  Theorem 4.17 and Proposition 5.6) are formally documented with counterexamples and sharp repairs
  in [Formalization Notes](#formalization-notes).

## Module Map

All paper-specific declarations live in `namespace Papers.arxiv_1710_03785` across the modules under
`Papers/arxiv_1710_03785/`:

| Module | Paper Sections & Contents |
| --- | --- |
| `Papers/arxiv_1710_03785/VertexCovers.lean` | Section 2.1–2.2: vertex covers, $N_D^\pm$, $L_1/L_2/L_3$ partitions, Propositions 2.4–2.5, Definition 2.6, Remarks 2.7 & 2.9, Corollary 2.8 |
| `Papers/arxiv_1710_03785/Unicycles.lean` | Section 2.3: oriented cycles, unicycle oriented graphs (Definition 2.11), Lemmas 2.12–2.13, Proposition 2.14, and Erratum 1 counterexample (`erratum_unicycleLiteral_fin4`) |
| `Papers/arxiv_1710_03785/WellCoveredGraphs.lean` | Well-covered simple graphs: vertex-cover equivalences, bipartite matching characterization, complete graphs, cycles, and paths |
| `Papers/arxiv_1710_03785/PrimaryDecomposition.lean` | Section 3: source normalization (Remark 3.3), irreducible ideals $I_C$, Lemmas 3.5 & 3.7–3.9, Theorems 3.10–3.11, Remark 3.12, Examples 3.13–3.14 |
| `Papers/arxiv_1710_03785/MinimalStrong.lean` | Section 4 (combinatorial): minimal-strong property (Definition 4.3, Remark 4.4), $c$-minors (Definition 4.5, Lemma 4.6), connected components (Lemmas 4.11–4.12), whiskers, and bipartite matchings |
| `Papers/arxiv_1710_03785/Unmixed.lean` | Section 4 (ideal-theoretic): Theorem 4.2, Proposition 4.7, Theorem 4.8, Proposition 4.9, Remark 4.10, Corollary 4.13, Theorems 4.16–4.17, and Erratum 2 bipartite counterexample (`erratum_bipartite_counterexample`) |
| `Papers/arxiv_1710_03785/UnmixedCycles.lean` | Section 4 (cycles): Lemmas 4.18–4.19, Figure 1 templates $D_1$–$D_4$, and Theorem 4.20 |
| `Papers/arxiv_1710_03785/CohenMacaulay.lean` | Section 5: Definition 5.1, Remark 5.2, Proposition 5.3, Example 5.4, Conjecture 5.5, Proposition 5.6 (with `k = 1` Erratum 2 counterexample), Theorem 5.7 (with `K_4` Erratum 1 counterexample) |
| `Papers/arxiv_1710_03785/ExampleCharDepBasic.lean` | Section 5, Example 5.8: 11-vertex graph $D$, weights, 25-generator ideal $I(D)$, well-coveredness, Hilbert function $10d^2 + 1$, and exact CM reduction $I(D) \leftrightarrow I(G)$ |
| `Papers/arxiv_1710_03785/ExampleCharDepLSOP.lean` | Section 5, Example 5.8: universal unimodular linear system of parameters $(\theta_0, \theta_1, \theta_2)$ and global Hironaka miracle-flatness criterion |
| `Papers/arxiv_1710_03785/ExampleCharDepCharNeTwo.lean` | Section 5, Example 5.8: characteristic $\neq 2$ Möbius sign-flip cycle and freeness/Cohen–Macaulayness proof |
| `Papers/arxiv_1710_03785/ExampleCharDep.lean` | Section 5, Example 5.8: unmixedness over all fields, characteristic $2$ linear-functional obstruction, and complete `IsCohenMacaulay ↔ (2 : K) ≠ 0` characterizations |

Reusable commutative-algebra prerequisites proved under standard Lean axioms in `PaperLib`:

- `PaperLib/RingTheory/MvPolynomial/PurePowerIrred.lean` — heights of coordinate variable ideals, irreducibility and primary characterization of pure-power monomial ideals, and unique irredundant irreducible decomposition of monomial ideals.
- `PaperLib/RingTheory/MvPolynomial/GradedCohenMacaulay.lean` — graded Cohen–Macaulayness criterion `depth = ringKrullDim` and height-unmixedness for homogeneous quotients of polynomial rings over a field.
- `PaperLib/RingTheory/MvPolynomial/CohenMacaulayRadical.lean` — Herzog–Takayama–Terai theorem (`isCohenMacaulay_quotient_radical`) and variable-squaring Cohen–Macaulay permanence (`isCohenMacaulay_quotient_map_sqVarAlgHom_iff`).

## Formalization Notes

These notes record genuine mathematical discrepancies observed between literal statements in
`arXiv:1710.03785v1` and the statements required for their proofs to hold under all standing
assumptions. Each item is accompanied by a formal counterexample and a sharp repaired theorem
under standard Lean axioms.

### 1. Degree threshold in Definition 2.11(3) (unicycle oriented graphs)

- **Location**: `arXiv:1710.03785v1`, Definition 2.11(3), affecting Lemma 2.12, Lemma 2.13,
  Proposition 2.14, and Theorem 5.7(3).
- **Literal statement**: Condition 3 of Definition 2.11 requires
  "$w(x) \neq 1$ if $\deg_G(x) \ge 1$."
- **Issue**: In a connected unicycle oriented graph with at least one edge, every vertex has
  $\deg_G(x) \ge 1$, so the literal condition forces $w(x) \neq 1$ for *all* vertices, including
  pendant leaves of degree $1$. However, the proofs of Lemma 2.12 (adding a leaf $x$ with
  $\deg_{D_2}(x) = 1$) and Proposition 2.14 (noting $\deg_{D_j}(y) \ge 2$) both rely on
  allowing degree-$1$ leaves to have weight $1$, i.e., requiring $w(x) \neq 1$ only when
  $\deg_G(x) \ge 2$.
- **Counterexample**: On `Fin 4`, take the tournament `erratumUnicycleDigraph` with directed
  $3$-cycle $0 \to 1 \to 2 \to 0$, arcs $0, 1, 2 \to 3$, and weights
  `erratumUnicycleWeights = ![2, 2, 2, 1]`. This digraph is oriented, positive-weight,
  source-normalized, and has complete underlying graph $K_4$. The full vertex set $V$ is a strong
  vertex cover (so $I(D)$ is mixed and not Cohen–Macaulay), yet vertex $3$ has weight $1$ and
  cannot belong to any subgraph satisfying the literal condition $\deg_G(x) \ge 1 \implies w(x) \neq 1$.
  Consequently:
  - In Lemma 2.12, the maximal literal unicycle subgraph on $\{0, 1, 2\}$ leaves the singleton
    $\{3\}$, for which $V(D')$ is not a strong vertex cover.
  - In Proposition 2.14 and Theorem 5.7(3), no partition of $V$ into literal unicycle oriented
    subgraphs exists.
  - Formalized in `Papers.arxiv_1710_03785.erratum_unicycleLiteral_fin4` (`Unicycles.lean`) and
    `Papers.arxiv_1710_03785.erratum_complete_unicycleLiteral_fin4` (`CohenMacaulay.lean`).
- **Sharp repair**: Replace $\deg_G(x) \ge 1$ with $\deg_G(x) \ge 2$ in Definition 2.11(3)
  (`Papers.arxiv_1710_03785.IsUnicycleOriented`). With this repair, Lemma 2.12
  (`isStrongVertexCover_univ_delete_maximal`), Lemma 2.13 (`exists_isUnicycleOrientedSubgraph`),
  Proposition 2.14 (`isStrongVertexCover_univ_iff_exists_partition`), and Theorem 5.7
  (`isCohenMacaulay_complete_tfae`) all hold without exception.

### 2. Missing no-isolated-vertices / `k ≥ 2` hypothesis in Theorem 4.17 and Proposition 5.6

- **Location**: `arXiv:1710.03785v1`, Theorem 4.17 and Proposition 5.6.
- **Literal statement**:
  - Theorem 4.17 states that for any bipartite weighted oriented graph $D$, $I(D)$ is unmixed if and
    only if $G$ has a perfect matching satisfying the chordality and weight conditions (1)–(2),
    citing Gitler–Villarreal [1, Theorem 2.5.7].
  - Proposition 5.6 states that for any path $G = (x_1, \ldots, x_k)$, $R/I(D)$ is Cohen–Macaulay
    $\iff$ $I(D)$ is unmixed $\iff$ $k = 2$ or $k = 4$ (with the weight condition for $k = 4$).
- **Issue**: Gitler–Villarreal [1, Theorem 2.5.7] applies to bipartite graphs *without isolated
  vertices*. Adding isolated vertices leaves $I(D)$ and its unmixedness/Cohen–Macaulayness
  unchanged while destroying the existence of a perfect matching.
- **Counterexamples**:
  - For Theorem 4.17: `erratumBipartiteDigraph` on `Fin 3` with single arc $0 \to 1$, isolated
    vertex $2$, and constant weight $1$ is oriented, positive-weight, source-normalized, bipartite,
    and has unmixed edge ideal over every field $K$, yet has odd cardinality $3$ and admits no
    perfect matching (`Papers.arxiv_1710_03785.erratum_bipartite_counterexample` in
    `Unmixed.lean`).
  - For Proposition 5.6: the $1$-vertex path $P_1$ (`k = 1`, empty digraph on `Fin 1`, weight $1$)
    has $I(D) = (0)$, so $K[x_1]/I(D) \cong K[x_1]$ is both Cohen–Macaulay and unmixed over every
    field $K$, whereas $k = 1 \notin \{2, 4\}$
    (`Papers.arxiv_1710_03785.erratum_path_one_counterexample` in `CohenMacaulay.lean`).
- **Sharp repair**: Add the no-isolated-vertices hypothesis `∀ v, ∃ u, G.Adj v u` to Theorem 4.17
  (`Papers.arxiv_1710_03785.isUnmixedIdeal_weightedEdgeIdeal_bipartite_iff`) and `2 ≤ k` to
  Proposition 5.6 (`Papers.arxiv_1710_03785.isCohenMacaulay_path_tfae`).
