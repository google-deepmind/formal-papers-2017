# A Note on the Polytope of Bipartite TSP

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Gergely Kovács, Zsolt Tuza, Béla Vizvári, and Hajie K. Jabbari** (*Hajieh K. Jabbari* in `main.tex`), *"A Note on the Polytope of Bipartite TSP"* (`arXiv:1703.10821v1`).

## Formalization Notes

The notes below record two minor discrepancies identified during formalization in `main.tex` (`arXiv:1703.10821v1`, Gergely Kovács, Zsolt Tuza, Béla Vizvári, and Hajie K. Jabbari / *Hajieh K. Jabbari* in `main.tex`, *"A Note on the Polytope of Bipartite TSP"*), together with the corresponding Lean 4 witnesses in `Papers/arxiv_1703_10821/Counterexamples.lean`.

### 1. Section 2: Omission of $\mathcal{T}_i \setminus \mathcal{H} \ne \emptyset$ in the Displayed Comb Definition

- **Source location**: `main.tex` (`arXiv:1703.10821v1`), Section 2, lines 221–226.
- **Note**: In formalizing the definition of a comb $(\mathcal{H}, \mathcal{T}_1, \dots, \mathcal{T}_t)$, lines 224–226 state only:
  1. $\mathcal{H} \cap \mathcal{T}_i \neq \emptyset$ for $i = 1, \dots, t$,
  2. $\mathcal{T}_i \cap \mathcal{T}_j = \emptyset$ for all $1 \le i \neq j \le t$,
  3. $t \ge 3$ and $t$ is odd,

  omitting the standard Chvátal comb condition that each tooth contains at least one vertex outside the handle ($\mathcal{T}_i \setminus \mathcal{H} \neq \emptyset$ for $i = 1, \dots, t$). Without $\mathcal{T}_i \setminus \mathcal{H} \neq \emptyset$, the comb inequality (5),
  $$\mathbf{x}(\mathcal{H}) + \sum_{i=1}^t \mathbf{x}(\mathcal{T}_i) \le |\mathcal{H}| + \sum_{i=1}^t |\mathcal{T}_i| - \frac{3t+1}{2},$$
  is not valid for the bipartite TSP polytope—even for integer Hamiltonian tours—and the cardinality formulas in Section 3 (which require $|\mathcal{T}_i \setminus \mathcal{H}| \ge 1$ so that $|\mathcal{T}_i \setminus \mathcal{H}| - 1 \ge 0$) do not apply.
- **Lean counterexample**: In `Papers/arxiv_1703_10821/Counterexamples.lean`, `literalCombEx` models the literal Section 2 definition (`LiteralComb`) on $K_{3,3}$ (`Fin 3 ⊕ Fin 3`, with bipartition classes $\{a_0, a_1, a_2\}$ and $\{b_0, b_1, b_2\}$) by taking handle $\mathcal{H} = \{a_0, b_1, b_2\}$ and teeth
  $$\mathcal{T}_0 = \{a_0\} \subseteq \mathcal{H}, \qquad \mathcal{T}_1 = \{b_1, a_1\}, \qquad \mathcal{T}_2 = \{b_2, a_2\}.$$
  The incidence vector `literalCombTourWeights` of the Hamiltonian $6$-cycle $a_0 - b_1 - a_1 - b_0 - a_2 - b_2 - a_0$ satisfies all degree, subtour elimination, and box constraints (`isTspLpFeasible_literalCombTourWeights`), yet yields left-hand side `4` (`literalCombLhs_literalCombEx`) and right-hand side $3 + (1 + 2 + 2) - 5 = 3$ (`literalCombRhs_literalCombEx`), violating the comb inequality (`not_satisfiesLiteralComb_literalCombEx`).
- **Resolution**: Adding $\mathcal{T}_i \setminus \mathcal{H} \neq \emptyset$ (`Comb.tooth_sdiff_hand_nonempty` in `PaperLib.Optimization.TspPolytope.Comb`) restores the validity of the comb inequality and all results of Section 3.

### 2. Section 3.2: Toothless Handle Vertex and Omitted Edge Weight in Table 2

- **Source location**: `main.tex` (`arXiv:1703.10821v1`), Section 3.2, Table 2 and accompanying text (lines 684–706).
- **Note**: Table 2 defines a comb on $K_{4,5}$ with bipartition classes $\mathcal{C}\ell_1 = \{a, b, f, g, h\}$ and $\mathcal{C}\ell_2 = \{c, d, e, i\}$, handle $\mathcal{H} = \{a, b, c, d, e\}$, and teeth $\mathcal{T}_1 = \{a, f, c, i\}$, $\mathcal{T}_2 = \{g, d\}$, and $\mathcal{T}_3 = \{h, e\}$ ($p = 1$, $q = 2$). Two typographical slips occur in lines 700 and 703:
  1. **Toothless handle vertex (line 700)**: Line 700 states *"In this case $e$ has no tooth, $w=1$ and $y=0$, $p=1$, $q=2$."* From Table 2, vertex $e \in \mathcal{H}^2$ belongs to $\mathcal{T}_3 = \{h, e\}$ (so every vertex of $\mathcal{H}^2 = \{c, d, e\}$ belongs to a tooth and $y = 0$), whereas vertex $b \in \mathcal{H}^1$ belongs to none of $\mathcal{T}_1, \mathcal{T}_2, \mathcal{T}_3$ (so $b$ is the unique toothless vertex of $\mathcal{H}$ and $w = 1$).
  2. **Omitted edge weight $x_{be} = 1$ (line 703)**: Line 703 lists the positive edge weights as $1 = x_{ac} = x_{fi} = x_{dg} = x_{eh}$ and $0.5 = x_{ad} = x_{ai} = x_{bc} = x_{bd} = x_{cf}$, omitting $x_{be} = 1$. Under only the printed weights, vertices $b$ and $e$ each have weighted degree $1$ instead of $2$, $\mathbf{x}(\mathcal{H}) = 2.5$ instead of the stated $3.5$, and the left-hand side of (5) equals $7.5 \le 8$, so the comb inequality holds rather than fails. Adding the edge $x_{be} = 1$ between the two degree-$1$ vertices $b \in \mathcal{H}^1$ and $e \in \mathcal{H}^2$ preserves all DFJ degree, subtour, and box constraints, raises $\mathbf{x}(\mathcal{H})$ to $3.5$, and gives left-hand side $8.5 > 8$, matching lines 704–706.
- **Lean verification**: In `Papers/arxiv_1703_10821/Counterexamples.lean`:
  - `tableTwo_toothless_counts` certifies that `toothlessHand₁ tableTwoComb tableTwoPartition = {b}`, `toothlessHand₂ tableTwoComb tableTwoPartition = ∅`, $w = 1$, $y = 0$, and $e \in \mathcal{T}_3$.
  - `isTspLpFeasible_tableTwoLiteralWeights`, `edgeWeightSum_tableTwoLiteral_hand` (`5 / 2`), and `satisfiesComb_tableTwoLiteral` (`15 / 2 ≤ 8`) verify that the printed edge-weight list omitting $x_{be} = 1$ is DFJ LP feasible and satisfies the comb inequality.
  - `isTspLpFeasible_tableTwoWeights`, `edgeWeightSum_tableTwo_hand` (`7 / 2`), `combLhs_tableTwo` (`17 / 2`), `combRhs_tableTwo` (`8`), and `not_satisfiesComb_tableTwo` verify that restoring $x_{be} = 1$ preserves DFJ LP feasibility and strictly violates the comb inequality (`17 / 2 > 8`).

## Source & Attribution

- **Title**: *A Note on the Polytope of Bipartite TSP*
- **Author(s)**: Gergely Kovács, Zsolt Tuza, Béla Vizvári, Hajie K. Jabbari (*Hajieh K. Jabbari* in `main.tex`)
- **Copyright**: Copyright © 2017 Gergely Kovács, Zsolt Tuza, Béla Vizvári, Hajie K. Jabbari (*Hajieh K. Jabbari* in `main.tex`) (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1703.10821 (`arXiv:1703.10821`, formalized version `arXiv:1703.10821v1`); arXiv math.CO (2017)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Scope

In the symmetric Traveling Salesman Problem (TSP) on complete graphs $K_n$, Chvátal comb inequalities form a fundamental family of facet-defining inequalities beyond the Dantzig–Fulkerson–Johnson (DFJ) degree, subtour elimination, and box constraints. Kovács, Tuza, Vizvári, and Jabbari show that when the underlying graph is bipartite with bipartition $V = \mathcal{C}\ell_1 \sqcup \mathcal{C}\ell_2$, large families of comb inequalities are already implied by the DFJ linear programming relaxation (and hence are not facet-defining):

1. **Single-intersection combs (Section 3.1)**: Every comb whose teeth each meet the handle in a single vertex ($|\mathcal{H} \cap \mathcal{T}_i| = 1$ for all $i$) satisfies the comb inequality for every DFJ LP feasible vector, first when the teeth cover $\mathcal{H}$ and then in full generality when $\mathcal{H}$ may contain toothless vertices.
2. **Multiple-intersection combs (Section 3.2)**: When teeth may intersect $\mathcal{H}$ in multiple vertices, if $p$ teeth meet $\mathcal{H}^1 = \mathcal{H} \cap \mathcal{C}\ell_1$ (with sizes $1 + s_i$ in $\mathcal{H}^1$ and $r_i$ in $\mathcal{H}^2$) and $q$ teeth are disjoint from $\mathcal{H}^1$ (with sizes $1 + r_i$ in $\mathcal{H}^2$), and $\mathcal{H}^1, \mathcal{H}^2$ contain $w, y$ toothless vertices respectively, then the comb inequality holds for every DFJ LP feasible vector whenever
   $$w \le y + \frac{q - (p + 1)}{2} + \sum_{i = p + 1}^t r_i.$$
   In particular, when the teeth cover $\mathcal{H}$ ($w = y = 0$) and $p < q$, the comb inequality always holds.
3. **Symmetric single-class teeth and implication hierarchy (Section 3.3)**: If every tooth intersects $\mathcal{H}$ in at most one bipartition class ($r_i = 0$ for all $1 \le i \le p$), the asymmetric margin condition holds automatically after potentially swapping $\mathcal{C}\ell_1$ and $\mathcal{C}\ell_2$, yielding an unconditional comb inequality that implies all single-intersection results.
4. **Sharpness counterexamples (Section 3.2, Tables 1 and 2)**: Explicit DFJ LP feasible vectors on $K_{4,4}$ (when $p = 2 > q = 1$) and $K_{4,5}$ (when $w = 1 > y + \frac{q - (p + 1)}{2} + \sum_{i = p + 1}^t r_i = 0$) strictly violate the comb inequality.

All results in `arXiv:1703.10821v1` are formalized unconditionally in Lean 4 with standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s or additional axioms.

## Module Structure & Source Correspondence

| Source (`arXiv:1703.10821v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2: DFJ LP relaxation, Chvátal combs, and bipartite cut weights (Eqs. (2)–(5)) | `PaperLib.Optimization.Combinatorial.TspPolytope` (`PaperLib/Optimization/Combinatorial/TspPolytope.lean`) | `PaperLib.Optimization.TspPolytope.IsTspLpFeasible`, `PaperLib.Optimization.TspPolytope.IsTspLpFeasible.edgeWeightSum_le_card_sub_one`, `PaperLib.Optimization.TspPolytope.Comb`, `PaperLib.Optimization.TspPolytope.SatisfiesComb`, `PaperLib.Optimization.TspPolytope.bipartiteCutWeight`, `PaperLib.Optimization.TspPolytope.edgeWeightSum_eq_bipartiteCutWeight` |
| Section 2–3 setup: bipartition classes, handle–tooth decomposition, master cut-weight bound, literal combs | `Papers.arxiv_1703_10821.Defs` (`Papers/arxiv_1703_10821/Defs.lean`) | `BipartitePartition`, `handClass₁`, `handClass₂`, `toothlessHand₁`, `toothlessHand₂`, `teethMeeting₁`, `teethDisjoint₁`, `combLhs_le_master`, `satisfiesComb_of_bipartite_margin`, `LiteralComb`, `SatisfiesLiteralComb` |
| Section 3.1: Lemma 1 and Lemma 2 | `Papers.arxiv_1703_10821.SingleIntersection` (`Papers/arxiv_1703_10821/SingleIntersection.lean`) | `combInequality_of_single_inter_cover`, `combInequality_completeBipartite_of_single_inter_cover`, `combInequality_of_single_inter`, `combInequality_completeBipartite_of_single_inter`, `combInequality_of_single_inter_cover_of_single_inter` |
| Section 3.2: Lemma 3 and Theorem 1 | `Papers.arxiv_1703_10821.MultipleIntersection` (`Papers/arxiv_1703_10821/MultipleIntersection.lean`) | `combInequality_of_bounded_class_cover_unordered`, `combInequality_of_bounded_class_cover`, `combInequality_completeBipartite_of_bounded_class_cover`, `combInequality_of_intersection_pattern_unordered`, `combInequality_of_intersection_pattern`, `combInequality_of_intersection_pattern_with_counts`, `combInequality_completeBipartite_of_intersection_pattern`, `combInequality_of_bounded_class_cover_of_theorem_one` |
| Section 3.3: Theorem 2 and implication hierarchy | `Papers.arxiv_1703_10821.SymmetricHierarchy` (`Papers/arxiv_1703_10821/SymmetricHierarchy.lean`) | `combInequality_of_forall_tooth_disjoint_class`, `combInequality_of_single_class_per_tooth`, `combInequality_completeBipartite_of_single_class_per_tooth`, `bounded_class_cover_of_intersection_pattern`, `single_inter_cover_of_bounded_class_cover`, `single_inter_of_forall_tooth_disjoint_class` |
| Section 3.2 Tables 1–2, Section 2 literal comb witness, and fractional intended-domain witnesses | `Papers.arxiv_1703_10821.Counterexamples` (`Papers/arxiv_1703_10821/Counterexamples.lean`) | `not_satisfiesComb_tableOne`, `tableTwo_toothless_counts`, `satisfiesComb_tableTwoLiteral`, `not_satisfiesComb_tableTwo`, `not_satisfiesLiteralComb_literalCombEx`, `intendedFractionalComb_hypotheses`, `satisfiesComb_intendedFractionalWeights`, `intendedFractionalCombFull_hypotheses`, `satisfiesComb_intendedFractionalWeightsFull` |

## Formalization Notes & Witnesses

Two minor statement/example discrepancies in `arXiv:1703.10821v1` (`main.tex`) are documented in detail in `## Formalization Notes` and certified with Lean counterexamples in `Papers/arxiv_1703_10821/Counterexamples.lean`:

- **Section 2 comb definition**: Omission of $\mathcal{T}_i \setminus \mathcal{H} \ne \emptyset$ in the displayed comb constraints (`not_satisfiesLiteralComb_literalCombEx` on $K_{3,3}$).
- **Section 3.2 Table 2 example**: Misidentification of the toothless handle vertex ($b \in \mathcal{H}^1$ rather than $e \in \mathcal{H}^2 \cap \mathcal{T}_3$, `tableTwo_toothless_counts`) and omission of $x_{be} = 1$ in the printed weight list (`satisfiesComb_tableTwoLiteral` vs. `not_satisfiesComb_tableTwo`).

## Building & Checking

```bash
lake build
```
