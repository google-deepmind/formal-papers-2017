# Agglomerative Clustering of Growing Squares (`arXiv:1706.10195`)

Complete Lean 4 (`v4.36.0`) formalization of Thom Castermans, Bettina Speckmann, Frank Staals,
and Kevin Verbeek, *Agglomerative Clustering of Growing Squares* (`arXiv:1706.10195`). All 17
compiled results (4 Observations, 8 Lemmas, and 5 Theorems), together with Section 3.2
intersection queries, the `O(n (\log n \log\log n)^2)` kinetic space bound, the order-3
Davenport–Schinzel lower-envelope analysis (reusing `Nat.inverseAckermann` from
`CslibFrontier.Foundations.Data.Nat.InverseAckermann`), a closed-vs-open interval linking
counterexample and repair, and a joint non-vacuity witness, are formalized unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Agglomerative Clustering of Growing Squares*
- **Author(s)**: Thom Castermans, Bettina Speckmann, Frank Staals, Kevin Verbeek
- **Copyright**: \Copyright{Thom Castermans, Bettina Speckmann, Frank Staals, and Kevin Verbeek}
- **Source**: https://arxiv.org/abs/1706.10195 (`arXiv:1706.10195`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Reuse

- `CslibFrontier.Foundations.Data.Nat.InverseAckermann`: reuses `Nat.ackermann`,
  `Nat.inverseAckermann`, and `Nat.inverseAckermann_mono` in
  `Papers/arxiv-1706.10195/LowerEnvelope.lean` and `Papers/arxiv-1706.10195/Clustering.lean` for
  the order-3 Davenport–Schinzel bound $\lambda_3(n) = O(n \alpha(n))$, the active-depth lower
  envelope bound, and Theorems 10–12.

## Module Structure

All declarations live under `namespace Papers.arxiv_1706_10195` and are exported via
`Papers/arxiv-1706.10195.lean`:

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv-1706.10195/Geometry.lean` | Growing squares `□_p(t)`, dominance `D(q)` / `D^-(q)` / `D^+(q)`, quadrant/swap views, merge operation, Observations 1–2, Lemma 3 |
| `Papers/arxiv-1706.10195/LeafTree.lean` | Leaf-oriented BSTs, canonical covers, Lemma 5 (`lem:matching_pairs`), Observation 8 (`obs:ancestor_testing`), height and geometric cover bounds |
| `Papers/arxiv-1706.10195/BBQuarterTree.lean` | Concrete weight-balanced `BB[1/4]` trees with Mehlhorn potential, rotations, `insertBB`, `deleteBB`, and amortized rebalancing bounds |
| `Papers/arxiv-1706.10195/DavenportSchinzel.lean` | Blocked `DS(n, 1)`, `DS(n, 2)`, and `DS(n, 3)` sequences with Ackermann recursion |
| `Papers/arxiv-1706.10195/LowerEnvelope.lean` | Unblocked `DS(n, 3)` bound via `Nat.inverseAckermann` and active-depth lower-envelope complexity of affine line segments |
| `Papers/arxiv-1706.10195/LinkRelations1D.lean` | 1D `BB[α]` dominance link analysis: Observation 13, Lemmas 14–15, Theorem 16 (`O(n)` links) |
| `Papers/arxiv-1706.10195/LinkRelations.lean` | Multi-dimensional `d`-layer range-tree dominance link bound: Theorem 17 (`O(n (\log n \log\log n)^{d-1})`) |
| `Papers/arxiv-1706.10195/KineticStructure.lean` | 3D kinetic range trees `(T^L, T^R)`, linking certificates, improved space bound (`O(n (\log n \log\log n)^2)`), Lemma 4 (`lem:locality`) |
| `Papers/arxiv-1706.10195/KineticDetection.lean` | Lemma 6 (`lem:detect_intersecting_squares`), closed-interval counterexample, and Section 3.2 `O(\log^3 n)` `D^+` intersection queries |
| `Papers/arxiv-1706.10195/AugBBTree.lean` | Generic augmented `BB[1/4]` trees and concrete 2-layer dynamic insertions/deletions with Mehlhorn potentials |
| `Papers/arxiv-1706.10195/KineticUpdates.lean` | Concrete 3-layer dynamic updates, Lemma 7 (`lem:updating_the_tree`), 3D ancestor test, and Lemma 9 (`lem:update`, `O(\log^7 n)` amortized) |
| `Papers/arxiv-1706.10195/Clustering.lean` | Theorems 10–12 (`thm:data_structure`, `thm:main_datastructure`, `thm:agglomerative_glyph_clustering`) and joint non-vacuity witness |

## Formalized Results (1:1 Source Map)

| Source Item (`main.tex`) | Lean Declaration (`Papers.arxiv_1706_10195.*`) |
| :--- | :--- |
| Observation 1 (`obs:dominating`, `main.tex:328-333`) | `observation_dominating` |
| Observation 2 (`obs:intersect`, `main.tex:346-357`) | `observation_intersect` |
| Lemma 3 (`lem:intersect`, `main.tex:365-385`) | `lemma_intersect` |
| Lemma 4 (`lem:locality`, `main.tex:522-527`) | `lemma_locality` |
| Lemma 5 (`lem:matching_pairs`, `main.tex:571-587`) | `LeafTree.lemma_matching_pairs`, `LeafTree.lemma_matching_pairs_open` |
| Lemma 6 (`lem:detect_intersecting_squares`, `main.tex:616-621`) | `lemma_detect_intersecting_squares` (see Formalization Notes) |
| Section 3.1 Improved Space Bound (`main.tex:683-686`) | `kineticStructure_space_bound` |
| Section 3.2 Queries (`sub:Queries`, `main.tex:689-704`) | `query_dplus_correct_and_time` |
| Lemma 7 (`lem:updating_the_tree`, `main.tex:729-733`) | `lemma_updating_the_tree` |
| Observation 8 (`obs:ancestor_testing`, `main.tex:792-799`) | `LeafTree.observation_ancestor_testing`, `LeafTree.observation_ancestor_testing_open`, `LeafTree.observation_ancestor_testing_left`, `LeafTree.observation_ancestor_testing_left_open`, `hasLinkingCert_iff_ancestor_test` |
| Lemma 9 (`lem:update`, `main.tex:812-816`) | `lemma_update` |
| Theorem 10 (`thm:data_structure`, `main.tex:835-844`) | `theorem_data_structure` |
| Theorem 11 (`thm:main_datastructure`, `main.tex:882-890`) | `theorem_main_datastructure` |
| Theorem 12 (`thm:agglomerative_glyph_clustering`, `main.tex:895-900`) | `theorem_agglomerative_glyph_clustering` |
| Observation 13 (`obs:once_per_level`, `main.tex:947-950`) | `observation_once_per_level` |
| Lemma 14 (`lem:num_spanning_intervals_node`, `main.tex:968-971`) | `lemma_num_spanning_intervals_node` |
| Lemma 15 (`lem:nodes-at-height`, `main.tex:1022-1025`) | `lemma_nodes_at_height` |
| Theorem 16 (`thm:link-count-1d`, `main.tex:1038-1041`) | `theorem_link_count_1d` |
| Theorem 17 (`thm:link-count-nd`, `main.tex:1047-1051`) | `theorem_link_count_nd` |
| Joint Non-Vacuity Witness (4-square clustering trace) | `nonvacuity_agglomerative_clustering` |

## Formalization Notes

### Strict Open vs. Closed Rays in Linking Certificates (`lem:matching_pairs` & `lem:detect_intersecting_squares`)

In `arXiv:1706.10195` (`main.tex`, lines 580–581 and 635–656),
the canonical covers defining linking certificates between $T^L$ and $T^R$ are written with
closed half-infinite intervals $[x', \infty)$ and $(-\infty, x]$. When both trees store the same
square set $P$, closed intervals permit equality at the boundary ($x' = x$), which allows a
linked pair $(w, z)$ to share a common square $p \in P_w \cap P_z$. Because
$\ell_p(0) = r_p(0) = (p_x, p_y)$, any such linking certificate already satisfies
$\min_{a \in P_w} (\ell_a(0))_x \le \max_{b \in P_z} (r_b(0))_x$ at $t = 0$, even when all
squares in $P$ are strictly disjoint at $t = 0$.

- **Witness (`closed_interval_linking_counterexample` in `KineticDetection.lean`)**: For the
  two general-position squares $q = (0, 0, w=1)$ and $p = (3, 1, w=1)$ with $p \in D^+(q)$ and
  first intersection time $t^* = 3$, every closed-interval linking certificate (`HasClosedLinkingCert`)
  in the valid balanced 3D range tree $(T, T)$ fails immediately at $t = 0$; consequently, no
  closed-interval linking certificate remains valid on $[0, 3)$ and fails at $t^* = 3$.
- **Repair**: Using strict open half-infinite rays $(x', \infty)$ and $(-\infty, x)$ (matching
  the strict separation $q \le x' < x \le p$ in the paper's proof at `main.tex:610` and the
  strict inequality $q_\gamma < p_\gamma$ in the definition of $D^+(q)$ at `main.tex:340-342`)
  ensures that $P_w$ and $P_z$ are strictly separated along all three coordinates and eliminates
  self-overlap failures. Both the closed-interval statements (`LeafTree.lemma_matching_pairs`,
  `LeafTree.observation_ancestor_testing`) and their strict open-interval counterparts
  (`LeafTree.lemma_matching_pairs_open`, `LeafTree.observation_ancestor_testing_open`,
  `LeafTree.observation_ancestor_testing_left_open`) are proved in `LeafTree.lean`, and all downstream
  results (`lemma_locality`, `lemma_detect_intersecting_squares`, `lemma_update`, Theorems
  10–12, and Theorems 16–17) hold with strict open-interval linking certificates (`HasLinkingCert`).
