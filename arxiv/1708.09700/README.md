# Walk Entropy and Walk-Regularity (`arXiv:1708.09700v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Walk entropy and walk-regularity* by Kyle Kloster, Daniel Král', and
Blair D. Sullivan (`arXiv:1708.09700v4`).

## Source & Attribution

- **Title**: *Walk entropy and walk-regularity*
- **Author(s)**: Kyle Kloster, Daniel Král', and Blair D. Sullivan
- **Source**: https://arxiv.org/abs/1708.09700 (`arXiv:1708.09700v4`, submitted 2017-08-31, updated 2018-02-07)
- **Copyright**: Copyright © 2017 Kyle Kloster, Daniel Král', and Blair D. Sullivan (retained under CC BY 4.0).
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original paper is provided "as-is" without warranties of any kind (see Section 5 of CC BY 4.0, https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_1708_09700/Counterexample.lean` and `Papers/arxiv_1708_09700/ClassifyingTemperatures.lean`) and companion documentation (`README.md`) are an AI-generated Lean 4 formalization adapted from the source preprint `arXiv:1708.09700v4`, translating its mathematical definitions, constructions, theorems, conjectures, and proofs into Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, theorems, corollaries, spectral identities, and conjecture refutations in
`arXiv:1708.09700v4`—including Benzi's accumulation-point theorem (Theorem 1, cited from
*Linear Algebra Appl.* 443 (2014), Theorem 2.2)—are formalized and proved in Lean under standard
Lean axioms, with zero `sorry`s:

- **Walk-regularity, subgraph centrality, and walk entropy (Section 1)**:
  - `SimpleGraph.IsWalkRegular`: walk-regularity of finite simple graphs, with equivalences via
    walk lengths $\ell \ge 1$, diagonal entries of adjacency powers $A^\ell$, and diagonal
    constancy of orthogonal spectral projections $E_\theta$, plus degree-regularity consequences.
  - `SimpleGraph.subgraphCentrality` and `SimpleGraph.walkEntropy`: subgraph centrality
    $[e^{\beta A}]_{vv}$, its Gibbs probability mass function `SimpleGraph.subgraphCentralityPMF`,
    the Shannon entropy bound $S^V(G, \beta) \in [0, \log n_G]$, and the maximization criterion
    $S^V(G, \beta) = \log n_G \iff \forall u, v,\, [e^{\beta A}]_{uu} = [e^{\beta A}]_{vv}$.
  - **Theorem 1** (`SimpleGraph.isWalkRegular_of_accPt_walkEntropy_eq_log_card`) and
    **Conjecture 1** (`SimpleGraph.isWalkRegular_iff_forall_nonneg_walkEntropy_eq_log_card`): if
    $S^V(G, \beta) = \log n_G$ on a set $I \subseteq \mathbb{R}$ admitting an accumulation point,
    then $G$ is walk-regular; in particular, $G$ is walk-regular iff $S^V(G, \beta) = \log n_G$
    for all $\beta \ge 0$.
- **Non--degree-regular 24-vertex counterexample $H_4$ (Section 2)**:
  - `Papers.arxiv_1708_09700.klosterGraph` ($H_m$), `Papers.arxiv_1708_09700.klosterGraphFour`
    ($H_4$ on `Fin 6 × Fin 4`), and `Papers.arxiv_1708_09700.klosterGraphFin24` (the isomorphic
    graph on `Fin 24`), together with block adjacency matrix identities (Figure 1), vertex degrees
    ($m$ vertices of degree $m + 1$ and $m^2 + m$ vertices of degree $m$), non-regularity,
    non-walk-regularity, and automorphism transitivity on equal-degree fibers.
  - Explicit 24-vector orthonormal eigenbasis `Papers.arxiv_1708_09700.klosterOrthonormalBasis`
    establishing the six distinct eigenvalues
    $\bigl\{\frac{3 \pm \sqrt{29}}{2}, 3, \frac{-1 \pm \sqrt{21}}{2}, -1\bigr\}$ (Table 1) and
    closed-form formulas for $f_1(\beta)$ (`Papers.arxiv_1708_09700.klosterHubCentrality_eq`) and
    $f_2(\beta)$ (`Papers.arxiv_1708_09700.klosterCliqueCentrality_eq`), derivatives at
    $\beta = 0$, and the numerical bounds $|f_1(1) - 6.481| < 10^{-3}$ and
    $|f_2(1) - 7.175| < 10^{-3}$.
  - **Theorem 2**
    (`Papers.arxiv_1708_09700.exists_pos_walkEntropy_klosterGraphFour_eq_log_twentyFour`,
    `Papers.arxiv_1708_09700.exists_mem_Ioo_zero_one_walkEntropy_klosterGraphFour_eq`), existence
    of a second root $\beta > 1$
    (`Papers.arxiv_1708_09700.exists_one_lt_walkEntropy_klosterGraphFour_eq_log_twentyFour`), and
    explicit refutations of **Conjecture 2**
    (`Papers.arxiv_1708_09700.not_forall_isWalkRegular_iff_exists_pos_walkEntropy_eq`) and
    **Conjecture 3**
    (`Papers.arxiv_1708_09700.not_forall_walkEntropy_lt_log_card_of_not_regular`).
- **Temperatures classifying walk-regularity (Section 3)**:
  - **Theorem 3** (`Papers.arxiv_1708_09700.finite_pos_walkEntropy_eq_log_card`): for any finite
    simple graph $G$ that is not walk-regular, only finitely many $\beta > 0$ satisfy
    $S^V(G, \beta) = \log n_G$.
  - **Corollary 4** (`Papers.arxiv_1708_09700.exists_pos_forall_isWalkRegular_iff_walkEntropy_eq`)
    and the infinite/uncountable strengthening from the Abstract and Section 1
    (`Papers.arxiv_1708_09700.infinite_pos_forall_isWalkRegular_iff_walkEntropy_eq`,
    `Papers.arxiv_1708_09700.not_countable_pos_forall_isWalkRegular_iff_walkEntropy_eq`): there
    exist uncountably (hence infinitely) many temperatures $\beta_0 > 0$ such that for every
    nonempty finite simple graph $G$, $G$ is walk-regular iff $S^V(G, \beta_0) = \log n_G$.
- **Open conjectures (Section 4)**:
  - The three open problems posed in Section 4—Estrada's $\beta = 1$ conjecture (Conjecture 4,
    `SimpleGraph.EstradaWalkEntropyAtOneConjecture`), the positive rational temperature conjecture
    (Conjecture 5, `SimpleGraph.WalkEntropyRationalTempConjecture`), and the $n_G - 1$ root-count
    bound (Conjecture 6, `SimpleGraph.WalkEntropyMaxRootsConjecture`)—are defined as `Prop`
    predicates with logical implications and characterizations via the countable exceptional set
    `Papers.arxiv_1708_09700.nonWalkRegularMaxEntropyTemps`.

## Section-to-Module Mapping

| Paper Section | Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1 (Walk-regularity, walk entropy, Conjecture 1, Theorem 1) & Section 2 Eq. (1) | `PaperLib/Combinatorics/SpectralGraph/WalkEntropy.lean` | `SimpleGraph.IsWalkRegular`, `SimpleGraph.subgraphCentrality`, `SimpleGraph.walkEntropy`, `SimpleGraph.isWalkRegular_of_accPt_walkEntropy_eq_log_card`, `SimpleGraph.isWalkRegular_iff_forall_nonneg_walkEntropy_eq_log_card` |
| Section 1 (Refutations of Conjectures 2 & 3) & Section 2 ($H_m$, $H_4$, Table 1, Theorem 2, $\beta > 1$ root) | `Papers/arxiv_1708_09700/Counterexample.lean` | `Papers.arxiv_1708_09700.klosterGraph`, `Papers.arxiv_1708_09700.klosterGraphFour`, `Papers.arxiv_1708_09700.klosterOrthonormalBasis`, `Papers.arxiv_1708_09700.exists_pos_walkEntropy_klosterGraphFour_eq_log_twentyFour`, `Papers.arxiv_1708_09700.exists_one_lt_walkEntropy_klosterGraphFour_eq_log_twentyFour`, `Papers.arxiv_1708_09700.not_forall_isWalkRegular_iff_exists_pos_walkEntropy_eq`, `Papers.arxiv_1708_09700.not_forall_walkEntropy_lt_log_card_of_not_regular` |
| Section 3 (Theorem 3, Corollary 4, infinite classifying set) & Section 4 (Conjectures 4–6) | `Papers/arxiv_1708_09700/ClassifyingTemperatures.lean` (with open-conjecture `Prop` definitions in `PaperLib/Combinatorics/SpectralGraph/WalkEntropy.lean`) | `Papers.arxiv_1708_09700.finite_pos_walkEntropy_eq_log_card`, `Papers.arxiv_1708_09700.exists_pos_forall_isWalkRegular_iff_walkEntropy_eq`, `Papers.arxiv_1708_09700.infinite_pos_forall_isWalkRegular_iff_walkEntropy_eq`, `SimpleGraph.EstradaWalkEntropyAtOneConjecture`, `SimpleGraph.WalkEntropyRationalTempConjecture`, `SimpleGraph.WalkEntropyMaxRootsConjecture` |
