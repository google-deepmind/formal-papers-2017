# A Duality Between Depth-Three Formulas and Approximation by Depth-Two (`arXiv:1705.03588v1`)

Lean 4 formalization of Shuichi Hirahara, *"A Duality Between Depth-Three Formulas and
Approximation by Depth-Two"* (`arXiv:1705.03588v1`).

## Source & Attribution

- **Title**: *A Duality Between Depth-Three Formulas and Approximation by Depth-Two*
- **Author(s)**: Shuichi Hirahara
- **Copyright**: Copyright © 2017 Shuichi Hirahara (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1705.03588 (`arXiv:1705.03588v1`, submitted 2017-05-09)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

All paper-specific definitions and results live in `namespace Papers.arxiv_1705_03588` and are
re-exported by `Papers/arxiv_1705_03588.lean`. Reusable textbook depth-three formula foundations live
in `PaperLib/Computability/Circuit/DepthThree.lean`.

| Module | Contents |
|---|---|
| `PaperLib.Computability.Circuit.DepthThree` | Textbook definitions of monotone CNFs, depth-three `OR ∘ AND ∘ OR` formulas, exact minimal sizes, and Quine's theorem (1954). |
| `Papers.arxiv_1705_03588.Defs` | Finite distributions `DistOn`, circuit classes `CircuitClass`, one-sided correlation per size `D_μ^𝒞(f)` / `D^𝒞(f)`, `OR ∘ 𝒞` size, shared-clause depth-three circuit size, and hypergraph hitting-set quantities `τ(ℋ)`, `t(ℋ)`, `T(n, τ)`. |
| `Papers.arxiv_1705_03588.Duality` | Chvátal greedy dual-fitting, LP strong duality via Farkas's lemma, attainment of hardest distributions, and the main duality theorem (Theorem 1 / Theorem 6). |
| `Papers.arxiv_1705_03588.HardDistributions` | Symmetry-invariant hardest distributions (Lemma 7, Corollary 8, Corollary 9), `AC⁰[p]` one-sided parity correlation (Theorem 4), hardest distribution for monotone CNFs on `MAJ_n` (Proposition 10), and hypergraph characterization of `L₃⁺(MAJ_n)` (Corollary 11). |
| `Papers.arxiv_1705_03588.MonotoneMajority` | Zykov's clique-counting theorem and tight `Θ̃(2^{n/2})` bounds for monotone bottom-fan-in-2 depth-three circuits computing `MAJ_n` (Proposition 12). |
| `Papers.arxiv_1705_03588.MonotoneApprox` | Quine's theorem recall, standard-axiom disproof of the reversed-inequality typo in Theorem 13, general duality transfer theorem, and unconditional exponential monotone vs. nonmonotone CNF approximation separation (Theorem 3 / Theorem 13). |
| `Papers.arxiv_1705_03588.UniversalBounds` | Extended Hamming-code sphere partition (Fact 17), sphere CNF and single-clause restriction facts (Facts 18–19), universal bound `L₃(f) ≤ 2^{n+3}/n` (Lemma 16) with counting tightness remark, random-function tail claim via Hoeffding's inequality (Claim 20), and tight universal CNF approximation bounds (Theorem 2 / Theorem 15). |
| `Papers.arxiv_1705_03588.ParityBounds` | Satisfiability Coding Lemma (Lemma 21), width-reduction coding bound (Theorem 22), tight one-sided CNF approximation bounds for `PAR_n` (Corollary 23), `2^{2√n - 5} ≤ L₃(PAR_n) ≤ 2^{2√n} √n` (Theorem 24), and the quadratic depth-three circuit vs. formula separation (Section 1 unnumbered Corollary). |

## Main Results Correspondence

| Paper Item (`arXiv:1705.03588v1`) | Lean Declaration (`Papers.arxiv_1705_03588.*`) |
|---|---|
| Quine's Theorem (Section 1, unnumbered) | `quine_exact_monotone_cnf` (`PaperLib.Circuit.minMonotoneCNFSize_eq_minCNFSize`) |
| Theorem 1 (Section 1, informal duality) | `CircuitClass.duality`, `CircuitClass.duality_and_attainment` |
| Theorem 2 (Section 1, informal universal approximator) | `thm_universal_approximator_upper`, `thm_universal_approximator_lower` |
| Theorem 3 (Section 1, informal monotone approximation separation) | `monotone_cnf_approx_separation`, `monotone_approx_separation_of_depthThree_gap` |
| Corollary (Section 1, unnumbered) | `cor_parity_circuit_vs_formula_separation` |
| Theorem 4 (Section 1) | `ac0Mod_oneSided_parity_correlation` |
| Theorem 6 (Section 2) | `CircuitClass.duality`, `duality_cnf`, `duality_monotone_cnf` |
| Lemma 7 (Section 3) | `exists_invariant_hardest_dist`, `lemma_symmetric_cnf` |
| Corollary 8 (Section 3) | `cor_symmetric_cnf`, `cor_symmetric_monotone_cnf` |
| Corollary 9 (Section 3) | `cor_hard_dist_of_parity` |
| Proposition 10 (Section 3) | `prop_hardest_for_maj` |
| Corollary 11 (Section 3) | `cor_characterizing_majority`, `hypergraphT_eq_choose_mul_monotoneCnfCorr` |
| Proposition 12 (Section 3) | `prop_monotone_maj_bottom_two` (using `card_isNClique_le_div_pow_of_cliqueFree`) |
| Theorem 13 (Section 4) | `monotone_cnf_approx_separation` (via `monotone_approx_separation_of_depthThree_gap`; see Formalization Notes) |
| Theorem 15 (Section 5) | `thm_universal_approximator_upper`, `thm_universal_approximator_lower` |
| Lemma 16 (Section 5) | `lemma_universal_bound` |
| Fact 17 (Section 5) | `fact_cover_by_sphere` |
| Fact 18 (Section 5) | `fact_sphere_cnf_size` |
| Fact 19 (Section 5) | `fact_clause_in_sphere` |
| Remark (Section 5, unnumbered) | `remark_universal_bound_tight` |
| Claim 20 (Section 5) | `claim_random_func_approx_prob` |
| Lemma 21 (Section 6) | `lemma_sat_coding` |
| Theorem 22 (Section 6) | `thm_isolated_solutions_bound` |
| Corollary 23 (Section 6) | `cor_parity_approx` |
| Theorem 24 (Section 6) | `thm_parity_depthThree_formula` |

## Formalization Notes

- **Reversed inequality in Theorem 13 (Section 4, `arXiv:1705.03588v1`)**:
  In the formal statement of Theorem 13, items 1 and 2 write
  `Pr_{x ∼ μ_n}[φ_n(x) = 1] ≤ ε(n)` and `Pr_{x ∼ μ_n}[φ_n^+(x) = 1] ≤ ε(n)` where `≥ ε(n)` is
  intended (as confirmed by the proof of Theorem 13 and the informal statement in Theorem 3).
  Under the literal `≤ ε(n)` condition, the constant-false monotone CNF `[[]]` of size `1`
  accepts no inputs, satisfies `φ⁻¹(1) ⊆ f_n⁻¹(1)`, and achieves
  `Pr_{x ∼ μ_n}[[[]](x) = 1] = 0 ≤ ε(n)`, making item 2 false for any `c > 0` and large `n`. We
  record this under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in
  `Papers.arxiv_1705_03588.monotone_approx_literal_le_false` and formalize the intended `≥ ε(n)`
  statement in `Papers.arxiv_1705_03588.monotone_cnf_approx_separation` (with its standard-axiom
  transfer core `Papers.arxiv_1705_03588.monotone_approx_separation_of_depthThree_gap`).
