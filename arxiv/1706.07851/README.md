# A practical fpt algorithm for Flow Decomposition and transcript assembly (`arXiv:1706.07851`)

Lean 4 (`v4.36.0`) formalization of all definitions, algorithms, lemmas, propositions, theorems,
corollaries, and open conjecture statements in Kyle Kloster, Philipp Kuinke, Michael P. O'Brien,
Felix Reidl, Fernando Sánchez Villaamil, Blair D. Sullivan, and Andrew van der Poel, *"A practical
fpt algorithm for Flow Decomposition and transcript assembly"* (`arXiv:1706.07851`).

All results are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`)
with zero `sorry`s and zero megatheorem axioms (including a self-contained proof of Drucker's
AND-distillation theorem and the Bodlaender–Jansen–Kratsch AND-cross-composition framework, as well
as a self-contained Steinitz-tube binary ILP FPT decider). All declarations live in
`namespace Papers.arxiv_1706_07851` and are exported by `Papers/arxiv_1706_07851.lean`.

## Source & Attribution

- **Title**: *A practical fpt algorithm for Flow Decomposition and transcript assembly*
- **Author(s)**: Kyle Kloster, Philipp Kuinke, Michael P. O'Brien, Felix Reidl, Fernando Sánchez Villaamil, Blair D. Sullivan, Andrew van der Poel
- **Copyright**: Copyright (c) 2017 Kyle Kloster, Philipp Kuinke, Michael O'Brien, Felix Reidl, Fernando Sánchez Villaamil, Blair D. Sullivan, Andrew van der Poel
- **Source**: https://arxiv.org/abs/1706.07851 (`arXiv:1706.07851`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

1. **Lemma 4 (`lem:num_routings`, `main.tex:507-544`, `arXiv:1706.07851`) — boundary case `k = 1`**:
   The paper states that for every integer `k` and every top-cut `A^+(S_i)`, there are at most
   `√k * (0.649 * k)^k` routings of `k` paths over `A^+(S_i)`. At `k = 1` and cut size `ℓ = 1`,
   however, there is `1` surjective routing (`S(1, 1) * 1! = 1`), whereas
   `√1 * (0.649 * 1)^1 = 0.649 < 1`. In `RoutingBounds.lean`, we record this boundary discrepancy
   via the public standard-Lean-axioms counterexample
   `Papers.arxiv_1706_07851.num_routings_counterexample_k_one`, and prove the sharp bound for all
   `k ≥ 2` in `Papers.arxiv_1706_07851.card_surjections_le_sqrt_mul_pow` and
   `Papers.arxiv_1706_07851.card_routing_le`. Downstream results (`card_dpTable_le_main`,
   `thm_runtime`, `thm_main_exp_sq`, `KFD_decidableInExpTime_sq`, `KFD_mem_FPT`) handle `k = 1`
   directly (where every table has at most `1` entry) and therefore hold unconditionally for all
   `k ≥ 1`.

## Scope & Implementation Notes

- **Lemma 7 (`lem:k_opt_bound`, `main.tex:668-689`, `arXiv:1706.07851`)**:
  The source states Lemma 7 under the assumption `|C₁| ≥ |C₂|`. The proof does not require this
  ordering between the two cut sizes, so `Papers.arxiv_1706_07851.k_opt_lower_bound` (and its
  integer form `k_opt_lower_bound_nat`) are proved for arbitrary pairs of top-cuts `C₁, C₂`,
  strictly generalizing the stated hypothesis.
- **Proposition 6 (`prop:ilp-fpt`, `main.tex:570-574`) and Proposition 9 (`thm:no-poly-kernel`, `main.tex:980-984`)**:
  Both cited external propositions are proved unconditionally from scratch under standard Lean
  axioms rather than assumed as axioms:
  - Proposition 6 is proved for binary (`{0, 1}`) linear systems via Cramer/conformal decomposition
    (`BinaryILP.lean`) and a discrete Steinitz-lemma tube-BFS algorithm (`SteinitzRuntime.lean`,
    `FPTExecILP.lean`), yielding an executable multi-tape Turing decider in `FPT`
    (`FPTDecider.lean`).
  - Proposition 9 is proved by formalizing Drucker's (2015) information-theoretic AND-distillation
    theorem (`AndDistillationCover.lean`, `AndDistillationAM.lean`, `AndDistillation.lean`),
    together with the Bodlaender–Jansen–Kratsch (2014) AND-cross-composition reduction and Yap's
    collapse `NP ⊆ coNP/poly → PH = Σ₃` from `CslibFrontier` (`AndCrossComp.lean`).
- **Conjecture 13 (`conjecture`, `main.tex:1144-1148`)**:
  Conjecture 13 is an open problem posed in Section 6; it is formalized as a `Prop` definition
  `Papers.arxiv_1706_07851.MinDecompFullRankConjecture` (not an axiom).

## Module Overview

| Module | Summary |
| :--- | :--- |
| `Defs.lean` | `StDAG`, `TopOrder`, `StPath`, `StFlow`, flow decompositions, `Routing`, `IsExtension` |
| `Instances.lean` | Concrete `FlowDAG`, multi-tape TM encodings, and `KFD`, `UKFD`, `UKFR`, `KFWA`, `X3HS` |
| `RoutingBounds.lean` | Stirling/Robbins bounds, `k = 1` counterexample, Lemma 4 for `k ≥ 2` |
| `DPAlgorithm.lean` | `BinEq`/`BinSystem`, DP tables, Lemma 3, Lemma 5, full-rank uniqueness, Conjecture 13 |
| `BinaryILP.lean` | Hadamard/Cramer bounds and shifted positive integer solution proximity for `{0, 1}` ILPs |
| `SteinitzRuntime.lean` | Discrete Steinitz lemma, tube reachability, Proposition 6, Theorem 7, Theorem 1 |
| `FPTDetKahn.lean` | Executable Kahn topological ordering and Leibniz determinant |
| `FPTLinearAlg.lean` | Executable full-row-rank check and equation merging (`addEqs`, `sameSolSet`) |
| `FPTExecDP.lean` | Executable DP table construction `dpTableExec` and equivalence with `dpTable` |
| `FPTExecILP.lean` | Executable tube-BFS positive ILP solver `solvePosILP` and padded decider `kfdPadDecide` |
| `FPTDeciderCore.lean` | Polynomial-time certificates for Kahn, determinants, linear algebra, and `dpTableExec` |
| `FPTDecider.lean` | Polynomial-time certificate for `kfdPadDecide`, `KFD_decidableInExpTime_sq`, `KFD_mem_FPT` |
| `Preprocessing.lean` | Arc reversal, Lemma 6 (out-deg 1 & in-deg 1 contraction + poly-time recovery), Lemma 7 |
| `FlowNP.lean` | Unary `encKFDUnary`, `IsFlowSplit124`, `NP` memberships, and `UKFD ↔ UKFR` Turing reduction |
| `FlowHardnessGadget.lean` | `ThreeSATThree → {1, 2, 4}` flow DAG gadget and polynomial-time computability |
| `FlowHardness.lean` | NP-completeness of `KFD`, `UKFD {1, 2, 4}` (binary & unary `k`), and `UKFR {1, 2, 4}` (Lemma 8) |
| `AndDistillationCover.lean` | Mutual information, Pinsker/TV bounds, and Drucker pair-template covering lemmas |
| `AndDistillationAM.lean` | AM amplification and template distinguisher for AND-compression |
| `AndDistillation.lean` | Drucker's AND-distillation theorem (`NP ⊆ coNP/poly` and `PH = Σ₃`) |
| `AndCrossComp.lean` | Definitions 8–9 (`IsPolyEquivalence`, `ANDCrossComposes`) and Proposition 9 |
| `FlowChain.lean` | Normalized DAGs, series chaining `chainTwo`/`chainList`/`chainNormDAGs`, and `gadgetDAG` |
| `NoPolyKernel.lean` | Weight-multiset equivalence, AND-cross-compositions, Theorem 10, and Corollary 11 |
| `X3HS.lean` | `PositiveOneInExactThreeSAT → X3HS` reduction, `X3HS_npComplete`, and `KFWA_mem_NP` |
| `WeightAssignment.lean` | `X3HS → KFWA` reduction, Theorem 12 (`KFWA_npComplete`), and Section 6 full-rank remark |
| `Witnesses.lean` | Non-degenerate concrete witnesses instantiating core definitions and theorems |

## Statement Mapping

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_1706_07851` | Module |
| :--- | :--- | :--- |
| Problem `$k$-FD` (`main.tex:258-261`) | `KFDInstance`, `encKFD`, `KFD` | `Instances` |
| Theorem 1 (`mainthm`, `main.tex:294-297`) | `thm_main_exp_sq`, `KFD_decidableInExpTime_sq`, `KFD_mem_FPT` | `SteinitzRuntime`, `FPTDecider` |
| Definition 2 (`def:extension`, `main.tex:374-379`) | `Routing`, `IsExtension` | `Defs` |
| Lemma 3 (`lem:correctness`, `main.tex:482-500`) | `dpFinalTable_correct_int`, `dpFinalTable_correct_pos`, `hasExactFlowDecomp_iff_dpFinalTable` | `DPAlgorithm` |
| Lemma 4 (`lem:num_routings`, `main.tex:507-544`) | `num_routings_counterexample_k_one`, `card_surjections_le_sqrt_mul_pow`, `card_routing_le` | `RoutingBounds` |
| Lemma 5 (`lem:linear-systems`, `main.tex:546-562`) | `ncard_dpSystems_mul_le`, `card_dpSystems_le`, `ncard_dpTable_le` | `DPAlgorithm` |
| Proposition 6 (`prop:ilp-fpt`, `main.tex:570-574`) | `prop_ilp_fpt`, `solvePosILP`, `solvePosILP_iff` | `SteinitzRuntime`, `FPTExecILP` |
| Theorem 7 (`thm:runtime`, `main.tex:580-604`) | `card_dpTable_le_main`, `thm_runtime`, `KFD_decidableInExpTime_sq` | `SteinitzRuntime`, `FPTDecider` |
| Algorithm 1 (`alg:main`, `main.tex:1198-1244`) | `kahnOrder`, `dpTableExec`, `solvePosILP`, `kfdPadDecide`, `kfdPadDecide_iff` | `FPTDetKahn`, `FPTExecDP`, `FPTExecILP` |
| Lemma 6 (`lem:contracted`, `main.tex:635-660`) | `contractOutDegOne_iff`, `contractInDegOne_iff`, `uncontractPathList`, `computableInPolyTime_uncontractPathList` | `Preprocessing` |
| Lemma 7 (`lem:k_opt_bound`, `main.tex:668-689`) | `cutFlowMultiset`, `k_opt_lower_bound_nat`, `k_opt_lower_bound` | `Preprocessing` |
| Problem `U-kFD` (`main.tex:918-921`) | `UKFD`, `encKFD`, `encKFDUnary` | `Instances`, `FlowNP` |
| Problem `U-kFR` (`main.tex:922-926`) | `UKFRInstance`, `encUKFR`, `UKFR` | `Instances` |
| Lemma 8 (`main.tex:928-938`) | `UKFR_124_npComplete`, `UKFD_124_npComplete`, `UKFD_124_npComplete_unary`, `KFD_npComplete`, `polyTimeTuringReducible_UKFD_UKFR` | `FlowHardness`, `FlowNP` |
| Definition 8 (Poly. equiv. rel., `main.tex:945-954`) | `IsPolyEquivalence` | `AndCrossComp` |
| Definition 9 (`def:and-cross-comp`, `main.tex:963-974`) | `IsANDCrossComposition`, `ANDCrossComposes` | `AndCrossComp` |
| Proposition 9 (`thm:no-poly-kernel`, `main.tex:980-984`) | `not_hasPolyKernel_of_andCrossComposes`, `not_hasPolyKernel_of_andCrossComposes_of_PH_ne_SigmaP_three`, `NP_subset_coNPPoly_of_andCrossComposes`, `PH_eq_SigmaP_three_of_andCrossComposes` | `AndCrossComp` |
| Theorem 10 (`thm:kfd_nopolyker`, `main.tex:986-1038`) | `andCrossComposes_UKFR_124_KFD`, `KFD_no_poly_kernel`, `KFD_no_poly_kernel_of_PH_ne_SigmaP_three`, `KFD_no_poly_compression`, `NP_subset_coNPPoly_of_KFD_hasPolyKernel`, `PH_eq_SigmaP_three_of_KFD_hasPolyKernel` | `NoPolyKernel` |
| Corollary 11 (`main.tex:1044-1047`) | `UKFD_no_poly_kernel`, `UKFD_unary_no_poly_kernel`, `UKFR_no_poly_kernel` (and `*_of_PH_ne_SigmaP_three` forms) | `NoPolyKernel` |
| Problem `kFWA` (`main.tex:1063-1068`) | `KFWAInstance`, `encKFWA`, `KFWA` | `Instances` |
| Problem `X3HS` (`main.tex:1074-1080`) | `X3HSInstance`, `encX3HS`, `X3HS`, `X3HS_npComplete` | `Instances`, `X3HS` |
| Theorem 12 (`thm:x3h-reduction`, `main.tex:1082-1123`) | `polyTimeReducible_X3HS_KFWA`, `KFWA_npHard`, `KFWA_npComplete` | `WeightAssignment` |
| Section 6 full-rank remark (`main.tex:1138-1141`) | `x3hsDAG_exists_fullRank_decomp`, `unique_solution_of_full_rank` | `WeightAssignment`, `DPAlgorithm` |
| Conjecture 13 (`conjecture`, `main.tex:1144-1148`) | `MinDecompFullRankConjecture` | `DPAlgorithm` |
