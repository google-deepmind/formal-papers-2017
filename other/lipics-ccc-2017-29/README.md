# Exponentially Small Soundness for the Direct Product Z-Test (`lipics-ccc-2017-29`)

> This formalization is of the published version of the paper (DOI `10.4230/LIPIcs.CCC.2017.29`) — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Irit Dinur and Inbal Livni Navon, *Exponentially Small Soundness for the Direct Product Z-Test* (LIPIcs CCC 2017).

## Source & Attribution

- **Title**: *Exponentially Small Soundness for the Direct Product Z-Test*
- **Author(s)**: Irit Dinur, Inbal Livni Navon
- **Copyright**: Copyright © Irit Dinur, Inbal Livni Navon (retained under CC BY 3.0).
- **Source**: `lipics-ccc-2017-29`; DOI: https://doi.org/10.4230/LIPIcs.CCC.2017.29; LIPIcs CCC 2017
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source paper. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules

- [`Papers/lipics-ccc-2017-29.lean`](Papers/lipics_ccc_2017_29/Umbrella.lean) — Umbrella module re-exporting all 18 submodules and proving non-vacuity witnesses (`nonvacuity_tuple_direct_product`, `nonvacuity_set_direct_product`, `nonvacuity_dense_agreement`).
- [`Defs.lean`](Papers/lipics_ccc_2017_29/Defs.lean) — Core definitions: approximate equality `approxEq`, `notApproxEq`, `approxEqOn`, `notApproxEqOn` (Definition 7); plurality `argmaxWeight`, `pluralityOf` (Definition 8); tuple tests `alphaV` (Test 2), `alphaZTwo` (Test 5), `alphaZ` (Test 1); set tests `SetFun`, `alphaZSet` (Tests 3 & 4), `alphaTriangleSet` (Test 6); correlated distributions `rhoCorrWeight` (Definition 13) and `almostRhoCorrWeight` (Definition 32); restrictions, excellence, and local averaging `Restriction`, `IsGoodRestriction`, `IsDPRestriction`, `IsExcellentRestriction`, `localAvgOp`, `candidateProductFun` (Definitions 17–20, 22–23, 25, 30); set pairs `IsGoodPair`, `IsDPPair` (Definitions 35–36); dense agreement and consistency `goodTupleSets`, `ConsistentProductFuns`, `consistentInputs`, `denseDiff`, `denseDiffGlobal`, `denseAgree`, `IsStrongEdge`, `IsWeakEdge`, `consistentInputsGlobal` (Definitions 38–39, 42, 46–47, 49, 55); and closeness/farness `IsEpsDeltaClose`, `IsEpsDeltaFar`, `IsSetEpsDeltaClose`, `IsSetEpsDeltaFar` (Definition 58).
- [`Concentration.lean`](Papers/lipics_ccc_2017_29/Concentration.lean) — Multiplicative Bernoulli Chernoff bounds (Fact 9: `chernoff_bernoulli_lower`, `chernoff_bernoulli_upper`), `ρ`-correlated subset Chernoff bounds (Corollary 10: `corollary10_lower`, `corollary10_upper`, `rhoCorrProb_inter_card_le`, `rhoCorrProb_inter_card_ge`), finite product Hoeffding bounds (Fact 12: `hoeffding_sum_unit_interval`), and counterexamples to literal source typos (`fact9_literal_mu_sq_counterexample`, `fact12_literal_counterexample`).
- [`SubsetConcentration.lean`](Papers/lipics_ccc_2017_29/SubsetConcentration.lean) — Fixed-size subset hypergeometric Chernoff bounds (Claim 11: `claim11_upper`, `claim11_upper_quarter`, `claim11_upper_third`, `claim11_lower`, `claim11_lower_compl`, `claim43_hypergeom_lower`), weighted fixed-size Chernoff bound (Claim 52: `claim52_strong`, `claim52`), subset coverage bound (Claim 54: `claim54`, `claim54_subtype`), and Appendix B permutation Chernoff bound (`perm_bad_locations_chernoff`).
- [`ReverseHypercontractivity.lean`](Papers/lipics_ccc_2017_29/ReverseHypercontractivity.lean) — Bridge from `rhoCorrWeight` to `BooleanFunction.prodMarkovKernel`, two-set reverse hypercontractivity (`two_set_reverse_hypercontractivity`, `two_set_rhc_three_fourths`, `two_set_rhc_half`, `lonely_set_measure_le`).
- [`Claim14RHC.lean`](Papers/lipics_ccc_2017_29/Claim14RHC.lean) — Single-site and tensorized two-exponent reverse hypercontractivity (`prodMarkov_claim14_rhc`) and unconditional proofs of Claim 14 (`claim14`), Corollary 15 (`corollary15`), and Claim 16 (`claim16_le`, `claim16`) under standard Lean axioms.
- [`LocalAveraging.lean`](Papers/lipics_ccc_2017_29/LocalAveraging.lean) — Section 3.1 & 3.2: restriction expectation (`restrictionDistExpect`, `restrictionDistProb_good_ge`) and Lemma 26 (`lemma26_general`, `lemma26`).
- [`LocalConsistency.lean`](Papers/lipics_ccc_2017_29/LocalConsistency.lean) — Section 3.1 & 3.3: Corollary 24 (`corollary24_general`, `corollary24_exp`, `corollary24`), pair-correlation calculus, and Lemma 27 (`lemma27_exp`, `lemma27`).
- [`LocalAgreement.lean`](Papers/lipics_ccc_2017_29/LocalAgreement.lean) — Section 3.3: Lemma 28 (`lemma28_exp`, `lemma28`).
- [`RestrictedCoupling.lean`](Papers/lipics_ccc_2017_29/RestrictedCoupling.lean) — Section 3.4: almost `ρ`-correlated coupling (`claim33`), Claim 31 (`claim31`), and Corollary 34 (`corollary34`).
- [`RestrictedStructure.lean`](Papers/lipics_ccc_2017_29/RestrictedStructure.lean) — Section 3.1 & 3.4: Lemma 29 (`lemma29_exp`, `lemma29`) and Restricted Global Structure (`excellent_is_dp_exp`, `theorem21_with_exponential_error`, `theorem21` / Theorem 6).
- [`DenseAgreement.lean`](Papers/lipics_ccc_2017_29/DenseAgreement.lean) — Section 5.3: dense agreement theorem (`claim50`, `claim51_strong`, `claim51`, `claim53`, `theorem48_with_clique`, `theorem48`).
- [`TupleConsistency.lean`](Papers/lipics_ccc_2017_29/TupleConsistency.lean) — Section 5.2: consistency between restricted global functions (`claim41_strong`, `claim41`, `claim43_of_dp`, `claim43`, `claim44`, `claim45`, `claim40_of_bounds`, `claim40`).
- [`GlobalTuples.lean`](Papers/lipics_ccc_2017_29/GlobalTuples.lean) — Section 5.4 & Section 1: Global Structure for Tuples (`claim56`, `claim57`, `theorem1_uniform`, `theorem1`).
- [`GlobalSets.lean`](Papers/lipics_ccc_2017_29/GlobalSets.lean) — Appendix B: collision probabilities `p₁, p₂` (`nonInjProb_le`, `nonInjCondProb_eq_val`, `nonInjCondProbVal_le`), tuple lift `setFunLift` / `setFunLiftOption` (Definition 61), Item 3 / `⊥`-rejecting V-test reduction (Definition 62, `claim63`, `alphaV_setFunLift_ge`), and `claim64`.
- [`GlobalSetsMain.lean`](Papers/lipics_ccc_2017_29/GlobalSetsMain.lean) — Section 4: Restricted Global Structure for Sets (`lemma37`) and Global Structure for Sets (`theorem5`).
- [`Examples.lean`](Papers/lipics_ccc_2017_29/Examples.lean) — Section 1 illustrative examples: `example2_random_function_expected_alphaZ`, `example2_random_function_far` (Example 2), and `example4_localized_dp_alphaV_lower` (Example 4).
- [`LowerBounds.lean`](Papers/lipics_ccc_2017_29/LowerBounds.lean) — Section 6 lower bound for Test 5 (`balancedMaster`, `balanced_implies_far_tuples`, `balanced_implies_far_sets`, `alphaZTwo_comm`, `claim59`).
- [`SetLowerBounds.lean`](Papers/lipics_ccc_2017_29/SetLowerBounds.lean) — Section 6 Triangle test lower bound (`claim60`) and Section 1 Example 3 (`example3_noisy_direct_product`).

## Theorem-to-Lean Index

| Paper Item | Lean Declaration | Module |
| --- | --- | --- |
| Theorem 1 | `Papers.lipics_ccc_2017_29.theorem1`, `theorem1_uniform` | [`GlobalTuples.lean`](Papers/lipics_ccc_2017_29/GlobalTuples.lean) |
| Test 1 | `Papers.lipics_ccc_2017_29.alphaZ` | [`Defs.lean`](Papers/lipics_ccc_2017_29/Defs.lean) |
| Example 2 | `Papers.lipics_ccc_2017_29.example2_random_function_expected_alphaZ`, `example2_random_function_far` | [`Examples.lean`](Papers/lipics_ccc_2017_29/Examples.lean) |
| Example 3 | `Papers.lipics_ccc_2017_29.example3_noisy_direct_product` | [`SetLowerBounds.lean`](Papers/lipics_ccc_2017_29/SetLowerBounds.lean) |
| Example 4 | `Papers.lipics_ccc_2017_29.example4_localized_dp_alphaV_lower` | [`Examples.lean`](Papers/lipics_ccc_2017_29/Examples.lean) |
| Test 2 | `Papers.lipics_ccc_2017_29.alphaV` | [`Defs.lean`](Papers/lipics_ccc_2017_29/Defs.lean) |
| Test 3 / Test 4 | `Papers.lipics_ccc_2017_29.alphaZSet` | [`Defs.lean`](Papers/lipics_ccc_2017_29/Defs.lean) |
| Theorem 5 | `Papers.lipics_ccc_2017_29.theorem5` | [`GlobalSetsMain.lean`](Papers/lipics_ccc_2017_29/GlobalSetsMain.lean) |
| Theorem 6 / Theorem 21 | `Papers.lipics_ccc_2017_29.theorem21`, `theorem21_with_exponential_error` | [`RestrictedStructure.lean`](Papers/lipics_ccc_2017_29/RestrictedStructure.lean) |
| Definitions 7–8 | `approxEq`, `notApproxEq`, `pluralityOf` | [`Defs.lean`](Papers/lipics_ccc_2017_29/Defs.lean) |
| Fact 9 | `chernoff_bernoulli_lower`, `chernoff_bernoulli_upper`, `fact9_literal_mu_sq_counterexample` | [`Concentration.lean`](Papers/lipics_ccc_2017_29/Concentration.lean) |
| Corollary 10 | `corollary10_lower`, `corollary10_upper`, `rhoCorrProb_inter_card_le`, `rhoCorrProb_inter_card_ge` | [`Concentration.lean`](Papers/lipics_ccc_2017_29/Concentration.lean) |
| Claim 11 | `claim11_upper`, `claim11_lower`, `claim11_lower_compl` | [`SubsetConcentration.lean`](Papers/lipics_ccc_2017_29/SubsetConcentration.lean) |
| Fact 12 | `hoeffding_sum_unit_interval`, `fact12_literal_counterexample` | [`Concentration.lean`](Papers/lipics_ccc_2017_29/Concentration.lean) |
| Definition 13 | `rhoCorrWeight`, `rhoCorrProb` | [`Defs.lean`](Papers/lipics_ccc_2017_29/Defs.lean) |
| Claim 14 / Corollary 15 / Claim 16 | `prodMarkov_claim14_rhc`, `claim14`, `corollary15`, `claim16`, `claim16_le`, `lonely_set_measure_le` | [`Claim14RHC.lean`](Papers/lipics_ccc_2017_29/Claim14RHC.lean) & [`ReverseHypercontractivity.lean`](Papers/lipics_ccc_2017_29/ReverseHypercontractivity.lean) |
| Definitions 17–20, 22–23, 25, 30, 32 | `consistentStrings`, `IsGoodRestriction`, `IsDPRestriction`, `restrictedFun`, `IsExcellentRestriction`, `localAvgOp`, `candidateProductFun`, `almostRhoCorrWeight` | [`Defs.lean`](Papers/lipics_ccc_2017_29/Defs.lean) |
| Corollary 24 | `corollary24` | [`LocalConsistency.lean`](Papers/lipics_ccc_2017_29/LocalConsistency.lean) |
| Lemma 26 | `lemma26` | [`LocalAveraging.lean`](Papers/lipics_ccc_2017_29/LocalAveraging.lean) |
| Lemma 27 | `lemma27` | [`LocalConsistency.lean`](Papers/lipics_ccc_2017_29/LocalConsistency.lean) |
| Lemma 28 | `lemma28` | [`LocalAgreement.lean`](Papers/lipics_ccc_2017_29/LocalAgreement.lean) |
| Lemma 29 | `lemma29` | [`RestrictedStructure.lean`](Papers/lipics_ccc_2017_29/RestrictedStructure.lean) |
| Claim 31, Claim 33, Corollary 34 | `claim31`, `claim33`, `corollary34` | [`RestrictedCoupling.lean`](Papers/lipics_ccc_2017_29/RestrictedCoupling.lean) |
| Definitions 35–36 | `IsGoodPair`, `IsDPPair` | [`Defs.lean`](Papers/lipics_ccc_2017_29/Defs.lean) |
| Lemma 37 | `lemma37` | [`GlobalSetsMain.lean`](Papers/lipics_ccc_2017_29/GlobalSetsMain.lean) |
| Definitions 38–39, 42 | `goodTupleSets`, `ConsistentProductFuns`, `consistentInputs` | [`Defs.lean`](Papers/lipics_ccc_2017_29/Defs.lean) |
| Claim 40, Claim 41, Claim 43, Claim 44, Claim 45 | `claim40`, `claim41`, `claim43`, `claim44`, `claim45` | [`TupleConsistency.lean`](Papers/lipics_ccc_2017_29/TupleConsistency.lean) |
| Definitions 46–47, 49 | `denseDiff`, `denseDiffGlobal`, `denseAgree`, `IsStrongEdge`, `IsWeakEdge` | [`Defs.lean`](Papers/lipics_ccc_2017_29/Defs.lean) |
| Theorem 48, Claim 50, Claim 51, Claim 53 | `theorem48`, `theorem48_with_clique`, `claim50`, `claim51`, `claim53` | [`DenseAgreement.lean`](Papers/lipics_ccc_2017_29/DenseAgreement.lean) |
| Claim 52, Claim 54 | `claim52`, `claim54` | [`SubsetConcentration.lean`](Papers/lipics_ccc_2017_29/SubsetConcentration.lean) |
| Definition 55, Claim 56, Claim 57 | `consistentInputsGlobal`, `claim56`, `claim57` | [`GlobalTuples.lean`](Papers/lipics_ccc_2017_29/GlobalTuples.lean) & [`Defs.lean`](Papers/lipics_ccc_2017_29/Defs.lean) |
| Definition 58, Test 5, Claim 59 | `IsEpsDeltaClose`, `IsEpsDeltaFar`, `alphaZTwo`, `claim59` | [`Defs.lean`](Papers/lipics_ccc_2017_29/Defs.lean) & [`LowerBounds.lean`](Papers/lipics_ccc_2017_29/LowerBounds.lean) |
| Test 6, Claim 60 | `alphaTriangleSet`, `claim60` | [`Defs.lean`](Papers/lipics_ccc_2017_29/Defs.lean) & [`SetLowerBounds.lean`](Papers/lipics_ccc_2017_29/SetLowerBounds.lean) |
| Definitions 61–62, Claim 63, Claim 64 | `setFunLift`, `setTestItem3PassProb`, `claim63`, `claim64` | [`GlobalSets.lean`](Papers/lipics_ccc_2017_29/GlobalSets.lean) |

## Formalization Notes

1. **Fact 9 (`paper.md` lines 262 and 268)**: The printed Chernoff formulas write $e^{-\delta^2 \mu^2 / 2}$ and $e^{-\delta^2 \mu^2 / 3}$ with $\mu^2$ in the exponent rather than $\mu = \mathbb{E}[X]$. Under the paper's hypotheses ($k = 8$, $p_i \equiv 1/2$, $\mu = 4$, $\delta = 1/2$), $\Pr[X \le 2] = 37/256 > e^{-2}$, disproving the literal $\mu^2$ form. `Concentration.lean` records the counterexample `fact9_literal_mu_sq_counterexample` alongside the standard multiplicative Chernoff bounds `chernoff_bernoulli_lower` and `chernoff_bernoulli_upper` (with $\mu$ in the exponent), which suffice for all downstream uses.
2. **Fact 12 (`paper.md` line 310)**: The printed Hoeffding formula writes $\Pr[|X - \mu| > t] \le 2 e^{-t^2 k}$ rather than $2 e^{-2 t^2 / k}$. Under $k = 4$, $X_i \sim \mathrm{Bern}(1/2)$, $t = 1$, $\Pr[|X - 2| > 1] = 1/8 > 2 e^{-4}$. `Concentration.lean` records `fact12_literal_counterexample` alongside the standard finite-sum Hoeffding bound `hoeffding_sum_unit_interval` (which directly establishes Claim 52 `claim52_strong` / `claim52` since $w \le k/10$ gives $2 (\alpha k)^2 / w \ge 20 \alpha^2 k$).
3. **Claim 14 / Corollary 15 / Claim 16 (`paper.md` lines 319–334, Appendix A)**: Both the symmetric two-set reverse hypercontractivity bounds (`two_set_reverse_hypercontractivity`, `two_set_rhc_three_fourths`, `two_set_rhc_half`, `lonely_set_measure_le` in `ReverseHypercontractivity.lean`) and the full two-exponent Mossel–Oleszkiewicz–Sen Proposition 9.2 inequality (`prodMarkov_claim14_rhc`), Claim 14 (`claim14`), Corollary 15 (`corollary15`), and Claim 16 (`claim16_le`, `claim16` in `Claim14RHC.lean`) are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero megatheorems.
4. **Theorem 1, Theorem 5, Theorem 21, and Claim 41 at $\varepsilon$ close to $1$ (`paper.md` lines 1235, 1102, 484)**: When $\varepsilon$ is close to $1$, bounds of the form $\varepsilon / 2 - \varepsilon^2 \ge \varepsilon / 3$ or $\varepsilon - 4 \varepsilon^2 > 0$ do not require $\varepsilon < 1/6$ or $1 - 4\varepsilon > 0$ once bad-good probabilities are bounded by $k^2 e^{-\alpha k / 60}$ (via `corollary24_exp`) rather than $\varepsilon^2$, and in Theorem 5 the conclusion $\varepsilon - 4 \varepsilon^2 \le 0$ holds trivially whenever $\varepsilon \ge 1/4$. All main theorems hold uniformly for all $\varepsilon \in (e^{-c \lambda^2 k}, 1]$ without needing $\varepsilon \ll 1$ or divisibility $10 \mid k$ (using `k / 10` for all sufficiently large $k$, which recovers the exact $10 \mid k$ case).
5. **Claim 59 and Claim 60 (`paper.md` lines 1817, 1932)**: The paper's proofs use probabilistic constructions over random balanced master functions $p_b : [N] \to [M] \setminus \{0\}$ (`M \le \sqrt{N}`, `M, N \ge e^{k^2}`) and random corruption coordinates per input. `LowerBounds.lean` and `SetLowerBounds.lean` construct an explicit deterministic balanced master map `balancedMaster` and prove existence of the corruption choice by averaging over finite choice spaces, establishing `claim59` and `claim60` cleanly for all sufficiently large $N, M$ (`N, M \ge M₀(k)`).
6. **Non-triviality of `N, M` in Theorem 1 (`paper.md` line 42) and Theorem 5 (`paper.md` line 99)**: In Theorem 1, `theorem1` assumes `1 < N` and `1 < M` matching the paper, while `theorem1_uniform` establishes the uniform statement for all `N, M > 0` with constants `c₁, c₂` independent of `N, M`. In Theorem 5, `0 < M` is included so `[M]` is nonempty, and $N > k^2 e^{10 c \lambda k}$ already forces $N > k^2 \ge k \ge 1$.
