# Power Control for Multi-Cell Networks with Non-Orthogonal Multiple Access (`arXiv:1707.08204v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Zhaohui Yang, Cunhua Pan, Wei Xu, Yijin Pan, Ming Chen, and Maged Elkashlan, *"Power Control for Multi-Cell Networks with Non-Orthogonal Multiple Access"* (`arXiv:1707.08204v2`).

## Formalization Notes

1. **Omitted $\log_2(\cdot)$ in the reduced multi-cell sum-rate objectives (Section IV-B, eqs. (19a) and (20a), `multicellNOMA20171031_versionF2arxiv.tex`, lines 568–574 and 646–652, `arXiv:1707.08204v2`)**
   - **Note**: In Section IV-A, equation (18) (lines 532–543) expresses the optimal single-cell negative sum-rate contribution on subchannel $m$ of base station $i$ as
     $$-B \log_2\!\left(1 + \frac{q_{im}}{2^{\sum_{j=J_{i(m-1)}+1}^{J_{im}-1} \frac{R_{ijm}}{B}} x_{i J_{im} m}} - \sum_{j=J_{i(m-1)}+1}^{J_{im}-1} \frac{\left(2^{\frac{R_{ijm}}{B}}-1\right)x_{ijm}}{2^{\sum_{l=j}^{J_{im}-1}\frac{R_{ilm}}{B}} x_{i J_{im} m}}\right) - \sum_{j=J_{i(m-1)}+1}^{J_{im}-1} R_{ijm},$$
     and Section IV-B retains $\log_2(\cdot)$ in the unnumbered difference-of-convex decomposition displays (lines 676–702). When substituting equation (18) into the multi-cell objective (19a) and the per-base-station subproblem (20a), the $\log_2(\cdot)$ operator around the parenthesized SINR expression was inadvertently omitted (printing $-B(\cdots)$ instead of $-B\log_2(\cdots)$).
   - **Counterexample (`errata_eq19a_missing_log2_counterexample` in `Papers/arxiv_1707_08204/MultiCellSumRate.lean`)**: Consider a single-cell, two-subchannel, two-user-per-subchannel NOMA network ($I = 1$, $M = 2$, $N_{1m} = 2$, $B = 1$, $R_{1jm} = 1$, $Q_1 = 10$) with effective interference vectors $H_{1\cdot 1} = (2, 1)$ and $H_{1\cdot 2} = (2, 1/2)$. Both subchannel power allocations $q_A = (9/2, 11/2)$ and $q_B = (4, 6)$ satisfy all reduced constraints (19b)–(19d) with $x = H$. Under the true logarithmic objective from equation (18), $q_A$ achieves strictly lower negative sum rate than $q_B$:
     $$-\log_2(9/4) - \log_2(9/2) - 2 = -\log_2(81/8) - 2 < -\log_2(10) - 2 = -\log_2(2) - \log_2(5) - 2,$$
     whereas under the unlogged affine expression printed in equations (19a) and (20a), $q_B$ gives a strictly smaller value ($-7 < -27/4$).
   - **Amended formalization**: `reducedNegSumRate` and `theorem5_sumRateMax_equiv` in `Papers/arxiv_1707_08204/MultiCellSumRate.lean` restore the $\log_2(\cdot)$ factor from equation (18), establishing exact equivalence between the master and reduced multi-cell sum-rate problems.

## Source & Attribution

- **Title**: *Power Control for Multi-Cell Networks with Non-Orthogonal Multiple Access*
- **Author(s)**: Zhaohui Yang, Cunhua Pan, Wei Xu, Yijin Pan, Ming Chen, Maged Elkashlan
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1707.08204 (`arXiv:1707.08204v2`); arXiv cs.IT (2017)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Version formalized**: `arXiv:1707.08204v2` (the latest version on arXiv; v1 submitted 2017-06-14, v2 revised 2017-11-02).
- **Mathematical scope**: Covers all analytical definitions, algorithms, theorems, corollaries, and appendix proofs in **Sections II–V and Appendices A–D**:
  - **Section II** (System Model and Problem Formulation): downlink SISO multi-cell NOMA networks, SIC decoding order, achievable rates, effective interference kernels $H_{ijm}$, and master power-control feasibility.
  - **Section III & Appendices A–B** (Sum Power Minimization): reduction to subchannel total powers (Theorem 1), standard interference function properties (Theorem 2), convergence of Algorithm 1 (DPC-SPM) to the unique positive fixed point (Corollary 1), componentwise minimality and global optimality (Corollaries 2–3), and strict antitonicity of minimum power in equal rate demands (Section III-C).
  - **Section IV & Appendices C–D** (Sum Rate Maximization): convexity of single-cell negative sum rate and feasible region (Theorem 3), closed-form single-cell power allocation via KKT optimality (Theorem 4), equivalence between the master and reduced multi-cell sum-rate problems (Theorem 5), difference-of-convex (DC) decomposition $K_i = F_i - G_i$ and majorization surrogate $\tilde{K}_i$ (Algorithm 2 DPC-SRM), monotone descent and uniform lower-boundedness of DPC-SRM (Section IV-C), and the cross-cell interference message identity (Section IV-D).
  - **Section V** (Extension to MIMO-NOMA Systems): cluster-level zero-forcing detection vectors, effective direct channel gains, effective interference kernel verification, and MIMO-NOMA specializations of Theorem 1, Corollary 1, and Theorem 5.
- **Out of scope**: **Section VI** (Numerical Results) empirical Monte Carlo simulations and figures.

## Module Mapping

| Source Section / Result | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Reusable Standard Interference Framework | `PaperLib/Optimization/MonotoneOperator/StandardInterference.lean` | `PaperLib.Optimization.IsStandardInterference`, `fixedPoint_unique`, `iterate_tendsto`, `feasible_iff_exists_fixedPoint` |
| Section II & Section V System Models (eqs. (1)–(8), (12), (26)–(32)) | `Papers/arxiv_1707_08204/SystemModel.lean` | `MultiCellNOMA`, `MIMOMultiCellNOMA`, `IsNOMAInterferenceKernel`, `MultiCellNOMA.interferenceTerm`, `MultiCellNOMA.achievableRate`, `IsMasterFeasible`, `sampleTwoCellNetwork` |
| Section III & Appendices A–B (Theorems 1–2, Corollaries 1–3, eqs. (9)–(12), (A.1)–(A.7), (B.1)–(B.2)) | `Papers/arxiv_1707_08204/SumPowerMin.lean` | `partialMinPower`, `closedFormMinPower`, `reducedPowerOp`, `theorem1_feasible_iff`, `theorem1_sumPowerMin_of_reduced_opt`, `theorem2_reducedPowerOp_isStandardInterference`, `dpcSpmIterate`, `corollary1_dpcSpm_converges`, `corollary2_componentwise_min`, `corollary3_feasible_iff_fixedPoint`, `corollary3_unique_optimal`, `equalRateDemand_strictAnti_power` |
| Section IV-A & Appendix C (Theorem 3, eqs. (15)–(16), (C.1)–(C.4)) | `Papers/arxiv_1707_08204/SingleCellConvexity.lean` | `singleCellNegSumRate`, `IsSingleCellFeasible`, `singleCellMinPowerThreshold`, `singleCellNegSumRate_telescoping`, `singleCellNegSumRate_convexOn`, `isSingleCellFeasible_convex`, `theorem3_singleCell_convexOn` |
| Section IV-A & Appendix D (Theorems 3–4, eqs. (16)–(18), (D.1)–(D.9)) | `Papers/arxiv_1707_08204/SingleCellSumRate.lean` | `singleCellOptPower`, `singleCellOptVal`, `theorem3_singleCell_feasible_iff`, `theorem4_singleCell_optVal`, `IsSingleCellKKT`, `theorem4_singleCell_kkt`, `theorem4_singleCell_isMinOn`, `sampleTwoUser_singleCell_benchmark` |
| Sections IV-B–IV-D & Section V (Theorem 5, Algorithm 2 DPC-SRM, MIMO-NOMA, eqs. (13)–(14), (19)–(25), (26)–(32)) | `Papers/arxiv_1707_08204/MultiCellSumRate.lean` | `masterNegSumRate`, `IsReducedRateFeasible`, `reducedNegSumRate`, `theorem5_sumRateMax_equiv`, `errata_eq19a_missing_log2_counterexample`, `crossCellPowerCap`, `crossCellMargin_eq_div_add`, `dcF`, `dcG`, `dcK`, `dcApproxK`, `dcF_convexOn`, `dcG_convexOn`, `dcK_le_dcApproxK`, `IsDPCSRMIterateSequence`, `dpcSrm_antitone_obj`, `reducedNegSumRate_bddBelow`, `dpcSrm_obj_tendsto`, `MIMOMultiCellNOMA.theorem1_sumPowerMin_of_reduced_opt`, `MIMOMultiCellNOMA.corollary1_dpcSpm_converges`, `MIMOMultiCellNOMA.theorem5_sumRateMax_equiv` |
