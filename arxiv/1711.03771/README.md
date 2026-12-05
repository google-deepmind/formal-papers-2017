# Formalization of `arXiv:1711.03771v1`

## Formalization Notes

This file records the mathematical discrepancies and claims that do not hold as stated found in the compiled LaTeX source `MCCFinalTMC_WithoutColor.tex` of Meysam Masoudi and Cicek Cavdar, *Device vs Edge Computing for Mobile Services: Delay-aware Decision Making to Minimize Power Consumption* (`arXiv:1711.03771v1`), together with the corresponding Lean 4 disproofs and witnesses formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### Refuted Claims (With Explicit Lean 4 Counterexamples)

### 1. Proposition 1 (Section III-A, `MCCFinalTMC_WithoutColor.tex:888`) and Eq. (24) (`MCCFinalTMC_WithoutColor.tex:906`)

- **Source statement**: Proposition 1 (`MCCFinalTMC_WithoutColor.tex:888`) asserts that, given a power vector, minimum power consumption is attained when each sub-channel in each cell is assigned to the mobile user with the highest effective interference `EI_{i,j,n}` on that sub-channel. Eq. (24) (`MCCFinalTMC_WithoutColor.tex:906`) further specifies the per-user rule `\tilde{a}_{i,j,\tilde{n}} = 1` at `\tilde{n} = \mathrm{argmax}_n EI_{i,j,n}` for all `(i, j)`.
- **Note**:
  1. The proof of Proposition 1 (`lines 891–902`) establishes only single-user, single-channel monotonicity of transmit power with respect to effective interference (`MecNetwork.singleChannelMinPower_antitone`). In a multi-user cell where one user has strictly higher effective interference than another user across every sub-channel, per-subchannel argmax assigns zero sub-channels to the weaker user, making all-user offloading infeasible and incurring higher total power than a cross-matched OFDMA assignment even when local processing is allowed.
  2. Eq. (24) (`line 906`) swaps the argmax quantifier from sub-channels to users: when multiple users in the same cell share the same best sub-channel, the rule assigns more than one user to that sub-channel, violating the OFDMA exclusivity constraint `C4` (`∑_j a_{i,j,n} ≤ 1`).
- **Lean 4 disproofs** (`SubchannelAssignment.lean`):
  - `Papers.arxiv_1711_03771.prop1_per_subchannel_argmax_not_optimal`: on the strictly positive 1-cell, 2-user, 2-subchannel network `prop1CounterexampleNet`, any binary allocation obeying the per-subchannel argmax rule leaves user `1` with zero sub-channels, admits no OFDMA-feasible full-offloading schedule, and forces strictly larger total power than the bijective cross-matching `prop1AltChannelAlloc` (`1/9 + 1/8 < 1`).
  - `Papers.arxiv_1711_03771.prop1_criterion_violates_ofdma`: on `prop1CounterexampleNet`, any allocation satisfying Eq. (24) assigns both users to sub-channel `0`, yielding `1 < ∑ j, a 0 j 0` and infeasibility for every `(p, s)`.

---

### 2. Proposition 2 (Section III-B.1, `MCCFinalTMC_WithoutColor.tex:983`, and Appendix A, `MCCFinalTMC_WithoutColor.tex:1535`)

- **Source statement**: Proposition 2 claims that for sufficiently large penalty parameter `λ`, the penalized continuous optimization problem (Section III-B.1) is equivalent to the binary-constrained reformulation (Section III-B.1).
- **Note**: Appendix A (`lines 1504–1534`) establishes weak duality, monotonicity of the dual function `φ(λ)`, and strong duality *assuming* a zero-penalty minimizer exists at some `λ*` (`MecNetwork.dualValue_monotone`, `MecNetwork.dualValue_le_binaryOpt`, `MecNetwork.exact_of_binary_minimizer`). However, the contradiction argued at `line 1535` treats the continuous minimizer `(p̃_λ, s_λ)` as fixed while letting `λ → ∞`: in fact, a fractional family `s_{i,j}(λ) = 1 - O(λ^{-2})` can achieve `O(λ^{-2})` penalty `∑ (s_{i,j} - s_{i,j}^2)` (hence `λ ∑ (s_{i,j} - s_{i,j}^2) = O(λ^{-1})`) together with a larger `O(λ^{-1})` power reduction, keeping the penalized infimum strictly below the binary optimum for every `λ ∈ ℝ`.
- **Lean 4 disproofs** (`PenaltyCounterexample.lean`):
  - `Papers.arxiv_1711_03771.prop2_exact_penalty_false`: exhibits a strictly positive 2-cell, 1-user/cell, 2-subchannel network (`prop2CounterexampleNet`) and OFDMA channel assignment `prop2AllOneAlloc` such that `net.dualValue a lam < net.binaryOptVal a` for every `lam : ℝ`, and no continuous-relaxation minimizer of `partialLagrangian` is binary-feasible.
  - `Papers.arxiv_1711_03771.prop2_exact_penalty_full_false`: generalizes the refutation for `partialLagrangianFull` to arbitrary amplifier efficiency `η > 0` and circuit power `p_c ≥ 0`.

---

### 3. Proposition 3 (Section III-B.1, `MCCFinalTMC_WithoutColor.tex:1080`, and Appendix B, `MCCFinalTMC_WithoutColor.tex:1595`)

- **Source statement**: Proposition 3 claims that the D.C. programming iteration solving the linearized J-PAD D.C. subproblem (Section III-B.1, `lines 1068–1077`) produces a sequence of feasible solutions that iteratively decrease the total power consumption `P^{Total}` of the network.
- **Note**: Appendix B (`lines 1538–1594`) actually proves feasibility preservation and monotone decrease of the *penalized surrogate* `f_1 - f_2 = P^{Total} + λ ∑ (s_{i,j} - s_{i,j}^2)` (`MecNetwork.dcTaylorFeasible_to_continuousRelax`, `MecNetwork.dcTaylorStep_descent`, `MecNetwork.dcSequence_feasible_and_antitone`). When the previous iterate `s^{t-1}` has fractional entries, decreasing the penalty term can outweigh an increase in `P^{Total}`. (When `s^{t-1}` is already binary and `λ ≥ 0`, unpenalized `simpleTotalPower` is indeed non-increasing: `MecNetwork.simpleTotalPower_step_le_of_isBinary`; similarly, fixing `(a, s)` in C-PAD restores monotone decrease of `P^{Total}` along optimal linearized steps: `MecNetwork.cpadTaylorStep_descent`, `MecNetwork.cpadFixedAllocOffload_totalPower_le`.)
- **Lean 4 disproofs** (`DCDescentAndCounterexample.lean`):
  - `Papers.arxiv_1711_03771.prop3_dc_total_power_not_decreasing`: on the strictly positive 1-cell, 1-user, 1-subchannel network `prop3CounterexampleNet` starting from the feasible fractional point `(p₀, s₀) = (1, 1/4)` (total power `7`), for every `λ ≥ 16`, `(0, 0)` is the unique global minimizer of the linearized J-PAD D.C. subproblem and increases `simpleTotalPower` from `7` to `8`.
  - `Papers.arxiv_1711_03771.prop3_dc_reformTotalPower_not_decreasing`: establishes the same strict power increase for full power `reformTotalPower` with arbitrary `η > 0` and `p_c ≥ 0`.

---

### 4. Expanded Total Power Formula (Eq. (12), `MCCFinalTMC_WithoutColor.tex:781`)

- **Source statement**: The expanded total power display (`MCCFinalTMC_WithoutColor.tex:781`, where `\nonumber` suppresses numbering on the first line and the second line is numbered Eq. (12)) writes `∑_i ∑_j ∑_n s_{i,j} (1/η)(a_{i,j,n} p_{i,j,n} + p_c) + ∑_i ∑_j (1 - s_{i,j}) M_{i,j} L_{i,j}^m / T_{i,j}^m`.
- **Note**: Substituting Eq. (8) (`line 755`) and Eq. (9) (`line 760`) into Eq. (10) (`line 770`) and the unnumbered `p_{i,j}` display (`line 774`, where `\nonumber` suppresses numbering on the `p_{i,j}` equation line) yields `s_{i,j} (p_c + (1/η) ∑_n a_{i,j,n} p_{i,j,n})`, not summing `p_c / η` over all `N` sub-channels. The discrepancy equals `∑_i ∑_j s_{i,j} (N / η - 1) p_c` (`MecNetwork.totalPowerErratum_sub_totalPower`).
- **Lean 4 witness** (`ProblemFormulation.lean`): `Papers.arxiv_1711_03771.totalPowerErratum_discrepancy_witness` exhibits an OFDMA-feasible network (`N = 2`, `η = 1/2`, `p_c = 1`, `s = 1`) where `net.totalPower a p s < net.totalPowerErratum a p s`. Subsequent formulations follow Eq. (9) and the `p_{i,j}` definition (`line 774`).

---

### 5. Missing `s_{i,j}` Factor in C-PAD Rate Constraints (Section III-B.2, `MCCFinalTMC_WithoutColor.tex:1112, 1130`)

- **Source statement**: `line 1112` (the unlabelled C-PAD rate constraint analogous to the Appendix B rate inequality at `line 1540`, referenced at `line 1110`) and the linearized C-PAD power subproblem (`line 1130`) write `Z_{i,j}(\tilde{p}^t) - Q_{i,j}(\tilde{p}^t) ≥ R_{min}` and `Z_{i,j}(\tilde{p}^t) - \tilde{Q}_{i,j}(\tilde{p}^t) ≥ R_{min}`.
- **Note**: Omitting the factor `s_{i,j}` from the right-hand side `s_{i,j} R_{min}` (present in the C-PAD fixed-decision power problem at `line 1103` and the J-PAD D.C. problem at `line 1011`) forces local-computing users (`s_{i,j} = 0`, whose transmit power is constrained to `0` by `C1`) to achieve `0 = Z_{i,j}(\tilde{p}) - Q_{i,j}(\tilde{p}) ≥ R_{min} > 0`, making the system infeasible whenever any user computes locally.
- **Lean 4 witness** (`AlgorithmsAndCPAD.lean`): `Papers.arxiv_1711_03771.MecNetwork.cpadErratum_missing_s_infeasible` proves that for any binary `a`, any `s` with `∃ i j, s i j = 0`, and any `p ≥ 0` satisfying `C1`, there exists `(i, j)` with `net.userZ a i j p - net.userQ a i p < net.minNormRate i j`.

---

### Minor Source Notation, Index, and Presentation Discrepancies

- **Interference user-count index limit (`lines 790, 1025, 1028, 1033`)**: The inner summation over users in interfering cell `k ≠ i` uses upper bound `F_i` instead of `F_k`; formalized consistently as `Fin (net.numUsers k)` in `MecNetwork.interference`, `MecNetwork.transInterference`, `MecNetwork.zTerm`, and `MecNetwork.qTerm`.
- **Amplifier efficiency and circuit power specialization in the J-PAD D.C. problem (`line 1001`)**: The J-PAD D.C. formulation (Section III-B.1) drops `1/η` and `p_c` (corresponding to `η = 1, p_c = 0`); both `simpleTotalPower` (`η = 1, p_c = 0`) and full `reformTotalPower` are formalized in `PenaltyReformulation.lean` and linked in `DCDecomposition.lean`, `DCDescentAndCounterexample.lean`, and `AlgorithmsAndCPAD.lean`.
- **Taylor gradient evaluation points and convexity inequality orientation (`lines 1129, 1132, 1542, 1547, 1553, 1557`)**: Linearizations in the linearized C-PAD power subproblem (`lines 1129, 1132`) and Appendix B (`lines 1542, 1547`) write `\nabla Q_{i,j}(\tilde{p}^t)` and `\nabla Z_i(\tilde{p}^t)` instead of evaluating the gradients at `\tilde{p}^{t-1}`, and Appendix B `lines 1553, 1557` state concavity bounds on `Z_{i,j}, Q_i` instead of `Q_{i,j}, Z_i` (`lines 1568–1575`). Formalized accurately in `userQTaylor`, `cellZTaylor`, `userQ_le_userQTaylor`, and `cellZ_le_cellZTaylor`.
- **Algorithm 2 subproblem reference (`line 1217`)**: Step 5a of Algorithm 2 cites the J-PAD D.C. problem (`line 1001`) instead of the linearized C-PAD power subproblem (`lines 1120–1135`); `IsCpadStep` uses `IsCpadTaylorFeasible` and `cpadPowerObj`.
- **Active constraint counts vs Section IV-C text (`lines 1234, 1240`)**: Section IV-C writes `N_c (3 F + N + 1)` (J-PAD) and `N_c (2 F + N + 1)` (C-PAD) constraints, whereas the compiled linearized J-PAD (`lines 1068–1077`) and C-PAD (`lines 1120–1135`) subproblems contain `N_c (3 F + 1)` and `N_c (2 F + 1)` constraints (`MecNetwork.card_jpadActiveConstraints`, `MecNetwork.card_cpadActiveConstraints`).

## Source & Attribution

- **Title**: *Device vs Edge Computing for Mobile Services: Delay-aware Decision Making to Minimize Power Consumption*
- **Author(s)**: Meysam Masoudi, Cicek Cavdar
- **Copyright**: Copyright © 2017 Meysam Masoudi, Cicek Cavdar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1711.03771 (`arXiv:1711.03771v1`); arXiv cs.IT (2017)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope

This formalization covers all mathematical models, optimization formulations, valid duality/convexity/descent arguments, offloading decision rules, J-PAD and C-PAD algorithm transition invariants, baseline bounds, and complexity counts from the compiled LaTeX source `MCCFinalTMC_WithoutColor.tex` (`arXiv:1711.03771v1`, written in English).

- **Refutations and omitted dependents**: Three central mathematical claims in the paper (Proposition 1 + Eq. (24), Proposition 2, and Proposition 3) do not hold as stated on well-posed `MecNetwork` instances. Their literal claims are formally refuted under standard Lean axioms via explicit strictly positive counterexamples (detailed in `## Formalization Notes` and summarized below), while their sound underlying components (single-channel monotonicity, weak duality and conditional strong duality, penalized D.C. feasibility/descent, conditional binary-iterate power descent, and fixed-decision C-PAD power descent) are proved in full. Downstream claims that strictly depend on these refuted propositions are omitted rather than proved conditionally on false assumptions.
- **Empirical content**: Section V simulation setups, figures (`Bitpow.eps`, `BitStreamSavingF.eps`, `FinalFig2.eps`, `Delay4.eps`, `UserVariation2.eps`, `UserNumber4.eps`, `1n.eps`, `2n.eps`), and Table IV empirical plots are out of scope; the mathematical baseline bounds used in Section V (`MecNetwork.minlpOptVal_le_allLocal`, `MecNetwork.noInterfOptVal_le_minlpOptVal`) and complexity counts in Section IV-C / Table III are formalized.

## Refuted Key Results

- **Proposition 1 (Section III-A, `MCCFinalTMC_WithoutColor.tex:888`, `arXiv:1711.03771v1`) and Eq. (24) (`MCCFinalTMC_WithoutColor.tex:906`, `arXiv:1711.03771v1`)**: formally refuted by `Papers.arxiv_1711_03771.prop1_per_subchannel_argmax_not_optimal` and `Papers.arxiv_1711_03771.prop1_criterion_violates_ofdma` (`SubchannelAssignment.lean`; see `## Formalization Notes`). On the strictly positive 1-cell, 2-user, 2-subchannel network `prop1CounterexampleNet`, per-subchannel argmax over effective interference starves user `1` (making all-user offloading infeasible and incurring strictly worse power than cross-matching), and the per-user argmax formula Eq. (24) assigns both users to sub-channel `0`, violating OFDMA constraint `C4`. Downstream dependent claims omitted (depend on refuted Proposition 1 and Eq. (24)): optimality of the sub-channel update step `a[t]` in Algorithm 1 (`lines 1175–1176`) and Algorithm 2 (`lines 1209–1210`), and global optimality or descent of the outer alternating iterations Eqs. (20)–(21) across changing sub-channel assignments.
- **Proposition 2 (Section III-B.1, `MCCFinalTMC_WithoutColor.tex:983`, and Appendix A, `MCCFinalTMC_WithoutColor.tex:1535`, `arXiv:1711.03771v1`)**: formally refuted by `Papers.arxiv_1711_03771.prop2_exact_penalty_false` and `Papers.arxiv_1711_03771.prop2_exact_penalty_full_false` (`PenaltyCounterexample.lean`; see `## Formalization Notes`). On the strictly positive 2-cell, 1-user/cell, 2-subchannel network `prop2CounterexampleNet` / `prop2ScaledNet`, for every `λ ∈ ℝ` a fractional offloading perturbation achieves `dualValue a lam < binaryOptVal a`, and no continuous-relaxation minimizer of `partialLagrangian` or `partialLagrangianFull` is binary-feasible. Downstream dependent claims omitted (depend on refuted Proposition 2): unconditional zero duality gap between the penalized continuous problem / J-PAD D.C. formulation and the binary-constrained reformulation (or the original MINLP Eq. (17)) for sufficiently large finite `λ`, and the guarantee (`lines 1193–1194`) that increasing `λ` forces J-PAD iterates to converge to a binary offloading solution `s_{i,j} ∈ {0, 1}`.
- **Proposition 3 (Section III-B.1, `MCCFinalTMC_WithoutColor.tex:1080`, and Appendix B, `MCCFinalTMC_WithoutColor.tex:1595`, `arXiv:1711.03771v1`)**: formally refuted by `Papers.arxiv_1711_03771.prop3_dc_total_power_not_decreasing` and `Papers.arxiv_1711_03771.prop3_dc_reformTotalPower_not_decreasing` (`DCDescentAndCounterexample.lean`; see `## Formalization Notes`). Starting from the continuous-relaxation feasible fractional point `(p₀, s₀) = (1, 1/4)` on `prop3CounterexampleNet` (`simpleTotalPower = 7`), for every `λ ≥ 16` the unique global minimizer of the linearized J-PAD D.C. subproblem is `(0, 0)`, strictly increasing total network power to `8` (and analogously increasing `reformTotalPower` by `4` for arbitrary `η > 0`, `p_c ≥ 0`). Downstream dependent claims omitted (depend on refuted Proposition 3): unconditional monotone decrease of unpenalized network power `P^{Total}` along Algorithm 1 (J-PAD) D.C. iterations from arbitrary continuous-relaxation feasible iterates (whereas monotone decrease of the penalized objective `f₁ - f₂`, conditional `P^{Total}` descent from binary `s₀`, and true `P^{Total}` descent for fixed-decision C-PAD in Algorithm 2 are formalized).

---

## Module Architecture

Root entrypoint: `Papers/arxiv_1711_03771.lean` (exports all eight submodules inside `namespace Papers.arxiv_1711_03771`).

| Module | Source Coverage | Key Formalized Declarations |
|:--- |:--- |:--- |
| `NetworkModel.lean` | Section II (Eqs. (7)–(15)) | `MecNetwork`, `localPower`, `txPower`, `offloadPower`, `userPower`, `totalPower`, `interference`, `sinr` (bridged to `Optimization.InterferenceFunction.sinr`), `txDelay`, `edgeDelay`, `totalOffloadDelay`, `network_nonvacuous_witness` |
| `ProblemFormulation.lean` | Sections II, II-D, V (Eqs. (12), (17)–(19)) | `IsOfdmaFeasible`, `IsOfdmaDelayFeasible` (reusing `Optimization.IsBinary`), `isOfdmaFeasible_iff_delay`, `totalPowerErratum_discrepancy_witness`, `minlpOptVal_le_allLocal`, `noInterfOptVal_le_minlpOptVal` |
| `SubchannelAssignment.lean` | Section III-A (Prop. 1, Eqs. (23)–(24)) | `effectiveInterference`, `singleChannelMinPower`, `singleChannelMinPower_antitone`, `prop1_per_subchannel_argmax_not_optimal`, `prop1_criterion_violates_ofdma` |
| `PenaltyReformulation.lean` | Section III-B.1 & Appendix A (power change-of-variable through J-PAD D.C. formulation) | `binary_mul_logb_one_add`, `penaltySum`, `mem_R1_R2_iff_isBinary`, `isOfdmaFeasible_iff_binaryReform`, `partialLagrangian`, `dualValue_monotone`, `dualValue_le_binaryOpt`, `exact_of_binary_minimizer` |
| `PenaltyCounterexample.lean` | Section III-B.1 Prop. 2 & Appendix A (`line 1535`) | `prop2ScaledNet`, `prop2CounterexampleNet`, `prop2CounterexampleNet_dualValue_lt_binaryOptVal`, `prop2_exact_penalty_false`, `prop2_exact_penalty_full_false` |
| `DCDecomposition.lean` | Section III-B.1 (`lines 1025–1044`) | `PowerVec`, `OffloadVec`, `dcF1`, `dcF2`, `isDC_partialLagrangian`, `userZ`, `userQ`, `cellZ`, `cellQ`, concavity proofs via `Optimization.concaveOn_log_one_add_affine`, `isContinuousRelaxFeasible_iff_dc` |
| `DCDescentAndCounterexample.lean` | Section III-B.1 Prop. 3 & Appendix B (linearized J-PAD D.C. subproblem) | `dcF2Taylor`, `userQTaylor`, `cellZTaylor`, `convex_isDCTaylorFeasible`, `convexOn_dcTaylorObj`, `dcTaylorStep_descent`, `dcSequence_feasible_and_antitone`, `simpleTotalPower_step_le_of_isBinary`, `prop3_dc_total_power_not_decreasing`, `prop3_dc_reformTotalPower_not_decreasing` |
| `AlgorithmsAndCPAD.lean` | Sections III-B.2, IV (C-PAD subproblems, offloading decision rule, Algs. 1–2, Table III) | `IsCpadPowerFeasible`, `cpadErratum_missing_s_infeasible`, `cpadSequence_feasible_and_antitone`, `cpadDecision`, `totalPower_cpadDecision_le`, `IsJpadStep`, `IsCpadStep`, `card_jpadVars`, `card_cpadVars`, `jpad_complexity_order`, `cpad_complexity_order`, `jpadStep_nonvacuous_witness`, `cpadStep_nonvacuous_witness` |
