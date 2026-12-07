# Association and Load Optimization with User Priorities in Load-Coupled Heterogeneous Networks

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Zhaohui Yang, Wei Xu, Jianfeng Shi, Hao Xu, and Ming Chen,
*Association and Load Optimization with User Priorities in Load-Coupled Heterogeneous Networks*
(`arXiv:1710.06587v1`).

## Source & Attribution

- **Title**: *Association and Load Optimization with User Priorities in Load-Coupled Heterogeneous Networks*
- **Author(s)**: Zhaohui Yang, Wei Xu, Jianfeng Shi, Hao Xu, and Ming Chen
- **Copyright**: Copyright © 2017 Zhaohui Yang, Wei Xu, Jianfeng Shi, Hao Xu, and Ming Chen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1710.06587 (`arXiv:1710.06587v1`); arXiv cs.IT (2017)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, structural theorems, convex reformulations, dual decompositions, KKT characterizations, iterative convergence results, and asymptotic complexity bounds in Sections II–V and Appendices A–E of `arXiv:1710.06587v1` are formalized and proved with zero `sorry`s (`InnerCellPower.lean` reuses `Optimization.perspectiveLogRate` and `Optimization.concaveOn_perspectiveLogRate` from `PaperLib.Optimization.NonlinearProgramming.QuadraticTransform`). Figure 1 (`fig1.eps`) illustrates the three-tier HetNet topology matching Section II, while numerical Monte Carlo simulation plots in Section VI (`fig2.eps`–`fig10.eps` and Tables II–III) are empirical simulation outputs outside the mathematical proof scope.

For four mathematical statement discrepancies identified and repaired during formalization—covering Theorem 3 binary association under dual ties, Appendix C KKT/barrier signs and indices (`KKT1`b–d, `max3_2`, `kkt1_2`–`kkt1_3`), Appendix D utility upper-bound step (d) (`convergenceProofIULP1_2`), and Theorem 4 iterate vs. objective-value convergence under tie-breaking—together with compiling counterexamples/disproofs under standard Lean axioms and amended statements, see [Formalization Notes](#formalization-notes).

## Module Structure

All declarations reside in `namespace Papers.arxiv_1710_06587`:

- [`Papers/arxiv_1710_06587.lean`](Papers/arxiv_1710_06587/): Root module importing all nine modules below.
- [`Model.lean`](Papers/arxiv_1710_06587/Model.lean): Downlink load-coupled heterogeneous network model (`HetNetParams`, `JointAllocation`, `load`, `sinr`, `linkRate`, `userRate`, `networkUtility`), joint problem (`IsFeasible`, `IsPositiveRateFeasible`), priority-reduced problem (`reducedUtility`, `IsReducedFeasible`, `IsBinaryReducedFeasible`), and joint satisfiability (`exists_isPositiveRateFeasible`).
- [`ResourceAndLoad.lean`](Papers/arxiv_1710_06587/ResourceAndLoad.lean): Priority-proportional resource allocation (`propAlloc`, `networkUtility_le_propAlloc`, `theorem_1_optimal_resource_allocation`, `theorem_1_equal_priority`), reduced utility reformulations (`networkUtility_propAlloc_eq_reducedUtility`, `reducedUtility_eq_assocConstant_add`), and binary optimal base-station loading (`strictMonoOn_log_mul_log_one_add_div`, `lemma_1_load_dominance`, `theorem_2_optimal_load_binary`).
- [`UserAssociation.lean`](Papers/arxiv_1710_06587/UserAssociation.lean): Continuous association simplex (`AssocSimplex`), separable entropy reformulation (`assocPrimalObj`, `assocPrimalObj_eq_reducedUtility`, `concaveOn_assocPrimalObj`), Lagrangian dual decomposition (`assocDualUserVal`, `assocDualLoadVal`, `assocDualObj`, `IsGreedyAssoc`, `dualLoadOpt`, `dualMultiplierStep`, `hasDerivAt_assocDualLoadVal_coord`, `hasDerivAt_assocLagrangian_coord`, `assocDualObj_subgradient`, `dualMultiplierStep_eq_self`), continuous strong duality (`theorem_3_strong_duality`), and sharp sufficient conditions for binary optimality (`theorem_3_binary_of_load_eq`, `theorem_3_binary_of_unique_argmax`).
- [`UserAssociationCounterexamples.lean`](Papers/arxiv_1710_06587/UserAssociationCounterexamples.lean): Non-vacuous intended-domain witness (`exists_hetNetParams_binary_optimality`) and symmetry-tie counterexamples refuting unconditional binary optimality and discrete zero duality gap for Theorem 3 on both `assocPrimalObj` and `reducedUtility` (`exists_hetNetParams_no_binary_max`, `exists_hetNetParams_two_users_no_binary_max`).
- [`PowerControlAndIULP.lean`](Papers/arxiv_1710_06587/PowerControlAndIULP.lean): Exponential variable transformation (`isPowerRateFeasible_iff_expForm`, `isPowerRateFeasible_iff_expForm_log`, `powerRateObj_exp_eq_expPowerObj`), affine bridge from `reducedUtility` (`reducedUtility_eq_affine_powerRateObj`, `isMaxOn_powerRateObj_sinr_eq`), strict concavity and constraint convexity (`strictConcaveOn_log_log_one_add_exp`, `concaveOn_expPowerObj`, `convex_expFormFeasibleSet`), Lagrangian partial derivatives (`hasDerivAt_kktLagrangian2_u`, `hasDerivAt_kktLagrangian2_v`, `hasDerivAt_kktLagrangian2_w`, `hasDerivAt_kktLagrangian2_s`), literal Appendix C sign-error refutation (`kkt1_literal_contradicts_dual_nonneg`), repaired KKT theory (`IsPowerControlKKT`, `kktF`, `strictAntiOn_kktF`, `kkt1_alpha_pos`, `kkt1_beta_neg`, `kkt1_lam_neg`, `kkt1_w_eq`, `kkt1_s_eq`, `barrierObj`, `barrierPowerOpt_isMaxOn`), dual fixed points (`dualAlphaStep_eq_self`, `dualBetaStep_eq_self`, `dualLambdaStep_eq_self`, `dualZetaStep_eq_self`), and KKT non-vacuity witness (`exists_isPowerControlKKT`).
- [`IULPConvergence.lean`](Papers/arxiv_1710_06587/IULPConvergence.lean): Active-BS positive-rate reduced feasibility (`IsPositiveReducedFeasible`), alternating coordinate-maximization sequence (`IsIULPSequence`), monotonicity (`iulp_obj_monotone`), unconditional finite upper bound (`iulp_obj_le_bound`), conditional exact paper upper bound (`iulp_obj_le_paper_bound`), step-(d) counterexample (`exists_hetNetParams_paper_bound_fails`), convergence (`theorem_4_iulp_converges`), strict-improvement witness (`exists_isIULPSequence`), and low-rate / inactive-BS verifications (`lowRate_positive_isIULPSequence`, `lowRate_inactiveBS_step3_unique`).
- [`IULPCounterexamples.lean`](Papers/arxiv_1710_06587/IULPCounterexamples.lean): Symmetric tie-breaking counterexample (`exists_isIULPSequence_not_convergent`) showing that literal iterate convergence in Theorem 4 does not hold unconditionally without a tie-breaking rule, whereas objective convergence holds unconditionally (`theorem_4_iulp_converges`).
- [`InnerCellPower.lean`](Papers/arxiv_1710_06587/InnerCellPower.lean): Inner-cell unequal power allocation (`IsCellPowerFeasible`, `cellOriginalObj`), perspective reformulation (`IsCellPerspectiveFeasible`, `cellPerspectiveRate`, `cellPerspectiveObj`), joint perspective concavity (`concaveOn_cellPerspectiveRate`, `concaveOn_cellPerspectiveObj`), KKT characterization (`icupaLagrangian`, `hasDerivAt_icupaLagrangian_y`, `hasDerivAt_icupaLagrangian_q`, `IsIcupaKKT`, `isIcupaKKT_iff_feasible_and_hasDerivAt_zero`, `icupaBarF`, `strictAntiOn_icupaBarF`, `icupa_kkt_multipliers_pos`, `icupa_kkt_power_eq`), unique bisection root and solution uniqueness (`icupaRootFn`, `strictAntiOn_icupaRootFn`, `existsUnique_icupaRootFn_zero`, `icupa_kkt_unique_solution`), dual fixed points (`icupaDualPsiStep_eq_self_of_kkt`, `icupaDualPhiStep_eq_self_of_kkt`), and non-vacuity witness (`exists_isIcupaKKT`).
- [`Complexity.lean`](Papers/arxiv_1710_06587/Complexity.lean): Asymptotic `IsBigO` / `IsLittleO` complexity bounds and typical-parameter evaluations (`ε₀ = ε₁ = ε₂ = 10⁻⁵`) for DGP, ABP, EBP, LDPC, IULP, IBAPC, and ICUPA (`dgpOps`, `abpOps`, `ebpOps`, `ldpcOps`, `iulpOps`, `ibapcOps`, `icupaOps`).

## Formalization Notes

This section records mathematical statement discrepancies identified while formalizing Zhaohui Yang, Wei Xu, Jianfeng Shi, Hao Xu, and Ming Chen, *Association and Load Optimization with User Priorities in Load-Coupled Heterogeneous Networks* (`arXiv:1710.06587v1`, `HetAssociationLong_arxiv_final.tex`). Every counterexample, disproof, and amended theorem below is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Binary Optimality of Dual-Optimal User Associations (Theorem 3, Lines 312–315 and 406–408)

#### Compiled Statement
In Section III.B (`HetAssociationLong_arxiv_final.tex`, Theorem 3, lines 312–315, and lines 406–408), the paper states that the continuous user association relaxation (`max1_2_21`) with fixed load and power can be solved via its Lagrangian dual (`max1_7`) using the binary greedy rule (`sol1`), yielding an optimal primal solution that automatically satisfies the discrete constraints $x_{ij} \in \{0, 1\}$ for all $i \in \mathcal{I}$ and $j \in \mathcal{J}$.

#### Discrepancy
While strong duality (zero duality gap) holds unconditionally over the continuous association simplex $\Delta_{\mathcal{A}} = \{x \ge 0 \mid \sum_{i \in \mathcal{A}} x_{ij} = 1\}$, a dual-optimal multiplier vector $\mu^*$ does not always admit a binary greedy selector $x^* \in \{0, 1\}^{\mathcal{A} \times \mathcal{J}}$ that achieves zero duality gap or global optimality over $\Delta_{\mathcal{A}}$. Specifically, when two or more active base stations have identical link coefficients $c_{ij}$ and equal optimal dual multipliers $\mu_i^*$, the linear subproblem (`max1_8`) exhibits ties across base stations, whereas the strictly concave entropy subproblem (`max1_9`) uniquely requires balanced priority-weighted loads $N_i^* = e^{(\ln 2)\mu_i^* - 1}$ that no binary assignment can realize.

#### Compiling Counterexamples & Witness
In [`Papers/arxiv_1710_06587/UserAssociationCounterexamples.lean`](Papers/arxiv_1710_06587/UserAssociationCounterexamples.lean), a non-vacuous witness and two counterexamples satisfying all standing positivity assumptions ($K, B, \sigma^2, P_i, g_{ij}, \omega_j, d_i, p_i > 0$) are formalized and proved:

1. `exists_hetNetParams_binary_optimality`: Non-vacuous `Fin 2` witness with unequal channel gains where `IsGreedyAssoc`, zero duality gap, and global optimality over `AssocSimplex` hold simultaneously.
2. `exists_hetNetParams_no_binary_max`: For $2$ identical base stations and $1$ user with $K = B = \sigma^2 = P_i = g_{ij} = \omega_1 = d_i = p_i = 1$, every binary association achieves strictly suboptimal `assocPrimalObj` and `reducedUtility` (at least $1$ below the continuous fractional solution $x_{1,1} = x_{2,1} = 1/2$) and leaves a duality gap of at least $1$ against every dual vector $\mu$.
3. `exists_hetNetParams_two_users_no_binary_max`: For $2$ identical base stations and $2$ users with priorities $\omega = (1, 2)$ and $K = B = \sigma^2 = P_i = g_{ij} = d_i = p_i = 1$ (where every base station carries strictly positive continuous load at the optimum), every binary association achieves strictly lower `assocPrimalObj` and `reducedUtility` than the fractional association `xFrac`, leaving a strict duality gap against every dual vector $\mu$.

#### Amended Statements
In [`Papers/arxiv_1710_06587/UserAssociation.lean`](Papers/arxiv_1710_06587/UserAssociation.lean), the formalization proves:
- `theorem_3_strong_duality`: Unconditional existence of a dual multiplier vector $\mu^*$ and a continuous association $\tilde{x} \in \Delta_{\mathcal{A}}$ achieving zero duality gap (`assocPrimalObj c ω xTil = assocDualObj c ω μStar`) and global optimality over $\Delta_{\mathcal{A}}$.
- `theorem_3_binary_of_load_eq` and `theorem_3_binary_of_unique_argmax`: A binary greedy selector $x^* \in \{0, 1\}^{\mathcal{A} \times \mathcal{J}}$ attains zero duality gap and global optimality over $\Delta_{\mathcal{A}}$ if its priority-weighted load matches $e^{(\ln 2)\mu_i^* - 1}$ for every active base station $i \in \mathcal{A}$ (which holds in particular whenever each user's dual subproblem `max1_8` has a unique maximizer).

### 2. Sign and Indexing Discrepancies in Power-Control KKT Conditions and Updates (Appendix C, Lines 1078–1146)

#### Compiled Statements
In Appendix C (`HetAssociationLong_arxiv_final.tex`, lines 1072–1146), the paper writes the KKT conditions (`KKT1`a–d, lines 1072–1094) of the convex power-control problem (`max1_4`) from its Lagrangian $\mathcal{L}_2$ (`Aeq6`, lines 497–512), introduces the barrier objective (`max3_2`, lines 1115–1118) with optimal $v_i$ update (`kkt1_4`, lines 1122–1132), and solves (`KKT1`c)–(`KKT1`d) for the slack updates (`kkt1_2`–`kkt1_3`, lines 1139–1146).

#### Discrepancies
1. **Sign discrepancies in (`KKT1`c)–(`KKT1`d) and (`kkt1_2`)–(`kkt1_3`)**: In lines 1085–1093, the derivatives $\partial \mathcal{L}_2 / \partial w_j$ and $\partial \mathcal{L}_2 / \partial s_{ij}$ are printed as $\alpha_j e^{w_j} - \beta_j = 0$ and $\alpha_j e^{s_{ij}} - \lambda_{ij} = 0$, omitting the minus signs on $\alpha_j e^{w_j}$ and $\alpha_j e^{s_{ij}}$ from $-\sum_j \alpha_j (e^{w_j} + \sum_{k \in \mathcal{A}\setminus\{b(j)\}} e^{s_{kj}} - 1)$ in $\mathcal{L}_2$ (`Aeq6`). This sign discrepancy propagates to (`kkt1_2`) and (`kkt1_3`) (lines 1141 and 1145), which print $w_j(t+1) = \ln(\beta_j(t)/\alpha_j(t))$ and $s_{ij}(t+1) = \ln(\lambda_{ij}(t)/\alpha_j(t))$ without the minus signs inside the logarithms (and line 1139 mislabels (`KKT1`c)–(`KKT1`d) as (`KKT1`b)–(`KKT1`c)).
2. **Indexing typos in (`KKT1`b) and $E$**: In lines 1078–1084, the third sum of (`KKT1`b) prints $\lambda_{ij}$ instead of $\lambda_{kj}$ and quantifies over $i \in \mathcal{I}$ instead of $i \in \mathcal{A}$; line 1130 repeats the same $\lambda_{ij}$ slip in the definition of $E$.
3. **Omitted priority weight in (`max3_2`)**: In line 1116, the first sum of the log-barrier modified objective (`max3_2`) omits the user priority weight $\omega_j$ present in (`max1_4`a) and (`KKT1`a).

#### Compiling Disproof & Witness
In [`Papers/arxiv_1710_06587/PowerControlAndIULP.lean`](Papers/arxiv_1710_06587/PowerControlAndIULP.lean), `kkt1_literal_contradicts_dual_nonneg` proves that for any nonempty user set $\kappa$ and any dual-nonnegative multiplier vector $\alpha_j \ge 0$, the literal printed equations (`KKT1`c)–(`KKT1`d) together with (`KKT1`a) imply `False` (since they force $\beta_j \ge 0$ and $\lambda_{ij} \ge 0$, contradicting $\omega_j f(u_j) > 0$). Conversely, `exists_isPowerControlKKT` constructs a concrete `Fin 2` feasible KKT point satisfying the repaired system together with complementary slackness.

#### Amended Statements
In [`Papers/arxiv_1710_06587/PowerControlAndIULP.lean`](Papers/arxiv_1710_06587/PowerControlAndIULP.lean):
- `hasDerivAt_kktLagrangian2_v`, `hasDerivAt_kktLagrangian2_w`, and `hasDerivAt_kktLagrangian2_s` prove the exact partial derivatives of `kktLagrangian2` (`Aeq6`).
- `IsPowerControlKKT` formulates the corrected stationarity system (`-α j * Real.exp (w j) - β j = 0`, `-α j * Real.exp (s i j) - lam i j = 0`, `0 ≤ α j`, `0 ≤ ζ i`), from which `kkt1_alpha_pos`, `kkt1_beta_neg`, `kkt1_lam_neg`, `kkt1_w_eq` (`w j = Real.log (-β j / α j)`), and `kkt1_s_eq` (`s i j = Real.log (-lam i j / α j)`) follow.
- `barrierObj` restores the $\omega_j$ factor in (`max3_2`), paired with `concaveOn_barrierObj`, `hasDerivAt_barrierLagrangian_v`, and `barrierPowerOpt_isMaxOn`.

### 3. Inner-Logarithm Hypothesis in the IULP Utility Upper Bound (Appendix D, Line 1207)

#### Compiled Statement
In Appendix D (`HetAssociationLong_arxiv_final.tex`, `convergenceProofIULP1_2`, line 1207), step (d) bounds the IULP objective value $V_{\mathrm{obj}}^{(t)}$ at iteration $t$ by dropping $x_{ij}^{(t)} \in [0, 1]$ to $1$:
$$V_{\mathrm{obj}}^{(t)} \le \sum_{i \in \mathcal{I}} \sum_{j \in \mathcal{J}} \omega_j \log_2\!\left(\frac{KB\omega_j}{\min_{l \in \mathcal{J}} \{\omega_l\}} \log_2\!\left(1 + \frac{P_i g_{ij}}{\sigma^2}\right)\right).$$

#### Discrepancy
Step (d) holds only when each inner logarithm $\log_2\!\left(\frac{KB\omega_j}{\min_l \omega_l} \log_2\left(1 + \frac{P_i g_{ij}}{\sigma^2}\right)\right)$ is nonnegative. Whenever the expression inside $\log_2(\cdots)$ is strictly less than $1$, replacing $x_{ij}^{(t)} = 0$ (or $x_{ij}^{(t)} < 1$) by $1$ adds a negative term and can make the right-hand side strictly smaller than $V_{\mathrm{obj}}^{(t)}$. (Theorem 4 itself remains valid because $V_{\mathrm{obj}}^{(t)}$ still admits a uniform finite upper bound.)

#### Compiling Counterexample
In [`Papers/arxiv_1710_06587/IULPConvergence.lean`](Papers/arxiv_1710_06587/IULPConvergence.lean), `exists_hetNetParams_paper_bound_fails` constructs a `Fin 2` network with $K = 1$ resource block, $B = 1/4$, $\sigma^2 = 1$, $P_i = 1$, $\omega = (1, 1)$, diagonal gains $g_{ii} = 3$, off-diagonal gains $g_{ij} = 1$, identity binary association $x = \mathrm{id}$, full load $d = 1$, and full power $p = 1$, proving that the literal right-hand side evaluates to $-6$ whereas `reducedUtility params x d p` is strictly greater than $-4$.

#### Amended Statements
In [`Papers/arxiv_1710_06587/IULPConvergence.lean`](Papers/arxiv_1710_06587/IULPConvergence.lean):
- `iulp_obj_le_bound` establishes a universal finite upper bound valid for every `IsReducedFeasible` allocation by replacing each term with $\omega_j \max(0, \log_2(KB \log_2(1 + P_i g_{ij}/\sigma^2))) + \omega_j / (e \ln 2)$, which drives `theorem_4_iulp_converges`.
- `iulp_obj_le_paper_bound` proves the exact bound (`convergenceProofIULP1_2`) under `IsBinaryReducedFeasible` and the explicit condition $1 \le KB(\omega_j / \omega_{\min}) \log_2(1 + P_i g_{ij} / \sigma^2)$.

### 4. Iterate vs. Objective Convergence in Theorem 4 (Section III.D, Lines 542–545, and Appendix D, Lines 1211–1212)

#### Compiled Statement
In Section III.D (`HetAssociationLong_arxiv_final.tex`, Theorem 4, lines 542–545), the paper states: *"Assuming $T_{\max}\rightarrow \infty$, the sequence ($\pmb x$, $\pmb d$, $\pmb p$) generated by IULP algorithm converges."* In Appendix D (lines 1211–1212), the proof argues that since $V_{\mathrm{obj}}^{(t)}$ is nondecreasing and finitely upper-bounded, *"the IULP algorithm must converge."*

#### Discrepancy
Monotone boundedness proves convergence of the scalar objective sequence $V_{\mathrm{obj}}^{(t)} = \bar{V}(\pmb{x}^{(t)}, \pmb{d}^{(t)}, \pmb{p}^{(t)})$ to a finite limit, but does not by itself force convergence of the primal iterate sequence $(\pmb{x}^{(t)}, \pmb{d}^{(t)}, \pmb{p}^{(t)})$ without a tie-breaking rule: when Step 3 (`max1_2_21`) admits multiple optimal binary associations, an `IsIULPSequence` can oscillate between distinct optimal association matrices while maintaining constant objective value.

#### Compiling Counterexample & Amended Statement
- In [`Papers/arxiv_1710_06587/IULPCounterexamples.lean`](Papers/arxiv_1710_06587/IULPCounterexamples.lean), `exists_isIULPSequence_not_convergent` constructs a symmetric `Fin 2 × Fin 2` network ($K = 200$, $B = 1$, $\sigma^2 = 1$, $P_i = 1$, $g_{ij} = 1/100$, $\omega_j = 1$) and an alternating binary `IsIULPSequence` (`xSeq t` alternating between identity and swap associations at full load `d = 1` and full power `p = 1`) whose association iterates `xSeq` fail to converge.
- In [`Papers/arxiv_1710_06587/IULPConvergence.lean`](Papers/arxiv_1710_06587/IULPConvergence.lean), `theorem_4_iulp_converges` formalizes what Appendix D proves: for every `IsIULPSequence`, the reduced utility sequence `t ↦ reducedUtility params (xSeq t) (dSeq t) (pSeq t)` converges to a finite limit `V_lim : ℝ`.

### Notation Normalization Note

In Section IV and Appendix E (`FurEq1`, line 563; `Furmax1`c, line 581; `Furmax2`c, line 598; `FurAeq6`, line 620; and `FurKKT11`, line 1282), the source TeX prints the summation index as $i \in \mathcal{J}_i$ inside the per-BS power constraint sum $\sum (\cdots) = p_i^*$; this is a harmless typographical slip for $j \in \mathcal{J}_i$ (consistent with (`Furmax1`b) and (`Furmax2`b)), normalized to $j \in \mathcal{J}_i$ in [`InnerCellPower.lean`](Papers/arxiv_1710_06587/InnerCellPower.lean).
