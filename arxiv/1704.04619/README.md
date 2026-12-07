# Two-Step General Linear Methods for Retarded Functional Differential Equations (`arXiv:1704.04619v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Anton Tuzov, *Two-step General Linear Methods for Retarded Functional Differential Equations* (compiled `.tex` title: *Two-step Runge-Kutta methods for Retarded Functional Differential Equations*, `arXiv:1704.04619v1`, 2017-04-15), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Two-step General Linear Methods for Retarded Functional Differential Equations* (compiled source title: *Two-step Runge-Kutta methods for Retarded Functional Differential Equations*)
- **Author(s)**: Anton Tuzov
- **Copyright**: Copyright © 2017 Anton Tuzov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1704.04619 (`arXiv:1704.04619v1`, `Two_step_RK_methods_for_RFDEs_Tuzov.tex`); arXiv math.NA (2017)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Assumptions

All declarations live in `namespace Papers.arxiv_1704_04619` (`Papers/arxiv_1704_04619/`) on canonical `Mathlib` carriers (`ContinuousMap`, `Polynomial ℝ`, `Matrix`, `Asymptotics.IsBigO`, `iteratedDerivWithin`, `fderiv`) and rely solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Please note the following mathematical scoping details and source discrepancies:

1. **RFDE and implicit-stage solution assumptions**: All convergence and order theorems parameterize over an RFDE solution `y` (`IsRFDESolution f a b φInit y`) with the indicated $C^q$ regularity (`ContDiffOn`) and a discrete TSRK trajectory `z` satisfying the step equations (`IsTSRKStepMatrix`). Local existence/uniqueness of non-continuable RFDE solutions from bounded continuous $f'$ (noted in Section 2 at `Two_step_RK_methods_for_RFDEs_Tuzov.tex:179`) and contraction solvability of implicit stages for sufficiently small $h$ are passed via those explicit solution/step hypotheses rather than re-proved as separate Picard contraction theorems, while explicit stage trajectories (`explicitLinearSeq`) and exact trajectories (`exactStageSeq`) are constructed directly for all explicit methods and counterexamples.
2. **Differentiability hypotheses in Theorems 3.6–3.7 and Corollaries 3.9–3.10**: `uniformOrderThree_of_hasOrderThreeCond`, `uniformOrderThree_of_stageOrderTwo`, `uniformOrderFour_of_hasOrderFourCond`, and `uniformOrderFour_of_stageOrderThree` carry explicit hypotheses that $f(t, \cdot)$ is Fréchet-differentiable with globally $L_2$-Lipschitz derivative `fderiv ℝ (f t)`, matching Section 2–3's standing $C^l$ assumption on $f$.
3. **Consistency vs. convergence in Theorems 3.5 and 3.11**: Uniform order $2$ (resp. $\widetilde{q}+1$) consistency on polynomial test equations holds iff $\Gamma_2 = 0$ (resp. $\Gamma_{\widetilde{q}+1} = 0$) identically on $[0, 1]$ (`uniformOrderTwo_consistency_iff`, `uniformOrder_succ_consistency_iff`), whereas uniform/discrete order $2$ (resp. $\widetilde{q}+1$) convergence holds iff $\Gamma_2(1) = 0$ (resp. $\Gamma_{\widetilde{q}+1}(1) = 0$) (`uniformOrderTwo_convergence_iff`, `uniformOrder_succ_convergence_iff`). `sharpThm35Method` (`Counterexamples.lean`) exhibits a zero-stable method with $\Gamma_2(1) = 0$ and $\Gamma_2(1/2) = 1/8 \ne 0$, separating the two notions.
4. **Source discrepancies and repairs**: Four compiled-source statement discrepancies—Theorem 2.7's starting-error hypothesis, Theorem 3.6's omitted $\widetilde{b}$ confluent condition, Theorem 3.7's omitted $\widetilde{b}$ and second-order confluent conditions, and Section 4's $4!$/$5!$ defect normalizations and zero-instability of $c_2 = (11 - \sqrt{41})/10$—are documented with compiling Lean counterexamples and repaired theorems in [Formalization Notes](#formalization-notes).
5. **Schematic illustration**: `Two_step_RK_methods_for_RFDEs_Tuzov.tex:224` includes the schematic figure `figure_1.eps` illustrating the step-grid geometry, which carries no mathematical claim beyond Eqs. (9a)–(9e).

## Module Architecture

- [Defs.lean](Papers/arxiv_1704_04619/Defs.lean): History spaces `HistorySpace` ($C([-r, 0], E)$) and `StageHistorySpace` ($C([-r, 0], E^{s+2})$), ODE GLM preconsistency reduction (Section 1, Eqs. (1)–(5)), `TSRKMethod`, direct and $A$-method matrix formulations (`IsTSRKStepDirect`, `IsTSRKStepMatrix`, Eqs. (6)–(19)), exact trajectory `exactStageSeq`, global error `globalError`, local defect `localDefect`, and consistency/convergence definitions (Definitions 2.2–2.4, 3.1–3.2).
- [Stability.lean](Papers/arxiv_1704_04619/Stability.lean): Zero-stability (`TSRKMethod.IsZeroStable`, Definition 2.5, Eq. (22)), explicit powers and minimal polynomial of $M(0)$, Lemma 2.6 (`TSRKMethod.isZeroStable_iff`), and global error recurrences (Eqs. (19)–(21)).
- [OrderConditions.lean](Papers/arxiv_1704_04619/OrderConditions.lean): Defect polynomials `gammaStagePoly` ($\Gamma_{ik}$, Eq. (30)) and `gammaPoly` ($\Gamma_k$, Eq. (31)), Remark 3.4, Taylor expansion of local defects (`localDefect_taylor_expansion`, Lemma 3.3, Eq. (29)), uniform stage order predicate `HasUniformStageOrderCond` (Eq. (32)), and Theorem 3.8 (`uniformStageOrder_iff`).
- [Convergence.lean](Papers/arxiv_1704_04619/Convergence.lean): Implicit discrete Gronwall inequality (`discrete_gronwall_implicit`), repaired Theorem 2.7 (`TSRKMethod.uniform_convergence_of_zeroStable`, Eqs. (23)–(28)), sharp weak-start $O(h^{p-1})$ convergence (`TSRKMethod.convergence_of_zeroStable_weak_start`), $L = 0$ discrete convergence, and output-consistency convergence (`TSRKMethod.uniform_output_convergence_of_zeroStable`).
- [HigherOrderConditions.lean](Papers/arxiv_1704_04619/HigherOrderConditions.lean): Theorem 3.11 characterization of output consistency (`uniformOrder_succ_consistency_iff`) and uniform/discrete convergence (`uniformOrder_succ_convergence_iff`) of order $\widetilde{q} + 1$ under uniform stage order $\widetilde{q}$.
- [PerturbationStability.lean](Papers/arxiv_1704_04619/PerturbationStability.lean): Perturbed discrete Gronwall convergence theorem (`TSRKMethod.perturbation_gronwall_bound`) eliminating low-order stage-error components.
- [OrderThree.lean](Papers/arxiv_1704_04619/OrderThree.lean): Theorem 3.5 (`uniformOrderTwo_consistency_iff`, `uniformOrderTwo_convergence_iff`, `uniformOrderTwo_of_gamma_two`), confluent sums (`confluentSum1`, `confluentSum2`), repaired Theorem 3.6 (`HasOrderThreeCond`, `uniformOrderThree_of_hasOrderThreeCond`), and Corollary 3.9 (`uniformOrderThree_of_stageOrderTwo`).
- [ConfluentOrderFour.lean](Papers/arxiv_1704_04619/ConfluentOrderFour.lean): Order-4 confluent hypothesis bundle `HasOrderFourCond`, iterated cutoff history maps `doubleCutoffHist`, two-level operator annihilation, and perturbation sequences for order 4.
- [OrderFour.lean](Papers/arxiv_1704_04619/OrderFour.lean): Repaired Theorem 3.7 (`uniformOrderFour_of_hasOrderFourCond`, Eq. (33)) and Corollary 3.10 (`uniformOrderFour_of_stageOrderThree`).
- [ExplicitMethods.lean](Papers/arxiv_1704_04619/ExplicitMethods.lean): Two-stage explicit TSRK families `twoStageOrder4Method` (Eqs. (34)–(35)) and `twoStageOrder5Method` (Eqs. (36)–(38)), algebraic order verification, zero-stability analysis (including instability at `optimalC2` vs. stability at $c_2 = 3/4$), convergence instantiations, and Remark 4.1 (`not_exists_explicit_oneStep_stageOrder_two`).
- [Counterexamples.lean](Papers/arxiv_1704_04619/Counterexamples.lean): Counterexamples for Theorem 2.7 (`theorem_2_7_counterexample`, `theorem_2_7_weak_start_discrete_sharpness`) and Theorem 3.5 consistency vs. convergence sharpness (`sharpThm35Method_*`).
- [Counterexamples3.lean](Papers/arxiv_1704_04619/Counterexamples3.lean): Linear-RFDE explicit trajectory helper (`explicitLinearSeq`) and compiling counterexample for unamended Theorem 3.6 (`unamendedThm36Method`, `unamended_theorem_3_6_counterexample`).
- [Counterexamples4.lean](Papers/arxiv_1704_04619/Counterexamples4.lean): Compiling counterexample for unamended Theorem 3.7 (`unamendedThm37Method`, `unamended_theorem_3_7_counterexample`).

## Source-to-Lean Correspondence

| Compiled TeX Item (`Two_step_RK_methods_for_RFDEs_Tuzov.tex`) | Lean Module | Main Declaration(s) |
| :--- | :--- | :--- |
| Sec. 1, Eqs. (1)–(5): GLM preconsistency reduction | `Defs.lean` | `IsTwoStepGLMPreconsistent`, `twoStepGLM_preconsistency_iff` |
| Sec. 2, Eqs. (6)–(8): History spaces, RFDE IVP, Lipschitz bound | `Defs.lean` | `HistorySpace`, `StageHistorySpace`, `IsRFDELipschitz`, `IsRFDESolution`, `isRFDELipschitz_of_fderiv_bound` |
| Sec. 2, Eqs. (9)–(19), Rem. 2.1, Def. 2.2: Direct & matrix TSRK | `Defs.lean` | `TSRKMethod`, `IsBasicValid`, `IsExplicit`, `IsOneStep`, `IsTSRKStepDirect`, `IsTSRKStepMatrix`, `isTSRKStepDirect_iff_isTSRKStepMatrix` |
| Sec. 2, Defs. 2.3–2.4: Stage convergence and consistency | `Defs.lean` | `HasUniformStageConvergence`, `HasDiscreteStageConvergence`, `HasUniformStageConsistency`, `HasDiscreteStageConsistency` |
| Sec. 2, Eqs. (19)–(22), Def. 2.5, Lemma 2.6: Zero-stability & error recurrences | `Stability.lean` | `TSRKMethod.IsZeroStable`, `TSRKMethod.matM_zero_pow`, `TSRKMethod.matM_zero_minimal_poly`, `TSRKMethod.isZeroStable_iff`, `TSRKMethod.globalError_step_eq` |
| Sec. 2, Theorem 2.7, Eqs. (23)–(28): Convergence (repaired + counterexamples) | `Convergence.lean`, `Counterexamples.lean` | `discrete_gronwall_implicit`, `TSRKMethod.uniform_convergence_of_zeroStable`, `TSRKMethod.convergence_of_zeroStable_weak_start`, `theorem_2_7_counterexample`, `theorem_2_7_weak_start_discrete_sharpness` |
| Sec. 3, Defs. 3.1–3.2: Output consistency and convergence | `Defs.lean` | `HasUniformConsistency`, `HasDiscreteConsistency`, `HasUniformConvergence`, `HasDiscreteConvergence` |
| Sec. 3, Lemma 3.3, Rem. 3.4, Eqs. (29)–(32): Defect polynomials & stage order 1 | `OrderConditions.lean` | `TSRKMethod.gammaStagePoly`, `TSRKMethod.gammaPoly`, `localDefect_taylor_expansion`, `TSRKMethod.gammaStagePoly_of_isOneStep` |
| Sec. 3, Theorem 3.5: Uniform order two conditions | `OrderThree.lean`, `Counterexamples.lean` | `TSRKMethod.uniformOrderTwo_consistency_iff`, `TSRKMethod.uniformOrderTwo_convergence_iff`, `TSRKMethod.uniformOrderTwo_of_gamma_two`, `sharpThm35Method_uniform_order_two_convergence` |
| Sec. 3, Theorem 3.6 & Corollary 3.9: Order three (repaired + counterexample) | `OrderThree.lean`, `Counterexamples3.lean` | `TSRKMethod.HasOrderThreeCond`, `TSRKMethod.uniformOrderThree_of_hasOrderThreeCond`, `TSRKMethod.uniformOrderThree_of_stageOrderTwo`, `unamended_theorem_3_6_counterexample` |
| Sec. 3, Theorem 3.7 (Eq. (33)) & Corollary 3.10: Order four (repaired + counterexample) | `ConfluentOrderFour.lean`, `OrderFour.lean`, `Counterexamples4.lean` | `TSRKMethod.HasOrderFourCond`, `TSRKMethod.uniformOrderFour_of_hasOrderFourCond`, `TSRKMethod.uniformOrderFour_of_stageOrderThree`, `unamended_theorem_3_7_counterexample` |
| Sec. 3, Theorem 3.8: Uniform stage order $\widetilde{q}$ | `OrderConditions.lean` | `TSRKMethod.HasUniformStageOrderCond`, `TSRKMethod.uniformStageOrder_iff` |
| Sec. 3, Theorem 3.11: Order $q = \widetilde{q} + 1$ under stage order $\widetilde{q}$ | `HigherOrderConditions.lean` | `TSRKMethod.uniformOrder_succ_consistency_iff`, `TSRKMethod.uniformOrder_succ_convergence_iff`, `TSRKMethod.uniformOrder_succ_of_gamma_zero` |
| Sec. 4, Eqs. (34)–(35): Two-stage explicit order-4 family | `ExplicitMethods.lean` | `twoStageOrder4Method`, `twoStageOrder4Method_isBasicValid`, `twoStageOrder4Method_isZeroStable`, `twoStageOrder4Method_hasUniformStageOrderCond`, `twoStageOrder4Method_uniformOrderFour`, `twoStageOrder4Method_gamma5_one` |
| Sec. 4, Eqs. (36)–(38): Two-stage explicit order-5 family | `ExplicitMethods.lean` | `twoStageOrder5Method`, `optimalC2`, `twoStageOrder5Method_optimalC2_not_isZeroStable`, `twoStageOrder5Method_three_quarters_isBasicValid_and_isZeroStable`, `twoStageOrder5Method_three_quarters_uniformOrderFive`, `twoStageOrder5Method_gamma25_one`, `twoStageOrder5Method_gamma6_one` |
| Sec. 4, Remark 4.1: One-step explicit stage-order-2 barrier | `ExplicitMethods.lean` | `explicit_oneStep_gammaStageVal_eq`, `explicit_oneStep_gammaStageVal_ne_zero`, `not_exists_explicit_oneStep_stageOrder_two` |

## Formalization Notes

The following discrepancies were identified when formalizing Anton Tuzov, *Two-step General Linear Methods for Retarded Functional Differential Equations* (`arXiv:1704.04619v1`, `Two_step_RK_methods_for_RFDEs_Tuzov.tex`). Each item cites the exact compiled location in `arXiv:1704.04619v1` and has an explicit compiling Lean 4 counterexample or verification on canonical `TSRKMethod` and `IsRFDESolution` objects alongside the repaired Lean statement.

---

### 1. Theorem 2.7 — Starting-Error Order Hypothesis (`Two_step_RK_methods_for_RFDEs_Tuzov.tex:459–533`, `arXiv:1704.04619v1`)

- **Discrepancy**: Theorem 2.7 (`Two_step_RK_methods_for_RFDEs_Tuzov.tex:462–469`) assumes only $\vvvert q^{[0]} \vvvert = O(h^{p-1})$ and $\|q^{[0]}(0)\| = O(h^p)$, whereas line 510 in the proof invokes $\vvvert q^{[0]} \vvvert \le \widetilde{\widetilde{C}}_0 h^p$. With only $\vvvert q^{[0]} \vvvert = O(h^{p-1})$, the global error propagation on $[-r, 0)$ preserves the $O(h^{p-1})$ perturbation across steps (and for delayed RFDEs with $L > 0$, feeds it into discrete point values $q^{[n]}(0)$).
- **Lean counterexamples** (`Papers/arxiv_1704_04619/Counterexamples.lean`):
  - `theorem_2_7_counterexample`: Uses the explicit zero-stable one-stage Euler TSRK method `eulerTSRK` ($s = 1$, $r = 1$, $p = 2$) on $y'(t) = 0$ ($L = 0$, exact solution $y \equiv 0$) with continuous starting perturbation `counterexampleZ0 h` satisfying $q^{[0]}(0) = 0$ and $\vvvert q^{[0]} \vvvert = h = O(h^{2-1})$, and proves $\neg \mathrm{HasUniformStageConvergence}\; q_{\mathrm{Err}}\; N\; \_ \; 2$ because $\vvvert q^{[1]} \vvvert \ge h$.
  - `theorem_2_7_weak_start_discrete_sharpness`: Uses `eulerTSRK` on the delayed equation $y'(t) = y(t - 1)$ ($L = 1$, exact solution $y \equiv 0$) with the same starting perturbation `counterexampleZ0 h`, and proves that even discrete output convergence of order $2$ fails ($\max_{n=1,\dots,N} |q^{[n],2}(0)| \ge h / 4 \ne O(h^2)$).
- **Repaired theorems** (`Papers/arxiv_1704_04619/Convergence.lean`):
  - `TSRKMethod.uniform_convergence_of_zeroStable`: Establishes uniform stage convergence and uniform output convergence of order $p$ under the strengthened starting assumption $\vvvert q^{[0]} \vvvert = O(h^p)$.
  - `TSRKMethod.convergence_of_zeroStable_weak_start`: Establishes sharp uniform stage and uniform output convergence of order $p - 1$ under the stated weaker starting assumption $\vvvert q^{[0]} \vvvert = O(h^{p-1})$, $\|q^{[0]}(0)\| = O(h^p)$.

---

### 2. Theorem 3.6 — Missing Confluent Condition Involving $\widetilde{b}_i$ (`Two_step_RK_methods_for_RFDEs_Tuzov.tex:622–630`, `arXiv:1704.04619v1`)

- **Discrepancy**: Theorem 3.6 (`Two_step_RK_methods_for_RFDEs_Tuzov.tex:622–630`) assumes uniform stage order $1$, $\Gamma_2 = \Gamma_3 = 0$, and the single confluent condition $\sum_{c_i = c_m^*} b_i(\alpha) \Gamma_{i,2}(\beta) = 0$, omitting the companion condition $\sum_{c_i = c_m^*} \widetilde{b}_i(\alpha) \Gamma_{i,2}(\beta) = 0$. In the global error propagation at $\omega = 0$, the previous-step term $h \widetilde{\mathcal{A}}(0) \Delta\Phi^{[n-1]}$ contributes $\sum_i \widetilde{b}_i(1) f_\varphi(t_{n-1} + (c_i - 1)h, \dots) \xi^{[n-1], i}$; when $f_\varphi \ne 0$, cancellation of the $O(h^2)$ stage defect $\xi^{[n-1], i}$ requires $\sum_{c_i = c_m^*} \widetilde{b}_i(\alpha) \Gamma_{i,2}(\beta) = 0$ as well.
- **Lean counterexample** (`Papers/arxiv_1704_04619/Counterexamples3.lean`):
  - `unamendedThm36Method` defines an explicit, zero-stable 2-stage TSRK method with $c = (1, 1)$.
  - `unamendedThm36Method_satisfies_unamended_thm36` verifies `IsBasicValid`, `IsExplicit`, `IsZeroStable`, `HasUniformStageOrderCond 1`, $\Gamma_2(\alpha) = \Gamma_3(\alpha) = 0$ on $[0, 1]$, and $\sum_{c_i = c_m^*} b_i(\alpha) \Gamma_{i,2}(\beta) = 0$, while `unamendedThm36Method_bTilde_confluentSum1_ne_zero` evaluates $\sum_{c_i = 1} \widetilde{b}_i(1) \Gamma_{i,2}(1) = -2/5 \ne 0$.
  - `unamended_theorem_3_6_counterexample` constructs the exact explicit step trajectory on the smooth affine RFDE $y'(t) = y(t) + 2t - t^2$ with solution $y(t) = t^2$ and exact starting values $z^{[0]} = Z^{[0]}$, proving that both discrete and uniform convergence of order $3$ fail.
- **Repaired theorem** (`Papers/arxiv_1704_04619/OrderThree.lean`):
  - `TSRKMethod.HasOrderThreeCond` adds $\sum_{c_i = c_m^*} \widetilde{b}_i(\alpha) \Gamma_{i,2}(\beta) = 0$, and `TSRKMethod.uniformOrderThree_of_hasOrderThreeCond` proves uniform order-$3$ convergence under `HasOrderThreeCond` (for Fréchet-differentiable $f(t, \cdot)$ with globally Lipschitz derivative).

---

### 3. Theorem 3.7 — Missing Confluent Conditions Involving $\widetilde{b}_i$ and $\widetilde{a}_{ij}$ (`Two_step_RK_methods_for_RFDEs_Tuzov.tex:632–643`, `arXiv:1704.04619v1`)

- **Discrepancy**: Theorem 3.7 (`Two_step_RK_methods_for_RFDEs_Tuzov.tex:632–643`, Eq. (33)) assumes uniform order $3$, $\Gamma_4 = 0$, $\sum_{c_i = c_m^*} b_i(\alpha)\Gamma_{i,3}(\beta) = 0$, and the single double-sum condition $\sum_{c_i = c_m^*} \sum_{c_j = c_l^*} b_i(\alpha) a_{ij}(\beta) \Gamma_{j,2}(\gamma) = 0$. In a two-step method with $f_\varphi \ne 0$, cancelling the $O(h^3)$ stage terms at $\omega = 0$ additionally requires $\sum_{c_i = c_m^*} \widetilde{b}_i(\alpha)\Gamma_{i,3}(\beta) = 0$ and the three remaining second-order confluent double sums over $(b_i, \widetilde{a}_{ij})$, $(\widetilde{b}_i, a_{ij})$, and $(\widetilde{b}_i, \widetilde{a}_{ij})$ with $\Gamma_{j,2}(\gamma)$ (together with the $\widetilde{b}_i \Gamma_{i,2}$ condition needed for order $3$).
- **Lean counterexample** (`Papers/arxiv_1704_04619/Counterexamples4.lean`):
  - `unamendedThm37Method` defines an explicit, zero-stable 3-stage TSRK method with $c = (0, 1, 1)$.
  - `unamendedThm37Method_satisfies_unamended_thm37` verifies `IsBasicValid`, `IsExplicit`, `IsZeroStable`, `HasOrderThreeCond`, $\Gamma_4(\alpha) = 0$ on $[0, 1]$, $\sum_{c_i = c_m^*} b_i(\alpha)\Gamma_{i,3}(\beta) = 0$, and all four second-order confluent double sums for $\Gamma_{j,2}$, while `unamendedThm37Method_bTilde_confluentSum1_ne_zero` evaluates $\sum_{c_i = 1} \widetilde{b}_i(1)\Gamma_{i,3}(1) = -4/9 \ne 0$.
  - `unamended_theorem_3_7_counterexample` constructs the exact explicit step trajectory on $y'(t) = y(t) + 3t^2 - t^3$ with solution $y(t) = t^3$ and exact starting values $z^{[0]} = Z^{[0]}$, proving that both discrete and uniform convergence of order $4$ fail.
- **Repaired theorem** (`Papers/arxiv_1704_04619/ConfluentOrderFour.lean`, `Papers/arxiv_1704_04619/OrderFour.lean`):
  - `TSRKMethod.HasOrderFourCond` packages `HasOrderThreeCond`, $\Gamma_4 = 0$, both first-order confluent conditions for $\Gamma_{i,3}$ ($b_i$ and $\widetilde{b}_i$), and all four second-order confluent double sums for $\Gamma_{j,2}$.
  - `TSRKMethod.uniformOrderFour_of_hasOrderFourCond` proves uniform order-$4$ convergence under `HasOrderFourCond`.

---

### 4. Section 4 — Defect Normalizations $\Gamma_5(1), \Gamma_6(1)$ and Zero-Instability at $c_2 = (11 - \sqrt{41})/10$ (`Two_step_RK_methods_for_RFDEs_Tuzov.tex:728, 763, 768`, `arXiv:1704.04619v1`)

- **Factorial normalizations (lines 728 and 768)**:
  - At `Two_step_RK_methods_for_RFDEs_Tuzov.tex:728`, the two-stage order-$4$ family (Eqs. (34)–(35)) satisfies $4!\,\Gamma_5(1) = 4/15$, whereas Eq. (31) includes the factor $1/(k - 1)! = 1/24$, giving $\Gamma_5(1) = 1/90 \ne 0$. Because $\Gamma_5(1) \ne 0$ still holds, the conclusion that discrete order $5$ is unattainable remains valid.
  - At `Two_step_RK_methods_for_RFDEs_Tuzov.tex:768`, the two-stage order-$5$ family at $c_2 = (11 - \sqrt{41})/10$ (Eq. (38)) satisfies $5!\,\Gamma_6(1) = -\frac{16(17 - 2\sqrt{41})}{75(71 - 11\sqrt{41})}$, whereas Eq. (31) includes $1/5! = 1/120$, giving $\Gamma_6(1) = -\frac{2(17 - 2\sqrt{41})}{1125(71 - 11\sqrt{41})} \ne 0$.
  - **Lean verification** (`Papers/arxiv_1704_04619/ExplicitMethods.lean`): `twoStageOrder4Method_gamma5_one`, `twoStageOrder4Method_factorial_gamma5_one`, `twoStageOrder5Method_gamma6_one`, and `twoStageOrder5Method_factorial_gamma6_one`.
- **Zero-instability of the specific parameter $c_2 = (11 - \sqrt{41})/10$ (Eq. (38), line 763)**:
  - Solving $\Gamma_{2,5}(1) = 0$ yields `optimalC2` $= (11 - \sqrt{41})/10$ (Eq. (38), `Two_step_RK_methods_for_RFDEs_Tuzov.tex:763`, verified by `twoStageOrder5Method_gamma25_one`). For this parameter, however, Eq. (37) gives $v(1) = \frac{16(c_2 - 1)}{11 c_2 - 5} < 0$ (`twoStageOrder5Method_optimalC2_v_eval_one_lt_zero`), violating Lemma 2.6's zero-stability criterion $0 \le v(1) < 2$. Hence `twoStageOrder5Method optimalC2` is not zero-stable (`twoStageOrder5Method_optimalC2_not_isZeroStable`) and does not yield a convergent order-$5$ method via Theorem 3.11.
  - Meanwhile, the general two-stage order-$5$ family `twoStageOrder5Method c2` (Eq. (37)) does contain valid, zero-stable members attaining uniform order $5$ and uniform stage order $4$—for instance $c_2 = 3/4$, where $v(1) = 28/29 \in [0, 2)$ (`twoStageOrder5Method_three_quarters_isBasicValid_and_isZeroStable`, `twoStageOrder5Method_three_quarters_uniformOrderFive`).
