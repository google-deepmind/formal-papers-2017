# Formalization of `arXiv:1710.07160v3`

Lean 4 formalization of *Hybrid Thermostatic Approximations of Junctions for some Optimal Control Problems on Networks* by Fabio Bagagiolo and Rosario Maggistro (`arXiv:1710.07160v3`; published in *SIAM J. Control Optim.*, 57(4), 2415–2442, 2019). Every definition, lemma, proposition, theorem, and remark in the compiled LaTeX source (`paper_siam_revised__3_.tex` + `ex_shared.tex`) is formalized under **standard Lean axioms** inside `namespace Papers.arxiv_1710_07160`: where literal preprint statements fail under the standing assumptions (Theorem 3.1 continuity without controllability, Definitions 4.4–4.5 / Theorem 4.6 / Theorem 4.7 unconstrained junction viscosity formulations, Remark after Theorem 4.8 four-triple reduction/uniqueness, and Definition 4.9 / Theorem 4.10 unconstrained and non-optimal-pair assertions), the formalization proves compiling counterexamples or unconstrained-emptiness theorems alongside the sharp repaired formulations (see [Refuted Key Results](#refuted-key-results) and [Formalization Notes](#formalization-notes)).

## Source & Attribution

- **Title**: *Hybrid Thermostatic Approximations of Junctions for some Optimal Control Problems on Networks*
- **Author(s)**: Fabio Bagagiolo, Rosario Maggistro
- **Copyright**: Copyright © 2019 Fabio Bagagiolo, Rosario Maggistro (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1710.07160 (`arXiv:1710.07160v3`); SIAM J.Control Optim., 57(4), 2415-2442, 2019
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every theorem, proposition, lemma, definition, and remark in the compiled LaTeX source (`paper_siam_revised__3_.tex` + `ex_shared.tex` from `arXiv:1710.07160v3`, numbered per `siamart1116.cls` with a shared per-section theorem/proposition/lemma/definition counter and global equation numbers `(1)`–`(74)`, including the Appendix contraction proof sketch of Proposition 4.1) is formalized in Lean 4 inside `namespace Papers.arxiv_1710_07160`, exported via `Papers/arxiv-1710.07160.lean`.
- Four mathematical discrepancies in `arXiv:1710.07160v3` (Theorem 3.1 continuity without controllability, Definitions 4.4–4.5 / Theorem 4.6 / Theorem 4.7 unconstrained junction viscosity formulations, Remark after Theorem 4.8 four-triple reduction/uniqueness, and Definition 4.9 / Theorem 4.10 pairwise HJB formulation) are documented in [Refuted Key Results](#refuted-key-results) and [Formalization Notes](#formalization-notes), each backed by compiling refutations/emptiness theorems under all standing assumptions alongside proofs of the sharp repaired statements (for Theorem 4.7, proving both emptiness of the unconstrained `IsThreefoldJunctionSubsol` class via `Papers.arxiv_1710_07160.not_isThreefoldJunctionSubsol` / `Papers.arxiv_1710_07160.theorem_4_8_unconstrained_subsol_empty` and the non-vacuous Kirchhoff-repaired Theorem 4.7 via `Papers.arxiv_1710_07160.theorem_4_8_maximal_kirchhoff_subsol`).

## Refuted Key Results

- **Theorem 4.7 (unconstrained maximal subsolution)** (`paper_siam_revised__3_.tex`, `arXiv:1710.07160v3`): Under standing controllability eq. `(5)`, dynamics eq. `(4)`, and cost eq. `(8)`, the class of bounded continuous unconstrained `IsThreefoldJunctionSubsol` functions is provably empty (`Papers.arxiv_1710_07160.not_isThreefoldJunctionSubsol` and `Papers.arxiv_1710_07160.theorem_4_8_unconstrained_subsol_empty` in `ThreefoldHJB.lean`), so the literal unconstrained conditional `IsThreefoldJunctionSubsol ... u → u ≤ V` would hold solely vacuously (`False → ...`). Rather than exporting a vacuous `False → ...` wrapper, the formalization proves emptiness of the unconstrained subsolution class directly and establishes the non-vacuous Kirchhoff-repaired Theorem 4.7 (`Papers.arxiv_1710_07160.theorem_4_8_maximal_kirchhoff_subsol`, jointly witnessed by `Papers.arxiv_1710_07160.threefold_hjb_intended_domain_witness`), with all downstream and paired results covered by verified sharp repairs. For the paired counterexamples and sharp repairs of Theorem 3.1, Definitions 4.4–4.5 / Theorem 4.6, Remark after Theorem 4.8, and Definition 4.9 / Theorem 4.10, see [Formalization Notes](#formalization-notes).

## Paper-to-Lean Correspondence

| Paper Item (`arXiv:1710.07160v3`, `paper_siam_revised__3_.tex`) | Lean Module | Key Declarations (`Papers.arxiv_1710_07160`) |
| --- | --- | --- |
| Theorem 1.1, eq. `(3)` | `TwoThermostatHJB.lean` | `twoThermostatVal_eq_exitValIci`, `twoThermostatVal_eq_exitValIic`, `theorem_1_1_twoThermostat_hjb` |
| Section 2 standing assumptions (eqs. `(4)`–`(8)`) & delayed thermostat | `Defs.lean`, `ThermostatDefs.lean` | `IsBranchDynamics`, `IsBranchControllable`, `IsBranchCost`, `branchTraj`, `twoThermTraj`, `twoThermostatVal`, `tildeThermostatVal` |
| Theorem 3.1, eqs. `(10)`–`(12)` | `SwitchingAsymptotics.lean`, `TwofoldJunction.lean` | `twofoldA0`, `twofoldConvexVal`, `twofoldLimitVal`, `theorem_3_1_controllable`, `theorem_3_1_case_i`, `theorem_3_1_continuous_extension_counterexample` |
| Remark after Theorem 3.1 & Theorem 3.2, eq. `(13)` | `JunctionViscosity.lean`, `TwofoldJunction.lean` | `IsTwofoldJunctionSol`, `isTwofoldJunctionSol_of_coupled_limit`, `theorem_3_3_twofold_ishii_sol` |
| Lemma 3.3, eqs. `(16)`–`(20)` | `SwitchingAsymptotics.lean` | `twofoldBarVal`, `twofoldBarVal_eq_discountedCost_true`, `twofoldBarVal_eq_discountedCost_false`, `lemma_3_4_deriv_diff_tendsto`, `lemma_3_4_of_mem_twofoldA0` |
| Theorem 3.4 | `TwofoldJunction.lean` | `theorem_3_5_maximal_subsol`, `twofold_intended_domain_witness` |
| Proposition 4.1, eq. `(35)` & Appendix | `ThermostatDefs.lean`, `ThreeThermostatHJB.lean` | `threeThermTraj`, `threeThermostatVal`, `threeThermostatVal_eq_exitValIci`, `proposition_4_1_threeThermostat_hjb` |
| Threefold junction problem (eqs. `(36)`–`(38)`) & Remark after eq. `(38)` | `JunctionViscosity.lean`, `ThreefoldSwitching.lean`, `ThreefoldUniform.lean` | `ThreeStar`, `threefoldWeight`, `threefoldA0`, `threefoldU123`, `remark_4_2_minimizing_seq`, `IsAdmissibleThreeStarTraj`, `threefoldJunctionVal` |
| Theorem 4.2, eqs. `(39)`–`(41)` | `ThreefoldUniform.lean` | `threefoldJunctionVal_junctionPt`, `threefoldJunctionVal_branchPt`, `theorem_4_3_threefold_char` |
| Theorem 4.3, eq. `(42)` | `ThreefoldUniform.lean` | `theorem_4_4_uniform_limit` |
| Definitions 4.4–4.5 & Theorem 4.6, eq. `(54)` | `JunctionViscosity.lean`, `ThreefoldHJB.lean` | `IsThreefoldTestFun`, `IsKirchhoffTestFun`, `IsKirchhoffJunctionSol`, `theorem_4_7_unconstrained_subsol_counterexample`, `theorem_4_7_unconstrained_supersol_counterexample`, `theorem_4_7_kirchhoff_sol` |
| Auxiliary `\bar{V}^ε` (eqs. `(59)`–`(61)`) & Theorem 4.7 | `ThreefoldSwitching.lean`, `ThreefoldHJB.lean` | `threefoldBarVal`, `sum_deriv_threefoldBarVal_zero`, `theorem_4_8_maximal_kirchhoff_subsol`, `not_isThreefoldJunctionSubsol`, `theorem_4_8_unconstrained_subsol_empty`, `threefold_hjb_intended_domain_witness` |
| Non-uniform control problem (eq. `(67)`) & Theorem 4.8, eqs. `(68)`–`(69)` | `ThreefoldSwitching.lean`, `ThreefoldNonUniform.lean` | `threefoldFreeBarA`, `threefoldNonUnifFreeU0`, `threefoldNonUnifFreeVal`, `theorem_4_9_nonunif_liminf` |
| Remarks after Theorem 4.8 (four triples & `V^* = V`) | `ThreefoldSwitching.lean`, `ThreefoldNonUniform.lean`, `ThreefoldNonUniformErrata.lean` | `threefoldPairVal`, `threefoldPairLimitVal`, `threefoldSpeedVal`, `remark_4_10_four_triples_counterexample`, `remark_4_11_eq_costs_of_all_branch_opt`, `remark_4_11_val_eq_uniform` |
| Definition 4.9 & Theorem 4.10, eq. `(73)` | `JunctionViscosity.lean`, `ThreefoldNonUniform.lean`, `ThreefoldNonUniformErrata.lean` | `IsPairwiseKirchhoffSolOnPair`, `theorem_4_13_pairwise_kirchhoff_sol`, `theorem_4_13_maximal_pairwise_kirchhoff_subsol`, `theorem_4_13_free_supersol_counterexample`, `theorem_4_13_speed_counterexamples`, `threefold_intended_domain_witness` |

## Module Structure

1. **`ViscosityHJB.lean`**: 1D discounted HJB viscosity solutions, stability under locally uniform convergence, and interior variable-doubling comparison.
2. **`ViscosityComparison.lean`**: Half-line Dirichlet comparison, state-constraint comparison, single-branch exit-time comparison, and coupled 2-branch and 3-branch cyclic uniqueness.
3. **`JunctionViscosity.lean`**: Viscosity monotonicity/antitonicity on intervals, twofold junction HJB and coupled-limit theorem, the three-branch network `ThreeStar` (`TR`), unconstrained and Kirchhoff test functions, and pairwise-to-twofold equivalence bridges.
4. **`Defs.lean`**: Standing assumptions on dynamics and running costs, constancy extensions, branch Hamiltonians, Carathéodory ODE trajectories (`PaperLib.Analysis.ODE.Caratheodory`), discounted costs, exit times, and single-branch value functions.
5. **`ThermostatDefs.lean`**: Two-branch and three-branch cyclic delayed thermostat epoch schedules, non-Zeno completeness, hybrid trajectories, running-cost splitting, and thermostatic value functions.
6. **`SingleBranchBounds.lean`**: Trajectory monotonicity, local constant-control steering, value bounds, periodic-excursion lower bound, chattering bounds, and Hamiltonian slope estimates.
7. **`SingleBranchDPP.lean`**: Dynamic programming inequalities and continuity of `stateConstraintValIci`/`Iic` and `exitValIci`/`Iic`.
8. **`SingleBranchHJB.lean`**: Inward subsolution inequality eq. `(55)`, viscosity HJB characterization of state-constraint and exit-time value functions, convergence of shifted constancy-extended state-constraint values, and linear barrier lower bounds.
9. **`SwitchingAsymptotics.lean`**: Twofold convexification `twofoldA0`/`twofoldConvexVal`, constant-velocity switching value `twofoldBarVal`, and Lemma 3.3.
10. **`ThreefoldSwitching.lean`**: Threefold weights, `threefoldA0`, `u_{1,2,3}(0)`, Remark after eq. `(38)`, `threefoldBarVal`, pairwise and non-uniform convexification values, and the second Remark after Theorem 4.8 (`remark_4_11_eq_costs_of_all_branch_opt`).
11. **`TwoThermostatHJB.lean`**: Two-branch thermostatic coupling equalities, Theorem 1.1, non-switching Case (i) reduction, junction closeness, switching upper bound, and barrier lower bound.
12. **`ThreeThermostatHJB.lean`**: Three-branch thermostatic coupling equality, Proposition 4.1, state-constraint upper bound, junction closeness, cyclic switching upper bound, and parametric barrier lower bound.
13. **`TwofoldJunction.lean`**: Twofold limit value function `twofoldLimitVal`, Theorem 3.1 (controllable and Case (i)), Theorem 3.1 continuity counterexample, Theorems 3.2 and 3.4, and Section 3 witness.
14. **`ThreefoldUniform.lean`**: Genuine threefold junction optimal control problem on `ThreeStar`, Theorem 4.2, and Theorem 4.3.
15. **`ThreefoldHJB.lean`**: Counterexamples to unconstrained Theorem 4.6, repaired Kirchhoff Theorem 4.6, Theorem 4.7 (maximal Kirchhoff subsolution and unconstrained subsolution emptiness), and Section 4.1 witness.
16. **`ThreefoldNonUniform.lean`**: Genuine free-weight non-uniform optimal control problem, Theorem 4.8, pairwise 4-triple limits and `threefoldSpeedVal`, repaired Theorem 4.10, and Section 4 witness.
17. **`ThreefoldNonUniformErrata.lean`**: Counterexamples to the Remark on four triples after Theorem 4.8, Definition 4.9, and unconstrained / non-optimal-pair assertions in Theorem 4.10, together with the second Remark's `V^* = V` coincidence theorem.

## Formalization Notes

This section records mathematical statements in the compiled LaTeX source (`paper_siam_revised__3_.tex` + `ex_shared.tex`, `arXiv:1710.07160v3`, numbered per `siamart1116.cls` with a shared per-section theorem/proposition/lemma/definition counter and global equation numbers `(1)`–`(74)`) of Fabio Bagagiolo and Rosario Maggistro, *Hybrid Thermostatic Approximations of Junctions for some Optimal Control Problems on Networks*, that do not hold literally as stated under the preprint's standing assumptions, together with the verified refutations and sharp repaired results in this formalization.

---

### 1. Theorem 3.1 (`paper_siam_revised__3_.tex:213–232`): Continuous Extension at `x = 0` Without Controllability

**Preprint statement.** Theorem 3.1 states: *"As `\varepsilon \rightarrow 0^{+}`, `\tilde{V}_{\varepsilon}` uniformly converges on `\mathbb{R}\setminus\{0\}` to a continuous function which, if `(4)`, `(8)` hold, continuously extends to a function `\tilde V` on the whole `\mathbb{R}`. If `(5)` holds, `\tilde V` coincides with the (already known as unique) viscosity solution of `(10)`."* That is, continuity of `\tilde V` across `x = 0` is asserted before assuming the controllability condition eq. `(5)` (`IsBranchControllable`).

**Counterexample.** On `A = Unit`, `\lambda = 1`, `f_1(x, a) \equiv 1`, `f_{-1}(x, a) \equiv -1`, `\ell_1(x, a) \equiv 1`, `\ell_{-1}(x, a) \equiv 2`, all hypotheses `(4)` and `(8)` hold (`CompactSpace Unit`, `IsBranchDynamics`, `IsBranchCost`), yet for every `\varepsilon > 0`, no trajectory can ever cross the junction from either side. Consequently `\tilde V_\varepsilon(x) = 1` for all `x > 0` and `\tilde V_\varepsilon(x) = 2` for all `x < 0`, so the uniform limit on `\mathbb{R} \setminus \{0\}` has a jump discontinuity `1 \neq 2` at `x = 0` and admits no continuous extension to `x = 0`.
- Verified counterexample: `Papers.arxiv_1710_07160.theorem_3_1_continuous_extension_counterexample` (`TwofoldJunction.lean`).

**Repair.** Under the controllability condition eq. `(5)` (`IsBranchControllable f₁` and `IsBranchControllable f₂`), `\tilde V_\varepsilon` converges uniformly on `\mathbb{R} \setminus \{0\}` to a continuous function `twofoldLimitVal` extending across `x = 0` and satisfying eq. `(10)` (`theorem_3_1_controllable`). In Case (i) (`\forall a, f_{-1}(0, a) \le 0`), the two one-sided branches still converge uniformly on `(-\infty, 0]` and `[0, \infty)` to `V_{sc(-1)}` and `exitValIci ... 0 (V_{sc(-1)}(0))` respectively (`theorem_3_1_case_i`), though the two limits need not match at `0`.

---

### 2. Definitions 4.4–4.5, Theorem 4.6, & Theorem 4.7 (`paper_siam_revised__3_.tex:650–945`): Unconstrained Junction Test Functions, Sign Error at `x = 0`, and Vacuity of Unconstrained Subsolutions

**Preprint statement.** Definitions 4.4–4.5 (`paper_siam_revised__3_.tex:650–677`) define test functions `\varphi \in C^0(TR)` with `\varphi|_{R_i} \in C^1(R_i)` and impose no compatibility condition relating the three outgoing right derivatives `\varphi_1'(0)^+, \varphi_2'(0)^+, \varphi_3'(0)^+`. In the proof of Theorem 4.6 (`paper_siam_revised__3_.tex:807, 846`), the left derivative at `0^-` of the reflected extension `\tilde\varphi_i(x) = \varphi_{i_s}(-x)` (`x < 0`) is written as `+\varphi_{i_s}'(0)^+` rather than `-\varphi_{i_s}'(0)^+` (dropping the chain-rule minus sign). Theorem 4.7 (`paper_siam_revised__3_.tex:900–901`) then asserts `u \le V` for every bounded continuous subsolution `u` of the unconstrained problem eq. `(54)`.

**Counterexamples and unconstrained inconsistency.**
- **Theorem 4.6 subsolution failure**: With `A = [-1, 1]`, `\lambda = 1`, `f_i(x, a) = a`, and `\ell_i(x, a) = 1` (all standing assumptions `(4)`, `(5)`, `(8)` satisfied), `V \equiv 1` on `TR`. The test function `\varphi(x, i) = 2x` has `\varphi_i'(0)^+ = 2` on every branch and `V - \varphi` attains a global maximum at `0`, yet `V(0) + H_i(0, 2) = 1 + 1 = 2 > 0` for all `i = 1, 2, 3`.
  - Verified counterexample: `Papers.arxiv_1710_07160.theorem_4_7_unconstrained_subsol_counterexample` (`ThreefoldHJB.lean`).
- **Theorem 4.6 supersolution failure**: With `A = [-1, 1]`, `\lambda = 1`, `f_i(x, a) = a`, `\ell_1(x, a) = 1 + a`, `\ell_2(x, a) = 2 + a`, `\ell_3(x, a) = 2 + a`, we have `V(0) \le 2/3` and `V(x, i) \ge V(0) - x` for all `x \ge 0` and all `i`. The test function `\varphi(x, i) = -x` has `\varphi_i'(0)^+ = -1` and `V - \varphi` attains a global minimum at `0`, yet `V(0) + H_1(0, -1) \le -1/3 < 0` and `V(0) + H_2(0, -1) = V(0) + H_3(0, -1) \le -4/3 < 0`.
  - Verified counterexample: `Papers.arxiv_1710_07160.theorem_4_7_unconstrained_supersol_counterexample` (`ThreefoldHJB.lean`).
- **Theorem 4.7 unconstrained subsolution emptiness (vacuity)**: Under standing assumptions `(4)` (`IsBranchDynamics`), `(5)` (`IsBranchControllable`), `(8)` (`IsBranchCost`), and `\lambda > 0`, **no** continuous function `u : TR \to \mathbb{R}` (and in particular no bounded continuous function `u`, not even `V` itself) satisfies the unconstrained subsolution condition `IsThreefoldJunctionSubsol` of Definitions 4.4–4.5. Indeed, near `x = 0`, controllability and cost boundedness give `H_i(x, p) \ge c|p| - M_\ell` (`c > 0`), forcing any interior branch subsolution `u` to satisfy `u(x, i) \le u(0) + L_0 x` on `[0, \delta)` for `L_0 = (\lambda(|u(0)| + 1) + M_\ell)/c + 1`; hence `\varphi(x, i) = (L_0 + 1)x` is an admissible unconstrained `IsThreefoldTestFun` touching `u` from above at `0` with `\lambda u(0) + H_i(0, L_0 + 1) \ge c > 0` for all `i = 1, 2, 3`. Consequently, the literal unconstrained statement of Theorem 4.7 (`paper_siam_revised__3_.tex:900–901`) holds solely vacuously (`False → ...`); rather than exporting a vacuous conditional wrapper `IsThreefoldJunctionSubsol ... u → u ≤ V`, the formalization proves emptiness of the unconstrained subsolution class directly alongside the non-vacuous Kirchhoff repair (`theorem_4_8_maximal_kirchhoff_subsol`).
  - Verified inconsistency theorems: `Papers.arxiv_1710_07160.not_isThreefoldJunctionSubsol` and `Papers.arxiv_1710_07160.theorem_4_8_unconstrained_subsol_empty` (`ThreefoldHJB.lean`).

**Repair.** Restricting junction test functions to Kirchhoff-compatible test functions satisfying `\sum_{i=1}^3 \varphi_i'(0)^+ = 0` (`IsKirchhoffTestFun`, the three-branch analogue of `\varphi \in C^1(\mathbb{R})` in Theorem 3.2, which is also satisfied automatically by the auxiliary test function `\bar{V}^\varepsilon` of eqs. `(59)`–`(60)` via `sum_deriv_threefoldBarVal_zero`) restores both Theorem 4.6 (`theorem_4_7_kirchhoff_sol`) and a genuinely non-vacuous Theorem 4.7 (`paper_siam_revised__3_.tex:900–945`, `theorem_4_8_maximal_kirchhoff_subsol`, with joint standing-hypothesis and Kirchhoff-solution/maximality witness `threefold_hjb_intended_domain_witness`).

---

### 3. Remark after Theorem 4.8 (`paper_siam_revised__3_.tex:1055–1066`): Restriction to Four Threshold Triples, Uniqueness, and Linear Threshold Ratios

**Preprint statement.** Following Theorem 4.8 (which characterizes the `\liminf` over all triples `(\varepsilon_1, \varepsilon_2, \varepsilon_3) \to (0^+, 0^+, 0^+)` using the free-weight control set `\overline{A}` where `\bar\mu_i + \bar\mu_j = 1` are arbitrary in `[0, 1]`), the first Remark after Theorem 4.8 asserts that one can restrict to the four triples `(\varepsilon, \varepsilon, \varepsilon)`, `(\varepsilon, \varepsilon, \varepsilon^2)`, `(\varepsilon, \varepsilon^2, \varepsilon)`, `(\varepsilon^2, \varepsilon, \varepsilon)`, that there exists a *"unique choice"* among these four realizing `V^*`, and that linear ratios `(c_1\varepsilon, c_2\varepsilon, c_3\varepsilon)` bring no new optimal behavior.

**Counterexample.** On `A = [-1, 1]`, `\lambda = 1`, `f_i(x, a) = a`, `\ell_1(x, a) = 1 + a`, `\ell_2(x, a) = 3 + a`, `\ell_3(x, a) = 3 + a` (satisfying all standing assumptions `(4)`, `(5)`, `(8)`):
1. The unrestricted `\liminf` value of Theorem 4.8 (`threefoldNonUnifFreeVal`) satisfies `V_{\mathrm{free}}^*(0) = 0` (attained via `(\varepsilon, \varepsilon^2, \varepsilon^2)`), whereas the minimum over the four speed-proportion triples (`threefoldSpeedVal`) satisfies `V_{\mathrm{speed}}^*(0) = 1 > 0`.
2. Both `(\varepsilon, \varepsilon, \varepsilon^2)` and `(\varepsilon, \varepsilon^2, \varepsilon)` attain the exact same limit `V_{0,1} = V_{0,2} = V_{\mathrm{speed}}^*`, so the minimizing triple among the four is not unique.
3. The linear threshold ratio `(10\varepsilon, \varepsilon, \varepsilon)` yields `V_{10\varepsilon, \varepsilon, \varepsilon}(0, 1) \to 1/3 < 1/2 < 1 = V_{\mathrm{speed}}^*(0)`, strictly improving upon all four triples.
- Verified counterexample: `Papers.arxiv_1710_07160.remark_4_10_four_triples_counterexample` (`ThreefoldNonUniformErrata.lean`).

**Repair.** Theorem 4.8 (`theorem_4_9_nonunif_liminf`) holds literally for the unrestricted `\liminf` over all vanishing positive triples and the free-weight value function `threefoldNonUnifFreeVal` (achieved via `(\varepsilon, \varepsilon^2, \varepsilon^2)` and permutations). Separately, the four speed-proportion triples converge uniformly to `V` and `V_{i,j}` (`threefoldPairLimitVal_is_limit`), whose minimum `threefoldSpeedVal` always equals `V_{i,j}` for at least one pair `i \neq j` (`threefoldU123_ge_min_pairVal`).

---

### 4. Definition 4.9 & Theorem 4.10 (eq. `(73)`, `paper_siam_revised__3_.tex:1072–1139`): Pairwise Junction HJB Formulation

**Preprint statement.** Definition 4.9 (`paper_siam_revised__3_.tex:1072–1090`) defines pairwise viscosity subsolutions and supersolutions on `TR` using `C^1(TR)` test functions without a Kirchhoff constraint on the tested pair `R_i \cup R_j`, and Theorem 4.10 (`paper_siam_revised__3_.tex:1092–1139`) asserts that `V^*` is a viscosity solution and maximal subsolution of eq. `(73)` across all pairs of branches.

**Counterexamples.** Under all standing assumptions `(4)`, `(5)`, `(8)` on `A = [-1, 1]`, `\lambda = 1`, `f_i(x, a) = a`:
- **For `V_{\mathrm{free}}^*`** (`\ell = (1+a, 3+a, 3+a)`): `V_{\mathrm{free}}^*` fails not only unconstrained `IsPairwiseJunctionSupersol`, but also `IsPairwiseKirchhoffSupersolOnPair` on **every** pair `i \neq j`.
  - Verified counterexample: `Papers.arxiv_1710_07160.theorem_4_13_free_supersol_counterexample` (`ThreefoldNonUniformErrata.lean`).
- **For `V_{\mathrm{speed}}^*`** (`\ell = (1+a, 1+a, 4+a)`, where `V_{\mathrm{speed}}^* = V_{0,1}` with `V_{\mathrm{speed}}^*(0) = 0`): `V_{\mathrm{speed}}^*` fails unconstrained `IsPairwiseJunctionSubsol`, fails unconstrained `IsPairwiseJunctionSupersol`, and fails `IsPairwiseKirchhoffSupersolOnPair` on both non-optimal pairs `(0, 2)` and `(1, 2)`.
  - Verified counterexample: `Papers.arxiv_1710_07160.theorem_4_13_speed_counterexamples` (`ThreefoldNonUniformErrata.lean`).

**Repair.** For the 4-triple speed-proportion limit `V_{\mathrm{speed}}^* = threefoldSpeedVal`, imposing the pairwise Kirchhoff condition `\varphi_i'(0)^+ + \varphi_j'(0)^+ = 0` on test functions tested over `R_i \cup R_j` yields:
1. There always exists a pair `i \neq j` such that `V_{\mathrm{speed}}^* = V_{i,j}` and `V_{\mathrm{speed}}^*` satisfies `IsPairwiseKirchhoffSolOnPair` (i.e., pairwise Kirchhoff subsolution on all three pairs and pairwise Kirchhoff supersolution on the optimal pair `(i, j)`): `theorem_4_13_pairwise_kirchhoff_sol` (`ThreefoldNonUniform.lean`).
2. `V_{\mathrm{speed}}^*` is the maximal bounded continuous `IsPairwiseKirchhoffSubsol` on `TR`: `theorem_4_13_maximal_pairwise_kirchhoff_subsol` (`ThreefoldNonUniform.lean`), jointly witnessed by `threefold_intended_domain_witness`.
