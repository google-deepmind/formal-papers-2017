# Two-Stage Robust Optimization for the Orienteering Problem with Stochastic Weights

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of the deterministic, recourse, static robust, and two-stage robust
orienteering models and equivalence theorems from Ke Shang, Felix T. S. Chan, Stephen Karungaru,
Kenji Terada, Zuren Feng, and Liangjun Ke, *Two-stage robust optimization for orienteering problem
with stochastic weights* (`arXiv:1701.00090v3`).

## Formalization Notes

Source: Ke Shang, Felix T. S. Chan, Stephen Karungaru, Kenji Terada, Zuren Feng, and Liangjun Ke,
*Two-stage robust optimization for orienteering problem with stochastic weights*,
`2ro.tex` (`arXiv:1701.00090v3`).

Two statement discrepancies appear in the Backward Checking pseudocode of Section 3.2
(Algorithm 2, lines 263–289 of `2ro.tex`) relative to the `Recourse-Concurrent` MILP
(eq. (3), (3a), (3b), (3c)–(3e), lines 245–255).

---

### 1. Realized Final Return Arc Shorter Than Expected Return (Algorithm 2, lines 272–286)

- **Source location**: `arXiv:1701.00090v3`, Section 3.2, Algorithm 2 (lines 272–286 of `2ro.tex`).
- **Note**: For a tour $(v_0, v_1, \dots, v_n, v_0)$ with $n \ge 2$, Algorithm 2 starts its
  backward scan at $k = n$ by testing
  $\mathrm{dist}(v_0, \dots, v_n) + \bar{d}_{v_n v_0} \le L$ (using the expected return weight
  $\bar{d}_{v_n v_0}$) rather than first checking whether the uncancelled realized tour satisfies
  $\sum_{(i,j)\in A} d_{ij} x_{ij} = \mathrm{dist}(v_0, \dots, v_n) + d_{v_n v_0} \le L$. When a
  realization in $\mathcal{U}$ has $d_{v_n v_0} < \bar{d}_{v_n v_0}$ such that the full realized
  tour satisfies the budget $L$ (so $y = 0$ is feasible for `Recourse-Concurrent` and
  $RC(\mathbf{x}, \mathbf{d}) = 0$), while $\mathrm{dist}(v_0, \dots, v_k) + \bar{d}_{v_k v_0} > L$
  for every $k \in \{1, \dots, n\}$, the loop completes with $k = 1 \ne n$ and
  $\mathrm{violation} = \mathrm{True}$, causing Algorithm 2 to return
  $-(s_{v_1} + \dots + s_{v_n}) < 0$ instead of $0$.
- **Lean counterexample**:
  `Papers.arxiv_1701_00090.Orienteering.exists_rcValue_ne_literalBackwardChecking_fin2` in
  `Papers/arxiv_1701_00090/ConcurrentRecourse.lean` constructs a planar Euclidean instance on
  `EuclideanSpace ℝ (Fin 2)` with depot `(0, 0)`, customers at `(24, 0)` and `(12, 5)`, scores
  `s = ![10, 20]`, deviations `dHat = (1 / 5 : ℝ) • dBar`, budget `L = 41`, tour `T = [0, 1]`,
  and realization `d = lowerExtremeWeight dBar dHat 1 ∈ boxUncertaintySet dBar dHat 1`. Every
  standing assumption (nonnegative scores, planar Euclidean expected distances, optimistic
  first-stage feasibility, and box realization) is satisfied; the realized tour length is `40 ≤ 41`
  so `rcValue = 0`, while the prefix expected-return lengths are `43.2 > 41` and `42.6 > 41`, so
  `literalBackwardCheckingRecourse = -30 ≠ 0`.

---

### 2. Single-Customer Tours With Budget Violation (Algorithm 2, lines 279–285)

- **Source location**: `arXiv:1701.00090v3`, Section 3.2, Algorithm 2 (lines 279–285 of `2ro.tex`).
- **Note**: For a single-customer tour $(v_0, v_1, v_0)$ ($n = 1$), when both
  $d_{v_0 v_1} + \bar{d}_{v_1 v_0} > L$ and $d_{v_0 v_1} + d_{v_1 v_0} > L$, cancelling all arcs
  is the only feasible recourse in `Recourse-Concurrent`, giving $RC(\mathbf{x}, \mathbf{d}) =
  -s_{v_1}$. However, the loop `for k = n to 1` executes only $k = 1 = n$ with
  $\mathrm{violation} = \mathrm{True}$; because lines 279 and 281 both check `k ≠ n`, both
  `if`/`else if` guards evaluate to false and control falls through to `else Loss = 0`, returning
  `0` instead of `-s_{v_1}`.
- **Lean counterexample**:
  `Papers.arxiv_1701_00090.Orienteering.exists_rcValue_ne_literalBackwardChecking_fin1` in
  `Papers/arxiv_1701_00090/ConcurrentRecourse.lean` constructs a planar Euclidean instance on
  `EuclideanSpace ℝ (Fin 2)` with depot `(0, 0)`, customer at `(3, 4)`, score `s = ![10]`,
  deviations `dHat = (1 / 5 : ℝ) • dBar`, budget `L = 10`, tour `T = [0]`, and realization
  `d = upperExtremeWeight dBar dHat 1 ∈ boxUncertaintySet dBar dHat 1`. Every standing assumption
  holds (`rcValue = -10 < 0`), whereas `literalBackwardCheckingRecourse = 0 ≠ -10`.

---

### Amended Statements (`ConcurrentRecourse.lean`)

- **Unconditional exact algorithm**:
  `Papers.arxiv_1701_00090.Orienteering.repairedBackwardCheckingRecourse` first tests
  whether the uncancelled tour satisfies $\sum_{(i,j)\in A} d_{ij} x_{ij} \le L$ (returning `0`),
  and otherwise takes the largest $k \in \{1, \dots, n\}$ with
  $\mathrm{dist}(v_0, \dots, v_k) + \bar{d}_{v_k v_0} \le L$ (returning
  $-\sum_{r = k + 1}^n s_{v_r}$, or $-\sum_{r = 1}^n s_{v_r}$ if no such $k$ exists). Theorem
  `Papers.arxiv_1701_00090.Orienteering.rcValue_eq_repairedBackwardCheckingRecourse` proves
  `rcValue s dBar d L (Optimization.tourArcFlow T) = repairedBackwardCheckingRecourse s d dBar L T`
  for every nonempty duplicate-free customer list `T`, `0 ≤ L`, and `∀ i, 0 ≤ s i`.
- **Exactness domain of literal Algorithm 2**: Theorem
  `Papers.arxiv_1701_00090.Orienteering.rcValue_eq_literalBackwardCheckingRecourse_of_ge` proves
  that literal Algorithm 2 agrees with `rcValue` whenever `2 ≤ T.length`, `T.Nodup`, `0 ≤ L`,
  `∀ i, 0 ≤ s i`, and `dBar (some (T.getLast _)) none ≤ d (some (T.getLast _)) none`.

## Source & Attribution

- **Title**: *Two-stage robust optimization for orienteering problem with stochastic weights*
- **Authors / Creators**: Ke Shang, Felix T. S. Chan, Stephen Karungaru, Kenji Terada, Zuren Feng,
  and Liangjun Ke
- **Copyright**: Copyright © 2016–2017 Ke Shang, Felix T. S. Chan, Stephen Karungaru, Kenji Terada,
  Zuren Feng, and Liangjun Ke (submitted 2016-12-31, announced 2017; retained under CC BY 4.0; no
  separate copyright notice is embedded in `2ro.tex`)
- **Source**: [https://arxiv.org/abs/1701.00090](https://arxiv.org/abs/1701.00090)
  (`arXiv:1701.00090v3`, `2ro.tex`; no DOI supplied)
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  canonical URL [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/),
  legal code
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The source work and this adapted formalization are provided without
  warranties of any kind, per Section 5 of CC BY 4.0
  ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Adaptation & Modification Notice**: This Lean 4 formalization (`Papers/arxiv_1701_00090.lean`,
  `Papers/arxiv_1701_00090/*.lean`, and `README.md`) is an AI-generated adapted work
  translating the definitions, models, and proofs of `arXiv:1701.00090v3` into Lean 4 (Lean code
  licensed under Apache-2.0, retaining CC BY 4.0 attribution to the source preprint).
- **Non-Endorsement**: No endorsement by the original authors or arXiv is implied.

## Scope

- **Formalized theory (Sections 2–5)**:
  - **Section 2 (`DOP`)**: Full Miller–Tucker–Zemlin (MTZ) rooted tour formulation on finite
    customer types `N` (augmented with depot `none : Option N`), planar Euclidean arc weights on
    `EuclideanSpace ℝ (Fin 2)`, finiteness, optimal tour attainment, box uncertainty set `𝒰` under
    `PiLp ⊤`, optimistic first-stage constraint, and tour prefix return lengths.
  - **Section 3.1 (`Recourse-Sequential` & Algorithm 1)**: Sequential recourse MILP, weight
    antitonicity, canonical position indicators, and exact equivalence with the linear-time Forward
    Checking algorithm.
  - **Section 3.2 (`Recourse-Concurrent` & Algorithm 2)**: Concurrent recourse MILP, complete
    suffix-cancellation classification (`suffixCancelFlow`), weight antitonicity, exact equivalence
    with repaired Backward Checking, sufficient conditions for literal Algorithm 2 exactness, and
    concrete Euclidean counterexamples exhibiting the two discrepancies of literal Algorithm 2
    documented in `## Formalization Notes`.
  - **Section 4.1 (`Two-stage-Sequential` & `Static-Sequential`)**: Proof of Theorem 1 (and its
    Remark for arbitrary nonempty uncertainty sets), concrete big-`M` sufficiency over the box
    `Static-Sequential`, and the continuous LP-relaxation equivalence (Proposition 1) via floor
    rounding.
  - **Section 4.2 (`Two-stage-Concurrent` & `Static-Concurrent`)**: Proof of Theorem 2 showing
    equivalence under box uncertainty via reduction to `upperExtremeWeight`.
  - **Section 4.3 (Theorem 3 & Corollary 1)**: Recourse alignment between Forward and Backward
    Checking under the depot triangle inequality (`dBar a none ≤ dBar a b + dBar b none`),
    constructive feasible/optimal solution maps proving Theorem 3, Corollary 1, and simultaneous
    four-model + LP-relaxation equivalence specialized to `EuclideanSpace ℝ (Fin 2)`.
  - **Section 5 (`One-stage-RO` & Comparison)**: One-stage robust formulation (eq. (23)),
    box-uncertainty robust counterpart, antitonicity of both one-stage and two-stage optimal values
    in the box uncertainty parameter `Θ`, general optimal-value dominance
    `oneStageROOptVal ≤ twoStageConcOptVal` (and across all four equivalent two-stage/static
    models), and a concrete 2D Euclidean witness strictly separating one-stage and two-stage values
    (`10 < 20`).
- **Out-of-scope empirical computations**: The numerical benchmark experiments in Section 5 (solving
  the 33-node Tsiligirides problem set 3 in CPLEX 12.6 and evaluating 1,000 uniform Monte Carlo
  scenarios in Tables 1–6 and Figures 1–3) are empirical numerical studies and are not formalized.
- **Note on Theorem 3's triangle inequality**: In the proof of Theorem 3 (eq. (19)), the preprint
  writes a strict inequality `>` from the triangle inequality; because collinear Euclidean nodes
  satisfy equality `≥` (`dBar a none ≤ dBar a b + dBar b none`), all equivalence theorems in
  Section 4.3 are proved under the non-strict depot triangle inequality covering all Euclidean
  metric instances.

## Section-to-Module Mapping

| Source section & labels | Lean module | Key declarations |
|:--- |:--- |:--- |
| Section 2 (eq. (1)), Section 4 (eqs. (4)–(6b)) | [Deterministic.lean](Papers/arxiv_1701_00090/Deterministic.lean) | `Papers.arxiv_1701_00090.Orienteering.IsDOPFeasible`, `Papers.arxiv_1701_00090.Orienteering.dopOptVal`, `Papers.arxiv_1701_00090.Orienteering.boxUncertaintySet`, `Papers.arxiv_1701_00090.Orienteering.IsFirstStageFeasible`, `Papers.arxiv_1701_00090.Orienteering.tourPrefixReturnLength` |
| Section 3.1 (eq. (2), Algorithm 1) | [SequentialRecourse.lean](Papers/arxiv_1701_00090/SequentialRecourse.lean) | `Papers.arxiv_1701_00090.Orienteering.IsRSFeasible`, `Papers.arxiv_1701_00090.Orienteering.rsValue`, `Papers.arxiv_1701_00090.Orienteering.forwardCheckingRecourse`, `Papers.arxiv_1701_00090.Orienteering.rsValue_eq_forwardCheckingRecourse` |
| Section 3.2 (eq. (3), Algorithm 2) | [ConcurrentRecourse.lean](Papers/arxiv_1701_00090/ConcurrentRecourse.lean) | `Papers.arxiv_1701_00090.Orienteering.IsRCFeasible`, `Papers.arxiv_1701_00090.Orienteering.rcValue`, `Papers.arxiv_1701_00090.Orienteering.suffixCancelFlow`, `Papers.arxiv_1701_00090.Orienteering.repairedBackwardCheckingRecourse`, `Papers.arxiv_1701_00090.Orienteering.exists_rcValue_ne_literalBackwardChecking_fin2` |
| Section 4.1 (eqs. (6)–(7), Theorem 1, Prop. 1) | [TwoStageSequential.lean](Papers/arxiv_1701_00090/TwoStageSequential.lean) | `Papers.arxiv_1701_00090.Orienteering.twoStageSeqOptVal`, `Papers.arxiv_1701_00090.Orienteering.IsStaticSeqFeasible`, `Papers.arxiv_1701_00090.Orienteering.twoStageSeqOptVal_eq_staticSeqOptVal`, `Papers.arxiv_1701_00090.Orienteering.staticSeqRelaxedOptVal_eq_staticSeqOptVal` |
| Section 4.2 (eqs. (10)–(11), Theorem 2) | [TwoStageConcurrent.lean](Papers/arxiv_1701_00090/TwoStageConcurrent.lean) | `Papers.arxiv_1701_00090.Orienteering.twoStageConcOptVal`, `Papers.arxiv_1701_00090.Orienteering.IsStaticConcFeasible`, `Papers.arxiv_1701_00090.Orienteering.twoStageConcOptVal_box_eq_staticConcOptVal` |
| Section 4.3 (Theorem 3, Corollary 1) | [ModelEquivalence.lean](Papers/arxiv_1701_00090/ModelEquivalence.lean) | `Papers.arxiv_1701_00090.Orienteering.rsValue_eq_rcValue_of_triangle`, `Papers.arxiv_1701_00090.Orienteering.staticSeqOptVal_box_eq_staticConcOptVal`, `Papers.arxiv_1701_00090.Orienteering.twoStageSeqOptVal_box_eq_twoStageConcOptVal`, `Papers.arxiv_1701_00090.Orienteering.fourModelOptVal_eq_box_euclidean` |
| Section 5 (eq. (23)) | [OneStageComparison.lean](Papers/arxiv_1701_00090/OneStageComparison.lean) | `Papers.arxiv_1701_00090.Orienteering.IsOneStageROFeasible`, `Papers.arxiv_1701_00090.Orienteering.oneStageROOptVal_box_antitone_theta`, `Papers.arxiv_1701_00090.Orienteering.oneStageROOptVal_le_fourModel_box`, `Papers.arxiv_1701_00090.Orienteering.exists_oneStageRO_lt_twoStage_fin2` |
| Paper umbrella | [Papers/arxiv_1701_00090.lean](Papers/arxiv_1701_00090/) | Exports all seven modules above |

Shared optimization primitives (`Optimization.IsMTZTourFlow`, `Optimization.tourArcFlow`,
`Optimization.budgetedUncertaintySet`) are provided by
`PaperLib.Optimization.Combinatorial.SubtourElimination.Basic` and
`PaperLib.Optimization.Robust.BudgetedUncertainty.Basic`.

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system PaperLib Papers
lake exe axioms --module Papers.arxiv_1701_00090
```
