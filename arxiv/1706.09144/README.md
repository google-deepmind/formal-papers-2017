# Study of LG–Holling Type III Predator–Prey Model with Disease in Predator (`arXiv:1706.09144`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of the mathematical model, global existence and uniform ultimate boundedness, equilibrium classification and polynomial root structure, boundary and interior stability analysis, global asymptotic stability, uniform persistence theory, and concrete Table 2–6 parameter stability classifications from Absos Ali Shaikh, Harekrishna Das, and Nijamuddin Ali, *"Study of LG-Holling type III predator-prey model with disease in predator"* (`arXiv:1706.09144v1`, submitted 2017-06-28; compiled TeX source in `AASK_HKD_NA.tex`).

## Formalization Notes

This document records mathematical discrepancies identified in the compiled TeX source (`AASK_HKD_NA.tex`) of Absos Ali Shaikh, Harekrishna Das, and Nijamuddin Ali, *"Study of LG-Holling type III predator-prey model with disease in predator"* (`arXiv:1706.09144v1`, submitted 2017-06-28), together with the corresponding Lean 4 counterexamples, disproofs, and sharp repairs in `Papers/arxiv-1706.09144/`.

---

### 1. Section 3.1 (L167–168): Integrating-Factor Exponents and Global Existence Argument

- **Source statement**: In the proof of the Existence theorem (`AASK_HKD_NA.tex`, L167–168), the solution coordinates are written as
  $$x(t) = x(0) e^{\int_0^t f_1(x,y,z)\,ds}, \quad y(t) = y(0) e^{\int_0^t f_2(x,y,z)\,ds}, \quad z(t) = z(0) e^{\int_0^t f_3(x,y,z)\,ds},$$
  and continuity of $f_1, f_2, f_3$ is invoked to deduce local Lipschitz regularity and global existence on $(0, +\infty)$ before establishing a priori bounds.
- **Discrepancy**: Integrating $\dot{x} = f_1(x,y,z)$ divides by $x$ (and similarly by $y$ and $z$), so the integrands in the exponents are the per-capita growth rates $f_1/x$, $f_2/y$, and $f_3/z$ rather than $f_1, f_2, f_3$. Moreover, continuity alone does not imply local Lipschitz continuity, and global existence on $[0, +\infty)$ requires the compact a priori trapping bounds proved in Section 3.2.
- **Formalization & repair (`Papers/arxiv_1706_09144/Model.lean`, `ExistenceBoundedness.lean`)**:
  - Real-analytic ($C^\omega$) and local Lipschitz regularity on `domainStrip` are proved directly in `LeslieGowerParams.contDiffOn_vectorField` and `LeslieGowerParams.locallyLipschitzOn_vectorField`.
  - Exact per-capita integrating-factor formulas are proved in `LeslieGowerParams.isLocalForwardODESol_coord_zero_eq`, `isLocalForwardODESol_coord_one_eq`, and `isLocalForwardODESol_coord_two_eq`.
  - Global forward existence and uniqueness on $[0, +\infty)$ (`LeslieGowerParams.existsUnique_globalForwardODESol_domainStrip` and `LeslieGowerParams.globalSol`) are established by combining forward invariance of `nonnegOrthant` with the compact a priori trapping region `LeslieGowerParams.trappingBox`.

---

### 2. Section 3.2 (L187–192): Differential Inequality and Trapping Region Notation

- **Source statement**: In the proof of the Boundedness theorem (`AASK_HKD_NA.tex`, L187–192), the negative competition term $-\frac{(c_2 y + c_3 z)(y + z)}{x + k_2}$ is dropped before bounding $(a_2 + \mu) y + (a_3 + \mu) z$, line 191 writes $e^{-ut}$ in place of $e^{-\mu t}$, and line 192 writes the absorbing set as $\gamma = \{(x,y,z) \in \mathbb{R}_+^3 : \omega = \frac{l}{\mu} + \varepsilon\}$.
- **Discrepancy**: Dropping the predator competition term leaves $(a_2 + \mu) y + (a_3 + \mu) z$ unbounded until an upper bound on $x$ is combined with quadratic competition in $y + z$ via $\frac{1}{x + k_2} \ge \frac{1}{X_{\max} + k_2}$. In addition, the absorbing region is defined by the inequality $\omega \le \frac{l}{\mu} + \varepsilon$ rather than the level surface $\omega = \frac{l}{\mu} + \varepsilon$.
- **Formalization & repair (`Papers/arxiv_1706_09144/ExistenceBoundedness.lean`)**:
  - Uniform ultimate boundedness into the compact absorbing region `LeslieGowerParams.absorbingBall ε` (`s 0 + s 1 + s 2 ≤ P.ultimateBound + ε`) is proved unconditionally for all positive parameters in `LeslieGowerParams.eventually_mem_absorbingBall` via a two-stage logistic differential comparison (`eventually_prey_le` followed by `eventually_predatorSum_le`).

---

### 3. Section 5 (L342): Coexistence Equilibrium Jacobian Entry $m_{11}$

- **Source statement**: At the interior coexistence equilibrium $E_*(x_*, y_*, z_*)$ (`AASK_HKD_NA.tex`, L342), the $(1,1)$ Jacobian entry is printed as
  $$m_{11} = a_1 - 2 b_1 x_* + \frac{2 c_1 x_*^3 y_*}{(x_*^2 + k_1)^2} + \frac{2 p c_1 x_*^3 z_*}{(x_*^2 + k_1)^2}.$$
- **Discrepancy**: Substituting the equilibrium balance $a_1 = b_1 x_* + \frac{c_1 x_* y_*}{x_*^2 + k_1} + \frac{p c_1 x_* z_*}{x_*^2 + k_1}$ into the general $(1,1)$ Jacobian entry from Section 2 (L130) yields
  $$J(E_*)_{11} = -b_1 x_* - \frac{c_1 x_* y_*}{x_*^2 + k_1} - \frac{p c_1 x_* z_*}{x_*^2 + k_1} + \frac{2 c_1 x_*^3 y_*}{(x_*^2 + k_1)^2} + \frac{2 p c_1 x_*^3 z_*}{(x_*^2 + k_1)^2},$$
  so the printed expression exceeds the true Jacobian entry $J(E_*)_{11}$ by $\frac{2 c_1 x_* y_*}{x_*^2 + k_1} + \frac{2 p c_1 x_* z_*}{x_*^2 + k_1}$.
- **Formalization & counterexample (`Papers/arxiv_1706_09144/InteriorLocalStability.lean`)**:
  - The exact simplified coexistence Jacobian is formalized in `LeslieGowerParams.eqCoexistJacobian` and verified equal to `P.jacobian (P.eqCoexist x_)` in `LeslieGowerParams.jacobian_eqCoexist`.
  - The exact algebraic difference is proved in `LeslieGowerParams.paperEqCoexistM11_sub_jacobian`, and a concrete counterexample on `paramGlobalWeighted` at $E_* = (1, 1, 1)$ is verified in `paramGlobalWeighted_paperEqCoexistM11_ne`.

---

### 4. Section 5.1 (L351–354): Omission of Routh–Hurwitz Determinant Positivity $A_3 > 0$ at $E_*$

- **Source statement**: Section 5.1 (`\subsection{Local Stability}`, `AASK_HKD_NA.tex`, L345–354) states that the coexistence equilibrium $E_*$ is locally asymptotically stable if `(i)` $m_{11} < 0$, `(ii)` $m_{32} > 0$, and `(iii)` at least one of $m_{11} m_{31} + m_{33} m_{31} + m_{21} m_{32} < 0$, $m_{11} m_{12} + m_{22} m_{12} + m_{13} m_{32} > 0$, or $m_{22} m_{23} + m_{33} m_{23} + m_{13} m_{21} > 0$ holds. In Section 5.1 (L346–354), Routh–Hurwitz requires $A_1 > 0$, $A_3 > 0$, and $A_1 A_2 - A_3 > 0$, and conditions `(i)`–`(iii)` are derived from $A_1 > 0$ and the nine-term expansion of $A_1 A_2 - A_3 > 0$, while $A_3 = -\det J(E_*) > 0$ is not enforced by `(i)`–`(iii)`.
- **Discrepancy**: At any coexistence equilibrium $E_*(x_*, y_*, z_*) \in \mathbb{R}_{>0}^3$, substituting the predator equilibrium formulas for $y_*$ and $z_*$ yields the exact identity (`LeslieGowerParams.rhA₃_eqCoexistJacobian_eq`)
  $$A_3 = -\det J(E_*) = \frac{y_* z_* \theta}{x_* + k_2} \left( -m_{11} q - \frac{(a_2 - a_3) c_1 x_*^2 (c_3 - p c_2)}{(x_*^2 + k_1) q} \right), \qquad q = \theta (x_* + k_2) + c_2 - c_3.$$
  Whenever $a_2 > a_3$ and $p < c_3 / c_2$ (which are compatible with `IsBiological`), the second term is negative and can dominate $-m_{11} q > 0$ even when `(i)`, `(ii)`, and all three inequalities in `(iii)` hold strictly, producing $A_3 < 0$, a positive real Jacobian eigenvalue, and nonlinear Lyapunov instability of $E_*$.
- **Formalization, counterexample & repairs (`Papers/arxiv_1706_09144/Model.lean`, `InteriorLocalStability.lean`, `ParameterStability.lean`)**:
  - **Premise-satisfying biological counterexample**: `paramCounterexampleSection5` ($a_1 = 898/100$, $a_2 = 29/3$, $a_3 = 4/3$, $b_1 = 169/100$, $c_1 = 10$, $c_2 = 1$, $c_3 = 2$, $\theta = 2$, $k_1 = 1$, $k_2 = 1$, $p = 1/10$) satisfies `IsBiological` (`a₃ < a₂` and `0 < p < 1`) and admits the exact interior coexistence equilibrium $E_* = (2, 1, 4) \in \mathbb{R}_{>0}^3$. Theorem `paramCounterexampleSection5_witness` proves that at $E_* = (2, 1, 4)$:
    - `(i)` $m_{11} = -1/50 < 0$, `(ii)` $m_{32} = 16/3 > 0$, and `(iii)` holds strictly (the first signed combination evaluates to $-404/45 < 0$, the third evaluates to $59/9 > 0$, $A_1 = 151/50 > 0$, and $A_1 A_2 - A_3 = 2967677/22500 > 0$),
    - yet $A_3 = -3028/45 < 0$, so `E_*` is **not** Lyapunov stable (`¬ ODE.IsLyapunovStable`).
    The universal implication from `(i)`–`(iii)` on `IsBiological` parameters to $A_3 > 0$ (respectively, to `ODE.IsLocallyAsymptoticallyStable`) is formally refuted in `not_forall_section5_conds_imply_rhA₃_pos` and `not_forall_section5_conds_imply_locallyAsymptoticallyStable`.
  - **Sharp repaired theorem & structural corollary**: `LeslieGowerParams.isLocallyAsymptoticallyStable_eqCoexist_of_section5` proves `ODE.IsLocallyAsymptoticallyStable` from `(i)`–`(iii)` together with $A_3 > 0$, and `LeslieGowerParams.isLocallyAsymptoticallyStable_eqCoexist_of_section5_and_c₃_le_p_c₂` shows that `(i)`–`(iii)` automatically imply $A_3 > 0$ whenever $c_3 \le p c_2$. Non-vacuity is witnessed both on the explicit rational parameter set `paramSection5Witness` at $E_* = (2, 1, 4)$ with $p = 9/10$ and $A_3 = 3616/45 > 0$ (`isLocallyAsymptoticallyStable_paramSection5Witness`) and on Table 2's `paramS1` (`isLocallyAsymptoticallyStable_eqCoexist_paramS1`).

---

### 5. Section 5.2 (L358–410): Singularity of the Unweighted Volterra–Goh Quadratic Form

- **Source statement**: In the Global Stability theorem and proof (`AASK_HKD_NA.tex`, L358–410), line 388 prints $-\theta z_*$ in place of $-\theta y_*$ inside $\frac{dL_3}{dt}$, and global asymptotic stability of $E_*$ is deduced from strict positivity of the three leading principal minors $P_1 \equiv A > 0$, $P_2 \equiv A B - H^2 > 0$, and $P_3 \equiv \det Q > 0$ of the symmetric matrix
  $$Q = \begin{pmatrix} A & H & G \\ H & B & F \\ G & F & C \end{pmatrix}, \qquad B = \frac{c_2}{x + k_2}, \quad C = \frac{c_3}{x + k_2}, \quad F = \frac{c_2 + c_3}{2(x + k_2)}.$$
- **Discrepancy**: Because $B - 2 F + C = \frac{c_2 - (c_2 + c_3) + c_3}{x + k_2} = 0$ identically, the vector $v = (0, 1, -1)^\top \neq 0$ satisfies $v^\top Q v = 0$ for every parameter tuple and every state $x$. Hence $Q$ is never positive definite, and $P_1 > 0 \wedge P_2 > 0 \wedge P_3 > 0$ is unsatisfiable for all parameters and states.
- **Formalization, counterexamples & repairs (`Papers/arxiv_1706_09144/VolterraLyapunov.lean`, `InteriorGlobalStability.lean`)**:
  - **Null vector and unconditional disproof**: `LeslieGowerParams.paperQuadraticMatrix_nullVec` proves `![0, 1, -1] ⬝ᵥ (P.paperQuadraticMatrix x_ y_ z_ x *ᵥ ![0, 1, -1]) = 0`, and `LeslieGowerParams.not_paperGlobalStabilityMinors` proves $\neg (P_1 > 0 \wedge P_2 > 0 \wedge P_3 > 0)$ for all `P` and `x_, y_, z_, x : ℝ`, with concrete witnesses `paramGlobalLaSalle_paperMinors_witness` ($P_3 = 0$) and `paramGlobalWeighted_paperMinors_witness` ($P_3 < 0$).
  - **Repair 1 (Weighted Volterra–Goh Lyapunov functional, $w_1 \neq w_2$)**: `LeslieGowerParams.isGloballyAsymptoticallyStableIn_of_weightedLyapunov` establishes global asymptotic stability of $E_*$ in `posOrthant` whenever positive weights $w = (w_0, w_1, w_2)$ yield uniform positive lower bounds on the three leading principal minors of `P.weightedLyapunovMatrix w x_ y_ z_ x` across $[0, X_{\max}]$, witnessed on `paramGlobalWeighted` with $w = (1, 1, 2)$ (`isGloballyAsymptoticallyStableIn_paramGlobalWeighted`).
  - **Repair 2 (LaSalle invariance for equal predator competition, $c_2 = c_3$, $p = 1$, $w_1 = w_2$)**: `LeslieGowerParams.isGloballyAsymptoticallyStableIn_of_equalCompetition_lasalle` proves global asymptotic stability of $E_*$ in `posOrthant` via LaSalle's invariance principle when $c_2 = c_3$ and $p = 1$ (where the zero-dissipation locus $\{y + z = y_* + z_*\}$ contains no nontrivial complete trajectories other than $E_*$), witnessed on `paramGlobalLaSalle` (`isGloballyAsymptoticallyStableIn_paramGlobalLaSalle`).

---

### 6. Section 6 (L422–467): Inconsistent Hypotheses and Boundary-to-Interior Persistence Proof

- **Source statement**: The Persistence proposition (`AASK_HKD_NA.tex`, L422–429) states that system `(2.1)` is persistent if:
  1. $\frac{a_2 c_3}{a_3} > c_2 + k_2 \theta$,
  2. $a_3 c_2 > a_2 c_3$,
  3. $a_3 c_2 > a_2 c_3$ and $a_1 > b_1 x_5 + \frac{a_2 c_1 x_5 (k_2 + x_5)}{c_2 (k_1 + x_5^2)}$,
  4. $\frac{a_2 c_3}{a_3} > c_2 + (k_2 + x_6)\theta$ and $a_1 c_3 (k_1 + x_6^2) > x_6 \bigl(a_3 c_1 p (k_2 + x_6) + b_1 c_3 (k_1 + x_6^2)\bigr)$.
- **Discrepancy**:
  - Condition 1 implies $a_2 c_3 > a_3 c_2 + a_3 k_2 \theta > a_3 c_2$ for positive parameters, which directly contradicts Condition 2 ($a_3 c_2 > a_2 c_3$). In the proof at L443, the positive term $+a_2 k_2 \theta$ needed at $E_2$ ($\Pi(E_2) = a_1 \gamma_1 + \frac{a_3 c_2 - a_2 c_3 + a_2 k_2 \theta}{c_2}\gamma_3$) was omitted when transcribing Condition 2 into the proposition statement.
  - At any positive-prey equilibrium $E_5(x_5, y_5, 0)$ with $y_5 = \frac{a_2(x_5 + k_2)}{c_2}$, the prey equilibrium equation $f_1(x_5, y_5, 0) = 0$ gives $a_1 = b_1 x_5 + \frac{a_2 c_1 x_5 (k_2 + x_5)}{c_2 (k_1 + x_5^2)}$ identically, so the strict inequality $a_1 > \dots$ in Condition 3 is false; similarly, at $E_6(x_6, 0, z_6)$ with $z_6 = \frac{a_3(x_6 + k_2)}{c_3}$, $f_1(x_6, 0, z_6) = 0$ gives equality in the second inequality of Condition 4, so the strict inequality is false.
- **Formalization, disproofs & full uniform persistence repairs (`Papers/arxiv_1706_09144/Persistence.lean`, `AverageLyapunovPersistence.lean`)**:
  - **Disproofs**: `LeslieGowerParams.not_paperPersistenceCond_one_and_two`, `not_paperPersistenceCond_three_at_eqFive`, `not_paperPersistenceCond_four_at_eqSix`, and `not_paperPersistenceCond` prove that the printed conjunction `paperPersistenceCond` is unsatisfiable for all positive parameters.
  - **Repair A (Average-Lyapunov uniform persistence from boundary transversality)**: `LeslieGowerParams.avgLyapunovRate_pos_boundary` (`Persistence.lean`) proves $\Pi(E_i) > 0$ at all seven boundary equilibria $E_0$–$E_6$ under the exact invasion inequalities $a_2 c_3 > a_3(c_2 + k_2 \theta)$, $a_3 c_2 + a_2 k_2 \theta > a_2 c_3$, $a_3 c_2 + a_2(k_2 + x_5)\theta > a_2 c_3$, and $a_2 c_3 > a_3(c_2 + (k_2 + x_6)\theta)$. Module `AverageLyapunovPersistence.lean` completes the entire Section 6 average-Lyapunov argument to uniform persistence (`P.IsPersistent hP` and `Dynamics.Semigroup.IsUniformlyPersistentOn`, equivalent via `isPersistent_iff_isUniformlyPersistentOn`): it proves joint semiflow continuity (`continuousOn_semiflowMap`), Hutson's average-Lyapunov integral theorem (`isPersistent_of_avgLyapunov_integral_pos`), and boundary-to-interior uniform persistence (`isPersistent_of_avgLyapunov_boundary`, `isPersistent_of_avgLyapunov_eqSix_tendsto`, and `isPersistent_of_avgLyapunov_unconditional`). In particular, Table 2's parameter set `paramS1` is formally proved uniformly persistent in `isPersistent_paramS1` and `isUniformlyPersistentOn_paramS1`.
  - **Repair B (Explicit differential-comparison uniform persistence)**: `LeslieGowerParams.isPersistent_of_explicit_bounds` (`Persistence.lean`) proves uniform persistence via explicit logistic differential comparison whenever each species has a strictly positive invasion growth rate against the asymptotic upper bounds of the other two species, witnessed on `paramPersistent` (`isPersistent_paramPersistent`).

---

### 7. Section 7 (L540–541, 604, 669, 723): Planar `(x, y)` Stability vs 3D Transverse Instability at $E_5^I$ for $S_2$ and $S_3$

- **Source statement**: In Section 7, Figure 3 (`AASK_HKD_NA.tex`, L539–542, parameter set $S_3$) simulates trajectories starting at $x_0 = 40, y_0 = 40, z_0 = 0$ and states that $E_5^I(0.3585095936, 411.2346427, 0)$ (Table 5, L723) is locally asymptotically stable because $\theta y_5 + a_3 = 10.4237 < 12.6285 = \frac{c_3 y_5}{x_5 + k_2}$, while Table 5 (L723) lists $E_5^I$ as locally asymptotically stable. Likewise, Figure 8 (L604, parameter set $S_2$) simulates trajectories starting at $x_0 = 100, y_0 = 200, z_0 = 0$ and Table 4 (L669) lists $E_5^I(3.751381115, 45.81484682, 0)$ as locally asymptotically stable.
- **Discrepancy**: At any disease-free equilibrium $E_5(x_5, y_5, 0)$ with $y_5 = \frac{a_2(x_5 + k_2)}{c_2}$, the ratio $\frac{c_3 y_5}{x_5 + k_2}$ simplifies identically to $\frac{a_2 c_3}{c_2}$. For $S_3$ ($a_2 = 7.8$, $a_3 = 1.5$, $c_1 = 1.7$, $c_2 = 1.05$, $c_3 = 1.0$, $k_2 = 55$, $\theta = 0.0217$), the figure `12.6285` in the caption of Figure 3 arises from evaluating $\frac{c_1 y_5}{x_5 + k_2} = \frac{1.7 \times 7.8}{1.05} \approx 12.62857$ with $c_1$ in place of $c_3$; the true value is $\frac{c_3 y_5}{x_5 + k_2} = \frac{a_2 c_3}{c_2} = \frac{52}{7} \approx 7.42857 < 10.4238 \approx \theta y_5 + a_3$, so the transverse infected-predator eigenvalue is $m_{33} \approx +2.995 > 0$. Similarly, for $S_2$ ($a_2 = 3.8$, $a_3 = 0.005$, $c_2 = 1.97$, $c_3 = 0.005$, $k_2 = 20$, $\theta = 0.0937$, $x_5 \approx 3.7514$, $y_5 \approx 45.8148$), $\frac{c_3 y_5}{x_5 + k_2} = \frac{a_2 c_3}{c_2} = \frac{19}{1970} \approx 0.009645 < 4.2979 \approx \theta y_5 + a_3$, so $m_{33} \approx +4.288 > 0$. Because both Figure 3 and Figure 8 initialize on the invariant disease-free plane $z_0 = 0$, trajectories converge in that plane (where the $2 \times 2$ $(x, y)$ block is Hurwitz stable with $m_{11} < 0$ and $m_{22} = -a_2 < 0$), whereas in the full 3D system $E_5^I$ is Lyapunov unstable for both $S_2$ and $S_3$.
- **Formalization (`Papers/arxiv_1706_09144/ParameterStability.lean`)**:
  - Theorems `eqFive_planar_stable_and_not_isLyapunovStable_paramS2` and `eqFive_planar_stable_and_not_isLyapunovStable_paramS3` prove both planar $(x, y)$ stability ($m_{11} < 0$, with $m_{22} = -a_2 < 0$) and full 3D transverse instability ($m_{33} > 0$ and $\neg \text{ODE.IsLyapunovStable}$) for $E_5^I$ under `paramS2` and `paramS3`.
  - All remaining stability and instability classifications across Tables 3–6 (`not_isLyapunovStable_eqFive_paramS1`, `not_isLyapunovStable_eqSix_paramS1`, `isLocallyAsymptoticallyStable_eqCoexist_paramS1`, `isLocallyAsymptoticallyStable_eqSix_paramS2`, `stability_eqSix_paramS3`, `stability_eqCoexist_paramS3`, `not_isLyapunovStable_eqFive_paramS4`, `not_isLyapunovStable_eqSix_paramS4`, and `stability_eqCoexist_paramS4`) match the source tables and are proved as nonlinear ODE stability/instability theorems.

## Source & Attribution

- **Title**: *Study of LG-Holling type III predator-prey model with disease in predator*
- **Author(s)**: Absos Ali Shaikh, Harekrishna Das, Nijamuddin Ali
- **Copyright**: Copyright © 2017 Absos Ali Shaikh, Harekrishna Das, Nijamuddin Ali (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1706.09144 (`arXiv:1706.09144`, v1, 2017-06-28); arXiv `math.DS`
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: This Lean 4 formalization and `README.md` (licensed under Apache-2.0) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Coverage

- All declarations for this paper live inside `namespace Papers.arxiv_1706_09144`.
- Section 7 numerical trajectory figures (Figures 1–8, whose `.eps` graphics are omitted from the arXiv source archive) are not formalized as numerical trajectory plots; however, all four Table 2 parameter sets ($S_1$–$S_4$), all exact equilibrium root counts, isolating intervals, and orthant feasibility classifications of Tables 3–6, concrete uniform persistence of $S_1$, and nonlinear local asymptotic stability / Lyapunov instability for all 17 feasible $E_5$, $E_6$, and $E_*$ equilibria across Tables 3–6 are formally verified in `Model`, `ParameterCases`, `AverageLyapunovPersistence`, and `ParameterStability`.

## Module Overview

| Module | Source Section | Mathematical Content |
| :--- | :--- | :--- |
| `Papers.arxiv_1706_09144.Model` | Section 2, Table 1, Table 2 | Three-species Leslie–Gower Holling type-III ODE `(2.1a)-(2.1c)` on `Fin 3 → ℝ`, parameter predicates (`IsPositive`, `IsBiological`), `3 × 3` Jacobian matrix, $C^\omega$ smoothness and local Lipschitzness on `domainStrip`, parameter sets `paramS1`–`paramS4`, and Section 5 / Section 6 witness parameters. |
| `Papers.arxiv_1706_09144.ExistenceBoundedness` | Sections 3.1–3.2 | Per-capita integrating-factor identities, forward invariance of `nonnegOrthant` and `posOrthant`, compact a priori trapping boxes, global forward existence and uniqueness on $[0, \infty)$, and uniform ultimate boundedness into `absorbingBall`. |
| `Papers.arxiv_1706_09144.Equilibria` | Section 3.3, Section 4.4, Section 8 | All eight equilibrium families $E_0$–$E_6$ and $E_*$, equilibrium polynomials $P(x), Q(x), R(x)$, exhaustive classification of all zeros in `nonnegOrthant`, positivity conditions for $E_3$, and positive-root existence via the intermediate value theorem. |
| `Papers.arxiv_1706_09144.ParameterCases` | Section 3.3, Tables 3–6 | General Case-1 and Case-2 real-root classification theorems for factored quartic $P(x)$ and cubics $Q(x), R(x)$, together with exact root counts, isolating intervals, and feasibility classifications for $S_1$–$S_4$. |
| `Papers.arxiv_1706_09144.BoundaryStability` | Sections 4.1–4.7 | Exact Jacobians, characteristic polynomial factorizations, positive eigenvalues, nonlinear Lyapunov instability ($E_0$–$E_4$), positive-orthant escape, and local exponential asymptotic stability and instability converses for $E_5$ and $E_6$. |
| `Papers.arxiv_1706_09144.VolterraLyapunov` | Section 5.2 | Volterra–Goh Lyapunov barrier functional $L(x,y,z)$, exact orbital derivative identity $\dot{L} = -V^\top Q V$, exact null vector $(0, 1, -1)^\top$ showing $B - 2F + C = 0$, and unconditional impossibility of $P_1, P_2, P_3 > 0$. |
| `Papers.arxiv_1706_09144.InteriorLocalStability` | Sections 5, 5.1 | Simplified coexistence Jacobian at $E_*$, exact characterization of the printed $(1,1)$ entry discrepancy, Routh–Hurwitz invariants $A_1, A_2, A_3$, exact factored $A_3$ identity, biological counterexample refuting sufficiency of `(i)`–`(iii)` without $A_3 > 0$, repaired local stability theorems with witnesses, and spectral instability converses. |
| `Papers.arxiv_1706_09144.InteriorGlobalStability` | Section 5.2 | Repaired global asymptotic stability theorems for $E_*$ in `posOrthant` via weighted Volterra–Goh Lyapunov functions ($w_1 \neq w_2$) and LaSalle's invariance principle ($c_2 = c_3$, $p = 1$), with concrete rational parameter witnesses. |
| `Papers.arxiv_1706_09144.Persistence` | Section 6 | Compact-set persistence (`IsPersistent`), bridge to semigroup uniform persistence, average Lyapunov function $V(x,y,z) = x^{\gamma_1} y^{\gamma_2} z^{\gamma_3}$, boundary-equilibrium rates $\Pi$, impossibility of the printed persistence inequalities, and explicit-bounds persistence. |
| `Papers.arxiv_1706_09144.AverageLyapunovPersistence` | Section 6, Table 2 | Joint semiflow continuity, equivalence `isPersistent_iff_isUniformlyPersistentOn`, Hutson's average-Lyapunov integral theorem, boundary-to-interior uniform persistence completing Repair A (`isPersistent_of_avgLyapunov_boundary`, `isPersistent_of_avgLyapunov_unconditional`), and formal uniform persistence of `paramS1`. |
| `Papers.arxiv_1706_09144.ParameterStability` | Section 7, Tables 3–6, Figures 1–8 | Concrete nonlinear local asymptotic stability and Lyapunov instability proofs for all 17 feasible $E_5$, $E_6$, and $E_*$ roots of `paramS1`–`paramS4` across Tables 3–6, including planar $(x, y)$ stability vs 3D transverse instability of $E_5^I$ for $S_2$ and $S_3$. |

General finite-dimensional nonlinear spectral instability (Lyapunov's first instability theorem via shifted exponential dichotomies and Chetaev functionals) is established in `PaperLib.Analysis.ODE.SpectralInstability`.

## Summary of Statement Discrepancies

Seven mathematical discrepancies identified during formalization of `arXiv:1706.09144` are documented with counterexamples and sharp repairs in [Formalization Notes](#formalization-notes):

1. **Section 3.1 (Existence proof, L167–168)**: Integrating-factor exponents omit division by $x, y, z$, and global existence on $(0, +\infty)$ is deduced from continuity prior to a priori bounds; formalized with exact per-capita rates and compact trapping boxes (`ExistenceBoundedness.lean`).
2. **Section 3.2 (Boundedness proof, L187–192)**: Negative competition terms are dropped prior to bounding $x$, $e^{-\mu t}$ is misprinted as $e^{-ut}$, and $\omega \le l/\mu + \varepsilon$ is printed as an equality; proved via a two-stage logistic differential comparison (`ExistenceBoundedness.lean`).
3. **Section 5 (Coexistence Jacobian entry $m_{11}$, L342)**: The printed $(1,1)$ entry omits $-\frac{2 c_1 x_* y_*}{x_*^2 + k_1} - \frac{2 p c_1 x_* z_*}{x_*^2 + k_1}$; both the true Jacobian and the exact discrepancy are formalized (`InteriorLocalStability.lean`).
4. **Section 5.1 (Local stability criterion at $E_*$, L351–354)**: Conditions `(i)`–`(iii)` ensure $A_1 > 0$ and $A_1 A_2 - A_3 > 0$ but omit $A_3 = -\det J(E_*) > 0$; refuted on `IsBiological` parameters via `paramCounterexampleSection5` at $E_* = (2, 1, 4)$ ($A_3 = -3028/45 < 0$, Lyapunov unstable) and paired with the sharp $A_3 > 0$ theorem, $c_3 \le p c_2$ sufficiency criterion, and rational witnesses (`InteriorLocalStability.lean`).
5. **Section 5.2 (Global stability theorem, L358–410)**: Line 388 misprints $-\theta z_*$ for $-\theta y_*$, and the unweighted quadratic-form matrix $Q$ satisfies $(0, 1, -1) Q (0, 1, -1)^\top = B - 2F + C = 0$ identically, making $P_1, P_2, P_3 > 0$ unsatisfiable; repaired via weighted Volterra–Goh Lyapunov functions and LaSalle invariance (`VolterraLyapunov.lean`, `InteriorGlobalStability.lean`).
6. **Section 6 (Persistence proposition, L422–467)**: Conditions 1 and 2 are mutually contradictory for positive parameters, and the prey-balance inequalities in Conditions 3 and 4 vanish identically at $E_5$ and $E_6$; repaired both to average-Lyapunov uniform persistence (`IsPersistent` / `IsUniformlyPersistentOn`, witnessed on `paramS1`) and via explicit logistic differential comparison (`Persistence.lean`, `AverageLyapunovPersistence.lean`).
7. **Section 7 (Figure 3 / Figure 8 and Tables 4–5 at $E_5^I$, L540–541, 604, 669, 723)**: Figure 3 evaluates $\frac{c_3 y_5}{x_5 + k_2}$ using $c_1 = 1.7$ instead of $c_3 = 1.0$, and both Figure 3 ($S_3$) and Figure 8 ($S_2$) initialize on the invariant plane $z_0 = 0$; while $E_5^I$ is Hurwitz stable in the 2D $(x, y)$ plane ($m_{11} < 0$), it has $m_{33} > 0$ and is Lyapunov unstable in 3D (`ParameterStability.lean`).
