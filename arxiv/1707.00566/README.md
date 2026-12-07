# An Active Sequential Xampling Detector for Spectrum Sensing

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *An Active Sequential Xampling Detector for Spectrum Sensing* by Lorenzo Ferrari and Anna Scaglione (`arXiv:1707.00566v2`, 2017-12-14), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The following discrepancies and regime clarifications were identified while formalizing compiled statements and proofs in `Active_Sequential_Sampling_DOUBLE.tex` (`arXiv:1707.00566v2`). For each discrepancy, a compiling Lean 4 counterexample on valid parameters satisfying all standing paper assumptions is included alongside the repaired formalization.

### 1. Sign in the expanded multiband signal formula (Eq. (9), Section 2, line 439)

- **Source statement**: Eq. (9) (line 439) writes
  $$x(t) = \sum_{k=1}^{K} \sum_{i=1}^{N} s_i x_i[k] e^{+j 2\pi R_s (i-1) t} \mathrm{sinc}(\pi (R_s t - k + 1)),$$
  whereas Eq. (2) (line 388, expanding Eq. (1)) writes $e^{-j 2\pi R_s (i-1) t}$ and Eq. (4) (line 417) multiplies by $g_k(t) = \sum_i a_{ki} e^{+j 2\pi R_s (i-1) t}$.
- **Note**: With $+j$ in Eq. (9), multiplying by the $i = 2$ (shift index $i - 1 = 1$) mixing tone $e^{+j 2\pi R_s t}$ at sample $k = 1$ (shift index $k - 1 = 0$) shifts the sub-band to frequency $+2 R_s$ instead of baseband $0$, so the LPF orthogonal projection evaluates to $0$ rather than $x_2[1]$.
- **Counterexample**: `erratum_eq439_expanded_sign` (`Papers/arxiv_1707_00566/SimulationWitnesses.lean`).
- **Amended form**: Use $e^{-j 2\pi R_s (i-1) t}$ as in Eq. (2), formalized in `multibandSignal` and `integral_multiband_mul_mixing_mul_lpf_eq` (`Papers/arxiv_1707_00566/SignalModel.lean`).

### 2. Omitted state factor $s_i$ in variance parameter (Eq. (14), Section 2, line 457)

- **Source statement**: Eq. (14) (line 457) writes $\theta[k] = \theta(\mathbf{b}_k, \mathbf{s}) \triangleq \mathbf{b}_k^T (\boldsymbol{\varphi} + \mathbf{n})$.
- **Note**: Line 447 gives $Y_{ki} \sim \mathcal{CN}(0, s_i \varphi_i + n_i)$ and Eq. (30) (line 722) gives $\theta_0[k] = \mathbf{b}_k^T \mathbf{n}$ when $s_i = 0$ on $\mathcal{A}_k$. Without $s_i$, $\theta(\mathbf{b}_k, \mathbf{s})$ fails to depend on $\mathbf{s}$ and overstates the variance whenever any sensed empty band has $\varphi_i > 0$.
- **Counterexample**: `erratum_eq457_theta_def_missing_state` (`Papers/arxiv_1707_00566/SimulationWitnesses.lean`).
- **Amended form**: $\theta(\mathbf{b}, \mathbf{s}) = \sum_i b_i (s_i \varphi_i + n_i)$, formalized as `thetaParam` (`Papers/arxiv_1707_00566/SignalModel.lean`).

### 3. Omitted absolute value in Assumption 1 for spectrum sensing (Assumption 1, Section 4.1, line 630)

- **Source statement**: Under the standing convention $r_i > 0$ and $\rho_i < 0$ (line 516), Assumption 1 (line 630) writes $\omega_i < \frac{\rho_i}{\rho_i + r_i}$ for the SS case (beside $\omega_i > \frac{r_i}{|\rho_i| + r_i}$ for the R case).
- **Note**: For $\rho_i < 0$, the literal quotient $\frac{\rho_i}{\rho_i + r_i}$ is negative whenever $|\rho_i| < r_i$ (e.g. $-1$ at $(r, \rho) = (2, -1)$, rejecting valid priors such as $\omega = 1/4$ whose unsensed utility is negative) and exceeds $1$ whenever $|\rho_i| > r_i$ (e.g. $2$ at $(r, \rho) = (1, -2)$, admitting $\omega = 3/4$ whose unsensed utility $1/4$ is positive).
- **Counterexample**: `erratum_eq630_literal_sign` (`Papers/arxiv_1707_00566/UtilityFramework.lean`).
- **Amended form**: $\omega_i < \frac{|\rho_i|}{|\rho_i| + r_i} = \frac{-\rho_i}{-\rho_i + r_i}$, formalized in `ss_unsensed_utility_lt` (`Papers/arxiv_1707_00566/UtilityFramework.lean`).

### 4. Direct-inspection false-alarm formula in radar mode (Eq. (21), Section 4.1, line 637)

- **Source statement**: Eq. (21) (line 637) defines $\alpha_i^{DI} = \min\left\{\left(\frac{|\rho_i|(1-\omega_i)}{r_i \omega_i (1 + \varphi_{\min}/n_i)}\right)^{\frac{1+\varphi_{\min}/n_i}{\varphi_{\min}/n_i}}, 1\right\}$ without separating the SS and R definitions of $\gamma_i$ from Eq. (20) (line 623).
- **Note**: Because Eq. (20) uses $\gamma_i = \frac{|\rho_i|\omega_i}{r_i(1-\omega_i)}$ in radar mode, the expression in Eq. (21) equals `alphaDI` only in spectrum sensing mode and disagrees with the GLRT false-alarm probability in radar mode (e.g. $9/784 \neq 9/49$ at $(\omega, r, \rho, \varphi, n) = (7/10, 2, -1, 1, 1)$). See also Note 11 for the GLRT threshold validity bound $\gamma_i \le \tau^{-1} e^{\tau - 1}$ in radar mode.
- **Counterexample**: `erratum_eq637_radar_mismatch` (`Papers/arxiv_1707_00566/UtilityFramework.lean`).
- **Amended form**: `alphaDI (thresholdGamma mode ω r ρ) (1 + φmin / n)` (`alphaDI_eq_expMeasure_glrt` in `Papers/arxiv_1707_00566/UtilityFramework.lean`).

### 5. Omitted clamping and absolute value in $\beta_{i,\max}^{DI}$ (Eq. (23), Section 4.1, line 642)

- **Source statement**: Eq. (23) (line 642) writes $\beta_{i,\max}^{DI} = 1 - \left(\frac{\rho_i(1-\omega_i)}{r_i \omega_i (1 + \varphi_{\min}/n_i)}\right)^{n_i/\varphi_{\min}}$.
- **Note**: In addition to omitting $|\cdot|$ around $\rho_i < 0$, the expression omits the $[0, 1]$ clamping inherited from $\alpha_i^{DI}$ in Eq. (21) (line 637); when $\gamma_i (1 + \varphi_{\min}/n_i) < 1$ (e.g. $(\omega, r, \rho, \tau) = (1/10, 1, -1, 2)$), the unclamped expression evaluates to $-7/2 < 0$ with $|\rho_i|$ and $11/2 > 1$ with signed $\rho_i$, whereas the actual miss probability is $0$.
- **Counterexample**: `erratum_eq642_unclamped_neg_bound` (`Papers/arxiv_1707_00566/UtilityFramework.lean`).
- **Amended form**: `betaMaxDI γ τ = 1 - (alphaDI γ τ) ^ (1 / τ)` (`betaDI_le_betaMaxDI`, `Papers/arxiv_1707_00566/UtilityFramework.lean`).

### 6. Sign of the missed-detection penalty in $u_i^{DI}$ (Eq. (26), Section 4.1, line 657)

- **Source statement**: Eq. (26) (line 657) writes $u_i^{DI} \triangleq \omega_i r_i (1 - \alpha_i^{DI}) - (1 - \omega_i) \rho_i \beta_{i,\max}^{DI}$.
- **Note**: Under the standing sign convention $\rho_i < 0$ (line 516, matching $+ (1 - \omega_i) \rho_i \beta_i$ in Eq. (16), line 518), subtracting $(1 - \omega_i)\rho_i \beta_{i,\max}^{DI}$ adds a positive term $+(1 - \omega_i)|\rho_i|\beta_{i,\max}^{DI}$ instead of subtracting a penalty, strictly exceeding the true Bayes expected utility whenever $\beta_{i,\max}^{DI} > 0$.
- **Counterexample**: `erratum_eq658_di_penalty_sign` (`Papers/arxiv_1707_00566/SimulationWitnesses.lean`).
- **Amended form**: `ω * r * (1 - α) + (1 - ω) * ρ * β_max` (`unitUtilityDI`, `Papers/arxiv_1707_00566/UtilityFramework.lean`).

### 7. Unclamped group-testing GLRT error probabilities (Eqs. (32)–(33), Section 4.2, lines 737–738)

- **Source statement**: Eqs. (32)–(33) (lines 737–738) write $\upalpha(\mathbf{b}_k, \gamma_k) = \left(\gamma_k \frac{\theta_{\min}}{\theta_0}\right)^{-\frac{\theta_{\min}/\theta_0}{\theta_{\min}/\theta_0 - 1}}$ and $\upbeta(\mathbf{b}_k, \gamma_k) = 1 - \upalpha(\mathbf{b}_k, \gamma_k)^{\theta_0 / \theta_{\min}}$ without clamping at $1$.
- **Note**: Whenever $\gamma_k (\theta_{\min}/\theta_0) < 1$ (compatible with all standing assumptions and the GLRT validity bound $\gamma_k \le \tau^{-1} e^{\tau - 1}$ discussed in Note 11), the unclamped formula for $\upalpha$ exceeds $1$ and the resulting expression for $\upbeta$ becomes negative (e.g. $64 > 1$ and $-15 < 0$).
- **Counterexample**: `erratum_eq737_unclamped` (`Papers/arxiv_1707_00566/GroupTesting.lean`).
- **Amended form**: Clamp $\upalpha$ at $1$ via `alphaDI γ (θ_min / θ_0)` and define $\upbeta$ via `betaDI` / `betaMaxDI` (`alphaDI_groupGLRT_eq`, `betaDI_groupGLRT_eq` in `Papers/arxiv_1707_00566/GroupTesting.lean`).

### 8. Unrestricted ceiling bound on optimal test count (Section 4.2.3, line 893)

- **Source statement**: Following Eq. (45), Section 4.2.3 (line 893) states that the optimal test count $|\mathscr{C}|$ never exceeds $\left\lceil \frac{K - 1}{2} \right\rceil$.
- **Note**: For odd horizons $K$, adding a test of equal positive utility at cardinality $(K - 1)/2$ gives zero marginal return, so a non-minimal optimal collection can reach size $(K + 1)/2 > \lceil (K - 1)/2 \rceil$. At $K = 5$ with three disjoint unit-utility singletons, $|\mathscr{C}^{OPT}| = 3 > 2 = \lceil (5 - 1)/2 \rceil$ attains the maximum utility $6$.
- **Counterexample**: `erratum_eq893_optimal_card_ceil` (`Papers/arxiv_1707_00566/SubmodularMatching.lean`).
- **Amended form**: Every optimal collection with strictly positive utility satisfies $|\mathscr{C}^{OPT}| \le \lfloor (K + 1)/2 \rfloor$ (`gtOptimal_card_le_half_add_one`), and a minimum-cardinality optimal collection satisfies $|\mathscr{C}^{OPT}| \le \lfloor K / 2 \rfloor \le \lceil (K - 1)/2 \rceil$ (`exists_gtOptimal_card_le_half`, `Papers/arxiv_1707_00566/SubmodularMatching.lean`).

### 9. Intermediate inequality in Case A of Appendix C (Eqs. (53)–(54), line 1168) and Fig. 8 diagram bound (line 1072)

- **Source statement**: Appendix C, Eqs. (53)–(54) (lines 1167–1168) infer from
  $$\frac{U_{\mathscr{C}^{OPT}} - u_{\mathcal{C}}}{K - |\mathscr{C}^{OPT}|} \le u_{\mathcal{C}} \le \frac{U_{\mathscr{C}^G}}{K - |\mathscr{C}^G| - 1}$$
  that $U_{\mathscr{C}^{OPT}} \le U_{\mathscr{C}^G} \frac{K - |\mathscr{C}^{OPT}|}{K - |\mathscr{C}^G|}$. Moreover, Fig. 8 (`Figures/factor_approximation_proof_general_new.pdf`, line 1072) prints $|\mathscr{C}^{OPT}| = |\mathscr{C}^G| + (d_{\mathcal{C}_1} - 1) + (d_{\mathcal{C}_2} - 1) \ge |\mathscr{C}^G| \max\{d_{\mathcal{C}_1}, d_{\mathcal{C}_2}\} - 1$.
- **Note**: Eq. (53) (line 1167) gives $U_{\mathscr{C}^{OPT}} \le (K - |\mathscr{C}^{OPT}| + 1) u_{\mathcal{C}} \le \frac{K - |\mathscr{C}^{OPT}| + 1}{K - |\mathscr{C}^G| - 1} U_{\mathscr{C}^G}$, which does not imply $U_{\mathscr{C}^{OPT}} \le \frac{K - |\mathscr{C}^{OPT}|}{K - |\mathscr{C}^G|} U_{\mathscr{C}^G}$ when $|\mathscr{C}^G| < |\mathscr{C}^{OPT}|$ (at $K = 5$, $U_{\mathscr{C}^{OPT}} = 4 > 9/4$). In Fig. 8, the graph's own parameters $|\mathscr{C}^G| = 2, d_{\mathcal{C}_1} = 3, d_{\mathcal{C}_2} = 1, |\mathscr{C}^{OPT}| = 4$ yield $|\mathscr{C}^G| \max\{d_{\mathcal{C}_1}, d_{\mathcal{C}_2}\} - 1 = 5 > 4 = |\mathscr{C}^{OPT}|$, violating the printed $\ge$.
- **Counterexamples**: `erratum_eq1168_appendixC_algebra` (`Papers/arxiv_1707_00566/SubmodularMatching.lean`) and `fig_approxFactor_diagram_counterexample` (`Papers/arxiv_1707_00566/SimulationWitnesses.lean`).
- **Amended form**: Whenever $|\mathscr{C}^G| < |\mathscr{C}^{OPT}| < K$, the Case A conclusion $U^{GT}(\mathscr{C}^{OPT}) \le U^{GT}(\mathscr{C}^G)$ follows directly from $(K - |\mathscr{C}^{OPT}|)(K - |\mathscr{C}^{OPT}| + 1) \le (K - |\mathscr{C}^G| - 1)(K - |\mathscr{C}^G|)$ (`gtGreedy_approximation_factor` in `Papers/arxiv_1707_00566/SubmodularMatching.lean`); in the iterative bound (line 1184), the valid additive inequality is $|\mathscr{C}^{OPT}| \ge |\hat{\mathscr{C}}^G| + d - 1$.

### 10. Diagonal weighting $\mathbf{C} = \mathrm{diag}(\mathbf{y})$ in linearized ML-LASSO (Eq. (48), Section 5, line 917)

- **Source statement**: Following Eq. (48) (line 914), line 917 sets $\mathbf{C} = \mathrm{diag}(\mathbf{y})$ while stating that $\mathbf{C}$ denotes the observation covariance and that the quadratic term $\frac{1}{2}\| \mathbf{y} - \mathbf{B}(\boldsymbol{\varphi}_{\mathcal{A}}^T + \boldsymbol{n}_{\mathcal{A}}^T) \|_{\mathbf{C}^{-1}}^2$ matches the second-order Taylor expansion in Eq. (47) (line 909).
- **Note**: For exponential observations $y[k] \sim \mathrm{Exp}(\theta[k])$, $\mathrm{Var}(y[k]) = \theta[k]^2$ (rather than $\theta[k]$), and the quadratic Taylor term in Eq. (47) is $\frac{1}{2}\sum_k ((y[k] - \theta[k]) / y[k])^2$, which uses $\mathbf{C} = \mathrm{diag}(y[1]^2, \dots, y[\kappa]^2)$ rather than $\mathrm{diag}(\mathbf{y})$.
- **Counterexample**: `erratum_eq917_diag_y_mismatch` (`Papers/arxiv_1707_00566/AlternativeEstimators.lean`).
- **Amended form**: Set $\mathbf{C} = \mathrm{diag}(y[1]^2, \dots, y[\kappa]^2)$, under which `lassoQuadratic` equals both the Eq. (47) quadratic term (`lassoQuadratic_diagSq_eq_taylor`) and the diagonal variance weighting at the expansion point (`lassoQuadratic_diagSq_with_energyVariance` in `Papers/arxiv_1707_00566/AlternativeEstimators.lean`).

### 11. GLRT closed-form energy-threshold validity regime $\gamma \le \tau^{-1} e^{\tau - 1}$ (Eqs. (19)–(22) and Eqs. (32)–(33), Sections 4.1–4.2)

- **Source statement**: In Section 4.1 (Eqs. (19)–(22)) and Section 4.2 (Eqs. (32)–(33)), the composite exponential GLRT $\sup_{\theta \ge \theta_{\min}} f(y \mid \theta) / f(y \mid \theta_0) \ge \gamma$ (with $\tau = \theta_{\min} / \theta_0 > 1$) is equated with the single-branch energy threshold $y \ge \frac{\ln(\gamma \tau)}{\theta_0^{-1} - \theta_{\min}^{-1}}$ obtained by substituting the boundary maximizer $\hat{\theta} = \theta_{\min}$.
- **Note**: Because the constrained MLE is $\hat{\theta}(y) = \max(y, \theta_{\min})$, the GLRT likelihood ratio switches from the boundary branch $\theta_{\min}$ to the interior branch $\hat{\theta} = y$ at $y = \theta_{\min}$, where the ratio equals $\tau^{-1} e^{\tau - 1}$. Consequently, the closed-form energy threshold $y \ge \frac{\ln(\gamma \tau)}{\theta_0^{-1} - \theta_{\min}^{-1}}$ coincides with the exact GLRT acceptance region if and only if $\gamma \le \tau^{-1} e^{\tau - 1}$:
  - In **spectrum sensing mode**, Assumption 1 implies $\gamma < 1 < \tau^{-1} e^{\tau - 1}$ for every $\tau > 1$, so the condition holds automatically (proved in `thresholdGamma_ss_lt_inv_mul_exp` and `thresholdGammaPair_lt_inv_mul_exp`).
  - In **radar mode**, Assumption 1 gives $\gamma > 1$, so $\gamma \le \tau^{-1} e^{\tau - 1}$ is a sharp regime guard. For example, at $(\omega, r, \rho, \tau) = (9/10, 1, -10, 2)$ and $\theta_0 = 1$ (which satisfies Assumption 1 in radar mode, $\omega = 9/10 > 1/11$), one has $\gamma = 90 > e / 2 \approx 1.359$, and at $y = 10$ the GLRT accepts on the interior branch ($\hat{\theta} = 10$, ratio $e^9 / 10 > 90$) even though $10 < \ln(180) / (1 - 1/2) \approx 10.386$.
- **Formalized guard**: The hypothesis `hγ_le : γ ≤ τ⁻¹ * Real.exp (τ - 1)` is explicitly carried in `glrt_accept_iff_ge_threshold`, `alphaDI_eq_expMeasure_glrt`, `betaDI_eq_expMeasure_glrt` (`Papers/arxiv_1707_00566/UtilityFramework.lean`), `alphaDI_groupGLRT_eq`, `betaDI_groupGLRT_eq`, `probReal_energySample_glrt_null`, `probReal_energySample_glrt_alt` (`Papers/arxiv_1707_00566/GroupTesting.lean`), and `di_glrt_scale_invariant` (`Papers/arxiv_1707_00566/SimulationWitnesses.lean`).

## Source & Attribution

- **Title**: *An Active Sequential Xampling Detector for Spectrum Sensing*
- **Author(s)**: Lorenzo Ferrari, Anna Scaglione
- **Copyright**: Copyright © 2017 Lorenzo Ferrari, Anna Scaglione (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1707.00566 (`arXiv:1707.00566v2`, 2017-12-14); arXiv cs.IT (2017)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all analytical models, optimization formulations, probability derivations, greedy approximation guarantees, and algebraic/analytic bounds in `Active_Sequential_Sampling_DOUBLE.tex` (`arXiv:1707.00566v2`), Sections 2–6 and Appendices A–C.

In Section 6 (numerical simulations), the paper illustrates theoretical trends through Monte Carlo plots (`K = 10, 30`, varying $K/N$ and $SNR_{\min}$, and belief-propagation / compressive-sensing / MWC comparisons). Those numerical experiments and empirical ROC curves are represented here by their underlying analytical results:
- monotonicity of the optimal group-testing utility in the maximum test size $L$ versus antitonicity of the greedy approximation factor $\alpha(K, L)$;
- exact parameter-regime witnesses showing `gtUtility` strictly exceeding every direct-inspection (`diUtility`) subset in the spectrum-sensing setting and confirming nonnegativity/submodularity in the radar setting;
- the geometric-trial approximation bound justifying linear horizon scaling in radar mode; and
- the exact unbiasedness and variance $2\sigma^4 / P$ of the Gaussian covariance ML estimator.

Minor typographical, sign, clamping, and regime discrepancies encountered in `arXiv:1707.00566v2` are amended in the formal definitions and theorems and documented in `## Formalization Notes`. Note also that Fig. 3 (`cycles_condition.pdf`, Section 4.2.2) displays the valid disjoint test configuration (`✓`) on the left and the intersecting invalid configuration (`✗`) on the right, whereas the surrounding text reverses "left" and "right"; `fig_cyclesCondition_feasible_and_infeasible` verifies both configurations directly.

## Section-to-Module Mapping

| Paper Section / Appendix | Lean Module | Main Formalized Content |
|:--- |:--- |:--- |
| Section 2 (Eqs. (1)–(15), Remark 1) | `Papers/arxiv_1707_00566/SignalModel.lean` | Modulated sinc basis $L^2$ orthogonality via Plancherel/inverse Fourier transforms (`sincAtom`, `integral_star_sincAtom_mul_sincAtom`), VCO mixing and LPF baseband projection (`multibandSignal`, `mixingSignal`, `integral_multiband_mul_mixing_mul_lpf_eq`), proper complex Gaussian and exponential sample laws (`hasLaw_mixedSample_properComplexGaussian`, `hasLaw_energySample_expMeasure`), non-Gaussian second-moment invariance (`integral_norm_sq_linearCombo_eq_thetaParam`). |
| Sections 3, 4.1 & Appendix A (Eqs. (16)–(29), Remark 2, Assumption 1, Lemma 1) | `Papers/arxiv_1707_00566/UtilityFramework.lean` | Spectrum-sensing and radar total utility (`SensingMode`, `totalUtility`), unique four-outcome reduction (`fourOutcomeUtility_ss_unique`, `fourOutcomeUtility_radar_unique`), Assumption 1 prior thresholds (`ss_unsensed_utility_lt`, `radar_unsensed_utility_lt`), exponential GLRT threshold characterization (`glrtScaleStar`, `glrt_accept_iff_ge_threshold`, `alphaDI_eq_expMeasure_glrt`, `betaDI_eq_expMeasure_glrt`, `betaDI_le_betaMaxDI`), reduction from `totalUtility` to `diUtility` (`totalUtility_eq_diUtility`), `diUtility` submodularity (`isSubmodular_diUtility`), greedy sorted-prefix optimality (`diUtility_sortedPrefix_maximizer`), and quadratic bound (`diUtility_le_sq_div_four`). |
| Sections 4.2.1–4.2.3 & Appendices B–C (Eqs. (40)–(46), (52)–(54), Lemmas 2–3, Algorithm 1) | `Papers/arxiv_1707_00566/SubmodularMatching.lean` | Test participation degree and disjointness (`testDeg`, `IsTestFeasible`), submodularity and non-monotonicity of penalized objective (`isSubmodular_penalizedGtUtility`, `exists_not_monotone_penalizedGtUtility`), exact penalty equivalence (`exists_penalty_equiv_constrained`), greedy test selection (`IsGtGreedyRun`, `exists_isGtGreedyRun`), approximation guarantee (`approxAlpha`, `gtGreedy_approximation_factor`), and optimal test-count bounds (`gtOptimal_card_le_half_add_one`, `exists_gtOptimal_card_le_half`). |
| Sections 4.2 & 4.2.1 (Eqs. (30)–(39)) | `Papers/arxiv_1707_00566/GroupTesting.lean` | Group-testing GLRT rates (`gtThetaNull`, `gtThetaMin`, `probReal_energySample_glrt_null`, `probReal_energySample_glrt_alt`), 4-cycle-free conditional independence (`HasNoFourCycles`, `iIndepFun_testsOf_cond_of_hasNoFourCycles`), Poisson-binomial majority-vote error rates and stochastic monotonicity (`hasLaw_sum_testsOf_cond`, `alphaGT`, `betaGT`, `alphaGT_monotone_in_pi`, `betaGT_antitone_in_pi`), equal-weight optimality (`pairThetaRatio_le_equalWeights`, `alphaDI_pair_equalWeights_le`), pairwise threshold optimality and nonnegativity (`thresholdGammaPair`, `unitUtilityGT_le_pairUnitUtility`, `unitUtilityGT_nonneg`), and bridge to `SubmodularMatching` (`testUtilityFromParams`, `gtGreedy_approximation_factor_fromParams`, `nonvacuity_gt_pairwise_instance`). |
| Sections 5 & 6 (Eqs. (47)–(49), radar & covariance analysis) | `Papers/arxiv_1707_00566/AlternativeEstimators.lean` | Exponential log-likelihood Taylor expansion and non-asymptotic cubic remainder bound (`expLogLik`, `expLogLikQuadApprox`, `abs_expLogLik_sub_quadApprox_le`), weighted LASSO quadratic equivalence under `diag(y^2)` (`lassoQuadratic_diagSq_eq_taylor`, `lassoQuadratic_diagSq_with_energyVariance`), geometric-trial linear approximation bound (`geomHitProb`, `linear_sub_geomHitProb_le`, `radarExpectedReward_approx_bound`), and sample-variance unbiasedness and variance `2 * sigma^4 / P` (`sampleSecondMoment`, `variance_sampleSecondMoment_sigma_eq`, `variance_sampleSecondMoment_pi_eq`). |
| Sections 4.1, 4.2.1–4.2.2, 6 & Appendix C (Remark 3, Figs. 3 & 8) | `Papers/arxiv_1707_00566/SimulationWitnesses.lean` | Reduction of `totalUtility .spectrumSensing` to pairwise/DI `gtUtility` via `piZero`/`piOne` (`totalUtility_pair_eq_gtUtility`), direct-inspection scale invariance (`gtThetaMin_div_gtThetaNull_smul`, `di_glrt_scale_invariant`), test-size monotonicity vs. `approxAlpha` decay (`gtOptimal_mono_in_testSize`, `approxAlpha_antitone_right`), Section 6 spectrum-sensing (`section6_ss_gt_strictly_beats_di`) and radar (`section6_radar_regime_witness`) parameter regimes, figure checks (`fig_cyclesCondition_feasible_and_infeasible`, `fig_approxFactor_diagram_counterexample`), and additional formalization notes witnesses. |
