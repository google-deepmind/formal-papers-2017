# The Beta Flexible Weibull Distribution

## Formalization Notes

All notes below refer to the compiled LaTeX source of `arXiv:1703.05757v1` (`BFWED.tex`).

### 1. Finite upper summation index `q - 1` for non-integer shape `q > 0`

- **Source location (`arXiv:1703.05757v1`)**: Section 1, line 142 and Eq. (1.7) (line 148); Section 2, Eq. (2.1) (line 168) and Eqs. (2.3)–(2.6) (lines 184–199).
- **Note**: The series expansions for $(1 - u)^{q-1}$, $F_{BG}(x; p, q, \varphi)$, and $F_{BFW}(x; \eta)$ write the upper summation limit as $q - 1$ while explicitly asserting validity for real non-integer $q > 0$. For non-integer $q > 0$, the expansion is an infinite series $\sum_{i=0}^{\infty}$ rather than a finite sum up to $\lfloor q - 1 \rfloor$; when $q = 3/2$, the truncated sum up to $i = 0$ retains only the leading term and disagrees with $(1 - u)^{1/2}$ and $I_y(1, 3/2)$ for every $u, y \in (0, 1)$.
- **Counterexample theorems**: `Papers.arxiv_1703_05757.one_sub_rpow_ne_truncated_gamma_sum` and `Papers.arxiv_1703_05757.regularizedIncompleteBeta_ne_truncated_series` (`BetaGeneralized.lean`), and `Papers.arxiv_1703_05757.bfwCDF_ne_truncated_series` (`Distribution.lean`), prove strict inequality at $q = 3/2$.
- **Amended theorems**: `hasSum_regularizedIncompleteBeta_series`, `hasSum_betaGenCDF_series` (`BetaGeneralized.lean`), and `hasSum_bfwCDF_series` (`Distribution.lean`) establish the convergent infinite series for all real $p, q > 0$, while `regularizedIncompleteBeta_nat_eq_sum`, `betaGenCDF_nat_eq_sum`, and `bfwCDF_nat_eq_sum` prove the exact finite sum $\sum_{i=0}^{q-1}$ when $q \in \mathbb{N}_{\ge 1}$.

### 2. Sign discrepancy in the mode critical-point equation

- **Source location (`arXiv:1703.05757v1`)**: Section 3.1, Eq. (3.1) (`BFWED.tex`, line 254).
- **Note**: Differentiating $\ln(1 - e^{-e^{\alpha x - \beta / x}})^{p-1}$ with respect to $x$ yields $+\frac{p-1}{e^{e^{\alpha x - \beta / x}} - 1} (\alpha + \beta / x^2) e^{\alpha x - \beta / x}$, so inside the factored derivative $f'_{BFW}(x; \eta)$ the bracket contains $q - \frac{p-1}{e^{e^{\alpha x - \beta / x}} - 1}$. Equation (3.1) prints a `+` sign before $\frac{p-1}{e^{e^{\alpha x - \beta / x}} - 1}$ instead of `-`.
- **Counterexample theorems**: `Papers.arxiv_1703_05757.bfwDerivFactor_ne_bfwPaperDerivFactor` and `Papers.arxiv_1703_05757.exists_mode_ne_paper_eq` (`Mode.lean`) show that the two factors never agree when $p \neq 1$ and exhibit a global mode at $(\alpha, \beta, p, q) = (1, 1, 2, 1)$ that does not satisfy Eq. (3.1).
- **Amended theorems**: `Papers.arxiv_1703_05757.hasDerivAt_bfwPDFReal`, `bfwPDFDerivReal_eq_zero_iff`, and `exists_global_mode_bfwPDFReal` (`Mode.lean`) establish the corrected critical-point equation and existence of a global mode on $(0, \infty)$ for all $\alpha, \beta, p, q > 0$.

### 3. Unconditional unimodality claim on $(0, \infty)$

- **Source location (`arXiv:1703.05757v1`)**: Section 3.1 (`BFWED.tex`, line 258).
- **Note**: Line 258 states that the BFW distribution has a single peak and is therefore unimodal for all $\alpha, \beta, p, q > 0$. In fact, for suitable parameter choices the density has multiple local maxima separated by a positive trough.
- **Counterexample theorem**: `Papers.arxiv_1703_05757.not_unimodal_bfwPDFReal` (`Mode.lean`) proves that for $(\alpha, \beta, p, q) = (13/100, 2, 1/2, 1/10)$, $f_{BFW}(5) < f_{BFW}(2)$ and $f_{BFW}(5) < f_{BFW}(8)$, giving a counterexample to unimodality across the positive parameter domain.

### 4. Divergent double/triple series in the $r$-th moment and MGF formulas

- **Source location (`arXiv:1703.05757v1`)**: Section 3.2, Theorem 3.1 and Eq. (3.2) (`BFWED.tex`, lines 263–345); Section 4, Theorem 4.1 (`BFWED.tex`, lines 384–425).
- **Note**: After the valid first binomial expansion of $[1 - e^{-e^{\alpha x - \beta / x}}]^{p-1}$, the derivations expand $e^{-(q+n)e^{\alpha x - \beta / x}}$ and $e^{(m+1)\alpha x}$ in power series and interchange summation with $\int_0^\infty$. Each intermediate integrand grows exponentially as $x \to +\infty$ and is non-integrable on $(0, \infty)$, and the resulting termwise integrals evaluate Euler's Gamma integral $\int_0^\infty e^{-tx} t^{\nu - 1}\,\mathrm{d}t$ at non-positive parameters $\nu = -r - \ell \le 0$ and $\nu = -r - \ell + 2$, where the integral diverges. Moreover, at $(\alpha, \beta, p, q, r) = (1, 10, 1, 1, 0)$, the triple series in Eq. (3.2) evaluates to $1 - e^{-1} \neq 1 = \mu_0'$ under standard `Real.Gamma` (`0` at negative integers), while under the regularized negative-integer Gamma expression cited at line 263 (`fisherKilicmanNegGamma`) the inner $\ell$-series diverges even for $n = m = r = 0$. The same triple-series divergence carries over to Theorem 4.1 for the MGF.
- **Counterexample theorems**: `Papers.arxiv_1703_05757.not_integrableOn_neg_gamma_kernel`, `not_integrableOn_paper_double_expansion_integrand`, `not_integrableOn_paper_triple_expansion_integrand`, `bfwRawMoment_ne_paper_triple_series`, and `fisherKilicmanNegGamma_ne_gamma` (`Moments.lean`).
- **Amended theorems**: Retaining only the valid first binomial expansion and substituting $z = e^{\alpha x - \beta / x}$ yields `bfwRawMoment_eq_z_integral` and the convergent single-series expansion `hasSum_bfwRawMoment_series` (`Moments.lean`) for all real $r$ and $\alpha, \beta, p, q > 0$, together with the convergent MGF power series `hasSum_bfwMGF_powerSeries` for all $t \in \mathbb{R}$.

### 5. Typo in the kurtosis numerator

- **Source location (`arXiv:1703.05757v1`)**: Section 3.2 (`BFWED.tex`, line 365).
- **Note**: The numerator of the kurtosis formula $Ku(X)$ prints $-4\mu E(X^2)$ instead of $-4\mu E(X^3)$.
- **Counterexample theorem**: `Papers.arxiv_1703_05757.bfwKurtosis_ne_bfwPaperKurtosis` (`Moments.lean`) proves `bfwKurtosis 1 1 1 1 ≠ bfwPaperKurtosis 1 1 1 1`.
- **Formalized statement**: `Papers.arxiv_1703_05757.bfwKurtosis_eq_centralMoment` (`Moments.lean`) proves equality between the corrected formula `bfwKurtosis` and `ProbabilityTheory.centralMoment id 4 (bfwMeasure α β p q) / (bfwVariance α β p q) ^ 2`.

### 6. Missing $1/x_i$ factors in second log-likelihood partials and Table 2 K–S comparison

- **Source location (`arXiv:1703.05757v1`)**: Section 6.2, Eq. (6.9) (`BFWED.tex`, line 561) and Eq. (6.12) (`BFWED.tex`, line 571); Section 7, Table 2 (`BFWED.tex`, line 637 vs. line 660).
- **Statement discrepancies**:
  1. Because $H_i$ (line 592) already contains a leading factor of $x_i$ and $\partial(\alpha x_i - \beta / x_i)/\partial\beta = -1/x_i$, differentiating the $(p-1)$ score term with respect to $\beta$ yields $-(p-1)\sum_{i=1}^n H_i / x_i$ in $\partial^2\mathcal{L}/\partial\alpha\partial\beta$ and $+(p-1)\sum_{i=1}^n H_i / x_i^3$ in $\partial^2\mathcal{L}/\partial\beta^2$, whereas Eqs. (6.9) and (6.12) omit the factor $1/x_i$ and print $-(p-1)\sum_{i=1}^n H_i$ and $+(p-1)\sum_{i=1}^n H_i / x_i^2$.
  2. In Section 7, line 660 states that BFWD achieves the smallest K–S statistic among all fitted models in Table 2, whereas Table 2 (line 637) reports K–S $= 0.1057$ for EWD compared to $0.1151$ for BFWD.
- **Counterexample theorems**: `Papers.arxiv_1703_05757.bfwHessAlphaBeta_ne_bfwPaperHessAlphaBeta`, `bfwHessBetaBeta_ne_bfwPaperHessBetaBeta`, `bfwHessAlphaBeta_ne_bfwPaperHessAlphaBeta_witness`, and `bfwHessBetaBeta_ne_bfwPaperHessBetaBeta_witness` (`Estimation.lean`), and `Papers.arxiv_1703_05757.table2EWDKS_lt_table2BFWDKS` (`Application.lean`).
- **Amended theorems**: `Papers.arxiv_1703_05757.hasDerivAt_bfwScoreAlpha_beta`, `hasDerivAt_bfwScoreBeta_beta`, and `bfwObservedInfoMatrix_isSymm` (`Estimation.lean`) prove exact second-partial differentiation and symmetry of the $4 \times 4$ observed information matrix.

## Source & Attribution

- **Title**: *The Beta Flexible Weibull Distribution*
- **Author(s)**: Beih S. El-Desouky, Abdelfattah Mustafa, Shamsan AL-Garash
- **Copyright**: Copyright © 2017 Beih S. El-Desouky, Abdelfattah Mustafa, Shamsan AL-Garash (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1703.05757 (`arXiv:1703.05757`); arXiv math.ST (2017)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization targets `arXiv:1703.05757v1` (`BFWED.tex`) and is verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) via the umbrella module `Papers.arxiv_1703_05757` (`Papers/arxiv_1703_05757.lean`).

- **Formalized**: All mathematical definitions, probability distributions, cumulative distribution and density functions, survival/hazard/reversed-hazard/cumulative-hazard functions, mode and unimodality analysis, moments, skewness, kurtosis, moment generating function, order statistics, maximum likelihood score equations, second partial derivatives, observed information and asymptotic covariance matrices, Wald confidence intervals, empirical dataset analysis, and formal counterexamples and repairs for statement discrepancies across Sections 1–7.
- **Outside formalization scope**: Visual curve plots (Figures 1–7) are graphical illustrations outside formalization scope.

## Module Mapping

| Source Section | Lean Module | Key Formalized Contents |
|:--- |:--- |:--- |
| Section 1 (Eqs. (1.1)–(1.2)) | `Papers.arxiv_1703_05757.FlexibleWeibull` | `fwExponent`, `fwInvExponent`, `fwCDF`, `fwPDFReal`, `fwPDF`, `fwMeasure`, `fwQuantile`, `isProbabilityMeasure_fwMeasure`, `cdf_fwMeasure_eq`, `hasPDF_fwMeasure` |
| Section 1 (Eqs. (1.3)–(1.7)) | `Papers.arxiv_1703_05757.BetaGeneralized` | `incompleteBeta`, `betaGenCDF`, `betaGenPDF`, `betaGenSurvival`, `betaGenHazard`, `gamma_div_factorial_mul_gamma_eq_choose`, `hasSum_betaGenCDF_series`, `betaGenCDF_nat_eq_sum`, `regularizedIncompleteBeta_ne_truncated_series` |
| Section 2 (Eqs. (2.1)–(2.6)) | `Papers.arxiv_1703_05757.Distribution` | `bfwCDF`, `bfwPDFReal`, `bfwPDF`, `bfwMeasure`, `bfwSurvival`, `bfwHazard`, `bfwReversedHazard`, `bfwCumHazard`, `isProbabilityMeasure_bfwMeasure`, `cdf_bfwMeasure_eq`, `map_fwQuantile_betaMeasure`, `hasSum_bfwCDF_series`, `bfwCDF_nat_eq_sum` |
| Section 3.1 (Eq. (3.1)) | `Papers.arxiv_1703_05757.Mode` | `bfwDerivFactor`, `bfwPaperDerivFactor`, `bfwPDFDerivReal`, `hasDerivAt_bfwPDFReal`, `tendsto_bfwPDFReal_nhdsGT_zero`, `tendsto_bfwPDFReal_atTop`, `exists_global_mode_bfwPDFReal`, `exists_mode_ne_paper_eq`, `not_unimodal_bfwPDFReal` |
| Sections 3.2 & 4 (Theorem 3.1, Eqs. (3.2)–(3.3), Theorem 4.1, Eqs. (4.2)–(4.3)) | `Papers.arxiv_1703_05757.Moments` | `bfwRawMoment`, `bfwMean`, `bfwVariance`, `bfwSkewness`, `bfwKurtosis`, `bfwMGF`, `bfwRawMoment_nat_eq_moment`, `bfwVariance_eq_variance`, `bfwMGF_eq_mgf`, `hasSum_bfwRawMoment_series`, `hasSum_bfwMGF_powerSeries`, `bfwRawMoment_ne_paper_triple_series`, `bfwKurtosis_ne_bfwPaperKurtosis` |
| Section 5 (Eqs. (5.1)–(5.4)) | `Papers.arxiv_1703_05757.OrderStatistics` | `bfwOrderStatPDFReal`, `bfwOrderStatPDF`, `bfwOrderStatMeasure`, `isProbabilityMeasure_bfwOrderStatMeasure`, `hasLaw_orderStatistic_iid_bfwMeasure`, `bfwOrderStat_one_eq_inf'`, `bfwOrderStat_last_eq_sup'`, `bfwOrderStatPDFReal_eq_sum_choose`, `bfwOrderStatPDFReal_nat_eq_sum_bfwPDFReal` |
| Section 6 (Eqs. (6.1)–(6.17)) | `Papers.arxiv_1703_05757.Estimation` | `bfwLikelihood`, `bfwLogLikelihood`, `bfwScoreAlpha`, `bfwScoreBeta`, `bfwScoreP`, `bfwScoreQ`, `isLocalMax_bfwLogLikelihood_scores_zero`, `bfwHessianAux`, `bfwObservedInfoMatrix`, `bfwAsymptoticCovMatrix`, `bfwWaldLower`, `bfwWaldUpper`, `bfwHessAlphaBeta_ne_bfwPaperHessAlphaBeta`, `bfwHessBetaBeta_ne_bfwPaperHessBetaBeta` |
| Section 7 (Tables 1–3) | `Papers.arxiv_1703_05757.Application` | `reactorPumpSample`, `mwdMeasure`, `rawdMeasure`, `ewdMeasure`, `bfwEmpiricalCDF`, `bfwKaplanMeier`, `bfwKSDistance`, `aic`, `aicc`, `bic`, `hqic`, `table2EWDKS_lt_table2BFWDKS`, `table3CovMatrix`, `table3CIUpper_approx` |
