# Robustness and Asymptotic Properties of MLEs for ESEP and ESGT Distributions (`arXiv:1707.05857v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of Mehmet Niyazi Çankaya and Olcay Arslan, *On the Robustness and Asymptotic Properties for Maximum Likelihood Estimators of Parameters in Exponential Power and its Scale Mixture Form Distributions* (`arXiv:1707.05857v1`, 2017-07-18).

## Formalization Notes

Several displayed expressions, monotonicity claims, and regularity hypotheses in `arXiv:1707.05857v1` (`MCOA3.tex`) contain sign, exponent, denominator, tail-limit, monotonicity, symmetry, regularity, positive-definiteness, domain, or location-centering discrepancies. Each is documented below with its exact amended statement and Lean formalization.

### Mathematical Discrepancies and Formalization Notes (`arXiv:1707.05857v1`)

All line and compiled equation references below refer to `MCOA3.tex` (`arXiv:1707.05857v1`, 2017-07-18). Every note below is accompanied by its repaired formalization, and Notes #1–#18 additionally include compiling counterexamples proved under the standing assumptions of the source paper.

### 1. Section 2.1, Equation (2.6): Sign of $\partial_\varepsilon \log L$ for $\mathrm{ESEP}$

- **Source statement** (`MCOA3.tex`, line 140, Equation (2.6)): Displays
  $$\frac{\partial}{\partial \varepsilon}\log L = \sum_{i=1}^n \frac{\alpha |x_i - \theta|^\alpha \mathrm{sign}(x_i - \theta)}{(\sqrt{2}(1 - \mathrm{sign}(x_i - \theta)\varepsilon)\sigma)^\alpha (1 - \mathrm{sign}(x_i - \theta)\varepsilon)}.$$
- **Note**: Because $\log L$ enters with a minus sign $-\sum_{i=1}^n |x_i - \theta|^\alpha / [\sqrt{2}(1 - \mathrm{sign}(x_i - \theta)\varepsilon)\sigma]^\alpha$ and $\frac{\partial}{\partial \varepsilon}(1 - s\varepsilon)^{-\alpha} = +\alpha s (1 - s\varepsilon)^{-\alpha-1}$, differentiating $\log L$ with respect to $\varepsilon$ carries a leading minus sign. Setting the derivative equal to zero yields the same estimating equation (2.9).
- **Lean repair & counterexample**:
  - Repaired derivative: `Papers.arxiv_1707_05857.hasDerivAt_esepSampleLogLik_eps` (`DistributionsESEP.lean`).
  - Counterexample (`n = 1, x₀ = 1, θ = 0, σ = 1, ε = 0, α = 2`, where the true derivative is `-1` while the unsigned printed expression equals `+1`): `Papers.arxiv_1707_05857.counterexample_esep_logLik_deriv_eps_sign` (`DistributionsESEP.lean`).

### 2. Section 3.1, Line 270: Matrix $T$ vs. $M^{-1}$ in the Influence Function

- **Source statement** (`MCOA3.tex`, line 270, following Equation (3.6)): States that $T_{ij}$ represents row $i$ and column $j$ of matrix $M$ in Equation (3.2).
- **Note**: Equation (3.1) (line 219) defines $\mathrm{IF}(x; \hat{\boldsymbol{\tau}}, F) = M(\psi, F)^{-1} \Psi(x; \hat{\boldsymbol{\tau}})$, so the matrix $T = (T_{ij})$ multiplying the score vector is $M(\psi, F)^{-1}$ rather than $M(\psi, F)$.
- **Lean repair & counterexample**:
  - Amended equations: `Papers.arxiv_1707_05857.influenceVec_apply` (`RobustnessDefs.lean`) and `Papers.arxiv_1707_05857.influenceVec_esepScoreVec_apply` (`RobustnessESEP.lean`).
  - Counterexample (`M = Matrix.diagonal ![1, 2, 3]` and `Ψ x = !₂[x, 1, 0]`, where `influenceVec M Ψ 0 1 = 1/2 ≠ 2 = M.toEuclideanLin (Ψ 0) 1`): `Papers.arxiv_1707_05857.counterexample_influenceVec_matrix_vs_inv` (`RobustnessDefs.lean`).

### 3. Section 3.1, Corollary 3.2, Item 1: Exponent in $\lim_{x \to \infty} \psi_\theta^2(x)$ at $\alpha = 1$

- **Source statement** (`MCOA3.tex`, line 291, Corollary 3.2, Item 1): States that for $\alpha = 1$, $\lim_{x \to \infty} \psi_\theta^2(x) = (2^{1/2}(1 - \mathrm{sign}(x)\varepsilon))^{-1}$.
- **Note**: From Equation (3.5), for $\alpha = 1$ and $x > 0$ we have $\psi_\theta(x) = [2^{1/2}(1 - \varepsilon)]^{-1}$, so its square has exponent $-2$: $\lim_{x \to \infty} \psi_\theta^2(x) = (2^{1/2}(1 - \varepsilon))^{-2} = (2(1 - \varepsilon)^2)^{-1}$.
- **Lean repair & counterexample**:
  - Repaired limit: `Papers.arxiv_1707_05857.cor32_item1_atTop` (`RobustnessESEP.lean`).
  - Counterexample (`ε = 0, α = 1`, where the true limit is `1/2` while `(√2)⁻¹ ≠ 1/2`): `Papers.arxiv_1707_05857.counterexample_cor32_item1_exponent` (`RobustnessESEP.lean`).

### 4. Section 3.1, Corollary 3.3: Symmetry Requirement for the $1/2$ Breakdown Point of $\mathrm{ESEP}$ Location

- **Source statement** (`MCOA3.tex`, line 344, Corollary 3.3): States that for $\alpha \le 1$, the finite-sample breakdown point of the ML estimator of $\theta$ in $\mathrm{ESEP}(\theta, \sigma, \varepsilon, \alpha)$ is $1/2$.
- **Note**: Because the negative log-likelihood slope scales differently on the two sides of $\theta$ by $(1+\varepsilon)^{-\alpha}$ versus $(1-\varepsilon)^{-\alpha}$, a single corrupted point ($m = 1$) can drive the minimizer arbitrarily far whenever $(n - 1)(1 - \varepsilon)^\alpha < (1 + \varepsilon)^\alpha$ (for $\varepsilon > 0$; symmetrically, $(n - 1)(1 + \varepsilon)^\alpha < (1 - \varepsilon)^\alpha$ for $\varepsilon < 0$). Thus the optimal finite-sample breakdown point $\lceil n/2 \rceil / n = \lfloor (n + 1)/2 \rfloor / n$ (approaching $1/2$ as $n \to \infty$) holds in the symmetric case $\varepsilon = 0$, but fails for asymmetric $\varepsilon \in (-1, 1) \setminus \{0\}$.
- **Lean repair & counterexample**:
  - Repaired symmetric breakdown point: `Papers.arxiv_1707_05857.sampleBreakdownPoint_esepLocLoss_zero` (`RobustnessESEPBreakdown.lean`).
  - Counterexample (`ε = 9/10, α = 1, n = 3`, where `(n - 1)(1 - ε)^α = 0.2 < 1.9 = (1 + ε)^α` so `m = 1` corrupted observation causes breakdown and the breakdown point is `≤ 1/3 < 2/3`): `Papers.arxiv_1707_05857.counterexample_esep_asymmetric_bdp` (`RobustnessESEPBreakdown.lean`).

### 5. Section 3.2, Theorem 3.2 / Equation (3.9) vs. Line 210: Score Sign Conventions and Signs of $\psi_\varepsilon, \psi_\nu$ for $\mathrm{ESt}$

- **Source statement** (`MCOA3.tex`, line 210 and lines 354–357, Theorem 3.2 and Equation (3.9); note that `MCOA3.tex` reuses the same TeX label `IFESEP` on both Theorem 3.1 and Theorem 3.2): Line 210 defines $\psi(x; \boldsymbol\tau) = \frac{\partial}{\partial \boldsymbol\tau}(-\log f)$. Equation (3.9) then prints $\psi_\theta, \psi_\sigma$ with $+\partial \log f$ signs, prints $\psi_\varepsilon(x)$ without the minus sign of $\partial_\varepsilon \log f$, and prints $\psi_\nu(x) = k(\nu) + \frac{1}{2}\log[\dots] - \frac{x^2}{\nu^2(1-\mathrm{sign}(x)\varepsilon)^2 + \nu x^2}\frac{\nu+1}{2}$.
- **Note**:
  1. Against $+\partial \log f_{\mathrm{ESt}}(x; 0, 1, \varepsilon, \nu)$: $\psi_\theta$ and $\psi_\sigma$ match $+\partial \log f_{\mathrm{ESt}}$, whereas $\partial_\varepsilon \log f_{\mathrm{ESt}} = -\psi_\varepsilon(x)$ and $\partial_\nu \log f_{\mathrm{ESt}} = k(\nu) - \frac{1}{2}\log\bigl[1 + \frac{x^2}{\nu(1-\mathrm{sign}(x)\varepsilon)^2}\bigr] + \frac{x^2}{\nu^2(1-\mathrm{sign}(x)\varepsilon)^2 + \nu x^2}\frac{\nu+1}{2} = 2k(\nu) - \psi_\nu(x)$.
  2. Against line 210's $\psi = \partial(-\log f)$: $\psi_\theta$ and $\psi_\sigma$ carry the opposite sign ($\partial(-\log f) = -\psi$), $\psi_\varepsilon$ carries $+\partial_\varepsilon(-\log f)$, and $\psi_\nu$ flips the sign on $k(\nu)$ relative to $\partial_\nu(-\log f)$.
- **Lean repair & counterexamples**:
  - Exact log-density derivatives: `Papers.arxiv_1707_05857.hasDerivAt_log_estPDFReal_theta`, `Papers.arxiv_1707_05857.hasDerivAt_log_estPDFReal_sigma`, `Papers.arxiv_1707_05857.hasDerivAt_log_estPDFReal_eps`, and `Papers.arxiv_1707_05857.hasDerivAt_log_estPDFReal_nu` (`RobustnessESGT.lean`).
  - Counterexamples (`ε = 0, ν = 1, x = 1` where `∂_ε log f(1) = -1 ≠ +1 = ψ_ε(1)` and `∂_ν log f(1) ≠ ψ_ν(1)`; and `∂_θ(-log f)(1) = -1 ≠ +1 = ψ_θ(1)`, `∂_σ(-log f)(0) = +1 ≠ -1 = ψ_σ(0)`): `Papers.arxiv_1707_05857.counterexample_est_score_eps_nu_sign` and `Papers.arxiv_1707_05857.counterexample_est_score_theta_sigma_sign_vs_neg_log` (`RobustnessESGT.lean`).

### 6. Section 3.2, Corollary 3.4, Item 5: Omitted $\mathrm{sign}(x)$ in $\lim_{x \to \pm\infty} \psi_\sigma(x)\psi_\varepsilon(x)$

- **Source statement** (`MCOA3.tex`, line 371, Corollary 3.4, Item 5): States $\lim_{x \to \infty} \psi_\sigma(x)\psi_\varepsilon(x) = \frac{\nu(\nu+1)}{1 - \mathrm{sign}(x)\varepsilon}$.
- **Note**: Since $\lim_{x \to \pm\infty} \psi_\sigma(x) = \nu$ and $\lim_{x \to \pm\infty} \psi_\varepsilon(x) = \frac{(\nu+1)\mathrm{sign}(x)}{1 - \mathrm{sign}(x)\varepsilon}$, the product limit retains the numerator factor $\mathrm{sign}(x)$: $\frac{\nu(\nu+1)\mathrm{sign}(x)}{1 - \mathrm{sign}(x)\varepsilon}$.
- **Lean repair & counterexample**:
  - Repaired limits: `Papers.arxiv_1707_05857.tendsto_estScoreSigma_mul_eps_atTop` and `Papers.arxiv_1707_05857.tendsto_estScoreSigma_mul_eps_atBot` (`RobustnessESGT.lean`).
  - Counterexample (`x → -∞`, where the true limit is `-ν(ν+1)/(1+ε) < 0` while the unsigned expression is `+ν(ν+1)/(1+ε) > 0`): `Papers.arxiv_1707_05857.counterexample_cor34_item5_sign` (`RobustnessESGT.lean`).

### 7. Section 4, Condition `(vi)`: Positive Definiteness of Fisher Information in Theorem 4.1

- **Source statement** (`MCOA3.tex`, line 404, Condition `(vi)`): States only $\det(I(\boldsymbol{\tau})) < \infty$.
- **Note**: Finiteness of $\det(I(\boldsymbol{\tau}_0))$ does not rule out a singular Fisher information matrix $\det(I(\boldsymbol{\tau}_0)) = 0$ (whereas Chanda 1954, Condition 3, p. 57, and Lehmann–Casella 1998, Theorem 6.5.1, p. 463 require $I(\boldsymbol{\tau}_0)$ to be positive definite so that $[I(\boldsymbol{\tau}_0)]^{-1}$ exists).
- **Lean repair & counterexample**:
  - Repaired general theorem requiring `(fisherInfoMatrix f μ τ₀).PosDef`: `Papers.arxiv_1707_05857.exists_consistent_normal_efficient_mle_of_chandaRegular` (`AsymptoticRegularity.lean`, `AsymptoticGeneral.lean`).
  - Counterexample (smooth identifiable cubic-mean Gaussian family $f(x;\tau) = \phi(x - \tau^3)$ at $\tau_0 = 0$, satisfying Conditions `(i)`–`(vii)` with $\det(I(0)) = 0 < \infty$, while $I(0) = 0$ is non-invertible and the unique global MLE $\hat{\tau}_n = \bar{X}_n^{1/3}$ diverges in probability at rate $\sqrt{n}$): `Papers.arxiv_1707_05857.counterexample_chanda_zero_det_fisher` (`AsymptoticCounterexample.lean`).

### 8. Section 4.1, Fisher Information Display: Sign of the Off-Diagonal Entry $I_{\theta,\varepsilon}$

- **Source statement** (`MCOA3.tex`, lines 424–431): Displays the $(1,3)$ entry of $\mathbf{I}_{\mathrm{ESEP}}$ as $+\frac{n \alpha^2}{\sqrt{2}\sigma\Gamma(1/\alpha)(1-\varepsilon^2)}$.
- **Note**: Direct evaluation of $\mathbb{E}[-\partial_\theta \partial_\varepsilon \log f_{\mathrm{ESEP}}]$ gives the negative entry $-\frac{n \alpha^2}{\sqrt{2}\sigma\Gamma(1/\alpha)(1-\varepsilon^2)}$ (consistent with the positive inverse covariance entry $\mathrm{Cov}(\hat{\theta}, \hat{\varepsilon}) > 0$ in Mudholkar–Hutson 2000 for $\alpha = 2$).
- **Lean repair & counterexample**:
  - Repaired matrix and identity: `Papers.arxiv_1707_05857.esepSingleFisherMatrix` (`AsymptoticESEPFisher.lean`) and `Papers.arxiv_1707_05857.fisherInfoMatrix_esepParamDensity` (`AsymptoticESEPScore.lean`).
  - Counterexample (`σ = 1, ε = 0, α = 2`, where `I₁(1,0,2) 0 2 = -2√2 / √π < 0` while the unsigned printed expression is positive): `Papers.arxiv_1707_05857.counterexample_esep_fisher_offdiag_sign` (`AsymptoticESEPFisher.lean`).

### 9. Section 4.1, Equation (4.3): Sign of $\mathrm{Cov}(\hat{\theta}, \hat{\varepsilon})$

- **Source statement** (`MCOA3.tex`, line 440, Equation (4.3)): Prints $\mathrm{Cov}(\hat{\theta}, \hat{\varepsilon}) = \frac{\sqrt{2}\sigma\Gamma(1/\alpha)(\varepsilon^2 - 1)}{n[\Gamma(1+1/\alpha)\Gamma(1-1/\alpha)\alpha^2 - \Gamma(1-1/\alpha)\Gamma(1+1/\alpha) - \alpha^2]}$.
- **Note**: Inverting the true Fisher matrix (with negative $(1,3)$ entry) yields $(1 - \varepsilon^2) > 0$ in the numerator rather than $(\varepsilon^2 - 1) < 0$.
- **Lean repair & counterexample**:
  - Repaired inverse covariance matrix: `Papers.arxiv_1707_05857.inv_esepSampleFisherMatrix` (`AsymptoticESEPFisher.lean`).
  - Counterexample (`n = 1, σ = 1, ε = 0, α = 2`, where the true inverse entry is strictly positive while the printed expression is strictly negative): `Papers.arxiv_1707_05857.counterexample_esep_asymp_cov_theta_eps_sign` (`AsymptoticESEPFisher.lean`).

### 10. Section 4.1, Line 489: Duplicated Term in $\det(\mathbf{I}_{\mathrm{ESEP}})$

- **Source statement** (`MCOA3.tex`, line 489): Prints the numerator of $\det(\mathbf{I}_{\mathrm{ESEP}})$ with $\Gamma(1-1/\alpha)\Gamma(1+1/\alpha)\alpha^2 - \Gamma(1-1/\alpha)\Gamma(1+1/\alpha)\alpha^2 - \Gamma(1-1/\alpha)\Gamma(1+1/\alpha) - \alpha^2$.
- **Note**: The duplicated $-\Gamma(1-1/\alpha)\Gamma(1+1/\alpha)\alpha^2$ cancels the leading positive term and makes the printed expression strictly negative for $\alpha > 1$; the true determinant is
  $$\det(\mathbf{I}_{\mathrm{ESEP}}) = \frac{n^3 \alpha^2 \bigl(\alpha^2 \Gamma(1+1/\alpha) + \alpha \Gamma(1+1/\alpha) - \Gamma(1/\alpha)\bigr)\bigl((\alpha^2 - 1)\Gamma(1+1/\alpha)\Gamma(1-1/\alpha) - \alpha^2\bigr)}{2 \sigma^4 \Gamma(1/\alpha)^3 (1 - \varepsilon^2)^2} > 0.$$
- **Lean repair & counterexample**:
  - Repaired determinant formula and positivity: `Papers.arxiv_1707_05857.det_esepSampleFisherMatrix` and `Papers.arxiv_1707_05857.det_esepSampleFisherMatrix_pos` (`AsymptoticESEPFisher.lean`).
  - Counterexample (`n = 1, σ = 1, ε = 0, α = 2`, where the printed expression equals `-2(π + 8)/π < 0` while the true determinant is `2(3π - 8)/π > 0`): `Papers.arxiv_1707_05857.counterexample_esep_det_line489_negative` (`AsymptoticESEPFisher.lean`).

### 11. Section 4.2, Line 501 and Table 2: Digamma–Beta Exponent, $\det(\mathbf{I}_{\mathrm{ESt}})$, and $\mathrm{Var}(\hat{\sigma})$

- **Source statement** (`MCOA3.tex`, line 501 and Table 2, lines 506–523): Writes $\log(1 + y^p)$ in $\int_0^\infty (1 + y^\alpha)^{(-q - 1/\alpha)} \log(1 + y^p)\,dy$, prints $\det(\mathbf{I}_{\mathrm{ESt}}) = -\frac{1}{2}\frac{n^3(\nu+1)^2\nu(16c^2 - 3)}{\sigma^6(\varepsilon^2 - 1)^2(\nu+3)^3}$, and in Table 2 ($\nu = 3, \sigma = 1$) lists `Var(\hat{\sigma})/n` as `0.13333`, `0.080000`, `0.040000`, `0.026667` for $n = 30, 50, 100, 150$. (Tables 1 and 2 also label row headers `Var(\hat{\tau})/n` where the numerical entries already include the $1/n$ sample-size scaling of $[\mathbf{I}^{-1}]_{jj}$.)
- **Note**:
  1. Differentiating Equation (2.13) with respect to $m$ requires matching base exponent $\log(1 + y^\alpha)$ rather than $\log(1 + y^p)$.
  2. The denominator of $\det(\mathbf{I}_{\mathrm{ESt}})$ scales as $\sigma^4 / 2$ rather than $2\sigma^6$ (the three Fisher diagonal entries scale as $\sigma^{-2}, \sigma^{-2}, \sigma^0$ and the $(\theta, \varepsilon)$ off-diagonal entry scales as $\sigma^{-1}$), so the true determinant is $\frac{2 n^3 \nu (\nu + 1)^2 (3 - 16 c^2)}{\sigma^4 (\nu + 3)^3 (1 - \varepsilon^2)^2}$, which is $4$ times the printed expression at $\sigma = 1$.
  3. Because the exact $(\sigma,\sigma)$ Fisher entry is $I_{\sigma,\sigma} = \frac{2 n \nu}{\sigma^2(\nu + 3)}$ (giving $n$ at $\nu = 3, \sigma = 1$), the exact inverse Fisher variance is $[\mathbf{I}_{\mathrm{ESt}}^{-1}]_{1,1} = \frac{\sigma^2(\nu+3)}{2 n \nu} = \frac{1}{n}$ (`0.033333`, `0.020000`, `0.010000`, `0.006667`), whereas Table 2 prints $4/n$ (corresponding to a factor-of-4 smaller $I_{\sigma,\sigma}$ consistent with item 2).
- **Lean repair & counterexamples**:
  - Repaired integral, determinant, and Table 2 formulas: `Papers.arxiv_1707_05857.integral_one_add_rpow_mul_log_Ioi`, `Papers.arxiv_1707_05857.det_estSampleFisherMatrix`, and `Papers.arxiv_1707_05857.est_table2_values` (`AsymptoticESGTFisher.lean`).
  - Counterexamples (`p = 0, α = 1, q = 1` giving `log 2 ≠ 1`; `n = 1, σ = 1, ε = 0, ν = 3` giving `det(I_ESt) = 4 * printed`; and `n = 50, 100, σ = 1, ε = -0.2, ν = 3` giving `1/50 ≠ 0.080000` and `1/100 ≠ 0.040000`): `Papers.arxiv_1707_05857.counterexample_digamma_beta_exponent_p`, `Papers.arxiv_1707_05857.counterexample_est_det_line501`, and `Papers.arxiv_1707_05857.counterexample_est_table2_var_sigma` (`AsymptoticESGTFisher.lean`).

### 12. Section 5, Lines 574–576: Location Centering in the $\mathrm{ESt}$ Random-Variate Generator

- **Source statement** (`MCOA3.tex`, lines 574–576, Steps 4 & 6): Forms $y = \theta + \sigma i g^{1/2}$ from $\mathrm{ESN}(\theta, \sigma, \varepsilon)$ and then sets $x = y z^{-1/2} (\nu / 2)^{1/2}$.
- **Note**: In Case III (line 555), $\theta = 0$, where $y z^{-1/2} (\nu / 2)^{1/2}$ indeed follows $\mathrm{ESt}(0, \sigma, \varepsilon, \nu)$. For general $\theta \ne 0$ and $\nu > 1$, multiplying $y$ by $z^{-1/2}(\nu / 2)^{1/2}$ before centering rescales the location parameter $\theta$ as well, shifting the expectation to $\theta \sqrt{\nu / 2}\,\Gamma((\nu - 1)/2)/\Gamma(\nu / 2) \ne \theta$; centering before scaling, $x = \theta + (y - \theta) z^{-1/2} (\nu / 2)^{1/2}$, produces $\mathrm{ESt}(\theta, \sigma, \varepsilon, \nu)$ for all $\theta \in \mathbb{R}$.
- **Lean repair & counterexample**:
  - Repaired general-location and zero-location laws: `Papers.arxiv_1707_05857.hasLaw_est_of_esn_gamma` and `Papers.arxiv_1707_05857.hasLaw_est_zero_of_esn_gamma` (`DistributionsSampling.lean`).
  - Counterexample (`θ ≠ 0, ν > 2`, specifically `θ = 1, σ = 1, ε = 0, ν = 3`, showing the uncentered product has mean `√(3π/2) ≠ 1`): `Papers.arxiv_1707_05857.counterexample_est_uncentered_scale_mixture_mean` and `Papers.arxiv_1707_05857.exists_uncentered_est_scale_mixture_counterexample` (`DistributionsSampling.lean`).

### 13. Section 3 (Line 210) vs. Section 3.1, Equation (3.5): Mixed Score Sign Conventions for $\mathrm{ESEP}$

- **Source statement** (`MCOA3.tex`, line 210 and lines 247–250, Equation (3.5)): Line 210 defines $\psi(x; \boldsymbol\tau) = \frac{\partial}{\partial \boldsymbol\tau}(-\log f)$, whereas Equation (3.5) writes $\psi_\theta(x), \psi_\sigma(x)$ using $+\partial \log f$ and $\psi_\varepsilon(x), \psi_\alpha(x)$ using $-\partial \log f = +\partial(-\log f)$.
- **Note**: No single sign convention ($\partial \log f$ or $-\partial \log f$) produces all four components of Equation (3.5) simultaneously: at $\varepsilon = 0, \alpha = 2$, $\partial_\theta(-\log f_{\mathrm{ESEP}})(1) = -1 \ne +1 = \psi_\theta(1)$ and $\partial_\sigma(-\log f_{\mathrm{ESEP}})(0) = +1 \ne -1 = \psi_\sigma(0)$, whereas $\partial_\varepsilon \log f_{\mathrm{ESEP}}(1) = -1 \ne +1 = \psi_\varepsilon(1)$ and $\partial_\alpha \log f_{\mathrm{ESEP}}(x) = -\psi_\alpha(x)$.
- **Lean verification & counterexample**:
  - Exact log-density derivatives: `Papers.arxiv_1707_05857.hasDerivAt_log_esepPDFReal_theta`, `Papers.arxiv_1707_05857.hasDerivAt_log_esepPDFReal_sigma`, `Papers.arxiv_1707_05857.hasDerivAt_log_esepPDFReal_eps`, and `Papers.arxiv_1707_05857.hasDerivAt_log_esepPDFReal_alpha` (`RobustnessESEP.lean`).
  - Counterexample: `Papers.arxiv_1707_05857.counterexample_esep_score_sign_convention` (`RobustnessESEP.lean`).

### 14. Section 3.1, Theorem 3.1(a)–(c): Left-Tail Divergence Signs ($-\infty$) and Unsplit $\alpha = 1$ Limit

- **Source statement** (`MCOA3.tex`, lines 254–256, Theorem 3.1; note that `MCOA3.tex` duplicates the TeX label `IFESEP` on both Theorem 3.1 and Theorem 3.2): Item (a) prints $\lim_{x \to \pm\infty} \psi_\theta(x) = \infty$ ($\alpha > 1$) and $\lim_{x \to \pm\infty} \psi_\varepsilon(x) = \infty$; items (b) and (c) also print $\lim_{x \to \pm\infty} \psi_\varepsilon(x) = \infty$, and item (c) prints $\lim_{x \to \pm\infty} \psi_\theta(x) = \frac{\mathrm{sign}(x)}{2^{1/2}(1 - \mathrm{sign}(x)\varepsilon)}$ without splitting $x \to +\infty$ and $x \to -\infty$.
- **Note**: Because $\psi_\theta$ (for $\alpha > 1$) and $\psi_\varepsilon$ (for all $\alpha > 0$) carry an odd factor $\mathrm{sign}(x)$, both diverge to $-\infty$ rather than $+\infty$ as $x \to -\infty$ (so only $|\psi_\theta|$ and $|\psi_\varepsilon|$ diverge to $+\infty$ on both tails). Moreover, at $\alpha = 1$, $\psi_\theta$ has distinct right and left limits $\frac{1}{\sqrt{2}(1-\varepsilon)} \ne -\frac{1}{\sqrt{2}(1+\varepsilon)}$, so no two-sided limit exists.
- **Lean repair & counterexample**:
  - Repaired directional and magnitude limits: `Papers.arxiv_1707_05857.tendsto_esepScoreTheta_atTop_of_one_lt`, `Papers.arxiv_1707_05857.tendsto_esepScoreTheta_atBot_of_one_lt`, `Papers.arxiv_1707_05857.tendsto_esepScoreEps_atBot`, `Papers.arxiv_1707_05857.theorem_3_1_a`, `Papers.arxiv_1707_05857.theorem_3_1_b`, and `Papers.arxiv_1707_05857.theorem_3_1_c` (`RobustnessESEP.lean`).
  - Counterexample: `Papers.arxiv_1707_05857.counterexample_theorem_3_1_atBot_neg` (`RobustnessESEP.lean`).

### 15. Section 3.1, Line 334: Asymmetric Left-Tail Loss Slope at $\alpha = 1$

- **Source statement** (`MCOA3.tex`, line 334, Huber–Zhang–Li Condition 3): States $\lim_{|x|\to\infty} \frac{\rho_{\mathrm{ESEP}}(x)}{|x|} = \frac{1}{2^{1/2}(1 - \varepsilon)}$ for $\alpha = 1$.
- **Note**: While the right-tail limit ($x \to +\infty$) is $\frac{1}{\sqrt{2}(1 - \varepsilon)}$, the left-tail limit ($x \to -\infty$) is $\frac{1}{\sqrt{2}(1 + \varepsilon)}$, which differs whenever $\varepsilon \in (-1, 1) \setminus \{0\}$; consequently, the two-sided cocompact limit fails for every $\varepsilon \ne 0$.
- **Lean repair & counterexample**:
  - Directional left and right slope limits: `Papers.arxiv_1707_05857.tendsto_esepLocLoss_div_abs_one_atTop` and `Papers.arxiv_1707_05857.tendsto_esepLocLoss_div_abs_one_atBot` (`RobustnessESEPBreakdown.lean`).
  - Counterexample (for all $\varepsilon \in (-1, 1) \setminus \{0\}$, e.g. $\varepsilon = 1/2$): `Papers.arxiv_1707_05857.counterexample_esepLocLoss_div_abs_one_asymmetry` (`RobustnessESEPBreakdown.lean`).

### 16. Section 3.1, Line 338: Root Claim at $x = 0$ and $\alpha \le 1$ Classification in Huber–Zhang–Li Condition 4

- **Source statement** (`MCOA3.tex`, line 338): Claims the root of $\psi_{\mathrm{ESEP}}'(x) = \frac{\alpha(\alpha-1)|x|^{\alpha-2}}{(2^{1/2}(1-\mathrm{sign}(x)\varepsilon))^\alpha} = 0$ is $x = 0$ and concludes Condition 4 fails.
- **Note**: On $(0, \infty)$, $\psi_\theta'(x)$ never vanishes: for $\alpha > 1$ (e.g., $\alpha = 2$, where $\psi_\theta(x) = x$ has derivative $1 \ne 0$ everywhere), $\psi_\theta$ is strictly increasing; for $\alpha = 1$, $\psi_\theta$ is constant on $(0, \infty)$ (hence weakly redescending holds trivially, while $\alpha(\alpha - 1)|x|^{\alpha-2}$ vanishes identically on $x \ne 0$ because $\alpha - 1 = 0$); for $0 < \alpha < 1$, $\psi_\theta$ is strictly decreasing on $(0, \infty)$ (failing Condition 4 by strict decrease on $(0, x_0]$, while $|x|^{\alpha - 2}$ diverges at $x = 0$).
- **Lean repair & counterexample**:
  - Complete $\alpha$-regime classification: `Papers.arxiv_1707_05857.isRedescendingOnPos_esepScoreTheta_one`, `Papers.arxiv_1707_05857.not_isRedescendingOnPos_esepScoreTheta_of_lt_one`, and `Papers.arxiv_1707_05857.not_isRedescendingOnPos_esepScoreTheta_of_one_lt` (`RobustnessESEPBreakdown.lean`).
  - Counterexample (`ε = 0, α = 2` where derivative at `0` is `1 ≠ 0`, and `ε = 0, α = 1/2` non-differentiable at `0`): `Papers.arxiv_1707_05857.counterexample_esepScoreTheta_deriv_at_zero_claim` (`RobustnessESEPBreakdown.lean`).

### 17. Section 3.2.1, Line 385: Monotonicity Direction of $\psi_{\mathrm{ESt}}$ on $[-\sqrt{\nu}(1+\varepsilon), 0)$

- **Source statement** (`MCOA3.tex`, line 385, Item 4): Explicitly asserts "It decreases on the interval $-\sqrt{\nu}(1+\varepsilon) \le x < 0$."
- **Note**: On $(-\infty, 0)$, the derivative $\psi_\theta'(x) = \frac{(\nu+1)(\nu(1+\varepsilon)^2 - x^2)}{(\nu(1+\varepsilon)^2 + x^2)^2}$ is strictly negative for $x < -\sqrt{\nu}(1+\varepsilon)$ and strictly positive for $-\sqrt{\nu}(1+\varepsilon) < x < 0$. Hence $\psi_\theta$ decreases on $(-\infty, -\sqrt{\nu}(1+\varepsilon))$ and **increases** on $[-\sqrt{\nu}(1+\varepsilon), 0)$.
- **Lean repair & counterexample**:
  - Repaired half-line monotonicity: `Papers.arxiv_1707_05857.antitoneOn_estScoreTheta_Iio_neg` and `Papers.arxiv_1707_05857.monotoneOn_estScoreTheta_Ico_neg` (`RobustnessESGTBreakdown.lean`).
  - Counterexample (parametric over all $\varepsilon \in (-1, 1), \nu > 0$ via $x_1 = -\sqrt{\nu}(1+\varepsilon) < x_2 = x_1/2 < 0$, and concretely at $\varepsilon = 0, \nu = 1$: `-1 < -4/5`): `Papers.arxiv_1707_05857.counterexample_est_loc_score_neg_interval_increasing` (`RobustnessESGTBreakdown.lean`).

### 18. Sections 4.1–4.2, Lines 488–490 and 501: Chanda Conditions `(iv)` ($C^3$ at $\theta = x$) and `(vii)` (Moment Envelope) for $\mathrm{ESN}$ and $\mathrm{ESt}$

- **Source statement** (`MCOA3.tex`, lines 488–490 and 501): Claims Conditions `(iv)` ($C^3$ on an open neighborhood $\omega$) and `(vii)` (with $M_{jkl} = (X - \theta)^r$) are satisfied for $\mathrm{ESN}$ ($\alpha = 2$) and $\mathrm{ESt}$ ($\alpha = 2, q = \nu/2$).
- **Note**:
  1. **Condition `(iv)`**: Because $1 - \mathrm{sign}(x - \theta)\varepsilon$ jumps across the location seam $\theta = x$ whenever $\varepsilon \ne 0$, neither $\mathrm{ESN}$ nor $\mathrm{ESt}$ has a $C^3$ (or even $C^2$) log-density on any open neighborhood $\omega$ of $(\theta_0, \sigma_0, \varepsilon_0)$: the location score $\partial_\theta \log f$ is non-differentiable at $\theta = x$ (`x` lies in the common support $\mathbb{R}$), so `IsChandaRegularFamily` fails for both $\mathrm{ESN}$ and $\mathrm{ESt}$ whenever $\varepsilon_0 \ne 0$. Our formalization repairs the asymptotic theorem via the piecewise-smooth seam regularity condition `IsSeamRegularFamily`, under which Theorem 4.1 holds rigorously for all $\varepsilon_0 \in (-1, 1)$.
  2. **Condition `(vii)`**: Printing $(X - \theta)^r$ without absolute values takes negative values on odd powers ($(\theta - 1 - \theta)^1 = -1 < 0$), and even on positive values at $x = \theta + 1$ ($\sigma = 1, \varepsilon = 0$) the envelope $(x - \theta)^r = 1$ fails to dominate $|\partial_\sigma^3 \log f|$ for **every** $r \in \mathbb{R}$ and $r \in \mathbb{N}$: $|\partial_\sigma^3 \log f_{\mathrm{ESN}}| = 10 > 1$ for $\mathrm{ESN}$ ($\alpha = 2$) and $|\partial_\sigma^3 \log f_{\mathrm{ESt}}| = 6 > 1$ for $\mathrm{ESt}$ ($\nu = 3$). Moreover, for $\mathrm{ESt}$ with finite degrees of freedom $\nu$ (e.g. Table 2's $\nu = 3$ and $r = 3$), $|X - \theta|^r$ is not even integrable for $r \ge \nu$; replacing $(X - \theta)^r$ with a uniform constant envelope for the piecewise off-seam second-derivative Lipschitz bound avoids moment restrictions on the third derivative altogether.
- **Lean repair & counterexamples**:
  - Seam-regularity repairs and Theorem 4.1 instantiations: `Papers.arxiv_1707_05857.IsSeamRegularFamily` (`AsymptoticRegularity.lean`), `Papers.arxiv_1707_05857.isSeamRegularFamily_esn` (`AsymptoticESEPRegularity.lean`), `Papers.arxiv_1707_05857.exists_consistent_normal_efficient_mle_esn` (`AsymptoticESEP.lean`), `Papers.arxiv_1707_05857.isSeamRegularFamily_est` (`AsymptoticESGTRegularity.lean`), and `Papers.arxiv_1707_05857.exists_consistent_normal_efficient_mle_est` (`AsymptoticESGT.lean`).
  - Counterexamples: `Papers.arxiv_1707_05857.not_differentiableAt_esn_score_theta_seam`, `Papers.arxiv_1707_05857.not_isChandaRegularFamily_esn`, `Papers.arxiv_1707_05857.counterexample_cond_vii_unabs_power` (`AsymptoticESEP.lean`), `Papers.arxiv_1707_05857.not_differentiableAt_est_score_theta_seam`, `Papers.arxiv_1707_05857.not_isChandaRegularFamily_est`, `Papers.arxiv_1707_05857.not_integrable_abs_pow_three_estMeasure_three`, and `Papers.arxiv_1707_05857.counterexample_est_cond_vii_power_envelope` (`AsymptoticESGT.lean`).

### 19. Section 2.2, Step 5: Implicit Denominator $\hat{\varepsilon}^{(k+1)}$ in the $\mathrm{ESEP}$ IRA Skewness Update

- **Source statement** (`MCOA3.tex`, line 177, Section 2.2, Step 5): Prints the skewness update with $(1 - \mathrm{sign}(x_i - \hat{\theta}^{(k+1)})\hat{\varepsilon}^{(k+1)})^2$ in the right-hand denominator rather than using the current iterate $\hat{\varepsilon}^{(k)}$, making Step 5 an implicit equation in $\hat{\varepsilon}^{(k+1)}$ rather than an explicit update step.
- **Note**: Substituting $\hat{\varepsilon}^{(k)}$ in the right-hand denominator yields an explicit one-step iterative reweighting operator whose fixed points coincide with the zero-score likelihood equations (and also satisfy the literal implicit Step 5 relation at every fixed point).
- **Lean formalization**:
  - Explicit IRA operator and fixed-point equivalence: `Papers.arxiv_1707_05857.esepIRAStep` and `Papers.arxiv_1707_05857.esepIRAStep_fixedPoint_iff_score_eq_zero` (`DistributionsESEP.lean`).
  - Literal implicit Step 5 relation: `Papers.arxiv_1707_05857.esepIRAStep5Implicit` (`DistributionsESEP.lean`).

### 20. Section 3.1, Corollary 3.2 Closing Remark: Domain of Boundedness for $\psi_\theta(x)$

- **Source statement** (`MCOA3.tex`, line 305, Corollary 3.2 closing remark): Writes $\lim_{x \to \infty} \psi_\theta(x) < \infty$ without stating the restriction $\alpha \le 1$, and suggests boundedness of $\psi_\theta$ without restricting away from $x = 0$ when $0 < \alpha < 1$.
- **Note**: For $\alpha > 1$, $|\psi_\theta(x)| \to \infty$ as $|x| \to \infty$. For $0 < \alpha < 1$, $\psi_\theta(x) \to 0$ as $|x| \to \infty$ so $|\psi_\theta(x)|$ is bounded on every tail $\{x \in \mathbb{R} \mid r \le |x|\}$ ($r > 0$), yet $|\psi_\theta(x)| \propto |x|^{\alpha - 1} \to \infty$ as $x \to 0$, so $\psi_\theta$ is not globally bounded on $\mathbb{R}$. Global boundedness on $\mathbb{R}$ holds at $\alpha = 1$.
- **Lean formalization**:
  - Global boundedness on $\mathbb{R}$ for $\alpha = 1$: `Papers.arxiv_1707_05857.bddAbove_abs_esepScoreTheta_one` (`RobustnessESEP.lean`).
  - Tail boundedness on $\{x \in \mathbb{R} \mid r \le |x|\}$ ($r > 0$) for $0 < \alpha \le 1$: `Papers.arxiv_1707_05857.bddAbove_abs_esepScoreTheta_on_abs_ge` (`RobustnessESEP.lean`).

## Source & Attribution

- **Title**: *On the Robustness and Asymptotic Properties for Maximum Likelihood Estimators of Parameters in Exponential Power and its Scale Mixture Form Distributions*
- **Author(s)**: Mehmet Niyazi Cankaya, Olcay Arslan
- **Copyright**: Copyright © 2017 Mehmet Niyazi Cankaya, Olcay Arslan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1707.05857 (`arXiv:1707.05857`, version `v1`); arXiv math.ST (2017)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Verification

- **Axioms**: Every theorem, lemma, and corollary in this formalization is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero custom axioms, and zero imported external axioms or open-conjecture hypotheses.
- **Mathematical Scope**: Covers all definitions, constructions, theorems, and corollaries in Sections 2, 3, 4, and 5 of `MCOA3.tex`:
  - **Section 2**: $\mathrm{ESEP}(\theta, \sigma, \varepsilon, \alpha)$ and $\mathrm{ESGT}(\theta, \sigma, \varepsilon, \alpha, q)$ / $\mathrm{ESt}(\theta, \sigma, \varepsilon, \nu)$ probability densities, normalization, Gaussian/Laplace/Student-$t$ specializations, central moments, log-likelihood functions, score partial derivatives, iterative reweighting algorithm (IRA) equations and fixed-point equivalences, and scale-mixture representations.
  - **Section 3**: Minimization and estimating-equation $M$-estimators, multivariate influence vectors and Hampel Gâteaux bridge, gross-error sensitivity ($\gamma_u^*$), information-standardized sensitivity ($\gamma_i^*$), redescending score functions, Huber–Zhang–Li loss criteria, Donoho–Huber finite-sample replacement breakdown points, score limit classifications for $\mathrm{ESEP}$ (Theorem 3.1, Corollaries 3.1–3.3) and $\mathrm{ESt}$ (Theorem 3.2, Corollaries 3.4–3.5).
  - **Section 4**: Multivariate maximum likelihood existence, strong and weak consistency, asymptotic normality, Bahadur efficient-influence-function linearity, and Cramér–Rao / Hájek–Le Cam asymptotic efficiency under Chanda–Lehmann–Casella regularity and its seam-regular extension across piecewise-skew location seams (Theorem 4.1), together with exact Fisher information matrices, determinant positivity, inverse covariance matrices, Table 1 ($\mathrm{ESN}$) and Table 2 ($\mathrm{ESt}$) formulas, digamma–beta integral, non-differentiability for $\alpha \le 1$, and full Theorem 4.1 instantiations for $\mathrm{ESN}(\theta_0, \sigma_0, \varepsilon_0)$ and $\mathrm{ESt}(\theta_0, \sigma_0, \varepsilon_0, \nu)$.
  - **Section 5**: Exact distributional proofs for the uniform/gamma random-variate generation algorithms for $\mathrm{ESEP}$, $\mathrm{ESN}$, $\mathrm{ESL}$, $\mathrm{ESGT}$, and $\mathrm{ESt}$ (Monte Carlo simulation output tables and empirical cDNA microarray fitting tables/CDF figures in Tables 3–6 and Figures 1–4 are empirical data summaries outside the theorem-proving scope).

## Module Map

| Module | Source Coverage | Main Contents |
|:--- |:--- |:--- |
| [`DistributionsESEP.lean`](Papers/arxiv_1707_05857/DistributionsESEP.lean) | Sections 2, 2.1, 2.2 | $\mathrm{ESEP}$ density, measure, moments, log-likelihood, score derivatives, IRA step, and Notes #1, #19 |
| [`Distributions.lean`](Papers/arxiv_1707_05857/Distributions.lean) | Section 2.3 | Half-line beta integral, $\mathrm{ESGT}$ and $\mathrm{ESt}$ densities, measures, moments, scores, and IRA equations |
| [`DistributionsSampling.lean`](Papers/arxiv_1707_05857/DistributionsSampling.lean) | Sections 2.3, 5 | Random-variate generation algorithms, scale-mixture laws, and uncentered $\mathrm{ESt}$ Step 6 counterexample |
| [`RobustnessDefs.lean`](Papers/arxiv_1707_05857/RobustnessDefs.lean) | Section 3 (intro) | $M$-estimators, influence matrix/vector, Hampel Gâteaux derivative, $\gamma_u^*$, $\gamma_i^*$, redescending & Huber–Zhang–Li conditions, finite-sample breakdown point |
| [`RobustnessESEP.lean`](Papers/arxiv_1707_05857/RobustnessESEP.lean) | Section 3.1 (Thm 3.1, Cor 3.1–3.2) | $\mathrm{ESEP}$ score derivatives & sign conventions, signed Theorem 3.1 tail limits, IF/GES/ISS divergence (Corollaries 3.1–3.2), and Notes #3, #13–#14, #20 |
| [`RobustnessESEPBreakdown.lean`](Papers/arxiv_1707_05857/RobustnessESEPBreakdown.lean) | Section 3.1 (HZL & Cor 3.3) | $\mathrm{ESEP}$ location loss, Huber–Zhang–Li classification ($\alpha < 1$, $\alpha = 1$, $\alpha > 1$), finite-sample breakdown point, and Notes #4, #15–#16 |
| [`RobustnessESGT.lean`](Papers/arxiv_1707_05857/RobustnessESGT.lean) | Section 3.2 (Thm 3.2, Cor 3.4) | $\mathrm{ESt}$ score derivatives & sign conventions, Theorem 3.2 tail limits, IF/GES/ISS boundedness, Corollary 3.4 score product limits, and Notes #5–#6 |
| [`RobustnessESGTBreakdown.lean`](Papers/arxiv_1707_05857/RobustnessESGTBreakdown.lean) | Sections 3.2.1, Cor 3.5 | $\mathrm{ESt}$ location loss, Huber–Zhang–Li conditions, redescending location score & negative half-line monotonicity, $\lceil n/2 \rceil / n$ breakdown point, and Note #17 |
| [`AsymptoticRegularity.lean`](Papers/arxiv_1707_05857/AsymptoticRegularity.lean) | Section 4 (defs) | Parametric measures, scores, Hessians, Fisher information, `IsChandaRegularFamily`, `IsSeamRegularFamily`, and Theorem 4.1 statements |
| [`AsymptoticGeneral.lean`](Papers/arxiv_1707_05857/AsymptoticGeneral.lean) | Section 4 (Thm 4.1) | Proofs of Theorem 4.1: measurable Fisher-scoring MLE roots, consistency, asymptotic normality, and Cramér–Rao / Hájek–Le Cam efficiency |
| [`AsymptoticCounterexample.lean`](Papers/arxiv_1707_05857/AsymptoticCounterexample.lean) | Section 4, cond. `(vi)` | Singular Fisher information counterexample ($f(x;\tau) = \phi(x - \tau^3)$ at $\tau_0 = 0$) and Gaussian location witness |
| [`AsymptoticESEPFisher.lean`](Papers/arxiv_1707_05857/AsymptoticESEPFisher.lean) | Section 4.1 | $\mathrm{ESEP}$ Fisher information matrix, global determinant positivity ($\alpha > 1$), inverse covariance, Table 1 $\mathrm{ESN}$ values, and Notes #8–#10 |
| [`AsymptoticESEPScore.lean`](Papers/arxiv_1707_05857/AsymptoticESEPScore.lean) | Section 4.1 | $\mathrm{ESEP}$ score vector, off-seam Hessian, and Bartlett / Fisher information identity (`fisherInfoMatrix_esepParamDensity`) |
| [`AsymptoticESEPSeam.lean`](Papers/arxiv_1707_05857/AsymptoticESEPSeam.lean) | Section 4.1 | Closed-form $\mathrm{ESN}$ score and uniform piecewise-smooth Lipschitz bound across $\tau_0 = x$ |
| [`AsymptoticESEPRegularity.lean`](Papers/arxiv_1707_05857/AsymptoticESEPRegularity.lean) | Section 4.1 | Proof of `IsSeamRegularFamily` for $\mathrm{ESN}(\theta_0, \sigma_0, \varepsilon_0)$ |
| [`AsymptoticESEP.lean`](Papers/arxiv_1707_05857/AsymptoticESEP.lean) | Section 4.1 | Non-differentiability for $\alpha \le 1$, ESN seam kink & Condition `(iv)`/`(vii)` counterexamples, and full Theorem 4.1 instantiation on $\mathrm{ESN}(\theta_0, \sigma_0, \varepsilon_0)$ |
| [`AsymptoticESGTFisher.lean`](Papers/arxiv_1707_05857/AsymptoticESGTFisher.lean) | Section 4.2 | $\mathrm{ESGT}$ digamma–beta integral, $\mathrm{ESt}$ Fisher matrix, determinant positivity, inverse covariance, Table 2 values, and Note #11 |
| [`AsymptoticESGTScore.lean`](Papers/arxiv_1707_05857/AsymptoticESGTScore.lean) | Section 4.2 | $\mathrm{ESt}$ score vector, global $C^1$ differentiability across the seam, and off-seam Hessian |
| [`AsymptoticESGTSeam.lean`](Papers/arxiv_1707_05857/AsymptoticESGTSeam.lean) | Section 4.2 | Uniform piecewise-smooth Lipschitz bound for the $\mathrm{ESt}$ score across $\tau_0 = x$ |
| [`AsymptoticESGTBartlett.lean`](Papers/arxiv_1707_05857/AsymptoticESGTBartlett.lean) | Section 4.2 | Exact $\mathrm{ESt}$ Fisher information matrix and Bartlett's information identity (`fisherInfoMatrix_estParamDensity`) |
| [`AsymptoticESGTRegularity.lean`](Papers/arxiv_1707_05857/AsymptoticESGTRegularity.lean) | Section 4.2 | Proof of `IsSeamRegularFamily` for $\mathrm{ESt}(\theta_0, \sigma_0, \varepsilon_0, \nu)$ |
| [`AsymptoticESGT.lean`](Papers/arxiv_1707_05857/AsymptoticESGT.lean) | Section 4.2 | ESt seam kink & Condition `(iv)`/`(vii)` counterexamples and full Theorem 4.1 instantiation on $\mathrm{ESt}(\theta_0, \sigma_0, \varepsilon_0, \nu)$ |
