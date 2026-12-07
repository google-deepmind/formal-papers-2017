# Fast Computation of Spectral Densities for Generalized Eigenvalue Problems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:1706.06610v1` (*"Fast computation of spectral densities for generalized eigenvalue problems"* by Yuanzhe Xi, Ruipeng Li, and Yousef Saad).

## Formalization Notes

The notes below record statement discrepancies, probe-normalization conventions, and proof adjustments identified while formalizing `arXiv:1706.06610v1` (Yuanzhe Xi, Ruipeng Li, and Yousef Saad, *"Fast computation of spectral densities for generalized eigenvalue problems"*, submitted 2017-06-20).

---

### 1. Theorem 2.6 (`gdos.tex` lines 763–781 in `arXiv:1706.06610v1`)

#### Source statement

For a Hermitian definite matrix pencil $(A, B)$ with eigenvalues $\lambda_1 \le \lambda_2 \le \dots \le \lambda_n$ of $B^{-1} A$, let $g_{k_1}(B)$ be the degree-$k_1$ Chebyshev polynomial approximation to $B^{-1}$ over $[a, b] \supseteq \sigma(B)$ ($a > 0$), let $\hat{\lambda}_1 \le \hat{\lambda}_2 \le \dots \le \hat{\lambda}_n$ be the eigenvalues of $g_{k_1}(B) A$, and set $\Delta B = g_{k_1}(B)^{-1} - B$. Theorem 2.6 states that if $\|g - g_{k_1}\|_\infty \le \tau$ and $\|B\|_2 \le 1 / \tau$, then
$$
|\lambda_i - \hat{\lambda}_i| \le \frac{|\lambda_i|}{\lambda_{\min}(B) - \|\Delta B\|_2} \|\Delta B\|_2,
\qquad
\|\Delta B\|_2 \le \frac{\|B\|_2^2}{1 - \|B\|_2 \tau} \tau.
$$

#### Note

The proof of Theorem 2.6 rewrites $g_{k_1}(B) A \tilde{x} = \tilde{\lambda} \tilde{x}$ as $A \tilde{x} = \tilde{\lambda} (B + \Delta B) \tilde{x}$ with $\Delta B = g_{k_1}(B)^{-1} - B$ and applies Theorem 2.5 (Nakatsukasa, Theorem 2.2, *Linear Algebra Appl.* 432 (2010), 242–248) with $\Delta A = 0$. Two threshold conditions are missing from the stated hypotheses $\|g - g_{k_1}\|_\infty \le \tau$ and $\|B\|_2 \le 1 / \tau$:

1. **Boundary singularity at $\|B\|_2 \tau = 1$**: When $\|B\|_2 = 1 / \tau$, the smallest eigenvalue $\theta_1 = \lambda_{\min}(B^{-1}) = \|B\|_2^{-1}$ equals $\tau$, so a polynomial approximation satisfying $|\theta_1 - \hat{\theta}_1| \le \tau$ can have $\hat{\theta}_1 = 0$ ($g_{k_1}(B)$ singular), and the denominator $1 - \|B\|_2 \tau$ in equation (2.27) vanishes.
2. **Missing Weyl threshold $\|\Delta B\|_2 < \lambda_{\min}(B)$**: Even under the strict inequality $\|B\|_2 < 1 / \tau$ (so $g_{k_1}(B)$ is positive definite and invertible), the condition $\|B\|_2 \tau < 1$ does not imply $\|\Delta B\|_2 < \lambda_{\min}(B)$, which is an explicit hypothesis of Theorem 2.5. Whenever $\|\Delta B\|_2 \ge \lambda_{\min}(B)$, the denominator $\lambda_{\min}(B) - \|\Delta B\|_2$ in equation (2.25) vanishes or becomes negative, reversing the sign of the right-hand side.

#### Concrete counterexample under standing paper assumptions

Theorem `Papers.arxiv_1706_06610.perturb_unamended_counterexample` in `Papers/arxiv_1706_06610/PerturbationAndKPM.lean` verifies the following explicit $2 \times 2$ example over $\mathbb{R}$:

- Take $A = I_2$ (symmetric/Hermitian) and $B = \mathrm{diag}(1, 4)$ (symmetric positive definite), with exact spectral interval $[a, b] = [\lambda_{\min}(B), \lambda_{\max}(B)] = [1, 4]$ ($a = 1 > 0$), truncation degree $k_1 = 1$, and tolerance $\tau = 1 / 6$.
- On $[-1, 1]$, the rescaled reciprocal is $\tilde{g}(t) = \bigl(\tfrac{5 + 3 t}{2}\bigr)^{-1}$ and its exact degree-$1$ truncated Chebyshev expansion (2.4) is $g_1(t) = \tfrac{1}{2} - \tfrac{1}{3} t$ (by `chebyshevTruncated_shiftedInv_one_four`).
- The uniform approximation error on $[-1, 1]$ is $\sup_{t \in [-1, 1]} |\tilde{g}(t) - g_1(t)| = 1 / 6 = \tau$, and $\|B\|_2 = 4 < 6 = 1 / \tau$, so both hypotheses of Theorem 2.6 hold (even with strict inequality $\|B\|_2 < 1 / \tau$).
- Evaluating $g_1$ at $(B - \tfrac{5}{2} I_2) / \tfrac{3}{2} = \mathrm{diag}(-1, 1)$ gives $g_1(B) = \mathrm{diag}(5 / 6, 1 / 6)$ (positive definite), $g_1(B)^{-1} = \mathrm{diag}(6 / 5, 6)$, and $\Delta B = g_1(B)^{-1} - B = \mathrm{diag}(1 / 5, 2)$, so $\|\Delta B\|_2 = 2 > 1 = \lambda_{\min}(B)$.
- The ordered eigenvalues of $B^{-1} A$ and $g_1(B) A$ are $(\lambda_1, \lambda_2) = (1 / 4, 1)$ and $(\hat{\lambda}_1, \hat{\lambda}_2) = (1 / 6, 5 / 6)$. For $i = 1$, $|\lambda_1 - \hat{\lambda}_1| = 1 / 12$ whereas $\frac{|\lambda_1|}{\lambda_{\min}(B) - \|\Delta B\|_2} \|\Delta B\|_2 = \frac{1 / 4}{1 - 2} \cdot 2 = -1 / 2$; for $i = 2$, $|\lambda_2 - \hat{\lambda}_2| = 1 / 6$ whereas the right-hand side equals $-2$.

#### Repaired Lean statements

In `Papers/arxiv_1706_06610/PerturbationAndKPM.lean`:

- `posDef_of_norm_inv_sub_le` and `norm_inv_sub_le_of_norm_inv_sub_le` prove that under the strict inequality $\|B\|_2 \tau < 1$, $g_{k_1}(B)$ is positive definite and $\Delta B = g_{k_1}(B)^{-1} - B$ satisfies equation (2.27), $\|\Delta B\|_2 \le \frac{\|B\|_2^2}{1 - \|B\|_2 \tau} \tau$.
- `abs_pencilEigenvalues_chebyshevInvApprox_sub_le` proves equation (2.25) under $\|B\|_2 \tau < 1$ together with the explicit Weyl threshold $\|\Delta B\|_2 < \lambda_{\min}(B)$.
- `abs_pencilEigenvalues_chebyshevInvApprox_sub_le_of_tau_lt` (and its Bernstein-ellipse corollary `abs_pencilEigenvalues_chebyshevInvApprox_sub_le_bernstein`) proves that the single smallness hypothesis $\|B\|_2 (\|B\|_2 + \lambda_{\min}(B)) \tau < \lambda_{\min}(B)$ (equivalently $\kappa_2(B)(\kappa_2(B) + 1) \|B^{-1}\|_2^{-1} \tau < 1$, satisfied for all sufficiently large Chebyshev degrees $k_1$) implies both $\|B\|_2 \tau < 1$ and $\|\Delta B\|_2 \le \frac{\|B\|_2^2 \tau}{1 - \|B\|_2 \tau} < \lambda_{\min}(B)$, establishing equation (2.25) as well as the closed-form $\tau$ bound
  $$
  |\lambda_i - \hat{\lambda}_i| \le \frac{|\lambda_i| \, \|B\|_2^2 \, \tau}{\lambda_{\min}(B)(1 - \|B\|_2 \tau) - \|B\|_2^2 \tau}.
  $$

---

### 2. Section 3.1 stochastic Hutchinson probe normalization (`gdos.tex` lines 850–864 in `arXiv:1706.06610v1`)

In Subsection 3.1 (`gdos.tex` lines 850–854), the exposition describes generating $n_{\mathrm{vec}}$ random probe vectors $v_0^{(1)}, \dots, v_0^{(n_{\mathrm{vec}})}$ with i.i.d. $\mathcal{N}(0, 1)$ entries normalized to $\|v_0^{(l)}\|_2 = 1$, immediately before writing the trace and moment estimators (3.3)–(3.4):
$$
\mathrm{Trace}(T_k(A)) \approx \frac{1}{n_{\mathrm{vec}}} \sum_{l=1}^{n_{\mathrm{vec}}} \bigl(v_0^{(l)}\bigr)^T T_k(A) v_0^{(l)},
\qquad
\mu_k \approx \frac{2 - \delta_{k0}}{n \pi n_{\mathrm{vec}}} \sum_{l=1}^{n_{\mathrm{vec}}} \bigl(v_0^{(l)}\bigr)^T T_k(A) v_0^{(l)}.
$$
Unit-normalizing a standard Gaussian vector in $\mathbb{R}^n$ gives $\mathbb{E}[v_0^{(l)} (v_0^{(l)})^T] = \frac{1}{n} I_n$, which scales the expectation of equations (3.3)–(3.4) by $1 / n$. In `Papers/arxiv_1706_06610/PerturbationAndKPM.lean`, `integral_kpmSampleTraceEst_eq_trace` and `integral_kpmSampleMomentEst_eq_kpmMoment` use unnormalized Hutchinson probes with independent, centered, unit-variance coordinates ($\mathbb{E}[v_{0,i}^{(l)}] = 0$, $\mathbb{E}[(v_{0,i}^{(l)})^2] = 1$) so that (3.3) and (3.4) are exact unbiased estimators of $\mathrm{Trace}(T_k(A))$ and $\mu_k$, and `measureReal_abs_kpmSampleTraceEst_sub_trace_ge_le_gaussian` establishes exponential concentration for i.i.d. $\mathcal{N}(0, 1)$ entries.

---

### 3. Theorem 4.1 proof step (`gdos.tex` lines 1175–1233 in `arXiv:1706.06610v1`)

In the proof of Theorem 4.1 (`gdos.tex` lines 1208–1209 and 1229–1230), equations (4.8)–(4.9) bound the geometric tail $\sum_{k=2m}^\infty 2 M(\rho) \rho^{-k}$ by $\frac{2 \rho^2 M(\rho)}{(\rho^2 - 1) \rho^{2m}}$, whereas the geometric series sums to $\frac{2 \rho M(\rho)}{(\rho - 1) \rho^{2m}} > \frac{2 \rho^2 M(\rho)}{(\rho^2 - 1) \rho^{2m}}$ for $\rho > 1$. The exact inequality (4.7) stated in Theorem 4.1,
$$
|\langle \phi, g \rangle - \langle \tilde{\phi}_{v_1}, g \rangle| \le \frac{4 \rho^2 M(\rho)}{(\rho^2 - 1) \rho^{2m}},
$$
nevertheless holds without modification. In `ShiftedInverseBounds.lean` (`tsum_abs_chebyshevCoeff_add_le_sqrt`) and `LanczosQuadrature.lean` (`abs_pencilDOSPairing_sub_lanczosApproxDOSPairing_le`), we establish the sharper $\ell^1$ Chebyshev tail bound $\sum_{k=2m}^\infty |\gamma_k| \le \frac{2 \rho M(\rho)}{\sqrt{\rho^2 - 1} \, \rho^{2m}} \le \frac{2 \rho^2 M(\rho)}{(\rho^2 - 1) \rho^{2m}}$ via circle Parseval and Cauchy–Schwarz, proving Theorem 4.1 exactly as stated.

## Source & Attribution

- **Title**: *Fast computation of spectral densities for generalized eigenvalue problems*
- **Author(s)**: Yuanzhe Xi, Ruipeng Li, Yousef Saad
- **Copyright**: Copyright © 2017 Yuanzhe Xi, Ruipeng Li, Yousef Saad (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1706.06610 (`arXiv:1706.06610v1`); arXiv math.NA (2017)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized version**: `arXiv:1706.06610v1` (submitted 2017-06-20).
- **Scalar generality**: Whereas the exposition in `arXiv:1706.06610v1` works primarily over real symmetric definite matrix pencils (noting Hermitian definite pencils in Section 2.3), the matrix spectral, perturbation, KPM, and Lanczos theorems here are proved uniformly over an arbitrary `RCLike` scalar field `𝕜` (`ℝ` or `ℂ`).
- **Coverage boundary**: Every mathematical definition, algorithm recurrence, lemma, proposition, and theorem in Sections 1–5 of `gdos.tex` is formalized. The empirical MATLAB timings and externally hosted sparse matrices in Subsections 5.1 and 5.2 (the $n = 3{,}657$ Earth normal-mode finite-element pencil and the $n = 17{,}493$ DFTB tight-binding pencil) are numerical experiments rather than mathematical theorems; all analytical quantities introduced in Section 5—Gaussian kernel regularization, smoothed exact and sampled Lanczos DOS, discrete relative $L^1$ error, heuristic Gaussian bandwidth, and Subsection 5.3 equal-mass spectrum slicing—are formalized.
- **Formalization notes (`## Formalization Notes`)**: Theorem 2.6 omits the strict threshold $\|\Delta B\|_2 < \lambda_{\min}(B)$ (and strict inequality $\|B\|_2 \tau < 1$) needed to invoke Theorem 2.5 (both a concrete $2 \times 2$ counterexample and sharp amended bounds are proved in `PerturbationAndKPM.lean`); Section 3.1 stochastic KPM estimators (3.3)–(3.4) are formalized with unnormalized unit-variance Hutchinson probes so they are unbiased; and Theorem 4.1's exact bound (4.7) is proved via circle Parseval and Cauchy–Schwarz.
- **Notation note on `g` and `q`**: In Subsection 2.2, equations (2.8)–(2.9) write $g(t) = (c + h t)^{-1/2}$ and $q(t) = (c + h t)^{-1}$, whereas from Subsection 2.3, equations (2.21)–(2.22), onward $g_{k_1}(B)$ denotes the Chebyshev approximation to $B^{-1}$ and $q_{k_2}(B)$ denotes the Chebyshev approximation to $B^{-1/2}$. To avoid ambiguity, the Lean formalization names the scalar functions `shiftedInvSqrt` and `shiftedInv` and the corresponding matrix polynomials `chebyshevInvSqrtApprox` and `chebyshevInvApprox`.

## Section-to-Module Mapping

| Paper section (`gdos.tex`) | Mathematical content | Lean module | Key declarations |
|:--- |:--- |:--- |:--- |
| §1, eqs. (1.1)–(1.5) & §2, eqs. (2.1)–(2.3) | Hermitian definite pencils $(A, B)$, ascending eigenvalues, $B$-orthonormal simultaneous diagonalization, Sylvester inertia, formal DOS measure, interval eigenvalue counts, and reductions $B^{-1} A$, $L^{-1} A L^{-\mathrm{H}}$, $B^{-1/2} A B^{-1/2}$ | `PencilFoundations.lean` | `pencilSymmetrized`, `pencilEigenvalues`, `exists_pencil_sorted_eigendecomp_fin`, `pencilDOS`, `pencilEigenvalueCount_eq_setIntegral`, `eigenvaluesInc_choleskySymmetrized` |
| §2.1 & §2.2, eqs. (2.4)–(2.7), Theorem 2.1, eqs. (2.10), (2.16) | Affine spectral rescaling $[a, b] \leftrightarrow [-1, 1]$, Chebyshev $L^2$ inner product and norm, Gauss–Chebyshev quadrature exactness, Bernstein-ellipse Chebyshev coefficient decay and uniform truncation bound | `ChebyshevApprox.lean` | `toUnitInterval`, `fromUnitInterval`, `chebyshevCoeff`, `chebyshevTruncated`, `gaussChebyshevQuad_eval_eq_integral`, `sSup_abs_sub_chebyshevTruncated_le`, `abs_chebyshevCoeff_le` |
| §2.2 (Lemma 2.2, Theorem 2.3, Proposition 2.4) & §2.3, eq. (2.19) | Circle Parseval $\ell^1$ Chebyshev tail bound, exact maximum moduli of $(c + h t)^{-1/2}$ and $(c + h t)^{-1}$ on $E_\rho$, $L^\infty$ and Chebyshev-norm error bounds, closed-form reciprocal Chebyshev coefficients, condition-number parameters $\rho_0 < \rho_1$ | `ShiftedInverseBounds.lean` | `sSup_norm_shiftedInvSqrtComplex_bernsteinEllipse`, `sSup_norm_shiftedInvComplex_bernsteinEllipse`, `sSup_abs_shiftedInvSqrt_sub_chebyshevTruncated_le`, `sSup_abs_shiftedInv_sub_chebyshevTruncated_le`, `chebyshevNorm_shiftedInvSqrt_sub_chebyshevTruncated_le`, `chebyshevNorm_shiftedInv_sub_chebyshevTruncated_le`, `zpow_neg_rhoOne_lt_rhoZero` |
| §2.3, eq. (2.20), Theorem 2.5, eqs. (2.21)–(2.23), Theorem 2.6 | Diagonal scaling $D^{-1/2} B D^{-1/2}$, Nakatsukasa's Weyl-type pencil perturbation bound, operator-norm bounds for $g_{k_1}(B)$ and $q_{k_2}(B)$, counterexample and adjusted formulations for Theorem 2.6 | `PencilFoundations.lean`, `PerturbationAndKPM.lean` | `pencilEigenvalues_diagScaledMatrix`, `abs_pencilEigenvalues_sub_le_weyl`, `norm_inv_sub_chebyshevInvApprox_le_bernstein`, `norm_inv_cfcSqrt_sub_chebyshevInvSqrtApprox_le_bernstein`, `perturb_unamended_counterexample`, `abs_pencilEigenvalues_chebyshevInvApprox_sub_le`, `abs_pencilEigenvalues_chebyshevInvApprox_sub_le_of_tau_lt` |
| §3.1 (Algorithm 1, eqs. (3.1)–(3.8)) & §3.2, eqs. (3.9)–(3.11) | Standard KPM Chebyshev moments, unbiased stochastic Hutchinson trace/moment estimators, three-term vector recurrence, polynomial moment exactness, $O(\rho^{-m})$ weak DOS convergence, Ritz residual bound, and single-$B^{-1}$ generalized KPM recurrences | `PerturbationAndKPM.lean` | `kpmMoment_eq_re_trace`, `integral_kpmSampleMomentEst_eq_kpmMoment`, `chebyshevVecIter_eq_aeval_mulVec`, `abs_integral_kpmApproxDOS_sub_pencilDOSPairing_le`, `exists_abs_eigenvaluesInc_sub_le_norm_residual`, `chebyshevVecIter_rescaledMatrix_inv_mul_eq`, `dotProduct_chebyshevVecIter_pencilSymmetrized_eq_bInner` |
| §4.1 (Algorithm 2, Theorem 4.1, eqs. (4.1)–(4.10)) | Hermitian Lanczos tridiagonalization and three-term recurrence, discrete Stieltjes measure and step-function CDF, Golub–Welsch quadrature exactness up to degree $2 r - 1$, $O(\rho^{-2m})$ Bernstein-ellipse DOS quadrature bound | `LanczosQuadrature.lean` | `lanczos_three_term_recurrence`, `stieltjesMeasure`, `re_inner_aeval_eq_integral_stieltjesMeasure`, `isArnoldiDecomp_golubWelsch_exact`, `abs_pencilDOSPairing_sub_lanczosApproxDOSPairing_le` |
| §4.2 (eqs. (4.11)–(4.12), Algorithm 3) & §1, §5, §5.3, eqs. (5.1)–(5.4) | Constructive generalized $B$-Lanczos iteration without $B^{1/2}$, equivalence of Ritz values and Golub–Welsch weights with symmetrized Lanczos, probe-vector covariance $B^{-1}$, Gaussian DOS smoothing, and existence/uniqueness of equal-mass spectrum-slicing nodes | `GenLanczosAndSlicing.lean` | `genLanczosVec_eq_inv_cfcSqrt_mulVec`, `genLanczosH_eq_arnoldiH`, `genLanczos_three_term_recurrence`, `abs_pencilDOSPairing_sub_genLanczosApproxDOSPairing_le`, `empiricalCov_cfcSqrt_mulVec`, `smoothedSampledGenLanczosDOS`, `exists_unique_equalMassSliceNodes` |
