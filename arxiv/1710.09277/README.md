# Aspects of 2D-Adaptive Fourier Decompositions (`arXiv:1710.09277v1`)

Lean 4 formalization of the mathematical theory, convergence rate estimates, and discrete decomposition algorithms in You Gao, Tao Qian, Vladimir Temlyakov, and Long-fei Cao, *Aspects of 2D-Adaptive Fourier Decompositions* (`arXiv:1710.09277v1`).

## Formalization Notes

The notes below record mathematical statement discrepancies identified in the compiled LaTeX source (`2Dafds_arxiv_.tex`) of You Gao, Tao Qian, Vladimir Temlyakov, and Long-fei Cao, *Aspects of 2D-Adaptive Fourier Decompositions* (`arXiv:1710.09277v1`), together with compiling Lean 4 counterexamples in [`Errata.lean`](Papers/arxiv_1710_09277/Errata.lean) and amended formulations in [`ErrorBounds.lean`](Papers/arxiv_1710_09277/ErrorBounds.lean) and [`ProductAFDAndGreedy2D.lean`](Papers/arxiv_1710_09277/ProductAFDAndGreedy2D.lean).

### 1. Pre-OGA $O(n^{-1/2})$ Error Bound over Unrestricted $\mathcal{H}(\tilde{\mathcal{D}}, N)$ (Section III-B2, eqs. (43)–(46), lines 820 & 851–859)

- **Compiled statement**: In Section III-B2, eq. (43) defines the completed-dictionary variation class $\mathcal{H}(\tilde{\mathcal{D}}, N)$ using arbitrary directional-derivative elements $\tilde{B}_k \in \bigcup_{l=0}^k \mathcal{D}_l$ taken at arbitrary base points in the dictionary $\mathcal{D}$. Line 851 (with $N$ written as $M$) then asserts in eq. (44) that for any $f \in \mathcal{H}(\tilde{\mathcal{D}}, N)$,
  $$\max_{k \ge 1} |\langle f_n, \tilde{B}_k \rangle| \le \max_{\psi \in \mathcal{D}} |\langle f_n, B_n^\psi \rangle|,$$
  and concludes $\|f_n\| \le N / \sqrt{n}$ for Pre-OGA ($t_k \equiv 1$).
- **Note**: The inequality $|\langle f_n, \tilde{B}_k \rangle| \le \sup_{\psi \in \mathcal{D}} |\langle f_n, B_n^\psi \rangle|$ holds when $\tilde{B}_k$ is a tangential directional derivative taken at a base point $\psi_0 \in \mathcal{D} \cap H_{n-1}$ already lying in the span $H_{n-1}$ of the first $n - 1$ selected atoms (as proved in Section II-C, eqs. (22)–(24)), because in that case $(I - P_{H_{n-1}})(\psi_0) = 0$ and the normalized difference quotients approach $\pm (I - P_{H_{n-1}})(\tilde{B}_k) / \|(I - P_{H_{n-1}})(\tilde{B}_k)\|$. When $\tilde{B}_k$ is a directional derivative at a base point $\psi_0 \notin H_{n-1}$, this projection identity does not hold, and $\|f_n\| \le N / \sqrt{n}$ can fail.
- **Counterexample and formalization**: `Papers.arxiv_1710_09277.counterexample_completeVariationClass_bound` (`ErrorBounds.lean`) and `Papers.arxiv_1710_09277.erratum_completeVariationClass_preoga_bound` (`Errata.lean`) construct on $\mathcal{H} = \mathbb{C}^2$ the unit-circle arc dictionary
  $$\mathcal{D} = \left\{ \left(\frac{1 - u^2}{1 + u^2}, \frac{2u}{1 + u^2}\right) : u \in \left[-\frac{1}{3}, \frac{1}{3}\right] \right\},$$
  which spans $\mathbb{C}^2$. Taking $f = (0, 1) \in \mathcal{D}_1 \subset \mathcal{H}(\tilde{\mathcal{D}}, 1)$ (as the normalized tangent vector at $u = 0$), an exact Pre-OGA realization ($t_k \equiv 1$) selects $\psi_1 = (4/5, 3/5)$ at step $1$, giving remainder $f_2 = (-12/25, 16/25)$ with $\|f_2\| = 4/5 > 1/\sqrt{2}$. Restricting directional-derivative atoms in the expansion of $f$ to base points in $H_{n-1}$ restores the bound $\|f_n\| \le N / \sqrt{n}$ (`Papers.arxiv_1710_09277.preoga_error_bound_subspaceAdapted`).

### 2. OGA vs. GA Remainder Inner Product Identity (Section II-B, line 683)

- **Compiled statement**: Line 683 states that for $k > 1$, the OGA orthogonal remainder $g_k$ and Gram–Schmidt element $u_k$ satisfy $\langle g_k, u_k \rangle = \langle \tilde{g}_k, e_{a_k} \otimes e_{b_k} \rangle$, where $\tilde{g}_k$ was defined in eqs. (17)–(18) (lines 672–675) as the non-orthogonal GA remainder.
- **Note**: Because $g_k \perp u_l$ for all $1 \le l \le k - 1$, orthogonality yields $\langle g_k, u_k \rangle = \langle g_k, e_{a_k} \otimes e_{b_k} \rangle$ with the OGA orthogonal remainder $g_k$ on both sides (`Papers.arxiv_1710_09277.inner_orthoRemainder_ogaOrthoAtom`). For non-orthogonal dictionary atoms, the GA remainder $\tilde{g}_k$ differs from $g_k$ for $k \ge 3$, so $\langle \tilde{g}_k, e_{a_k} \otimes e_{b_k} \rangle \ne \langle g_k, u_k \rangle$.
- **Counterexample**: `Papers.arxiv_1710_09277.erratum_oga_vs_ga_remainder_inner` (`Errata.lean`) exhibits non-orthogonal unit vectors $d_0 = (1, 0)$ and $d_1 = (3/5, 4/5)$ in $\mathbb{C}^2$, target $f = (1, 0)$, and selection sequence $[d_1, d_0, d_1]$, for which at the third step ($k = 3 > 1$) the OGA remainder vanishes ($\langle g_3, u_3 \rangle = 0$) while the GA remainder satisfies $\langle \tilde{g}_3, d_1 \rangle = -48/125 \ne 0$.

### 3. WGA Remainder Recurrence Typo & Indexing Notes (Section II-B, eqs. (15) & (19), and Section II-C, eq. (25))

- **WGA remainder recurrence (eq. (15), line 668)**: Printed as $f_j^\tau = f_j^\tau - \langle f_j^\tau, \psi_j^\tau \rangle \psi_j^\tau$ with subscript $j$ instead of $j + 1$ on the left-hand side. As verified in `Papers.arxiv_1710_09277.erratum_wga_remainder_self_eq` (`Errata.lean`), whenever $\langle f_j^\tau, \psi_j^\tau \rangle \ne 0$, the literal equality forces $\psi_j^\tau = 0$, contradicting $\|\psi_j^\tau\| = 1$. The standard recurrence $f_{j+1}^\tau = f_j^\tau - \langle f_j^\tau, \psi_j^\tau \rangle \psi_j^\tau$ is formalized in `ErrorBounds.lean`.
- **OGA Gram–Schmidt summation index (eq. (19), line 681)**: Printed with lower summation limit $l = 0$ ($\sum_{l=0}^{k-1}$) although $u_1$ is the first element; the sum runs over $1 \le l \le k - 1$.
- **Completed Szegő basis subscript (eq. (25), line 723)**: The final term is printed as $(1 - \overline{a_1} z)^{-m_n}$ instead of $(1 - \overline{a_n} z)^{-m_n}$.

## Source & Attribution

- **Title**: *Aspects of 2D-Adaptive Fourier Decompositions*
- **Author(s)**: You Gao, Tao Qian, Vladimir Temlyakov, Long-fei Cao
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1710.09277v1 (`arXiv:1710.09277v1`); arXiv math.NA (2017)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, error-bound theorems, algorithm specifications, and counterexamples in `Papers.arxiv_1710_09277` are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms. The analytical definitions of the Section IV two-variable test signal and the Section V image quality indicators (Bhattacharyya distance, MSE, PSNR, and QA/MSSIM) are formalized; numerical MATLAB simulation plots and empirical tables on the 193-point grid and the $64 \times 64$ test image in Sections IV–V are outside the scope of deductive formalization.

## Module Overview

- **[`Papers/arxiv_1710_09277.lean`](Papers/arxiv_1710_09277/)**: Public umbrella re-exporting all modules in `namespace Papers.arxiv_1710_09277`.
- **[`TorusHardy.lean`](Papers/arxiv_1710_09277/TorusHardy.lean)** (Sections I & II, eqs. (2)–(4), Remark 1):
  - $L^2(\mathbb{T}^2)$ on `UnitAddTorus (Fin 2)` with orthonormal 2D Fourier basis (`L2Torus2`, `fourierCoeff2D`, `fourierMode2D`, `orthonormal_fourierMode2D`).
  - Four-quadrant Fourier projections $f^{+,+}, f^{+,-}, f^{-,+}, f^{-,-}$ and the 2D Hardy space $H^2(\mathbb{T}^2) = \{f \in L^2(\mathbb{T}^2) : f = f^{+,+}\}$ (`quadrantPP`, `quadrantPM`, `quadrantMP`, `quadrantMM`, `HardySpace2D`).
  - Marginal projections $F, G$, four-quadrant inclusion–exclusion identity (`quadrant_inclusion_exclusion`), conjugate reflection symmetry, and the real-signal quadrant decomposition (`real_quadrant_decomp`, `ae_real_quadrant_decomp`).
  - Isometric tensor product embedding $H^2(\mathbb{T}) \otimes H^2(\mathbb{T}) \hookrightarrow H^2(\mathbb{T}^2)$ (`tensorHardy2D`, `inner_tensorHardy2D`, `norm_tensorHardy2D`), 2D Takenaka–Malmquist orthonormal system $\mathcal{B}_N^{\mathbf{a}} \otimes \mathcal{B}_M^{\mathbf{b}}$ (`takenakaMalmquist2D`, `orthonormal_takenakaMalmquist2D`), and zero-pole reduction to the 2D Fourier basis (`takenakaMalmquist2D_zero_poles`, Remark 1).
- **[`ErrorBounds.lean`](Papers/arxiv_1710_09277/ErrorBounds.lean)** (Sections II-B/C & III, Lemma 1, Remark 2):
  - Unit dictionaries $\mathcal{D}$ and $\ell^1$-variation classes $\mathcal{H}(\mathcal{D}, M)$ (`IsUnitDictionary`, `variationClass`).
  - Prefix spans, orthogonal remainders, pre-orthogonal candidates $\xi_j^\psi$, and realizations of WGA, WOGA, and WPre-OGA (`prefixSpan`, `orthoRemainder`, `preOrthogonalCandidate`, `IsWGARealization`, `IsWOGARealization`, `IsWPreOGARealization`).
  - Tangential directional-derivative limit for repeated-pole pre-orthogonal candidates (`tendsto_preOrthogonalCandidate_of_tangential_limit`) and the completed dictionary $\tilde{\mathcal{D}} = \bigcup_{k=0}^\infty \mathcal{D}_k$ (`iteratedDerivDictionary`, `completeDictionary`, `completeVariationClass`).
  - Temlyakov's quadratic recurrence (Lemma 1, `temlyakov_seq_bound`).
  - *A posteriori* WOGA error bound (`woga_aposteriori_error_bound`) and strict sharpening over the classical *a priori* WOGA bound (`woga_aposteriori_le_classical`).
  - WPre-OGA error bound in $\mathcal{H}(\mathcal{D}, M)$ (`wpreoga_error_bound_variationClass`), Pre-OGA $O(n^{-1/2})$ error bound under subspace-adapted directional derivatives (`preoga_error_bound_subspaceAdapted`), infimum variation comparison $N_f \le M_f$ (Remark 2, `completeVariationInf_le_variationInf`), and concrete two-dimensional witnesses (`exists_woga_and_wpreoga_witness_euclidean2`, `counterexample_completeVariationClass_bound`).
- **[`DiscreteAlgorithms.lean`](Papers/arxiv_1710_09277/DiscreteAlgorithms.lean)** (Sections II-A & V, Algorithms 1 & 2):
  - Discrete unit-disc parameter grid $\widetilde{\mathbb{D}}$ (`discreteDiskGrid`, `zero_mem_discreteDiskGrid`).
  - Discrete Takenaka–Malmquist vectors, discrete 2D inner product (`discreteTMVector`, `discreteInner2D`), greedy shell energy maximization, and discrete Product AFD (Algorithm 1, `discreteProductAFDStep`, `discreteProductAFD`).
  - 2D discrete Fourier transform and inversion on `ZMod m × ZMod n`, discrete four-quadrant decomposition (`discreteQuadrantPP`, `discreteQuadrantPM`, `discreteQuadrantMP`, `discreteQuadrantMM`, `discrete_quadrant_inclusion_exclusion`, `discrete_real_quadrant_conj`, `discrete_real_quadrant_decomp`), and real-signal Product AFD (Algorithm 2, `discreteRealProductAFD`). Note that `discrete_real_quadrant_conj` and `discrete_real_quadrant_decomp` explicitly assume `Odd m` and `Odd n` so that negation maps positive DFT frequencies bijectively onto negative frequencies without self-conjugate Nyquist modes on even-sized DFT grids.
  - Section V image quality indicators: Bhattacharyya histogram distance (`bhattacharyyaDistance`), mean squared error (`imageMSE`), and peak signal-to-noise ratio (`imagePSNR`).
- **[`ProductAFDAndGreedy2D.lean`](Papers/arxiv_1710_09277/ProductAFDAndGreedy2D.lean)** (Sections I, II-A/B/C, IV, V, Assumption 1, Algorithm 3):
  - 1D Szegő dictionary $\mathcal{D}_S$ (`szegoAtom1D`, `szegoDict1D`) and 2D product-Szegő dictionary $\mathcal{A} = \{e_a \otimes e_b : a, b \in \mathbb{D}\}$ (`productSzegoAtom`, `productSzegoDict`), with unit-norm and density proofs in $H^2(\mathbb{T}^2)$ (`topologicalClosure_span_productSzegoDict`).
  - Continuous Product AFD partial sums $S_N(f)$, orthogonal shells $D_{k_0}(f)$, Parseval shell energy identity (`norm_sq_productAFDShell`), and $(2k_0 + 1)$ shell cardinality (`card_productAFDShellIndices`).
  - OGA Gram–Schmidt orthogonalized atoms (`ogaOrthoAtom`), inner-product identity (`inner_orthoRemainder_ogaOrthoAtom`), and norm bound `0 < ‖u_k‖ ≤ 1`.
  - Boundary vanishing condition (Assumption 1, `PreOGABoundaryVanishing`), rational Szegő derivative span (`szegoDerivAtom1D_mem_span_power`), and discrete Pre-OGA (Algorithm 3, `discretePreOGA`).
  - Section IV two-variable test signal $f = f_1 \otimes f_2 \in H^2(\mathbb{T}^2)$ (`section4Factor1`, `section4Factor2`, `section4TestSignal`) and Section V circular-symmetric Gaussian MSSIM (`gaussianWindowWeights11`, `imageMSSIM`).
- **[`Errata.lean`](Papers/arxiv_1710_09277/Errata.lean)** & **`## Formalization Notes`**:
  - Compiling counterexamples and repairs for statement discrepancies in the source preprint (`erratum_completeVariationClass_preoga_bound`, `erratum_oga_vs_ga_remainder_inner`, `erratum_wga_remainder_self_eq`).
