# Fourier-like multipliers and applications for integral operators (`arXiv:1711.05418`)

Lean 4 formalization of Saifallah Ghobber, *"Fourier-like multipliers and applications for integral operators"* (`arXiv:1711.05418v1`, DOI: `10.1007/s11785-018-0839-9`).

## Formalization Notes

All notes below concern compiled LaTeX displays in `main.tex` (`arXiv:1711.05418v1`) that do not hold verbatim under the paper's standing assumptions, together with explicit counterexamples and amended statements formalized in `Papers.arxiv_1711_05418`.

1. **Equation `(4.5)` (Section 4.2, Theorem 4.4, `main.tex:1084–1089`)**:
   - **Compiled statement**: For $\sigma \in L^1(\Omega, \mu)$ and unit-$L^2$ windows $\phi, \psi \in L^\infty(\Omega, \mu) \cap L^2(\Omega, \mu)$, Equation `(4.5)` displays
     $$\|P_{\sigma,\phi,\psi}\|_{S_2}^2 = \int_\Omega \sigma(\xi) \langle P_{\bar\sigma,\psi,\phi}\,\bar\psi, \bar\phi\,|\mathcal{K}_\xi|^2 \rangle_\mu\,\mathrm{d}\mu(\xi) \le \|\sigma\|_{L^1_\alpha}^2.$$
   - **Discrepancies**:
     1. *Omitted kernel factors inside the inner product*: On line `1104` of the proof, Parseval's identity yields $\int_\Omega \sigma(\xi) \langle P_{\bar\sigma,\psi,\phi}(\overline{\psi\,\mathcal{K}_\xi}), \overline{\phi\,\mathcal{K}_\xi} \rangle_\mu\,\mathrm{d}\mu(\xi)$. Omitting $\mathcal{K}_\xi$ inside both slots of the inner product changes the value of the integral even when $|\mathcal{K}(x,\xi)| = 1$: `Papers.arxiv_1711_05418.estim3n_unrepaired_integral_false` (`WaveletMultiplier.lean`) constructs an explicit 1D Euclidean Fourier transform example ($c_{\mathcal{K}} = 1$, $|\mathcal{K}_\xi| = 1$) with unit-$L^2$ windows $\phi = \psi$ and $\sigma \in L^1(\mathbb{R})$ for which the unedited integral vanishes while $\|P_{\sigma,\phi,\psi}\|_{S_2}^2 > 0$.
     2. *Omitted kernel-bound factor $c_{\mathcal{K}}^4$ in the $L^1$ bound*: On line `1110` of the proof, applying Proposition 4.2 and $|\mathcal{K}_\xi| \le c_{\mathcal{K}}$ yields $\|P_{\sigma,\phi,\psi}\|_{S_2}^2 \le c_{\mathcal{K}}^4 \|\sigma\|_{1,\mu}^2$, where the factor $c_{\mathcal{K}}^4$ is omitted in `(4.5)` (which also prints $\|\sigma\|_{L^1_\alpha}^2$ for $\|\sigma\|_{1,\mu}^2$). `Papers.arxiv_1711_05418.estim3n_unrepaired_bound_false` (`WaveletMultiplier.lean`) exhibits a scaled 1D Fourier-like transform with $\mu = \frac{1}{4}\mathrm{vol}$, kernel $4 e^{-2\pi i x \xi}$ ($c_{\mathcal{K}} = 4$), unit-$L^2$ windows $\phi = \psi$, and $\sigma \in L^1(\mu)$ satisfying $\|P_{\sigma,\phi,\psi}\|_{S_2}^2 > \|\sigma\|_{1,\mu}^2$.
   - **Formalization**: `Papers.arxiv_1711_05418.FourierLikeTransform.sq_gauge_schatten_two_waveletMultiplierL1_eq_complex` and `Papers.arxiv_1711_05418.FourierLikeTransform.sq_gauge_schatten_two_waveletMultiplierL1_eq` (`WaveletMultiplier.lean`) prove the exact proof-line identity
     $$\|P_{\sigma,\phi,\psi}\|_{S_2}^2 = \int_\Omega \sigma(\xi) \langle P_{\bar\sigma,\psi,\phi}(\overline{\psi\,\mathcal{K}_\xi}), \overline{\phi\,\mathcal{K}_\xi} \rangle_\mu\,\mathrm{d}\mu(\xi) \le c_{\mathcal{K}}^4 \|\sigma\|_{1,\mu}^2.$$

## Source & Attribution

- **Title**: *Fourier-like multipliers and applications for integral operators*
- **Author(s)**: Saifallah Ghobber
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1711.05418 (`arXiv:1711.05418`, `v1`); DOI: https://doi.org/10.1007/s11785-018-0839-9; Published (`math.CA`, DOI `10.1007/s11785-018-0839-9`)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Verification Scope

All declarations in `Papers.arxiv_1711_05418` are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, megatheorems, or external conjecture hypotheses. Every mathematical definition, proposition, lemma, theorem, and corollary in Sections 1–5 of `main.tex` (`arXiv:1711.05418v1`) is formalized on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers, together with concrete Euclidean instantiations on `euclideanFourierTransform d` (`NeZero d`) and counterexamples plus adjusted formulations for Equation `(4.5)` (documented in `## Formalization Notes`).

## Module Map

- [`ConeTransform.lean`](Papers/arxiv_1711_05418/ConeTransform.lean): Polar-homogeneous cone measures `HomogeneousConeMeasure`, Fourier-like transforms `FourierLikeTransform`, unitary dilations `dilationOp` and intertwining `transform_dilationOp`, and the canonical Euclidean instantiation `euclideanFourierTransform d`.
- [`Defs.lean`](Papers/arxiv_1711_05418/Defs.lean): Time-limiting projections `timeLimitingOp`, Fourier-like multipliers `fourierLikeMultiplier`, frequency-limiting projections `freqLimitingOp`, localization sets `L2LocalizedSet` and `L1L2LocalizedSet`, weighted dispersion norms, and Paley–Wiener weak annihilation on bounded Euclidean sets.
- [`SchattenCriteria.lean`](Papers/arxiv_1711_05418/SchattenCriteria.lean): Orthonormal-basis trace-class and Hilbert–Schmidt criteria, positive nuclear norm identity, and Ky Fan bounds (Section 2.2).
- [`SchattenInterpolation.lean`](Papers/arxiv_1711_05418/SchattenInterpolation.lean): Riesz–Thorin complex interpolation via Hadamard's three-lines theorem and $L^p$ extension to bounded operators and Schatten classes $S_p$.
- [`UncertaintyL2Local.lean`](Papers/arxiv_1711_05418/UncertaintyL2Local.lean): Hilbert–Schmidt bound on $F_\Sigma E_S$, Donoho–Stark uncertainty on $L^2(\varepsilon_1,\varepsilon_2,S,\Sigma)$, dilation scaling of dispersion, and Faris-type local uncertainty inequalities (Sections 3.1 and 3.1.1).
- [`UncertaintyL2.lean`](Papers/arxiv_1711_05418/UncertaintyL2.lean): Benedicks–Amrein–Berthier support uncertainty, essential-support dispersion inequalities, localized Heisenberg uncertainty principles on $L^2(\varepsilon_1,\varepsilon_2,S,\Sigma)$, and global $L^2$ Heisenberg uncertainty principles (Sections 1, 3.1, and 5.2.2).
- [`UncertaintyL1L2.lean`](Papers/arxiv_1711_05418/UncertaintyL1L2.lean): Donoho–Stark inequality on $L^1 \cap L^2(\varepsilon_1,\varepsilon_2,S,\Sigma)$, Carlson and Nash inequalities, and $L^1 \cap L^2$ localized and global dispersion inequalities (Section 3.2, Theorem 1.1(2), Theorem B(2)).
- [`WaveletMultiplier.lean`](Papers/arxiv_1711_05418/WaveletMultiplier.lean): Wavelet multipliers $P_{\sigma,\phi,\psi}$ for $\sigma \in L^p$ ($1 \le p \le \infty$), boundedness, compactness, trace formula, Schatten $S_p$ estimates (Theorem C), set-multiplier uncertainty, and Equation `(4.5)` counterexamples (Section 2.3 and Section 4).
- [`PhaseSpaceOperator.lean`](Papers/arxiv_1711_05418/PhaseSpaceOperator.lean): Phase space restriction operator $L_{S,F} = E_S F_F E_S$, wavelet multiplier identity, trace formula, spectral decomposition, localization comparison (Proposition 5.3), spectral characterization of $L^2(\varepsilon,S,F)$, and finite eigenfunction approximation (Theorem D, Section 5.1).
- [`GapUncertainty.lean`](Papers/arxiv_1711_05418/GapUncertainty.lean): Dyadic orthonormal sequence with bounded dispersion product (Section 5.2.3, including an explicit Euclidean Schwartz radial bump witness) and the support-complement existence theorem (Lemma 5.12).
- [`ShapiroUncertainty.lean`](Papers/arxiv_1711_05418/ShapiroUncertainty.lean): Eigenfunction span localization, finite dimensionality of orthonormal systems in $L^2(\varepsilon_1,\varepsilon_2,S,F)$ (Theorem 5.7, Corollary 5.8), Shapiro's quantitative sum dispersion lower bound and unboundedness (Corollary 5.9, Theorem 5.10 / Theorem A(1), Corollary 5.11), strong uncertainty for orthonormal bases (Theorem 5.13 / Theorem A(2)), and the joint Euclidean non-vacuity witness `euclidean_phaseSpace_joint_witness`.
