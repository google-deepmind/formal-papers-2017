# Miyachi's Theorem for the Quaternion Fourier Transform (`arXiv:1711.07519v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Youssef El Haoui and Said Fahlaoui, *"Miyachi's Theorem for the Quaternion Fourier Transform"* (`arXiv:1711.07519v2`; published in *Circuits, Systems, and Signal Processing*, 2019, DOI `10.1007/s00034-019-01243-6`).

## Scope

- **Scope**: Formalizes all compiled mathematical definitions, lemmas, examples, theorems, and corollaries of `main.tex` (Sections 2–4: Quaternion Algebra & `L¹ + L^∞` spaces, Two-Sided Quaternion Fourier Transform properties, Complex Entire Log-Growth Lemma, Miyachi's Theorem across all three regimes `α * β > π²`, `α * β = π²`, and `α * β < π²`, Example 4.3, Hardy's Uncertainty Principle with counterexamples and adjusted formulations, and Cowling–Price's Uncertainty Principle), together with non-vacuity witnesses on concrete quaternion signals.

## Formalization Notes

Compiled source checked: `main.tex` (`arXiv:1711.07519v2`, updated 2019-09-18; published in *Circuits, Systems, and Signal Processing*, 2019, DOI `10.1007/s00034-019-01243-6`).

### 1. Corollary 4.4 (`main.tex:457-470`): Squared-Modulus Exponent Mismatch in Decay Conditions (i)–(ii)

- **Compiled statement**: Corollary 4.4 (*Hardy's uncertainty principle for the QFT*, `main.tex`, lines 461–462) states the spatial and frequency decay hypotheses with squared norms:
  $$|f(\mathbf{x})|^2 < C e^{-\alpha |\mathbf{x}|^2}, \qquad |\mathcal{F}\{f\}(\mathbf{y})|^2 < C' e^{-\beta |\mathbf{y}|^2},$$
  and claims vanishing a.e. when $\alpha \beta > \pi^2$ and Gaussian characterization $f(\mathbf{x}) = C_0 e^{-\alpha |\mathbf{x}|^2}$ when $\alpha \beta = \pi^2$.
- **Note**: Taking square roots shows that the literal hypotheses correspond to $|f(\mathbf{x})|_Q < \sqrt{C}\, e^{-(\alpha/2)|\mathbf{x}|^2}$ and $|\mathcal{F}\{f\}(\mathbf{y})|_Q < \sqrt{C'}\, e^{-(\beta/2)|\mathbf{y}|^2}$ (half the exponential decay rates), whereas the proof (`main.tex`, lines 471–473) treats the hypotheses as first-power bounds $|f(\mathbf{x})|_Q \le C e^{-\alpha |\mathbf{x}|^2}$ and $|\mathcal{F}\{f\}(\mathbf{y})|_Q \le C' e^{-\beta |\mathbf{y}|^2}$. Under the literal squared-modulus conditions, the true critical threshold is $\alpha \beta = 4\pi^2$ rather than $\alpha \beta = \pi^2$:
  1. **Critical counterexample ($\alpha \beta = \pi^2$)**: Taking $\alpha = \beta = \pi$ and $f(\mathbf{x}) = e^{-(\pi/2)|\mathbf{x}|^2} \in L^1(\mathbb{R}^2, \mathbb{H})$, we have $|f(\mathbf{x})|_Q^2 = e^{-\pi |\mathbf{x}|^2} < 2 e^{-\pi |\mathbf{x}|^2}$ and $\mathcal{F}\{f\}(\mathbf{y}) = 2 e^{-2\pi |\mathbf{y}|^2}$, so $|\mathcal{F}\{f\}(\mathbf{y})|_Q^2 = 4 e^{-4\pi |\mathbf{y}|^2} < 5 e^{-\pi |\mathbf{y}|^2}$, yet $f$ is not a.e. equal to $C_0 e^{-\pi |\mathbf{x}|^2}$ for any $C_0 \in \mathbb{H}$. Formalized in `Papers.arxiv_1711_07519.erratum_hardy_squared_bound_critical_counterexample`.
  2. **Supercritical counterexample ($\alpha \beta > \pi^2$)**: Taking $\alpha = \beta = 4$ ($\alpha \beta = 16 > \pi^2$) and $f(\mathbf{x}) = e^{-2|\mathbf{x}|^2} \in L^1(\mathbb{R}^2, \mathbb{H})$, we have $|f(\mathbf{x})|_Q^2 = e^{-4|\mathbf{x}|^2} < 2 e^{-4|\mathbf{x}|^2}$ and $\mathcal{F}\{f\}(\mathbf{y}) = (\pi/2) e^{-(\pi^2/2)|\mathbf{y}|^2}$ with $\pi^2/2 > 4$, so $|\mathcal{F}\{f\}(\mathbf{y})|_Q^2 = (\pi^2/4) e^{-\pi^2 |\mathbf{y}|^2} < 3 e^{-4|\mathbf{y}|^2}$, yet $f$ does not vanish almost everywhere. Formalized in `Papers.arxiv_1711_07519.erratum_hardy_squared_bound_supercritical_counterexample`.
- **Adjusted formulations formalized**:
  - `Papers.arxiv_1711_07519.hardy_uncertainty_qft` (and `hardy_uncertainty_qft_strict`): restores the first-power bounds $\|f(\mathbf{x})\| \le C e^{-\alpha \|\mathbf{x}\|^2}$ and $\|\mathcal{F}\{f\}(\mathbf{y})\| \le C' e^{-\beta \|\mathbf{y}\|^2}$ matching the proof at lines 471–473, under which all three regimes around $\alpha \beta = \pi^2$ hold.
  - `Papers.arxiv_1711_07519.hardy_uncertainty_qft_squared`: keeps the squared-modulus bounds $\|f(\mathbf{x})\|^2 \le C e^{-\alpha \|\mathbf{x}\|^2}$ and $\|\mathcal{F}\{f\}(\mathbf{y})\|^2 \le C' e^{-\beta \|\mathbf{y}\|^2}$ and proves the sharp three-regime dichotomy around the corrected threshold $\alpha \beta = 4\pi^2$ with critical extremal $C_0 e^{-(\alpha/2)\|\mathbf{x}\|^2}$.

### 2. Corollary 4.4 (`main.tex:461-467`): Strict vs. Non-Strict Inequality in the Critical Case $\alpha \beta = \pi^2$

- **Compiled statement**: With first-power strict inequalities $|f(\mathbf{x})|_Q < C e^{-\alpha |\mathbf{x}|^2}$ and $|\mathcal{F}\{f\}(\mathbf{y})|_Q < C' e^{-\beta |\mathbf{y}|^2}$ for fixed $C, C' > 0$, item (2) states that when $\alpha \beta = \pi^2$, $f$ is a constant quaternion multiple of $e^{-\alpha |\mathbf{x}|^2}$.
- **Mathematical note**: While every solution for fixed $C, C' > 0$ has the form $C_0 e^{-\alpha |\mathbf{x}|^2}$ (`Papers.arxiv_1711_07519.hardy_uncertainty_qft_strict`), conversely an arbitrary multiple $C_0 e^{-\alpha |\mathbf{x}|^2}$ satisfies the strict bounds only when $\|C_0\| < \min(C, (\alpha/\pi) C')$, whereas non-strict bounds (`Papers.arxiv_1711_07519.hardy_uncertainty_qft`, matching line 473 of the proof) hold for every $C_0 \in \mathbb{H}$ with $C = \|C_0\| + 1$ and $C' = (\pi/\alpha)\|C_0\| + 1$.

## Source & Attribution

- **Title**: *Miyachi's Theorem for the Quaternion Fourier Transform*
- **Author(s)**: Youssef El Haoui, Said Fahlaoui
- **Copyright**: Copyright © 2017 Youssef El Haoui, Said Fahlaoui (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1711.07519 (`arXiv:1711.07519v2`); DOI: https://doi.org/10.1007/s00034-019-01243-6; Circuits, Systems, and Signal Processing, 2019
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture (`namespace Papers.arxiv_1711_07519`)

- [`Papers/arxiv_1711_07519/QuaternionQFT.lean`](Papers/arxiv_1711_07519/QuaternionQFT.lean): Sections 2–3 — Clifford algebra isomorphism `ℍ ≃ₐ[ℝ] CliffordAlgebra (CliffordAlgebraQuaternion.Q (-1 : ℝ) (-1 : ℝ))`, vector norm/anticommutator identities, `MemL1AddLInfty` (`L¹ + L^∞`) Banach-sum API, `L²` QFT inversion (`twoSidedQFT_inversion_L2`), dilation scaling (`twoSidedQFT_scaling`), anisotropic and isotropic quaternion Gaussian QFTs (`twoSidedQFT_anisotropicGaussian`, `twoSidedQFT_isotropicGaussian`), and polynomial-Gaussian QFT degree preservation (`twoSidedQFT_mvPolynomial_mul_gaussian`).
- [`Papers/arxiv_1711_07519/EntireLogLemma.lean`](Papers/arxiv_1711_07519/EntireLogLemma.lean): Lemma 4.1 — 1D and 2D entire function constancy under `|h(z)| ≤ A exp(B ‖Re z‖²)` and `log⁺ |h(y)| ∈ L¹(ℝ²)` (`entire_const_of_re_sq_growth_and_posLog_integrable`), plus sharpness witness (`entire_re_sq_growth_and_posLog_sharpness`).
- [`Papers/arxiv_1711_07519/ComplexFourierLaplace.lean`](Papers/arxiv_1711_07519/ComplexFourierLaplace.lean): Complexified 2D Fourier–Laplace transform `fourierLaplace2` under `exp(π ‖x‖²) • φ ∈ L¹ + L^∞`, analyticity on `ℂ²`, growth bound `K exp(π ‖z‖²)`, complex 2D Miyachi theorem at `α = β = π` (`complex_miyachi_pi`), and critical Gaussian benchmark (`complex_miyachi_pi_benchmark_gaussian`).
- [`Papers/arxiv_1711_07519/SubcriticalHermite.lean`](Papers/arxiv_1711_07519/SubcriticalHermite.lean): 1D and 2D Hermite–Gaussian Schwartz functions (`hermitePhi1D`, `hermitePhi2D`, `hermitePhi2DSchwartz`), `ℝ`-linear independence (`linearIndependent_hermitePhi2D`), and the unified subcritical QFT family (`exists_subcritical_qft_family`) for `α * β < π²`.
- [`Papers/arxiv_1711_07519/MiyachiTheorem.lean`](Papers/arxiv_1711_07519/MiyachiTheorem.lean): Theorem 4.2 — Miyachi's theorem for the two-sided QFT in the normalized critical case (`miyachi_qft_pi`), general critical case (`miyachi_qft_critical`, `miyachi_qft_critical_of_continuous`), supercritical vanishing (`miyachi_qft_supercritical`), subcritical infinite family (`miyachi_qft_subcritical`), combined theorem (`miyachi_theorem_qft`), and critical non-vacuity witness (`miyachi_qft_critical_gaussian_witness`).
- [`Papers/arxiv_1711_07519/UncertaintyCorollaries.lean`](Papers/arxiv_1711_07519/UncertaintyCorollaries.lean): Example 4.3 (`example_critical_gaussian`), Corollary 4.4 formalization note counterexamples (`erratum_hardy_squared_bound_critical_counterexample`, `erratum_hardy_squared_bound_supercritical_counterexample`) and adjusted formulations (`hardy_uncertainty_qft`, `hardy_uncertainty_qft_strict`, `hardy_uncertainty_qft_squared`), Corollary 4.5 (`cowling_price_uncertainty_qft`, `cowling_price_qft_critical_eq_zero`), and critical non-vacuity witnesses (`hardy_qft_critical_witness`, `cowling_price_qft_critical_witness`).

## Source-to-Lean Correspondence

| Compiled TeX Item | Lean Declaration (`Papers.arxiv_1711_07519`) | Status |
|:--- |:--- |:--- |
| Eq. (2.1)–(2.3) (`main.tex:149-182`) | `cliffordZeroTwoEquiv`, `vecToQuat_sq`, `inner_eq_neg_half_vecToQuat_anticomm` | Formalized |
| `L¹ + L^∞` space (`main.tex:193`) | `MemL1AddLInfty`, `integrable_of_exp_sq_smul_memL1AddLInfty` | Formalized |
| Definition 3.1 (`main.tex:201-208`) | `PaperLib.Quaternion.twoSidedQFT` (from `PaperLib.Analysis.Fourier.QuaternionFourier`) | Formalized |
| Lemma 3.2 (`main.tex:209-215`) | `twoSidedQFT_inversion_L2` | Formalized |
| Lemma 3.3 (`main.tex:218-224`) | `twoSidedQFT_scaling` | Formalized |
| Lemma 3.4 (`main.tex:236-245`) | `twoSidedQFT_anisotropicGaussian`, `twoSidedQFT_isotropicGaussian` | Formalized |
| Lemma 3.5 (`main.tex:260-268`) | `twoSidedQFT_mvPolynomial_mul_gaussian` | Formalized |
| Lemma 4.1 (`main.tex:273-282`) | `entire_const_of_re_sq_growth_and_posLog_integrable` | Formalized |
| Theorem 4.2 (`main.tex:286-304`) | `miyachi_theorem_qft`, `miyachi_qft_supercritical`, `miyachi_qft_critical`, `miyachi_qft_subcritical` | Formalized |
| Example 4.3 (`main.tex:445-455`) | `example_critical_gaussian` | Formalized |
| Corollary 4.4 (`main.tex:457-470`) | `hardy_uncertainty_qft`, `hardy_uncertainty_qft_strict`, `hardy_uncertainty_qft_squared` | Repaired (see `## Formalization Notes`) |
| Corollary 4.5 (`main.tex:479-491`) | `cowling_price_uncertainty_qft`, `cowling_price_qft_critical_eq_zero` | Formalized |
