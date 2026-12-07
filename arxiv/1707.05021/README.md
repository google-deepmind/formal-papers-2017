# Formalization of `arXiv:1707.05021v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Strong Local Nondeterminism of Spherical Fractional Brownian Motion*
- **Author(s)**: Xiaohong Lan, Yimin Xiao
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1707.05021v2 (`arXiv:1707.05021v2`, revised 2017-11-16; v1 submitted 2017-07-17); arXiv math.ST (2017)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and this README (including [Formalization Notes](#formalization-notes)) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization establishes the definitions, angular power spectrum estimates, covariance positive semidefiniteness, existence of spherical fractional Brownian motion (SFBM), spherical harmonic RKHS lower bounds, quadratic-form expansion, and strong local nondeterminism (SLND) from Lan and Xiao (`arXiv:1707.05021v2`, `main.tex`) **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

Three statement discrepancies in the source preprint are documented in [Formalization Notes](#formalization-notes) and formalized with explicit counterexamples under standard Lean axioms in [`ErrataWitnesses.lean`](Papers/arxiv_1707_05021/ErrataWitnesses.lean), alongside the sharp repaired theorems for all $0 < H < 1/2$:

- **Theorem 2.2 (Eq. (9))**: The raw angular power spectrum `angularPowerSpectrum H ℓ` ($d_\ell$, Eq. (7)) is strictly negative for all $\ell \ge 1$ when $0 < H < 1/2$, while at $H = 1/2$ it satisfies $d_1 = -\pi/4 < 0$ and $d_{2k} = 0$ for all $k \ge 1$. The sharp repaired bounds `signedAngularPowerSpectrum_bounds` and `angularPowerSpectrum_neg_bounds` hold for the sign-corrected spectrum $d_0^{\mathrm{spec}} = d_0$, $d_\ell^{\mathrm{spec}} = -d_\ell$ ($\ell \ge 1$) across all $0 < H < 1/2$.
- **Eq. (20)**: Substituting the unnegated raw spectrum `angularPowerSpectrum H ℓ` yields the negative of the mean squared linear prediction error; with `signedAngularPowerSpectrum H ℓ`, Eq. (20) holds identically for all $0 < H < 1/2$ (`integral_linear_comb_sq_eq_tsum_s2Harmonic`).
- **Theorem 3.2 (Eq. (18))**: Fails at the Brownian endpoint $H = 1/2$, where Lévy spherical Brownian motion satisfies $B(x) + B(-x) = B(-N)$ almost surely (`sfbm_half_antipodal_ae_eq`), giving $\mathrm{Var}(B(x) \mid B(-x), B(-N)) = 0$ almost surely for $x = (1, 0, 0)$ despite minimum separation $\pi / 2 > 0$. The sharp SLND theorem (`slnd_of_lt_half` and `integral_slnd_of_lt_half`) holds for every SFBM with $0 < H < 1/2$.

Note also that Eq. (20) and Theorem 3.2 are proved directly from `IsSphericalFractionalBrownianMotion`, the Legendre series expansion of $d_{\mathbb{S}^2}(u, v)^{2H}$, and the spherical harmonic addition theorem, without needing the infinite stochastic Karhunen–Loève series Eq. (4) from Istas (2006) as an intermediate axiom.

## Module Structure

| Module | Contents |
| :--- | :--- |
| [`Defs.lean`](Papers/arxiv_1707_05021/Defs.lean) | $\mathbb{S}^2 \subset \mathbb{R}^3$, geodesic distance $d_{\mathbb{S}^2}$, `IsSphericalFractionalBrownianMotion` (Definition 2.1, Eqs. (2)–(3)), covariance & variogram identities, `angularPowerSpectrum` (Eq. (7)), `signedAngularPowerSpectrum`, polar reduction (Eq. (10)), antipodal identities, and `s2Harmonic` |
| [`PowerSpectrum.lean`](Papers/arxiv_1707_05021/PowerSpectrum.lean) | $[-1, 1]$ Legendre integral form, positivity $d_0 > 0$, exact $H = 1/2$ values ($d_0 = \pi$, $d_1 = -\pi/4$, $d_{2k} = 0$), Legendre Laplace transforms (`legendreCosLaplace`, `legendreSinLaplace`), and strict negativity $d_\ell < 0$ for $\ell \ge 1$ and $0 < H < 1/2$ |
| [`PowerSpectrumBounds.lean`](Papers/arxiv_1707_05021/PowerSpectrumBounds.lean) | Sharp two-sided bounds $\Theta(\ell^{-(2H+2)})$ for `signedAngularPowerSpectrum` on $0 < H < 1/2$ (`signedAngularPowerSpectrum_bounds`, `angularPowerSpectrum_neg_bounds`) and weighted summability $\sum_\ell (2\ell + 1)|d_\ell| < \infty$ |
| [`LocalNondeterminism.lean`](Papers/arxiv_1707_05021/LocalNondeterminism.lean) | Lemma 3.1 (Eq. (17)), harmonic quadratic-form identity (Eq. (20)), positive semidefiniteness (`isCovarianceKernel_sfbmCov`) & SFBM existence (`exists_sfbm`) for $0 < H \le 1/2$, and Theorem 3.2 (Eq. (18)) on $0 < H < 1/2$ |
| [`ErrataWitnesses.lean`](Papers/arxiv_1707_05021/ErrataWitnesses.lean) | Disproofs and explicit counterexamples under standard Lean axioms for literal Theorem 2.2 (Eq. (9)), raw-spectrum Eq. (20), and Theorem 3.2 (Eq. (18)) at $H = 1/2$, paired with the standing non-vacuity witness `nonempty_sfbm_half` |

## Source-to-Lean Correspondence

All declarations live inside `namespace Papers.arxiv_1707_05021`.

| Source item (`arXiv:1707.05021v2`, `main.tex`) | Lean declaration(s) | Status |
| :--- | :--- | :--- |
| Definition 2.1 (Eqs. (2)–(3), lines 205–217) | `IsSphericalFractionalBrownianMotion`, `covariance_eval`, `integral_linear_comb_sq_eq_variogram_sum` | Formalized |
| SFBM existence on $H \in (0, 1/2]$ (lines 221–226, citing Istas 2005) | `isCovarianceKernel_sfbmCov`, `exists_sfbm` | Formalized |
| Angular power spectrum Eq. (7) & Eq. (10) (lines 294–298, 366–369) | `angularPowerSpectrum`, `signedAngularPowerSpectrum`, `angularPowerSpectrum_eq_integral` | Formalized |
| Theorem 2.2 (Eq. (9), lines 346–359) | `signedAngularPowerSpectrum_bounds`, `angularPowerSpectrum_neg_bounds`, `not_apsBound_of_Ioc`, `not_apsBound_uniform`, `not_apsBound_abs_at_half` | Repaired on $0 < H < 1/2$; literal form disproved (see [Formalization Notes](#formalization-notes)) |
| Lemma 3.1 (Eq. (17), lines 579–592) | `sphericalHarmonic_rkhs_series_summable`, `sphericalHarmonic_rkhs_lower_bound_of_sep`, `sphericalHarmonic_rkhs_lower_bound_of_spectrum_bounds` | Formalized |
| Eq. (20) (lines 651–667) | `integral_linear_comb_sq_eq_tsum_s2Harmonic`, `not_eq2_raw_angularPowerSpectrum` | Repaired sign for $\ell \ge 1$; raw sign disproved (see [Formalization Notes](#formalization-notes)) |
| Theorem 3.2 (Eq. (18), lines 598–611) | `slnd_of_lt_half`, `integral_slnd_of_lt_half`, `sfbm_half_antipodal_ae_eq`, `condVar_half_equator_ae_eq_zero`, `not_slnd_at_half`, `not_slnd_exists_half_counterexample`, `not_integral_slnd_at_half` | Repaired & generalized to all $n \in \mathbb{N}$ on $0 < H < 1/2$; $H = 1/2$ disproved (see [Formalization Notes](#formalization-notes)) |

## Verification

Build, lint, module-system hygiene, and axiom checks pass under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

```bash
lake build --no-ansi -q Papers_arxiv_1707_05021
```

## Formalization Notes

This section documents mathematical discrepancies identified during the formalization of Xiaohong Lan and Yimin Xiao, *Strong Local Nondeterminism of Spherical Fractional Brownian Motion* (`arXiv:1707.05021v2`, revised 2017-11-16; v1 submitted 2017-07-17; `main.tex`). Every item below is backed by formal disproofs and counterexamples under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in [`ErrataWitnesses.lean`](Papers/arxiv_1707_05021/ErrataWitnesses.lean) together with sharp repaired theorems in [`PowerSpectrum.lean`](Papers/arxiv_1707_05021/PowerSpectrum.lean), [`PowerSpectrumBounds.lean`](Papers/arxiv_1707_05021/PowerSpectrumBounds.lean), and [`LocalNondeterminism.lean`](Papers/arxiv_1707_05021/LocalNondeterminism.lean).

### 1. Sign and $H = 1/2$ Endpoint in Theorem 2.2 (Eq. (9))

- **Location**: `main.tex:346-359` (`arXiv:1707.05021v2`), together with Eq. (7) (`main.tex:294-298`) and the proof steps Eq. (11) (`main.tex:398-401`) and Eq. (16) (`main.tex:538-541`).
- **Source statement**: For $H \in (0, 1/2]$, there exists a constant $K_1$ such that $K_1^{-1} \le d_0 \le K_1$ and $K_1^{-1} \ell^{-(2H+2)} \le d_\ell \le K_1 \ell^{-(2H+2)}$ for all $\ell \ge 1$, where $d_\ell = \frac{1}{2\pi}\int_{\mathbb{S}^2} d_{\mathbb{S}^2}(x, N)^{2H} P_\ell(\langle x, N\rangle)\,d\sigma(x)$.
- **Mathematical discrepancy**:
  1. **Missing minus sign for $\ell \ge 1$**: For every $0 < H < 1/2$ and every $\ell \ge 1$, the integral `angularPowerSpectrum H ℓ` is strictly negative (`angularPowerSpectrum_neg_of_lt_half`), and at $H = 1/2$ one has $d_1 = -\pi/4 < 0$ (`angularPowerSpectrum_one_half`). Since $d_0 > 0$ (`angularPowerSpectrum_zero_pos`), $d_0 \le K_1$ forces $K_1 > 0$, contradicting $K_1^{-1} \ell^{-(2H+2)} \le d_\ell$ at $\ell = 1$ for every $H \in (0, 1/2]$. (In the source proof, the sign flip occurs when Eq. (11) applies a pointwise inequality under an oscillatory integral against $\sin((\ell + 1/2)\varphi)$, and when Eq. (16) drops the overall minus sign from the closed contour relation $\int_{\mathcal{C}} = -\lim_{\epsilon \to 0} \int_{\mathcal{L}_1 + \mathcal{C}_1 + \mathcal{L}_2 + \mathcal{C}_2}$.)
  2. **Failure at the Brownian endpoint $H = 1/2$**: Even if $d_\ell$ is replaced by $|d_\ell|$ (or $-d_\ell$), all even modes $\ell = 2k \ge 2$ vanish identically at $H = 1/2$: $d_{2k}(1/2) = 0$ (`angularPowerSpectrum_half_even_eq_zero`), because $\arccos x = \pi / 2 - \arcsin x$ is constant plus odd on $[-1, 1]$ while $P_{2k}$ is even and orthogonal to $1$ for $k \ge 1$.
- **Formal disproofs (under standard Lean axioms)**:
  - `Papers.arxiv_1707_05021.not_apsBound_of_Ioc`: disproves the literal two-sided bounds of Eq. (9) for each individual $H \in (0, 1/2]$.
  - `Papers.arxiv_1707_05021.not_apsBound_uniform`: disproves the $H$-uniform version across $(0, 1/2]$.
  - `Papers.arxiv_1707_05021.not_apsBound_abs_at_half`: disproves the $\ell^{-(2H+2)}$ lower bound at $H = 1/2$ even for $|d_\ell|$ (using $d_2(1/2) = 0$).
- **Sharp repair**: Defining the sign-corrected spectral sequence `signedAngularPowerSpectrum H ℓ` ($d_0$ for $\ell = 0$, $-d_\ell$ for $\ell \ge 1$), `Papers.arxiv_1707_05021.signedAngularPowerSpectrum_bounds` (equivalently `angularPowerSpectrum_neg_bounds`) proves the two-sided $\Theta(\ell^{-(2H+2)})$ bounds for all $0 < H < 1/2$ via the real-variable Legendre Laplace transform (`PowerSpectrum.lean`, `PowerSpectrumBounds.lean`).

### 2. Raw-Spectrum Sign in Eq. (20)

- **Location**: `main.tex:651-667` (`arXiv:1707.05021v2`), using Eq. (7) (`main.tex:294-298`).
- **Source statement**: $\mathbb{E}[(B(x) - \sum_{j=1}^n \gamma_j B(x_j))^2] = \pi \sum_{\ell=0}^\infty \sum_{m=-\ell}^\ell d_\ell |Y_{\ell m}(x) - \sum_{j=0}^n \gamma_j Y_{\ell m}(x_j)|^2$ with $x_0 = N$ and $\gamma_0 = 1 - \sum_{j=1}^n \gamma_j$.
- **Mathematical discrepancy**: Because the $\ell = 0$ harmonic $Y_{00}$ is constant and $\sum_{j=0}^n \gamma_j = 1$, the $\ell = 0$ summand vanishes identically; for $\ell \ge 1$, raw $d_\ell < 0$ for all $0 < H < 1/2$, so inserting raw `angularPowerSpectrum H ℓ` yields the negative of the left-hand side whenever the right-hand side is nonzero (for instance at $n = 1$, $x = -N$, $x_1 = N$, $\gamma_1 = 0$, where $\mathbb{E}[B(-N)^2] = \pi^{2H} > 0$ while the raw series gives $-\pi^{2H} < 0$).
- **Formal disproof and repair**:
  - Disproof: `Papers.arxiv_1707_05021.not_eq2_raw_angularPowerSpectrum`.
  - Sharp repair: `Papers.arxiv_1707_05021.integral_linear_comb_sq_eq_tsum_s2Harmonic` proves Eq. (20) identically for all $0 < H < 1/2$ using `signedAngularPowerSpectrum H ℓ` ($-d_\ell$ for $\ell \ge 1$).

### 3. Failure of Strong Local Nondeterminism (Theorem 3.2, Eq. (18)) at $H = 1/2$

- **Location**: `main.tex:598-611` (Theorem 3.2, Eq. (18), `arXiv:1707.05021v2`).
- **Source statement**: For any SFBM $B$ of Hurst index $H \in (0, 1/2]$, there exists $K_2 > 0$ depending only on $H$ such that for all integers $n \ge 1$ and all $x, x_1, \dots, x_n \in \mathbb{S}^2$,
  $\mathrm{Var}(B(x) \mid B(x_1), \dots, B(x_n)) \ge K_2 \min_{0 \le k \le n} d_{\mathbb{S}^2}(x, x_k)^{2H}$ almost surely, where $x_0 = N$.
- **Mathematical discrepancy**: At the Brownian endpoint $H = 1/2$ (Lévy spherical Brownian motion), genuine SFBMs exist (`nonempty_sfbm_half`), and the variogram $d_{\mathbb{S}^2}(u, v)$ together with $d_{\mathbb{S}^2}(-u, v) = \pi - d_{\mathbb{S}^2}(u, v)$ and $B(N) = 0$ a.s. implies the deterministic linear relation
  $$B(x) + B(-x) = B(-N) \quad \text{almost surely}$$
  for every $x \in \mathbb{S}^2$ (`sfbm_half_antipodal_ae_eq`). Taking $x = (1, 0, 0) \in \mathbb{S}^2$, $n = 2$, $x_1 = -x = (-1, 0, 0)$, and $x_2 = -N = (0, 0, -1)$ gives positive minimum distance $\min_{0 \le k \le 2} d_{\mathbb{S}^2}(x, x_k) = \pi / 2 > 0$ whereas $B(x) = -B(x_1) + B(x_2)$ a.s., forcing $\mathrm{Var}(B(x) \mid B(x_1), B(x_2)) = 0$ almost surely (`condVar_half_equator_ae_eq_zero`). Consequently, no $K_2 > 0$ can satisfy Eq. (18) at $H = 1/2$.
- **Formal disproofs and standing-hypothesis non-vacuity witness (under standard Lean axioms)**:
  - Standing witness: `Papers.arxiv_1707_05021.nonempty_sfbm_half` (constructed via `exists_sfbm`).
  - Disproofs: `Papers.arxiv_1707_05021.not_slnd_at_half`, `Papers.arxiv_1707_05021.not_slnd_exists_half_counterexample`, and `Papers.arxiv_1707_05021.not_integral_slnd_at_half`.
- **Sharp repair**: `Papers.arxiv_1707_05021.slnd_of_lt_half` and `Papers.arxiv_1707_05021.integral_slnd_of_lt_half` establish Theorem 3.2 unconditionally for all $0 < H < 1/2$ and all $n \in \mathbb{N}$ (including all $n \ge 1$).
