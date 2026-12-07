# Can Balloons Produce Li-Fi? A Disaster Management Perspective (`arXiv:1712.04687v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of the mathematical definitions, geometric
specifications, signal-to-interference-plus-noise-ratio (SINR) formulas, and mean co-channel
interference theorems from *Can Balloons Produce Li-Fi? A Disaster Management Perspective*
(`arXiv:1712.04687v1`).

## Formalization Notes

The notes below record mathematical discrepancies identified during the Lean 4 formalization of
Atchutananda Surampudi, Sankalp Shirish Chapalgaonkar, and Paventhan Arumugam, *Can Balloons Produce
Li-Fi? A Disaster Management Perspective* (`arXiv:1712.04687v1`, compiled source
`paperballoon.tex`). Each item below is accompanied by a compiling Lean 4 counterexample on
canonical Poisson point process realizations (`Papers/arxiv_1712_04687/ErrataWitnesses.lean`) and
a proved amended statement (`Papers/arxiv_1712_04687/MeanInterference.lean`).

---

### 1. One-Sided vs. Two-Sided 1D Integration Domain in Lemma 1

- **Source location**: `arXiv:1712.04687v1`, Section III-B, Lemma 1 (p. 4) and its proof (Eq. (2)).
- **Note**: In the full-line 1D balloon network model (Fig. 2 and Eq. (1)), the tagged balloon sits
  at the origin, the victim photodiode lies at horizontal offset $z \ge 0$, and co-channel
  interferers $\psi \setminus \{0\}$ lie along the full line $\mathbb{R}$ at horizontal distances
  $r \ge z$ from the victim subject to the field-of-view (FOV) constraint $|r| \le h \tan(\theta_f)$,
  i.e., on the two-sided union $[-h \tan(\theta_f), -z] \cup [z, h \tan(\theta_f)]$. In the proof of
  Lemma 1 (Eq. (2)), the integration domain is restricted to the positive half-interval
  $\mathbb{S} = [z, h \tan(\theta_f)]$, omitting the symmetric negative interferer interval
  $[-h \tan(\theta_f), -z]$ and yielding half of the full-line 1D mean co-channel interference. In
  addition, the direct power-series representation
  ${}_2F_1(\tfrac{1}{2}, \beta; \tfrac{3}{2}; -\tan^2(\theta_f))$ requires $\theta_f \in [0, \pi / 4)$
  for unit-disk convergence ($|\tan(\theta_f)| < 1$), whereas Pfaff analytic continuation extends
  the closed form to all $\theta_f \in [0, \pi / 2)$.
- **Lean counterexample**: `Papers.arxiv_1712_04687.lemma1_two_sided_ne_lemma1Formula_witness`
  in `Papers/arxiv_1712_04687/ErrataWitnesses.lean` constructs a canonical homogeneous 1D Poisson
  random measure on $\mathbb{R}$ with unit intensity $\lambda = 1$, height $h = 1$, half-power
  semi-angle $\theta_h = \pi / 3$ ($\beta = 4$), FOV $\theta_f = \pi / 6 < \pi / 4$, and victim
  position $z = 0$, proving that the full-line mean co-channel interference equals twice
  `lemma1Formula` and is strictly unequal to `lemma1Formula 1 1 (π / 6) (pathLossExponent (π / 3)) 0`.
- **Amended theorems**: `Papers.arxiv_1712_04687.lemma1_one_sided` and `lemma1_one_sided_pfaff`
  formalize the exact one-sided integral over $[z, h \tan(\theta_f)]$, while
  `lemma1_two_sided_repaired`, `lemma1_two_sided_repaired_pfaff`,
  `lemma1_two_sided_repaired_translated`, and `lemma1_two_sided_repaired_translated_pfaff` prove
  the repaired two-sided 1D mean interference ($2 \cdot \mathrm{lemma1Formula}$ for
  $\theta_f \in [0, \pi / 4)$ and $2 \cdot \mathrm{lemma1PfaffFormula}$ for all
  $\theta_f \in [0, \pi / 2)$).

---

### 2. Omitted Factors in the Intermediate Polar Integral of Lemma 2

- **Source location**: `arXiv:1712.04687v1`, Section III-B, Proof of Lemma 2 (p. 4).
- **Note**: The closed-form statement of Lemma 2,
  $$\mathbb{E}(\mathcal{I}_x) = \lambda \left( \frac{\pi (h^2 + z^2)^{1 - \beta}}{\beta - 1} - \frac{\pi h^{2 - 2\beta} \cos^{2\beta - 2}(\theta_f)}{\beta - 1} \right),$$
  is exact for $0 \le z \le h \tan(\theta_f)$, $\theta_f \in [0, \pi / 2)$, $h > 0$, and $\beta > 1$.
  However, the intermediate equations in its proof write $f(x, y) = (x^2 + y^2 + h^2)^{-1}$
  (omitting the path-loss exponent $\beta$) and convert to polar coordinates as
  $$2\pi \int_z^{h \tan(\theta_f)} \frac{1}{r^2 + h^2}\,\mathrm{d}r,$$
  omitting the intensity $\lambda$, the polar Jacobian factor $r$, and the exponent $\beta$.
- **Lean counterexample**:
  `Papers.arxiv_1712_04687.lemma2_intermediate_polar_integral_ne_witness` in
  `Papers/arxiv_1712_04687/ErrataWitnesses.lean` evaluates both expressions on a canonical
  homogeneous 2D Poisson random measure on $\mathbb{R}^2$ at $\lambda = 1$, $h = 1$, $z = 0$,
  $\theta_f = \pi / 4$, and $\theta_h = \pi / 3$ ($\beta = 4$): the intermediate polar integral
  equals $\pi^2 / 2$, whereas the true 2D mean co-channel interference (and Lemma 2's stated
  formula) equals $7\pi / 24 \ne \pi^2 / 2$.
- **Amended theorems**: `Papers.arxiv_1712_04687.lemma2_mean_interference` and
  `lemma2_mean_interference_translated` in `Papers/arxiv_1712_04687/MeanInterference.lean` derive
  Lemma 2 directly from 2D polar integration with the radial Jacobian $r$ and integrand
  $\lambda r (r^2 + h^2)^{-\beta}$.

---

### 3. Inhomogeneous Intensity Factoring and Differentiated Integrand in Appendix A

- **Source location**: `arXiv:1712.04687v1`, Appendix A (Proof of Mean Interference, Eqs. (3)–(4),
  p. 5).
- **Note**:
  1. In Eq. (3), for a Poisson point process with spatially varying intensity $\lambda(x)$, the
     Laplace functional $\mathcal{L}_{\mathcal{I}_x}(s) = \mathbb{E}[e^{-s\mathcal{I}_x}]$ is written
     as $\exp\left(-\lambda(x) \int_{\mathbb{R}} (1 - e^{-s f(x)})\,\mathrm{d}x\right)$ with
     $\lambda(x)$ factored outside the integral as a function of the dummy integration variable $x$,
     which holds only when $\lambda(x) \equiv \lambda$ is constant; the general inhomogeneous
     Laplace functional is $\exp\left(-\int (1 - e^{-s f(x)}) \lambda(x)\,\mathrm{d}x\right)$.
  2. In Eq. (4), differentiating $\mathcal{L}_{\mathcal{I}_x}(s)$ with respect to $s$ omits the
     attenuation factor $e^{-s f(x)}$ inside the spatial integral
     $\int f(x) e^{-s f(x)} \lambda(x)\,\mathrm{d}x$ (though substituting $s = 0$ on the subsequent
     line recovers $\int \lambda(x) f(x)\,\mathrm{d}x$ because $e^0 = 1$).
- **Lean counterexamples**:
  - `Papers.arxiv_1712_04687.appendixA_eq3_inhomogeneous_counterexample` in
    `Papers/arxiv_1712_04687/ErrataWitnesses.lean` constructs an inhomogeneous 1D Poisson random
    measure with intensity $\lambda(x) = \mathbf{1}_{[-1, 1]}(x)$ and shows that at $s = 1$,
    $\mathbb{E}[e^{-\mathcal{I}}] < 1$ whereas evaluating the factored expression at $x_0 = 2$
    yields $\exp(0) = 1$.
  - `Papers.arxiv_1712_04687.appendixA_eq4_derivative_counterexample` in
    `Papers/arxiv_1712_04687/ErrataWitnesses.lean` shows that even for constant intensity
    $\lambda(x) \equiv 1$ at $s = 1 > 0$, $\mathbb{E}[\mathcal{I} e^{-\mathcal{I}}]$ is strictly
    less than $\exp\left(-\int_{\mathbb{R}} (1 - e^{-f(x)})\,\mathrm{d}x\right) \int_{\mathbb{R}} f(x)\,\mathrm{d}x$.
- **Amended theorems**: `Papers.arxiv_1712_04687.laplaceFunctional_cochannelInterference_real`,
  `hasDerivAt_laplaceFunctional_cochannelInterference`, and `theorem1_via_laplace` in
  `Papers/arxiv_1712_04687/CampbellLaplace.lean` prove the exact inhomogeneous Laplace functional
  for $s \ge 0$, its $s$-derivative for $s > 0$, and the $s \to 0^+$ limit recovering Theorem 1.

## Source & Attribution

- **Title**: *Can Balloons Produce Li-Fi? A Disaster Management Perspective*
- **Author(s)**: Atchutananda Surampudi, Sankalp Shirish Chapalgaonkar (printed as "Sankalp Sirish Chapalgaonkar" in `paperballoon.tex` / PDF), Paventhan Arumugam
- **Copyright**: Copyright © 2017 Atchutananda Surampudi, Sankalp Shirish Chapalgaonkar, Paventhan Arumugam (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1712.04687 (`arXiv:1712.04687v1`); arXiv cs.IT (2017)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized version**: `arXiv:1712.04687v1` (the sole submitted version on arXiv).
- **Mathematical scope**:
  - **Section I & Section IV**: Narrative introduction, emergency-response context (earthquakes and
    floods), and concluding future-work discussion contain no formal mathematical definitions or
    theorems.
  - **Section II (Fig. 1, Tables I–II)**: Formalizes the balloon physical dimensions (`90` cm
    base diameter, `45` cm basket height, `70` cm sheet radius, `30` cm transceiver pad diameter,
    `15` cm LED height, `10` cm wireless node dimensions), the 7-subsystem Philips Li-Fi hardware
    bill of materials (`16` total components, `6.6` kg total payload), and the 2D planar geometry on
    `EuclideanSpace ℝ (Fin 2)` (quarter-turn linear isometric symmetry, containment of the four
    transceiver pads inside the base disk, pairwise and central-reserve disjointness, and zero-sum
    horizontal center-of-mass balance).
  - **Section III (Eq. (1), Theorem 1, Lemmas 1–2) & Appendix A (Eqs. (3)–(4))**: Formalizes
    the effective Lambertian emission order $m = -\ln 2 / \ln(\cos \theta_h)$ (including the
    half-power identity $(\cos \theta_h)^m = 1/2$), path-loss exponent $\beta = m + 3$, photodiode
    field-of-view (FOV) indicator $\rho$, 1D and 2D optical channel kernels, co-channel
    interference $\mathcal{I}_x = \sum_{x \in \psi \setminus \{0\}} f(x)$, SINR $\gamma(z)$
    (including exact finite-configuration Dirac-sum evaluations), Campbell first-moment mean
    interference (Theorem 1), 1D hypergeometric evaluation (Lemma 1, both direct ${}_2F_1$ on
    $\theta_f \in [0, \pi / 4)$ and Pfaff-continued ${}_2F_1$ on all $\theta_f \in [0, \pi / 2)$,
    for both the one-sided interval $[z, h \tan \theta_f]$ and the repaired two-sided full line),
    2D polar-coordinate annular evaluation (Lemma 2), the inhomogeneous Laplace functional and
    $s$-derivative (Appendix A), and canonical `Λ.poissonLaw` non-vacuity witnesses.
  - **Discrepancies documented in `## Formalization Notes`**: Three mathematical discrepancies in
    `arXiv:1712.04687v1` (one-sided vs. two-sided 1D domain in Lemma 1, omitted factors in the
    intermediate polar integral of Lemma 2's proof, and inhomogeneous $\lambda(x)$ factoring /
    missing $e^{-s f(x)}$ in Appendix A Eqs. (3)–(4)) are documented in
    `## Formalization Notes`, repaired in `MeanInterference.lean`, and witnessed by
    compiling counterexamples in `ErrataWitnesses.lean`.

## Module Map

| Source Section / Item | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section II, Table I (dimensions of the balloon) | `Papers/arxiv_1712_04687/Defs.lean` | `BalloonDimensions`, `philipsBalloonDimensions`, `philipsBalloonDimensions_physicallyConsistent` |
| Section II, Table II (components used per balloon) | `Papers/arxiv_1712_04687/Defs.lean` | `BalloonHardwareSpec`, `philipsBalloonHardware`, `philipsBalloonHardware_totalPayload`, `philipsBalloonHardware_totalComponentCount` |
| Section II, Fig. 1 & Section II-A | `Papers/arxiv_1712_04687/BalloonGeometry.lean` | `balloonBaseDisk`, `centralReserveOpenDisk`, `transceiverPadCenter`, `wirelessNodeCenter`, `quarterTurnRotation`, `transceiverPad_subset_baseDisk`, `transceiverPad_disjoint_centralReserve`, `transceiverPad_pairwiseDisjoint`, `transceiverPadCenter_sum_zero` |
| Section III, Lambertian order $m$ & $\beta = m + 3$ | `Papers/arxiv_1712_04687/Defs.lean`, `Papers/arxiv_1712_04687/BalloonGeometry.lean` | `lambertianOrder`, `pathLossExponent`, `lambertianOrder_pos`, `three_lt_pathLossExponent`, `cos_rpow_lambertianOrder` |
| Section III-B, Figs. 2–3 & Eq. (1) | `Papers/arxiv_1712_04687/Defs.lean`, `Papers/arxiv_1712_04687/BalloonGeometry.lean` | `fovIndicator`, `signalGain1D`, `interfererKernel1D`, `signalGain2D`, `interfererKernel2D`, `cochannelInterference`, `sinr1D`, `sinr2D`, `cochannelInterference_finsetSum_dirac`, `sinr1D_finsetSum_dirac`, `sinr2D_finsetSum_dirac` |
| Section III-B, Theorem 1 | `Papers/arxiv_1712_04687/CampbellLaplace.lean` | `theorem1_general`, `theorem1_real`, `theorem1_euclidean2` |
| Section III-B, Lemma 1 & Eq. (2) | `Papers/arxiv_1712_04687/MeanInterference.lean` | `lemma1_one_sided`, `lemma1_one_sided_pfaff`, `lemma1_two_sided_repaired`, `lemma1_two_sided_repaired_pfaff`, `lemma1_two_sided_repaired_translated`, `lemma1_two_sided_repaired_translated_pfaff` |
| Section III-B, Lemma 2 | `Papers/arxiv_1712_04687/MeanInterference.lean` | `lemma2_mean_interference`, `lemma2_mean_interference_translated` |
| Appendix A, Eqs. (3)–(4) | `Papers/arxiv_1712_04687/CampbellLaplace.lean` | `laplaceFunctional_cochannelInterference_real`, `hasDerivAt_laplaceFunctional_cochannelInterference`, `theorem1_via_laplace` |
| Intended-domain Poisson witnesses | `Papers/arxiv_1712_04687/MeanInterference.lean` | `exists_libnet_1d_poisson_witness`, `exists_libnet_2d_poisson_witness` |
| Counterexamples for `## Formalization Notes` | `Papers/arxiv_1712_04687/ErrataWitnesses.lean` | `lemma1_two_sided_ne_lemma1Formula_witness`, `lemma2_intermediate_polar_integral_ne_witness`, `appendixA_eq3_inhomogeneous_counterexample`, `appendixA_eq4_derivative_counterexample` |

## Building

From this package directory:

```bash
lake build Papers_arxiv_1712_04687
```
