# Full-duplex Multi-Antenna Relay Assisted Cooperative Non-Orthogonal Multiple Access

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of `arXiv:1708.03919v1` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Full-duplex Multi-Antenna Relay Assisted Cooperative Non-Orthogonal Multiple Access*
- **Author(s)**: Zahra Mobini, Mohammadali Mohammadi, Himal A. Suraweera, Zhiguo Ding
- **Copyright**: Copyright © 2017 Zahra Mobini, Mohammadali Mohammadi, Himal A. Suraweera, Zhiguo Ding (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1708.03919 (`arXiv:1708.03919v1`); arXiv cs.IT (2017)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All mathematical definitions, channel-law derivations, PPP nearest-user derivations, propositions,
corollaries, integral identities, Gauss-Chebyshev convergence theorems, and structural comparisons
in `arXiv:1708.03919v1` are formalized under standard Lean axioms in
`namespace Papers.arxiv_1708_03919`:

- **Section II — System Model, Signal Equations, and Matrix Beamforming**
  (`Papers/arxiv_1708_03919/SystemModel.lean`):
  - Planar polar coordinate geometry on `EuclideanSpace ℝ (Fin 2)` (`polarPoint`), the near-user
    disc $D_n$ of radius $R_1$ (`nearUserDisc`), the far-user annulus $D_f$ between radii $R_2$
    and $R_3$ (`farUserRing`), the planar law-of-cosines relay-to-user Euclidean distance
    $\sqrt{R_1^2 + r^2 - 2 R_1 r \cos(\theta_r - \theta)}$ (`relayUserDist`,
    `dist_polarPoint_eq_relayUserDist`), and circular decode-and-forward relay deployment and
    minimum-distance selection (`circularRelayPoint`, `minRelayDist`,
    `exists_relay_eq_minRelayDist`, `dist_circularRelayPoint_le_iff_cos_le`,
    `dist_circularRelayPoint_eq_minRelayDist_iff_forall_cos_le`, Eq. (12)).
  - Downlink NOMA superposition coding and signal equations (`nomaSuperposition`,
    `relayTransmitSignal`, `relayReceivedSignal`, `relayCombinedSignal`, `nearReceivedSignal`,
    `farReceivedSignal`, Eqs. (1)–(4), (6), (9)) and received SINR/SNR formulas at the full-duplex
    relay (`relaySINR`, Eq. (5)), near user decoding the far user's message (`nearDecodeFarSINR`,
    Eq. (7)), near user decoding its own message after successive interference cancellation
    (`nearDecodeOwnSINR`, Eq. (8)), and far user (`farUserSNR`, Eq. (10)).
  - Maximal ratio combining (`mrcBeamformer`, `mrcBeamformer_is_optimal`) on
    `EuclideanSpace ℂ (Fin N_R)` and matrix-level transmit zero-forcing (`effectiveSIChannel`,
    `tzfProjMatrix`, `tzfProj`, `tzfBeamformer`, `tzfBeamformerOfMatrix`) on
    `EuclideanSpace ℂ (Fin N_T)`, proving exact self-interference cancellation
    (`inner_mrcBeamformer_H_RR_tzfBeamformerOfMatrix`, `relaySINR_mrc_tzf_matrix`), feasibility
    for $N_T > 1$ (`exists_unit_ortho_of_one_lt`), and global Cauchy-Schwarz optimality for the
    constrained beamforming problem (Eq. (11), `tzfBeamformerOfMatrix_is_optimal`).
- **Sections II–IV — Spatial Distributions and Canonical Planar Uniform Measures**
  (`Papers/arxiv_1708_03919/SpatialModel.lean`):
  - Radial probability densities and cumulative distribution functions for uniform user locations
    (`uniformDiscRadialPDF`, `uniformDiscRadialCDF`, `b₃`, `uniformRingRadialPDF`,
    `uniformRingRadialCDF`) and conditioned homogeneous PPP nearest-user distances (`upsilonNear`,
    `nearestNearRadialPDF`, `nearestNearRadialCDF`, `upsilonFar`, `nearestFarRadialPDF`,
    `nearestFarRadialCDF`, Eq. (35)).
  - Planar Lebesgue volumes (`volume_nearUserDisc`, `volume_farUserRing`) and canonical uniform
    probability measures (`uniformDiscMeasure`, `uniformRingMeasure`, `uniformAngleMeasure`) with
    polar-coordinate integration identities (`integral_uniformDiscMeasure_eq_polar`,
    `integral_uniformRingMeasure_eq_polar`, `integral_uniformRingMeasure_radial`).
- **Section II — Rayleigh Fading Channel Gain Distributions and Coupled TZF Laws**
  (`Papers/arxiv_1708_03919/ChannelModel.lean`):
  - Exact probability-law derivations from circularly symmetric proper complex Gaussian channels
    (`TauCeti.Probability.properComplexGaussianMeasure`): scalar Rayleigh fading
    $|h_{1,i}|^2 \sim \mathrm{Exp}(1)$ (`hasLaw_norm_sq_properComplexGaussian_one`), residual
    inter-user interference gain $|\mathbf{f}_{1,i}^T \mathbf{w}|^2 \sim \mathrm{Exp}(1/q_r)$
    (`hasLaw_norm_sq_dotProduct_unit_properComplexGaussian`, and random-unit-beamformer joint law
    `hasLaw_prod_dotProduct_random_unit_properComplexGaussian`), MRC source-to-relay gain
    $\|\mathbf{h}_R\|^2 \sim \mathrm{Gamma}(N_R, 1)$ (`hasLaw_mrc_gain_properComplexGaussian`),
    TZF relay-to-far-user gain $\|\mathbf{B} \mathbf{f}_{2,i}^*\|^2 \sim \mathrm{Gamma}(N_T - 1, 1)$
    for $N_T > 1$ (`hasLaw_tzf_far_gain_properComplexGaussian`), almost-sure TZF non-vanishing and
    unit-norm laws (`ae_effectiveSIChannel_ne_zero_of_properComplexGaussian`,
    `ae_norm_tzfBeamformerOfMatrix_eq_one`), coupled joint law (`hasLaw_coupled_tzf_far_gain`), and
    Erlang/Gamma and Exponential tail formulas.
- **Sections III–IV — PPP Nearest-User Distributions and Gauss-Chebyshev Quadrature**
  (`Papers/arxiv_1708_03919/PPPAndQuadrature.lean`):
  - Homogeneous 2D Poisson point process (`TauCeti.Probability.IsPoissonRandomMeasure`)
    void-probability derivations of the conditional nearest-user radial CDFs on $D_n$ and $D_f$
    (`ppp_nearestNear_cond_cdf`, `ppp_nearestFar_cond_cdf`), CDF-to-measure uniqueness and
    conditional law bridges (`eq_nearestNearRadialMeasure_of_cdf`,
    `hasLaw_nearestNearRadialMeasure_of_cond_cdf`, `eq_nearestFarRadialMeasure_of_cdf`,
    `hasLaw_nearestFarRadialMeasure_of_cond_cdf`), canonical induced radial probability measures
    (`nearestNearRadialMeasure`, `nearestFarRadialMeasure`), Gauss-Chebyshev quadrature nodes
    (`chebyshevNode`, `nearChebyshevRadius`, `farChebyshevRadius`), and convergence of $M$-point
    Gauss-Chebyshev quadrature for continuous integrands on $[-1, 1]$
    (`tendsto_gaussChebyshevQuadrature`).
- **Section III-A — Near-User Outage Probability under RNRF Selection**
  (`Papers/arxiv_1708_03919/RandomSelectionNear.lean`):
  - Two-stage SIC decoding threshold reduction (`rateThreshold`, `b₀Param`, `b₁Param`, `zetaParam`,
    `muParam`, `nearDecode_success_iff_gt_mu`, `nearDecode_outage_iff_le_mu`,
    `nearDecode_impossible_of_ratio_le`, Eqs. (13), (15)–(16)), closed-form Laplace averaging over
    $Y_0 \sim \mathrm{Exp}(1/q_r)$ (`nearPointwiseOutage`, `integral_exp_nearPointwiseOutage`,
    Eq. (17)), relay-angle invariance (`rnrfNearOutageIntegral_indep_theta_r`), and end-to-end
    probability theorems (`rnrfNearOutage_prob_eq`, `rnrfNearOutage_randomBeamformer_prob_eq`,
    coupled matrix TZF `rnrfNearOutage_tzf_prob_eq`, Proposition 1, Eq. (14)) with the sharp
    strict boundary $\tau_2 < a_{2,i}/a_{1,i}$.
  - Directional angular upper ($\eta = 1$) and lower ($\eta = -1$) integral bounds, their
    $M$-point Gauss-Chebyshev quadrature expressions, and convergence as $M \to \infty$
    (`nearDirectionalOutage`, `rnrfNearOutageBoundIntegral`, `rnrfNearOutageChebyshev`,
    `rnrfNearOutageBoundIntegral_neg_one_le_integral`,
    `rnrfNearOutageIntegral_le_boundIntegral_one`, `tendsto_rnrfNearOutageChebyshev_atTop`,
    Corollary 1, Eqs. (18)–(19)).
- **Section III-B — Far-User Outage Probability under RNRF Selection**
  (`Papers/arxiv_1708_03919/RandomSelectionFar.lean`):
  - Two-hop far-user outage decomposition and first-hop/second-hop probability derivations
    (`twoHopOutageFromFailure`, `relayDecodeSuccessProb`, `relayFirstHop_decode_prob_eq`,
    `rnrfFarSecondHopOutageIntegral`, `rnrfFarSecondHop_prob_eq`,
    `rnrfFarSecondHop_exactDist_sandwich`, Eqs. (20), (22)–(24)), Gradshteyn-Ryzhik Eq. (2.33.10)
    incomplete-Gamma power-exponential integral identity (`integral_rpow_mul_exp_neg_rpow`), and
    the end-to-end closed-form RNRF far-user outage theorem under coupled MRC/matrix-TZF
    beamforming (`rnrfFarOutageTZF`, `rnrfFarOutageTZF_eq_twoHopOutage`,
    `rnrfFarOutageTZF_prob_eq`, Proposition 2, Eq. (21)).
  - Closed-form $\alpha = 2$ finite-sum simplification and high-SNR limit as $\rho_s \to \infty$
    (`farAlphaTwoG`, `rnrfFarOutageAlphaTwoHighSNR`, `rnrfFarOutageTZF_alpha_two`,
    `tendsto_rnrfFarOutageTZF_alpha_two_atTop`, Corollary 2, Eq. (25)).
- **Section IV-A — Near-User Outage Probability under NNNF Selection**
  (`Papers/arxiv_1708_03919/NearestSelectionNear.lean`):
  - End-to-end NNNF near-user outage probability theorems (`nnnfNearOutageIntegral`,
    `nnnfNearOutageTZF`, `nnnfNearOutageIntegral_indep_theta_r`, `nnnfNearOutage_prob_eq`,
    `nnnfNearOutage_randomBeamformer_prob_eq`, coupled matrix TZF `nnnfNearOutage_tzf_prob_eq`,
    Proposition 3, Eqs. (26)–(28)) and directional bounds with $M$-point Gauss-Chebyshev quadrature
    convergence (`nnnfNearOutageBoundIntegral`, `nnnfNearOutageChebyshev`,
    `nnnfNearOutageBoundIntegral_neg_one_le_integral`, `nnnfNearOutageIntegral_le_boundIntegral_one`,
    `tendsto_nnnfNearOutageChebyshev_atTop`, Corollary 3, Eq. (29)).
- **Section IV-B — Far-User Outage Probability under NNNF Selection**
  (`Papers/arxiv_1708_03919/NearestSelectionFar.lean`):
  - End-to-end coupled MRC/TZF NNNF far-user outage probability theorem (`nnnfPsiIntegral`,
    `nnnfFarSecondHopIntegral_eq_sum`, `nnnfFarSecondHop_prob_eq`, `nnnfFarOutageTZF`,
    `nnnfFarOutageTZF_prob_eq`, `nnnfFarSecondHop_exactDist_sandwich`, Eqs. (32)–(36)) and
    $M$-point Gauss-Chebyshev quadrature convergence (`nnnfPsiChebyshev`, `nnnfFarOutageChebyshev`,
    `tendsto_nnnfPsiChebyshev_atTop`, `tendsto_nnnfFarOutageChebyshev_atTop`,
    `tendsto_nnnfFarOutageChebyshev_atTop_tzf`, Proposition 4, Eqs. (31), (37)).
  - Closed-form $\alpha = 2$ evaluation of $\Psi_k$ and high-SNR limit as $\rho_s \to \infty$
    (`nnnfDelta`, `nnnfFarAuxH`, `nnnfFarOutageAlphaTwoHighSNR`,
    `nnnfPsiIntegral_alpha_two_eq_auxH`, `nnnfFarOutageIntegral_alpha_two_eq`,
    `nnnfFarOutageTZF_alpha_two`, `tendsto_nnnfFarOutageIntegral_alpha_two_atTop`,
    `tendsto_nnnfFarOutageTZF_alpha_two_atTop`, Corollary 4, Eq. (38)).
- **Section V — Analytical Comparisons and Joint Non-Vacuity Witnesses**
  (`Papers/arxiv_1708_03919/PerformanceComparison.lean`):
  - Strict first-order radial stochastic dominance of NNNF over RNRF on $(0, R_1)$ and $(R_2, R_3)$
    (`uniformDiscRadialCDF_lt_nearestNearRadialCDF`,
    `uniformRingRadialCDF_lt_nearestFarRadialCDF`), strict NNNF < RNRF outage superiority at both
    near and far users (`nnnfNearOutageTZF_lt_rnrfNearOutageTZF`,
    `nnnfFarOutageTZF_lt_rnrfFarOutageTZF`), strict density antitone theorems for NNNF
    (`nnnfNearOutageTZF_strictAnti_lam`, `nnnfFarOutageTZF_strictAnti_lam`), parameter monotonicity
    in $q_r$, $\mu$, $\tau_1$, and $\lambda_n$ (`rnrfNearOutageTZF_mono_qr`,
    `nnnfNearOutageTZF_mono_qr`, `rnrfNearOutageIntegral_mono_mu`, `nnnfNearOutageIntegral_mono_mu`,
    `rnrfNearOutageTZF_mono_tau1`, `nnnfNearOutageTZF_mono_tau1`, `nearestNearRadialCDF_mono_lam`),
    and concrete canonical product-probability-space witnesses satisfying all standing and local
    hypotheses of Propositions 1–4 simultaneously on the Section V benchmark parameters
    (`SectionVBenchSpace`, `sectionVBenchMeasure`, `sectionV_benchmark_joint_nonvacuity`,
    `sectionV_benchmark_coupled_tzf_nonvacuity`).

## Formalization Notes

- **Strict NOMA feasibility boundary $\tau_2 < a_{2,i} / a_{1,i}$ in Propositions 1–4**:
  - In Proposition 1 (`FD_NOMA_Cell_arxive.tex:508,518,524`,
    `arXiv:1708.03919v1`), the branch condition for the integral formula is stated with the
    non-strict inequality $\tau_2 \le a_{2,i} / a_{1,i}$, with $\mu = \max(1/\zeta, \tau_1 / b_1)$
    and $\zeta = (\rho_s a_{2,i} - \rho_s a_{1,i} \tau_2) / \tau_2$. At the boundary
    $\tau_2 = a_{2,i} / a_{1,i}$, $\zeta = 0$ (proved in
    `Papers.arxiv_1708_03919.prop1_boundary_zeta_eq_zero`), the SINR $\gamma_{1,i}^{x_{2,i}}$
    is strictly bounded above by $a_{2,i} / a_{1,i}$ so the true near-user outage probability is
    identically $1$ (`Papers.arxiv_1708_03919.prop1_boundary_true_outage_eq_one`), whereas
    evaluating the unguarded integral formula yields a value strictly below $1$
    (`Papers.arxiv_1708_03919.prop1_boundary_naive_formula_lt_one`). The formalization repairs
    this boundary condition to the sharp strict inequality $\tau_2 < a_{2,i} / a_{1,i}$ (with
    outage probability $1$ whenever $\tau_2 \ge a_{2,i} / a_{1,i}$) in both `rnrfNearOutageTZF`
    and `nnnfNearOutageTZF`.
  - Similarly, in the proof of Proposition 2
    (`FD_NOMA_Cell_arxive.tex:600`, `arXiv:1708.03919v1`), the
    feasibility condition is stated as $a_{2,i} / a_{1,i} \ge \tau_2$, while the incomplete-Gamma
    argument $\frac{\tau_2 R_1^\alpha}{\rho_s (a_{2,i} - \tau_2 a_{1,i})}$ divides by zero at
    $\tau_2 = a_{2,i} / a_{1,i}$ (`Papers.arxiv_1708_03919.prop2_boundary_denom_zero`) and
    first-hop relay decoding deterministically fails
    (`Papers.arxiv_1708_03919.prop2_boundary_firstHop_always_fails`), giving true outage
    probability $1$ (`Papers.arxiv_1708_03919.prop2_boundary_outage_eq_one`). Both
    `rnrfFarOutageTZF` and `nnnfFarOutageTZF` use the sharp strict threshold
    $\tau_2 < a_{2,i} / a_{1,i}$.
- **Far-field distance approximation $\ell(\mathbb{R}, U_{2,i}) \approx \ell(U_{2,i})$ in
  Propositions 2 and 4**: Under the paper's standing far-field assumption $R_2 \gg R_1$, the
  proofs of Proposition 2 (`FD_NOMA_Cell_arxive.tex:609`) and Proposition 4
  (`FD_NOMA_Cell_arxive.tex:715`) approximate the relay-to-far-user distance
  $\ell(\mathbb{R}, U_{2,i})$ by the BS-to-far-user distance $\ell(U_{2,i})$. The main outage
  theorems (`rnrfFarOutageTZF_prob_eq`, `nnnfFarOutageTZF_prob_eq`) formalize this exact model,
  while `rnrfFarSecondHop_exactDist_sandwich` and `nnnfFarSecondHop_exactDist_sandwich` prove the
  exact two-sided bounds for the unapproximated Euclidean distance $\ell(\mathbb{R}, U_{2,i})$
  between $r - R_1$ and $r + R_1$.
- **Numerical plots (Section V, Figs. 2–5)**: Section V contains numerical evaluation plots (and
  an FD-vs-HD curve comparison in Fig. 5 whose HD formulas are referenced from external literature
  rather than derived as numbered propositions); all analytical comparisons discussed in Section V
  (NNNF vs. RNRF outage dominance, $q_r$/$\mu$/$\tau_1$/$\lambda_n$/$\lambda_f$ monotonicity, and
  the Section V benchmark parameters) are formally proved in `PerformanceComparison.lean`.

## Module Organization

| Paper Section | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Section II | `Papers/arxiv_1708_03919/SystemModel.lean` | `polarPoint`, `relayUserDist`, `minRelayDist`, `nomaSuperposition`, `relaySINR`, `nearDecodeFarSINR`, `nearDecodeOwnSINR`, `farUserSNR`, `mrcBeamformer`, `tzfProjMatrix`, `tzfBeamformerOfMatrix`, `tzfBeamformerOfMatrix_is_optimal` |
| Sections II–IV | `Papers/arxiv_1708_03919/SpatialModel.lean` | `uniformDiscRadialPDF`, `uniformRingRadialPDF`, `nearestNearRadialPDF`, `nearestFarRadialPDF`, `uniformDiscMeasure`, `uniformRingMeasure`, `uniformAngleMeasure`, `integral_uniformDiscMeasure_eq_polar`, `integral_uniformRingMeasure_radial` |
| Section II | `Papers/arxiv_1708_03919/ChannelModel.lean` | `hasLaw_norm_sq_properComplexGaussian_one`, `hasLaw_norm_sq_dotProduct_unit_properComplexGaussian`, `hasLaw_prod_dotProduct_random_unit_properComplexGaussian`, `hasLaw_mrc_gain_properComplexGaussian`, `hasLaw_tzf_far_gain_properComplexGaussian`, `hasLaw_coupled_tzf_far_gain`, `measureReal_Ioi_gammaMeasure_nat` |
| Sections III–IV | `Papers/arxiv_1708_03919/PPPAndQuadrature.lean` | `ppp_nearestNear_cond_cdf`, `ppp_nearestFar_cond_cdf`, `hasLaw_nearestNearRadialMeasure_of_cond_cdf`, `hasLaw_nearestFarRadialMeasure_of_cond_cdf`, `nearestNearRadialMeasure`, `nearestFarRadialMeasure`, `chebyshevNode`, `tendsto_gaussChebyshevQuadrature` |
| Section III-A | `Papers/arxiv_1708_03919/RandomSelectionNear.lean` | `muParam`, `nearDecode_outage_iff_le_mu`, `rnrfNearOutageTZF`, `rnrfNearOutage_prob_eq`, `rnrfNearOutage_tzf_prob_eq`, `prop1_boundary_true_outage_eq_one`, `prop1_boundary_naive_formula_lt_one`, `tendsto_rnrfNearOutageChebyshev_atTop` |
| Section III-B | `Papers/arxiv_1708_03919/RandomSelectionFar.lean` | `relayFirstHop_decode_prob_eq`, `rnrfFarSecondHop_prob_eq`, `rnrfFarSecondHop_exactDist_sandwich`, `integral_rpow_mul_exp_neg_rpow`, `rnrfFarOutageTZF`, `rnrfFarOutageTZF_prob_eq`, `prop2_boundary_firstHop_always_fails`, `tendsto_rnrfFarOutageTZF_alpha_two_atTop` |
| Section IV-A | `Papers/arxiv_1708_03919/NearestSelectionNear.lean` | `nnnfNearOutageTZF`, `nnnfNearOutage_prob_eq`, `nnnfNearOutage_tzf_prob_eq`, `tendsto_nnnfNearOutageChebyshev_atTop` |
| Section IV-B | `Papers/arxiv_1708_03919/NearestSelectionFar.lean` | `nnnfFarOutageTZF`, `nnnfFarOutageTZF_prob_eq`, `nnnfFarSecondHop_exactDist_sandwich`, `tendsto_nnnfFarOutageChebyshev_atTop_tzf`, `nnnfFarOutageTZF_alpha_two`, `tendsto_nnnfFarOutageTZF_alpha_two_atTop` |
| Section V | `Papers/arxiv_1708_03919/PerformanceComparison.lean` | `uniformDiscRadialCDF_lt_nearestNearRadialCDF`, `uniformRingRadialCDF_lt_nearestFarRadialCDF`, `nnnfNearOutageTZF_lt_rnrfNearOutageTZF`, `nnnfFarOutageTZF_lt_rnrfFarOutageTZF`, `nnnfNearOutageTZF_strictAnti_lam`, `nnnfFarOutageTZF_strictAnti_lam`, `sectionV_benchmark_joint_nonvacuity`, `sectionV_benchmark_coupled_tzf_nonvacuity` |
