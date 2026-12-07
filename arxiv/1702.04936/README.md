# Performance Analysis of Dense Small Cell Networks with Generalized Fading

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Bin Yang, Ming Ding, Guoqiang Mao, and Xiaohu Ge, *"Performance Analysis of Dense Small Cell Networks with Generalized Fading"* (`arXiv:1702.04936v1`, 2017), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

1. **Regularity and positive-denominator guards in Lemma 1 (Section II-B, `Draft_ICC2017_v4.tex`, lines 278–288)**:
   - **Source statement**: For a nonnegative sequence $\{a_q\}_{q \in \mathbb{N}}$ and noise power $W$, $\frac{a_m}{\sum_{q \neq m} a_q + W} > \frac{a_n}{\sum_{q \neq n} a_q + W}$ if and only if $a_m > a_n$.
   - **Clarification**: The paper's statement leaves summability of $\{a_q\}$ and positivity of the interference-plus-noise denominators implicit. When $W = 0$ and at most one base station has strictly positive received power, the denominator $\sum_{q \neq m} a_q + W$ vanishes so the ratio is undefined.
   - **Formalization**: `Papers.arxiv_1702_04936.seqSinr_gt_iff_gt` (`CellAssociation.lean`) proves the equivalence under explicit hypotheses `∀ q, 0 ≤ a q`, `Summable a`, and `0 < W`, and `Papers.arxiv_1702_04936.seqSinr_gt_iff_gt_of_pos_denom` gives the general form whenever both denominators and the total received power are strictly positive (covering $W = 0$ whenever at least two base stations have positive power).

2. **Explicit regularity and integrability hypotheses in Theorem 2 (Section III-A and Appendix, `Draft_ICC2017_v4.tex`, lines 324–371, 663–775)**:
   - **Clarification**: The analytical double-integral representations of $p_c^{\mathrm{NL}}(\lambda, T)$, $p_c^{\mathrm{L}}(\lambda, T)$, and $p_c(\lambda, T)$ (Eqs. (10)–(12)) rely on positive thermal noise ($\eta > 0$), Campbell/Kingman interference-tail integrability for the PGFL evaluation, and $L^1$ integrability of the conditional characteristic functions (`hint_cf` / `hint_cf_NL`, `hint_cf_L`) so that Gil–Pelaez inversion converges by dominated convergence and $1/\mathrm{SINR}$ has no atom at $1/T$.
   - **Formalization**: These hypotheses are stated explicitly in `coverageProbNlos_eq_tierCoverageIntegral`, `coverageProbLos_eq_tierCoverageIntegral`, and `coverageProb_eq_tierCoverageIntegral` (`CoverageProbability.lean`), while `coverageProbNlos_eq_tierCoverageIntegral_of_ae_ne` and `coverageProbLos_eq_tierCoverageIntegral_of_ae_ne` expose the weaker general a.e.-non-atomic form directly.

3. **Grouping in the Rician-to-Nakagami-$m$ mapping (Section III-C, Special Case 2, `Draft_ICC2017_v4.tex`, line 440)**:
   - **Clarification**: The inline expression `$m=(K+1)^2/2K+1$` at line 440 omits parentheses around the denominator.
   - **Formalization**: `Papers.arxiv_1702_04936.ricianToNakagamiM` (`NakagamiFading.lean`) formalizes the standard intended expression $(K + 1)^2 / (2K + 1)$.

## Source & Attribution

- **Title**: *Performance Analysis of Dense Small Cell Networks with Generalized Fading*
- **Author(s)**: Bin Yang, Ming Ding, Guoqiang Mao, Xiaohu Ge
- **Copyright**: Copyright © 2017 Bin Yang, Ming Ding, Guoqiang Mao, Xiaohu Ge (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1702.04936 (`arXiv:1702.04936v1`); arXiv cs.NI (2017)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

The paper develops an analytical stochastic-geometry framework for downlink small cell networks (SCNs) whose base stations form a homogeneous planar Poisson point process (PPP), distinguishing non-line-of-sight (NLOS) and line-of-sight (LOS) propagation with general distance-dependent LOS probability $p^{\mathrm{L}}(r)$ and generalized multi-path fading.

Every declaration in this formalization lives inside `namespace Papers.arxiv_1702_04936` and builds directly on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (planar and 1D Poisson random measures, marked thinning, reduced Slivnyak–Mecke Palm calculus, characteristic functionals, upper and lower incomplete gamma functions, and the real sine integral).

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers.arxiv_1702_04936.CellAssociation` | NLOS/LOS path-loss received power model (Eqs. (2)–(6)) and Lemma 1 equivalence between maximum-SINR and strongest-received-power cell association (Eqs. (7)–(8)). |
| `Papers.arxiv_1702_04936.NakagamiFading` | Closed-form incomplete-gamma intensity measures and densities under Nakagami-$m$ fading and step-function LOS probability (Special Case 1, Eqs. (17)–(22)) and Rayleigh/Rician specializations (Special Case 2, inline Rician mapping and Eqs. (23)–(24)). |
| `Papers.arxiv_1702_04936.PointProcessDisplacement` | Independent NLOS/LOS thinning, planar-to-1D Poisson point process displacement theorem, polar cumulative intensity evaluation (Eqs. (13)–(16)), void probability (Eq. (29)), and nearest-point distance/density (Eq. (34)). |
| `Papers.arxiv_1702_04936.GilPelaezPgfl` | Gil–Pelaez characteristic function inversion (Eq. (30)), atomlessness under $L^1$ characteristic functions, PGFL factorization of the conditional characteristic function (Eqs. (31)–(33)), and fixed-$y$ inner $\omega$-integral evaluation. |
| `Papers.arxiv_1702_04936.CoverageProbability` | Semantic random downlink network SINR `networkSinr` under strongest-received-power cell association, event-probability definitions `coverageProb`, `coverageProbNlos`, `coverageProbLos` (Eq. (9)), and Theorem 2 (Eqs. (10)–(12)) proved via nearest-point reduced Slivnyak–Mecke conditioning. |
| `Papers.arxiv_1702_04936.AreaSpectralEfficiency` | Layer-cake tail-integral identity for area spectral efficiency (Eq. (25)) bridged to `networkSinr`, `coverageProb`, and Theorem 2's `tierCoverageIntegral`, Gauss–Chebyshev quadrature nodes and weights (Eqs. (26)–(27)), and joint parameter satisfiability on the Section IV benchmark configuration. |

## Source Correspondence

| Paper Location (`Draft_ICC2017_v4.tex`) | Lean Declarations (`namespace Papers.arxiv_1702_04936`) |
|:--- |:--- |
| Section II-A, Eqs. (2)–(6) | `pathLossGain`, `linkReceivedPower`, `seqSinr`, `tierSinr`, `networkSinr` |
| Section II-B, Lemma 1, Eqs. (7)–(8) | `seqSinr_gt_iff_gt_of_pos_denom`, `seqSinr_gt_iff_gt`, `isMaxSinr_iff_isMaxPower` |
| Section III-A, Eq. (9) & Theorem 2, Eqs. (10)–(12) | `coverageProb`, `coverageProbNlos`, `coverageProbLos`, `tierCoverageIntegrand`, `tierCoverageIntegral`, `coverageProb_eq_totalProb`, `coverageProbNlos_eq_tierCoverageIntegral_of_ae_ne`, `coverageProbLos_eq_tierCoverageIntegral_of_ae_ne`, `coverageProbNlos_eq_tierCoverageIntegral`, `coverageProbLos_eq_tierCoverageIntegral`, `coverageProb_eq_tierCoverageIntegral` |
| Section III-A, Eqs. (13)–(16) | `equivDistance`, `independent_nlos_los_thinning`, `isPoissonRandomMeasure_displaced`, `cumIntensityFromPdf`, `displacedIntensity_Ioc_eq` |
| Section III-B, Special Case 1, Eqs. (17)–(22) | `gammaGainDensity`, `stepLosProb`, `stepNlosProb`, `nakagamiNlosCumIntensity`, `nakagamiLosCumIntensity`, `nakagamiNlosCumIntensity_eq`, `nakagamiLosCumIntensity_eq`, `nakagamiNlosIntensity`, `nakagamiLosIntensity`, `hasDerivAt_nakagamiNlosCumIntensity`, `hasDerivAt_nakagamiLosCumIntensity` |
| Section III-C, Special Case 2, Eqs. (23)–(24) | `ricianToNakagamiM`, `rayleighNlosCumIntensity_eq`, `rayleighNlosIntensity_eq` |
| Section III-D, Eqs. (25)–(27) | `areaSpectralEfficiency`, `ase_eq_integral_tail`, `ase_networkSinr_eq_integral_coverageProb`, `ase_networkSinr_eq_integral_tierCoverageIntegral`, `gcqNode`, `gcqWeight`, `gcqNode_pos`, `gcqWeight_pos` |
| Section IV, Benchmark Parameters | `smallCellBenchmark_joint_satisfiable` |
| Appendix, Eqs. (28)–(34) | `void_prob_Ioc_eq_expNeg`, `gilPelaezKernel`, `intervalIntegral_gilPelaezKernel_mul_cexp`, `tendsto_integral_gilPelaezKernel_charFun`, `ae_ne_of_integrable_charFun`, `interferenceFunctional`, `condCharFunInvSinr`, `pgfl_interference_charFun`, `condCharFunInvSinr_eq_expectation`, `tierCoverageIntegrand_eq_product`, `integrable_tierCoverageIntegrand_of_integrable_condCharFun`, `tierCoverage_inner_eq_prob_mul_density`, `nearestPointDistance`, `nearestPointDistance_rpow_neg_lt_iff`, `nearestPointDensity`, `hasDerivAt_nearestPointCdf` |

## Scope

All analytical results in Sections II–III and the Appendix of `arXiv:1702.04936v1` are formalized and proved under standard Lean axioms. Section IV presents Monte Carlo simulation plots (Figs. 1–3) and qualitative regime commentary; its concrete system parameter configuration is verified for joint satisfiability in `smallCellBenchmark_joint_satisfiable`.
