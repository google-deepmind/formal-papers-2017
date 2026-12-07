# Inequalities of Jackson–Stechkin Type for Approximation of Elements of a Hilbert Space

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Vladyslav Babenko and Svitlana Konareva, *Inequalities of Jackson–Stechkin type for approximation of elements of Hilbert space (in Russian)* (`arXiv:1703.04655v1`).

## Formalization Notes

The notes below record two statement clarifications and repairs relative to Vladyslav Babenko and Svitlana Konareva, *Inequalities of Jackson–Stechkin type for approximation of elements of Hilbert space (in Russian)* (`arXiv:1703.04655v1`, `main.tex`), together with the sharp formulations proved in [`OperatorInequalities.lean`](Papers/arxiv_1703_04655/OperatorInequalities.lean) and [`LinearMethodEstimates.lean`](Papers/arxiv_1703_04655/LinearMethodEstimates.lean).

### 1. Bounded Restricted-Inverse Composition in Section 2 (Theorem 1 and Corollary 1)

- **Source location**: `arXiv:1703.04655v1`, `main.tex`, Section 2 (lines 173–190, 219–225), Theorem 1 (eqs. (5)–(7)) and Corollary 1 (eq. (8)).
- **Source statement**: For commuting bounded linear operators $S, T : H \to H$ on a complex Hilbert space $H$, Section 2 assumes that $S|_{T(H)} : T(H) \to S(T(H))$ has an inverse $(S|_{T(H)})^{-1}$, and then forms the bounded adjoint $\left((S|_{T(H)})^{-1}T\right)^*$ on $H$ in eqs. (5)–(8).
- **Note**: Injectivity of $S$ on $T(H)$ alone ensures the algebraic existence of $(S|_{T(H)})^{-1} : S(T(H)) \to T(H)$, but does not guarantee that $T(H) \subseteq S(T(H))$ or that $(S|_{T(H)})^{-1}T$ defines a bounded linear operator on $H$. For example, on $\ell^2(\mathbb{N})$ with $S = \mathrm{diag}(1 / (n + 1))$ (`diagInvSuccOp`) and $T = I$, the operators $S$ and $T$ commute (`diagInvSuccOp_comm_id`) and $S$ is injective on $T(H) = \ell^2(\mathbb{N})$ (`injOn_diagInvSuccOp_range_id`), yet $(S|_{T(H)})^{-1}T$ is unbounded and not everywhere defined on $\ell^2(\mathbb{N})$ (`not_hasBoundedRestrictedInvComp_diagInvSuccOp`):
  - the literal inner-product inequality in Theorem 1 fails without boundedness (`not_exists_inner_bound_diagInvSuccOp`);
  - the literal norm inequality in Corollary 1 fails without boundedness (`not_exists_norm_bound_diagInvSuccOp`).
- **Formalization**: `HasBoundedRestrictedInvComp S T` in [`OperatorInequalities.lean`](Papers/arxiv_1703_04655/OperatorInequalities.lean) makes explicit both injectivity of $S$ on $T(H)$ and the existence of a bounded linear operator $R : H \to H$ satisfying $S \circ R = T$ and $R(H) \subseteq T(H)$ (uniquely determined as `restrictedInvComp S T h`). Under this hypothesis and `AdjointRangeCondition S T h` (eq. (6)):
  - Theorem 1 is formalized by `theorem_1_ineq`, `theorem_1_sharp_inner`, and `theorem_1_sharp`;
  - Corollary 1 is formalized by `corollary_1_ineq`, `corollary_1_sharp`, `corollary_1_inf_const`, and `corollary_1_attained` (proving sharpness unconditionally via near-maximizers, alongside exact attainment when a unit-sphere maximizer exists);
  - joint non-vacuity on $\ell^2(\mathbb{N})$ is witnessed by `section2_hypotheses_inhabited_l2`, and `hasBoundedRestrictedInvComp_spectral` in [`LinearMethodEstimates.lean`](Papers/arxiv_1703_04655/LinearMethodEstimates.lean) verifies that `HasBoundedRestrictedInvComp` holds automatically for all admissible spectral approximation methods in Sections 5–7.

### 2. Vanishing Denominator $\mathcal{H}(V, \delta, \sigma)$ and Unbound Variable in Section 6

- **Source location**: `arXiv:1703.04655v1`, `main.tex`, Section 6, definition of $\mathcal{H}(V, \delta, \sigma)$ (lines 417–419), eq. (13) (lines 439–443), and Theorem 3 eq. (14) (lines 474–478).
- **Source statement**: For $\sigma > 0$, $\delta > 0$, a weight $V$ on $[0, 1]$, and $\lambda$ continuous and bounded on $(-\sigma, \sigma)$ with $\lambda(t) \equiv 1$ on $(-\varepsilon, \varepsilon)$ ($0 < \varepsilon < \sigma$), the paper defines
  $$\mathcal{H}(V, \delta, \sigma) = \inf_{|t| \le \sigma} \Gamma(V; \delta t), \qquad \mathcal{G}(V, \delta, \sigma) = \inf_{|t| \ge \sigma} \Gamma(V; \delta t),$$
  and writes for the squared adjoint norm $\left\|\left((S|_{T(H)})^{-1}T\right)^*\right\|^2$ and the linear approximation bound:
  $$\max\left\{\frac{|1 - \lambda(t)|^2}{\mathcal{H}(V; \delta; \sigma)},\; \frac{1}{\mathcal{G}(V; \delta; \sigma)}\right\}.$$
- **Note**:
  1. For every $\psi \in \Phi$ and weight $V$, $\Gamma(V; 0) = \int_0^1 \psi(0) V(s)\,ds = 0$. Since $t = 0 \in [-\sigma, \sigma]$ whenever $\sigma \ge 0$, we have $\mathcal{H}(V, \delta, \sigma) = 0$ identically (`erratum_HFunc_vanishes` in [`LinearMethodEstimates.lean`](Papers/arxiv_1703_04655/LinearMethodEstimates.lean)), so $|1 - \lambda(t)|^2 / \mathcal{H}(V; \delta; \sigma)$ divides by zero.
  2. The variable $t$ in $|1 - \lambda(t)|^2$ is unbound in eqs. (13) and (14). Moreover, even if one replaces $\mathcal{H}(V, \delta, \sigma)$ by $\inf_{\varepsilon \le |t| \le \sigma} \Gamma(V; \delta t)$ and the numerator by $\sup_{|t| < \sigma} |1 - \lambda(t)|^2$, separating the supremum of the numerator from the infimum of the denominator strictly overestimates $\left\|\left((S|_{T(H)})^{-1}T\right)^*\right\|^2$ and loses the equality claimed in eq. (13).
- **Compiling counterexample**: In [`LinearMethodEstimates.lean`](Papers/arxiv_1703_04655/LinearMethodEstimates.lean) (`erratum_HFunc_vanishes` and `erratum_separated_bound_not_sharp`), on $H = L^2(\mathbb{R})$ with the spectral measure `mulRealLpPVM volume id` (equivalently `realLinePVM` by unitary conjugation), $\varphi(z) = z - 1$ ($\psi(t) = 2 - 2\cos t \in \Phi$), $V \equiv 1$, $\delta = 1$, $\sigma = 2$, $\varepsilon = 1/2$, and $\lambda(t) = 1 + 10\max(|t| - 3/2, 0)$:
  - `HFunc ψ V 1 2 = 0`;
  - the true squared operator norm satisfies $\left\|\left((S|_{T(H)})^{-1}T\right)^*\right\|^2 \le 75 / 2$;
  - the separated bound $\max\left\{\frac{\sup_{|t| < 2} |1 - \lambda(t)|^2}{\inf_{1/2 \le |t| \le 2} \Gamma(V; t)},\; \frac{1}{\mathcal{G}(V, 1, 2)}\right\}$ is at least $192 > 75 / 2$.
- **Formalization**: Coupling $|1 - \lambda(t)|^2$ and $\Gamma(V; \delta t)$ pointwise before taking the supremum yields the exact sharp constant (`exactMethodConst` in [`LinearMethodEstimates.lean`](Papers/arxiv_1703_04655/LinearMethodEstimates.lean)):
  $$C(\psi, V, \delta, \sigma, \lambda) = \max\left\{\sup_{|t| < \sigma} \frac{|1 - \lambda(t)|^2}{\Gamma(V; \delta t)},\; \frac{1}{\mathcal{G}(V, \delta, \sigma)}\right\}$$
  (with the standard convention $0 / 0 = 0$ on $(-\varepsilon, \varepsilon)$ where $1 - \lambda(t) = 0$ and $\Gamma(V; 0) = 0$). Under the paper's full-support assumption $E([t, t + \eta]) \ne 0$ for all $t \in \mathbb{R}$ and $\eta > 0$, `theorem_3_norm_eq` proves that $\left\|\left((S|_{T(H)})^{-1}T\right)^*\right\|^2 = C(\psi, V, \delta, \sigma, \lambda)$, and `theorem_3_ineq`, `theorem_3_sharp`, and `theorem_3_inf_const` establish both the upper bound and its sharpness.

## Source & Attribution

- **Title**: *Inequalities of Jackson–Stechkin type for approximation of elements of Hilbert space (in Russian)*
- **Author(s)**: Vladyslav Babenko, Svitlana Konareva
- **Copyright**: Copyright © 2017 Vladyslav Babenko, Svitlana Konareva (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1703.04655 (`arXiv:1703.04655v1`); arXiv math.FA (2017)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: All compiled results in Sections 2–7 of `arXiv:1703.04655v1` are formalized inside `namespace Papers.arxiv_1703_04655` under standard Lean axioms, including full proofs of the cited auxiliary weight inequalities of S. N. Vasil'ev (2001, 2002) used in Theorems 4–6 and concrete spectral realizations on $L^2(\mathbb{T})$, $L^2(\mathbb{R})$, and the Besicovitch completion $\widetilde{\Pi}$ of Bohr almost periodic functions.
- **Formalization Notes**:
  - In Section 2 (`arXiv:1703.04655v1`, eqs. (5)–(8)), `HasBoundedRestrictedInvComp S T` makes explicit the range-inclusion and boundedness requirement for $(S|_{T(H)})^{-1}T$; see `## Formalization Notes` (Entry 1).
  - In Section 6 (`arXiv:1703.04655v1`, eqs. (13) and (14)), the constant expression contains a division-by-zero and unbound-variable discrepancy; see `## Formalization Notes` (Entry 2) for the exact sharp formula formalized in `exactMethodConst` and verified by compiling counterexamples on $L^2(\mathbb{R})$.
  - In Section 7 ($L^2(\mathbb{R})$), conjugating frequency-space multiplication by $\xi \mapsto \xi$ via the unitary Bochner–Plancherel transform corresponds to $-i \frac{d}{du}$, whose spectral projection onto $[s, t]$ has Dirichlet kernel phase $u - z$ (`realLinePVM_proj_Icc_eq_dirichlet_integral`) and coincides identically with $i \frac{d}{du}$ on every symmetric spectral interval $(-\sigma, \sigma)$ (`range_realLinePVM_proj_Ioo_eq_bandLimitedSubspace`).

## Statement Mapping

| Source Statement | Compiled TeX Location | Equations | Lean Declarations (`Papers.arxiv_1703_04655.*`) |
|---|---|---|---|
| **Theorem 1** (`Теорема 1`) | `main.tex:177-190` | Eqs. (5)–(7) | `theorem_1_ineq`, `theorem_1_sharp_inner`, `theorem_1_sharp` |
| **Corollary 1** (`Следствие 1`) | `main.tex:219-225` | Eq. (8) | `corollary_1_ineq`, `corollary_1_sharp`, `corollary_1_inf_const`, `corollary_1_attained` |
| **Theorem 2** (`Теорема 2`) | `main.tex:396-408` | Eq. (12) | `theorem_2_ineq`, `theorem_2_sharp`, `theorem_2_proj`, `theorem_2_proj_sharp` |
| **Theorem 3** (`Теорема 3`) | `main.tex:472-488` | Eqs. (13)–(15) | `theorem_3_norm_le`, `theorem_3_norm_eq`, `theorem_3_ineq`, `theorem_3_sharp`, `theorem_3_inf_const`, `theorem_3_bestApprox`, `theorem_3_bestApprox_sharp` (Section 7: `periodic_theorem_3_bestApprox`, `realLine_theorem_3_bestApprox`, `realLine_theorem_3_bestApprox_sharp`, `besicovitch_theorem_3_bestApprox`, `besicovitch_theorem_3_bestApprox_sharp`) |
| **Corollary 2** (`Следствие 2`) | `main.tex:491-497` | Eq. (16) | `corollary_2_lp`, `corollary_2_sup` (Section 7: `periodic_corollary_2_lp`, `periodic_corollary_2_sup`, `realLine_corollary_2_lp`, `realLine_corollary_2_sup`, `besicovitch_corollary_2_lp`, `besicovitch_corollary_2_sup`) |
| **Theorem 4** (`Теорема 4`) | `main.tex:521-523` | Eqs. (18)–(19) | `theorem_4`, `theorem_4_sup` (Section 7: `periodic_theorem_4`, `realLine_theorem_4`, `besicovitch_theorem_4`) |
| **Theorem 5** (`Теорема 5`) | `main.tex:543-545` | Eqs. (18)–(19) | `theorem_5_lp`, `theorem_5_sup` (Section 7: `periodic_theorem_5_lp`, `periodic_theorem_5_sup`, `realLine_theorem_5_lp`, `realLine_theorem_5_sup`, `besicovitch_theorem_5_lp`, `besicovitch_theorem_5_sup`) |
| **Theorem 6** (`Теорема 6`) | `main.tex:560-566` | Eq. (20) | `theorem_6_lp`, `theorem_6_sup` (Section 7: `periodic_theorem_6_lp`, `periodic_theorem_6_sup`, `realLine_theorem_6_lp`, `realLine_theorem_6_sup`, `besicovitch_theorem_6_lp`, `besicovitch_theorem_6_sup`) |

## Module Map

- [`OperatorInequalities.lean`](Papers/arxiv_1703_04655/OperatorInequalities.lean): Section 2 — sharp inner-product inequality (`theorem_1_ineq`, `theorem_1_sharp`), operator-norm inequality (`corollary_1_ineq`, `corollary_1_sharp`, `corollary_1_inf_const`, `corollary_1_attained`), $\ell^2(\mathbb{N})$ counterexamples (`not_hasBoundedRestrictedInvComp_diagInvSuccOp`, `not_exists_norm_bound_diagInvSuccOp`, `not_exists_inner_bound_diagInvSuccOp`), and non-vacuity witness (`section2_hypotheses_inhabited_l2`).
- [`ModulusOfContinuity.lean`](Papers/arxiv_1703_04655/ModulusOfContinuity.lean): Sections 3–4 — function classes `Φ` (`InPhiClass`) and `Ψ` (`InPsiClass`), weight functions (`IsWeight`, `IsNormalizedWeight`), generalized differences `genDiff` ($\Delta_t^\varphi x$), generalized moduli `genModulus` ($\omega_\varphi(x, \delta)$) and `weightedGenModulus` ($\omega_\varphi(x; L_{p,V}([0, \delta]))$), $p \to \infty$ limit (`tendsto_weightedGenModulus_atTop`), Hölder inequality (`weightedGenModulus_two_le`, `weightedGenModulus_two_le_genModulus`), averaging kernel `gammaKernel` ($\Gamma(V; t)$), and spectral infima `GFunc` and `HFunc`.
- [`LinearMethodEstimates.lean`](Papers/arxiv_1703_04655/LinearMethodEstimates.lean): Sections 5–6 — spectral subspaces `spectralSubspace` ($W_\sigma$) and best approximation `bestSpectralApprox` ($E_\sigma(x)$), admissible linear methods (`IsAdmissibleLambda`, `approxMethod`), functional estimates (`theorem_2_ineq`, `theorem_2_sharp`, `theorem_2_proj`, `theorem_2_proj_sharp`), linear-method and best-approximation bounds (`exactMethodConst`, `theorem_3_norm_eq`, `theorem_3_ineq`, `theorem_3_sharp`, `theorem_3_inf_const`, `theorem_3_bestApprox`, `theorem_3_bestApprox_sharp`, `corollary_2_lp`, `corollary_2_sup`), and $L^2(\mathbb{R})$ counterexamples (`erratum_HFunc_vanishes`, `erratum_separated_bound_not_sharp`).
- [`VasilievPhiWeights.lean`](Papers/arxiv_1703_04655/VasilievPhiWeights.lean): Section 6 — Vasil'ev's (2002) polynomial weight existence theorem (`exists_normalizedWeight_and_gamma_ge_psiMean`) for $\psi \in \Phi$.
- [`VasilievPsiWeights.lean`](Papers/arxiv_1703_04655/VasilievPsiWeights.lean): Section 6 — Vasil'ev's (2001) spline weight $V^*$ (`vasilievVStar`, `psiMean_le_GFunc_vasilievVStar`) and step weight $\widehat{V}$ (`vasilievVHat`, `three_fourths_psiMean_le_GFunc_vasilievVHat`) inequalities for $\psi \in \Psi$.
- [`SpectralRealizations.lean`](Papers/arxiv_1703_04655/SpectralRealizations.lean): Section 7 — concrete spectral resolutions of the identity `periodicPVM` on $L^2(\mathbb{T})$, `realLinePVM` on $L^2(\mathbb{R})$ (with full support `realLinePVM_proj_Icc_ne_zero`, Paley–Wiener identification `range_realLinePVM_proj_Ioo_eq_bandLimitedSubspace`, and Dirichlet kernel `realLinePVM_proj_Icc_eq_dirichlet_integral`), and `besicovitchPVM` on the Besicovitch completion `BesicovitchSpace` ($\widetilde{\Pi}$) of Bohr almost periodic functions (`BohrAlmostPeriodic`, `bohrMean`, `bohrCoeff`, `countable_bohrSpectrum`, `besicovitchPVM_proj_compl_norm_sq`).
- [`JacksonStechkin.lean`](Papers/arxiv_1703_04655/JacksonStechkin.lean): Section 6 Theorems 4 (`theorem_4`, `theorem_4_sup`), 5 (`theorem_5_lp`, `theorem_5_sup`), and 6 (`theorem_6_lp`, `theorem_6_sup`), Section 7 specializations (`periodic_*`, `realLine_*`, `besicovitch_*`), and joint intended-domain non-vacuity checks (`inPsiClass_associatedPsi_firstDiffPhi`, `joint_hypotheses_inhabited_realLine`).
