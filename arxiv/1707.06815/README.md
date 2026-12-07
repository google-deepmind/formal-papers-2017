# Ricci Solitons on Submanifolds of $(LCS)_n$-Manifolds (`arXiv:1707.06815v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record three mathematical formula/statement discrepancies encountered while formalizing Shyamal Kumar Hui, Rajendra Prasad, and Tanumoy Pal, *"Ricci Solitons on submanifolds of $(LCS)_n$-Manifolds"*, `arXiv:1707.06815v1` (`main.tex`). Each item is verified by a compiling smooth counterexample in [`Witnesses.lean`](Papers/arxiv_1707_06815/Witnesses.lean) on $4$-dimensional flat-sliced de Sitter spacetime (`deSitterLCS (d := 3)`, dimension $n = 4 > 2$, Lorentzian signature $(3, 1)$, connected paracompact Hausdorff smooth manifold, $\alpha \neq 0$) and paired with its sharp amended theorem.

---

### 1. Sign of the $\xi$-Component in Section 2, Eq. (2.16)

- **Source location**: `arXiv:1707.06815v1`, Section 2, Eq. (2.16) (`main.tex` lines 267–270):
  $$\widetilde{R}(X, Y)Z = \phi\widetilde{R}(X, Y)Z + (\alpha^2 - \rho)\{g(Y, Z)\eta(X) - g(X, Z)\eta(Y)\}\xi.$$
- **Note**: By Eq. (2.7), $\phi W = W + \eta(W)\xi$, so $W = \phi W - \eta(W)\xi$ for every tangent vector $W$. Setting $W = \widetilde{R}(X, Y)Z$ and applying metric skew-symmetry together with Eq. (2.12) ($\widetilde{R}(X, Y)\xi = (\alpha^2 - \rho)[\eta(Y)X - \eta(X)Y]$) yields
  $$\eta(\widetilde{R}(X, Y)Z) = g(\widetilde{R}(X, Y)Z, \xi) = -g(\widetilde{R}(X, Y)\xi, Z) = (\alpha^2 - \rho)\{g(Y, Z)\eta(X) - g(X, Z)\eta(Y)\}.$$
  Because $W = \phi W - \eta(W)\xi$, the $\xi$-term carries the opposite sign:
  $$\widetilde{R}(X, Y)Z = \phi\widetilde{R}(X, Y)Z + (\alpha^2 - \rho)\{g(X, Z)\eta(Y) - g(Y, Z)\eta(X)\}\xi.$$
  Equivalently, setting $X = \xi$ and $\eta(Z) = 0$ in Eq. (2.13) gives $\widetilde{R}(\xi, Y)Z = (\alpha^2 - \rho)g(Y, Z)\xi$, whereas printed Eq. (2.16) evaluates to $0 + (\alpha^2 - \rho)g(Y, Z)(-1)\xi = -(\alpha^2 - \rho)g(Y, Z)\xi$.
- **Compiling counterexample**: `Papers.arxiv_1707_06815.counterexample_eq_2_16_sign` in [`Witnesses.lean`](Papers/arxiv_1707_06815/Witnesses.lean) (on $4$-dimensional de Sitter spacetime with $c = 1$ at $p = (0, 0)$, $X = \xi_p$, and unit spacelike $Y = Z = (0, e_0)$).
- **Formalized statement**: `Papers.arxiv_1707_06815.LCSBaseStructure.curvatureTensor_decomp` in [`LCSStructure.lean`](Papers/arxiv_1707_06815/LCSStructure.lean). (Eq. (2.16) is not invoked in the proofs of Sections 3–5, so no downstream theorem of the paper is affected.)

---

### 2. Soliton Regime Classification in Section 3, Theorem 3.2

- **Source location**: `arXiv:1707.06815v1`, Section 3, line 422 and Theorem 3.2 (`main.tex` lines 422–427):
  > Putting $Z = \xi$ in (3.5) and using (2.2) and (3.6) we get $\lambda = -(m - 1)(\alpha^2 - \rho)$. This leads to the following:
  > **Theorem 3.2.** *A Ricci soliton $(g, \xi, \lambda)$ on an invariant submanifold of a $(LCS)_n$-manifold is shrinking, steady and expanding according as $\alpha^2 - \rho < 0$, $\alpha^2 - \rho = 0$ and $\alpha^2 - \rho > 0$ respectively.*
- **Note**: Although the algebraic relation $\lambda = -(m - 1)(\alpha^2 - \rho)$ on line 422 holds on every invariant submanifold carrying a Levi-Civita Ricci soliton (`lambda_eq_of_invariant_ricciSoliton`), deducing the printed regime equivalences from it fails in two ways:
  1. **$m = 1$ worldline submanifolds**: when $m = \dim M = 1$, the factor $m - 1$ vanishes, forcing $\lambda = 0$ (steady) regardless of the sign of $\alpha^2 - \rho$. In particular, $1$-dimensional timelike invariant worldlines in $4$-dimensional de Sitter spacetime satisfy $\alpha^2 - \rho = c^2 > 0$ everywhere while their Ricci soliton is steady ($\lambda = 0$), not expanding.
  2. **Sign reversal and contracted-Bianchi obstruction for $m > 1$**: when $m > 1$, multiplying $\Delta = \alpha^2 - \rho$ by $-(m - 1) < 0$ reverses strict inequalities ($\lambda < 0 \iff \alpha^2 - \rho > 0$ and $\lambda > 0 \iff \alpha^2 - \rho < 0$). Furthermore, combining Eqs. (3.5)–(3.6) with the pseudo-Riemannian contracted second Bianchi identity $2\,\mathrm{div}_{g_M} S = dR_{\mathrm{scal}}$ (`two_mul_divRicci_eq_mvfderiv_scalarCurvature`) and $\alpha \neq 0$ forces $(m - 1)(\rho - 2\alpha^2) = 0$, hence $(m - 1)\alpha^2$ is locally constant, and differentiating along $\xi$ gives $(m - 1)\alpha^3 = 0$, so every nonempty Hausdorff invariant submanifold admitting a Levi-Civita Ricci soliton $(g_M, \xi^\top, \lambda)$ necessarily has $\dim M = 1$ and $\lambda = 0$.
- **Compiling counterexamples**: `Papers.arxiv_1707_06815.counterexample_thm_3_2_steady_worldline` and `Papers.arxiv_1707_06815.counterexample_thm_3_2_reversed_sign` in [`Witnesses.lean`](Papers/arxiv_1707_06815/Witnesses.lean).
- **Amended statements**: `Papers.arxiv_1707_06815.lambda_eq_of_invariant_ricciSoliton`, `Papers.arxiv_1707_06815.finrank_eq_one_and_steady_of_invariant_ricciSoliton`, and `Papers.arxiv_1707_06815.soliton_sign_iff_of_lambda_eq` in [`RicciSolitons.lean`](Papers/arxiv_1707_06815/RicciSolitons.lean). Note also that `finrank_tangentSpace_eq_one_of_lcs_ricciSoliton` proves minimality ($H = 0$, and in fact $h = 0$) in Theorem 3.1 without needing the intermediate step on `main.tex` line 401 (`h(fX, Y) = f h(X, Y)` applied pointwise to $\eta(X)$).

---

### 3. Constant Term in Section 4, Eqs. (4.7) and (4.8)

- **Source location**: `arXiv:1707.06815v1`, Section 4, Eqs. (4.7)–(4.8) (`main.tex` lines 480–486):
  $$\overline{S}(Y, Z) = S(Y, Z) + [\alpha(1 - 2a) + a]g(Y, Z) + [\alpha(m - 2a) + a - 1]\eta(Y)\eta(Z), \tag{4.7}$$
  $$S(Y, Z) = [2\alpha(a - 1) + 1 - a - \lambda]g(Y, Z) + [\alpha(2a - m - 1) + 2 - a]\eta(Y)\eta(Z). \tag{4.8}$$
- **Note**: Contracting the submanifold quarter-symmetric curvature identity Eq. (4.6) (matching ambient Eq. (2.29) on the $m$-dimensional invariant submanifold with $a = \mathrm{tr}(\phi_M) = m - 1$) gives
  $$\overline{S}(Y, Z) = S(Y, Z) + (\alpha - 1)g(Y, Z) + (m\alpha - 1)\eta(Y)\eta(Z) - (2\alpha - 1)a\,g(\phi Y, Z).$$
  Substituting $g(\phi Y, Z) = g(Y, Z) + \eta(Y)\eta(Z)$ produces the $g(Y, Z)$ coefficient $(\alpha - 1) - (2\alpha - 1)a = \alpha(1 - 2a) + a - 1$, so $-1$ is omitted in Eq. (4.7). Substituting the corrected Eq. (4.7) and Eq. (4.5) into the soliton equation $(\overline{\mathcal{L}}_\xi g)(Y, Z) + 2\overline{S}(Y, Z) + 2\lambda g(Y, Z) = 0$ correspondingly shifts the $g(Y, Z)$ coefficient in Eq. (4.8) from $2\alpha(a - 1) + 1 - a - \lambda$ to $2\alpha(a - 1) + 2 - a - \lambda$:
  $$\overline{S}(Y, Z) = S(Y, Z) + [\alpha(1 - 2a) + a - 1]g(Y, Z) + [\alpha(m - 2a) + a - 1]\eta(Y)\eta(Z),$$
  $$S(Y, Z) = [2\alpha(a - 1) + 2 - a - \lambda]g(Y, Z) + [\alpha(2a - m - 1) + 2 - a]\eta(Y)\eta(Z).$$
  Because $a = m - 1$ and $\lambda$ are constants, the qualitative conclusion of Theorem 4.1 ($M$ is $\eta$-Einstein with respect to its Levi-Civita connection) remains valid, and in fact for $m = 3$ ($a = 2$) the corrected Eq. (4.8) gives $S = (2\alpha - \lambda)g_M$, matching the Einstein de Sitter slice $S = 2c^2 g_M$ at $\lambda = 2c(1 - c)$ (`isRicciSolitonFor_qsmc_deSitterSlice_two`). (Similarly, in the proof of Theorem 4.2 on `main.tex` lines 500–504, an anti-invariant submanifold satisfies $\overline{\nabla} = \nabla$ and $\overline{S} = S$ directly via `ricciTensor_inducedQsmc_eq_leviCivita_of_antiInvariant`, so $\overline{S} = -\lambda g_M$ immediately implies $S = -\lambda g_M$, confirming Theorem 4.2.)
- **Compiling counterexample**: `Papers.arxiv_1707_06815.counterexample_eq_4_7_and_4_8_constant_shift` in [`Witnesses.lean`](Papers/arxiv_1707_06815/Witnesses.lean) (on the $3$-dimensional Lorentzian invariant slice $M_3 \hookrightarrow dS_4$ with $c = 2$ and $\lambda = -4$, where $\overline{S}_p(v, v) = 3 \neq 4$ and $S_p(v, v) = 8 \neq 7$ on unit spacelike $v$).
- **Amended statements**: `Papers.arxiv_1707_06815.ricciTensor_inducedQsmc_expanded` in [`LCSSubmanifold.lean`](Papers/arxiv_1707_06815/LCSSubmanifold.lean) and `Papers.arxiv_1707_06815.ricciTensor_of_invariant_qsmc_ricciSoliton` / `Papers.arxiv_1707_06815.etaEinstein_of_invariant_qsmc_ricciSoliton` in [`RicciSolitons.lean`](Papers/arxiv_1707_06815/RicciSolitons.lean).

## Source & Attribution

- **Title**: *Ricci Solitons on submanifolds of $(LCS)_n$-Manifolds*
- **Author(s)**: Shyamal Kumar Hui, Rajendra Prasad, Tanumoy Pal
- **Copyright**: Copyright © 2017 Shyamal Kumar Hui, Rajendra Prasad, Tanumoy Pal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1707.06815 (`arXiv:1707.06815v1`); arXiv math.DG (2017)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope & Overview

This directory contains a complete formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of **Shyamal Kumar Hui, Rajendra Prasad, and Tanumoy Pal**, *"Ricci Solitons on submanifolds of $(LCS)_n$-Manifolds"* (`arXiv:1707.06815v1`). No external `megatheorem` axioms or unproven conjecture hypotheses are used.

Every differential-geometric object in the paper is formalized on smooth $C^\infty$ manifolds (`IsManifold I ∞ M`) equipped with smooth non-degenerate pseudo-Riemannian metrics (`ContMDiffNondegenerateMetric`) and smooth bundle connections (`CovariantDerivative`):

- **Ambient Lorentzian concircular structure ($(LCS)_n$) manifolds**: smooth Lorentzian manifolds $(\widetilde{M}, g)$ of signature $(n - 1, 1)$ ($n > 2$) carrying a unit timelike concircular vector field $\xi$, smooth non-vanishing scalar function $\alpha$ satisfying $d\alpha = \rho\,\eta$, associated $1$-form $\eta(X) = g(X, \xi)$, symmetric $(1, 1)$ structure endomorphism $\phi X = \frac{1}{\alpha}\widetilde{\nabla}_X \xi = X + \eta(X)\xi$, and the canonical quarter-symmetric metric connection $\overline{\widetilde{\nabla}}_X Y = \widetilde{\nabla}_X Y + \eta(Y)\phi X - g(\phi X, Y)\xi$.
- **Semi-Riemannian submanifolds**: smooth immersions $\iota : M \to \widetilde{M}$ ($\dim M < \dim \widetilde{M}$) whose pullback metric $g_M$ is everywhere non-degenerate, inducing the orthogonal splitting $\iota^* T\widetilde{M} = d\iota(TM) \oplus T^\perp M$, the Levi-Civita induced connection $\nabla$, the induced quarter-symmetric metric connection $\overline{\nabla}$, the Gauss and Weingarten formulas, the second fundamental form $h$, shape operator $A_V$, normal connection $\nabla^\perp$, and mean curvature vector $H = \frac{1}{m}\sum_{i=1}^m g_M(e_i, e_i)\,h(e_i, e_i)$ on any local pseudo-orthonormal frame.
- **Ricci solitons on invariant and anti-invariant submanifolds**: full classification of submanifolds carrying a Ricci soliton $(g_M, \xi^\top, \lambda)$ under both the Levi-Civita connection and the induced quarter-symmetric metric connection, together with concrete smooth flat-sliced de Sitter $(LCS)_{d+1}$ spacetimes (`deSitterLCS`) and totally geodesic isometric slices (`semiRiemannianSubmanifold_deSitterSlice`) realizing 3-dimensional Lorentzian shrinking, steady, and expanding quarter-symmetric Ricci solitons as well as 1-dimensional timelike worldline solitons inside 4-dimensional de Sitter spacetime.

Three formula/statement discrepancies in `arXiv:1707.06815v1` (the sign of the $\xi$-component in Eq. (2.16), the soliton-regime sign and $m = 1$ worldline behavior in Theorem 3.2, and an omitted $-1$ term in the $g(Y, Z)$ coefficient of Eqs. (4.7)–(4.8)) are documented in `## Formalization Notes` alongside smooth counterexamples on 4-dimensional de Sitter spacetime and sharp amended statements. Note also two benign typographical slips in the preprint prose: on `main.tex` line 310 the inline formula for mean curvature omits $h(e_i, e_i)$ (formalized canonically via `LinearMap.BilinForm.metricContract` and proved equivalent to $\frac{1}{m}\sum_i g_M(e_i, e_i)\,h(e_i, e_i)$ in `meanCurvatureVec_eq_sum_pseudoOrthonormal`), and in Theorem 4.2 (`main.tex` line 506) the submanifold is once printed as $\widetilde{M}$ before being referred to as $M$ in the conclusion.

---

## Section-to-Module Mapping

| Paper Section (`arXiv:1707.06815v1`) | Lean Module | Key Formalized Content |
|:--- |:--- |:--- |
| **Section 1** (Introduction, Eqs. (1.1)–(1.3)) | [`LCSStructure.lean`](Papers/arxiv_1707_06815/LCSStructure.lean), [`RicciSolitons.lean`](Papers/arxiv_1707_06815/RicciSolitons.lean) | `IsRicciSolitonFor`, `IsRicciSoliton`, `IsShrinkingSoliton`, `IsSteadySoliton`, `IsExpandingSoliton`, `IsQuarterSymmetricConnection`, `IsQuarterSymmetricMetricConnection` |
| **Section 2** (Def. 2.1, Eqs. (2.1)–(2.16), (2.22)–(2.29)) | [`LCSStructure.lean`](Papers/arxiv_1707_06815/LCSStructure.lean) | `covDerivOneForm`, `IsClosedOneForm`, `IsConcircularFieldWith`, `LCSBaseStructure`, `LCSStructure`, `IsLPSasakian`, `curvatureTensor_decomp` (repaired Eq. (2.16)), `qsmcConnection`, Hayden uniqueness, `curvatureTensor_qsmcConnection` (Eq. (2.28)), `ricciTensor_qsmcConnection` (Eq. (2.29)) |
| **Section 2** (Submanifolds, Eqs. (2.17)–(2.21)) | [`SemiRiemannianSubmanifold.lean`](Papers/arxiv_1707_06815/SemiRiemannianSubmanifold.lean), [`GaussWeingarten.lean`](Papers/arxiv_1707_06815/GaussWeingarten.lean) | `SemiRiemannianSubmanifold`, `tanProj`, `normProj`, `inducedConnection`, `isLeviCivitaConnection_inducedConnection`, `gauss_formula`, `weingarten_formula`, `shapeOp`, `normalCovDeriv`, `meanCurvatureVec`, `IsTotallyUmbilical`, `IsTotallyGeodesic`, `IsMinimal` |
| **Sections 2–4** (Submanifold $(LCS)$ & QSMC structure, Eqs. (3.2)–(3.4), (3.6), (4.2)–(4.7), (4.9)) | [`LCSSubmanifold.lean`](Papers/arxiv_1707_06815/LCSSubmanifold.lean) | `IsXiTangent`, `xiSub`, `etaSub`, Lorentzian signature inheritance, `IsInvariantSubmanifold`, `inducedLCSBase`, `inducedConnection_qsmcConnection_apply`, `curvatureTensor_inducedQsmc`, `ricciTensor_inducedQsmc_expanded` (repaired Eq. (4.7)), `IsAntiInvariantSubmanifold`, `inducedConnection_qsmcConnection_eq_leviCivita` |
| **Sections 3–5** (Main Ricci Soliton Theorems 3.1–3.4, 4.1–4.2, 5.1) | [`RicciSolitons.lean`](Papers/arxiv_1707_06815/RicciSolitons.lean) | Pseudo-Riemannian contracted second Bianchi identity (`two_mul_divRicci_eq_mvfderiv_scalarCurvature`), intrinsic Bianchi $1$-dimensionality (`finrank_tangentSpace_eq_one_of_lcs_ricciSoliton`), automatic $\xi$-tangency of positive-dimensional anti-invariant submanifolds (`isXiTangent_of_antiInvariant`), and Theorems 3.1–3.4, 4.1–4.2, 5.1 |
| **Curved Lorentzian Models & Witnesses** | [`DeSitterModel.lean`](Papers/arxiv_1707_06815/DeSitterModel.lean), [`Witnesses.lean`](Papers/arxiv_1707_06815/Witnesses.lean) | Smooth flat-sliced de Sitter metric `deSitterMetric d c` on $\mathbb{R} \times \mathbb{R}^d$, `deSitterLCS`, totally geodesic slices `semiRiemannianSubmanifold_deSitterSlice`, 3D Lorentzian QSMC solitons (`c = 2` shrinking, `c = 1` steady, `c = 1/2` expanding), 1D worldline solitons, and counterexamples for `## Formalization Notes` |

---

## Summary of Main Theorems

All declarations live in `namespace Papers.arxiv_1707_06815`:

- **Theorem 3.1** (`etaEinstein_and_minimal_of_invariant_ricciSoliton`): Every Hausdorff invariant submanifold $M$ of an $(LCS)_n$-manifold carrying a Levi-Civita Ricci soliton $(g_M, \xi^\top, \lambda)$ is $\eta$-Einstein and minimal in $\widetilde{M}$.
- **Theorem 3.2 (repaired)** (`lambda_eq_of_invariant_ricciSoliton`, `finrank_eq_one_and_steady_of_invariant_ricciSoliton`, `soliton_sign_iff_of_lambda_eq`): On an invariant submanifold carrying a Levi-Civita Ricci soliton, $\lambda = -(\dim M - 1)(\alpha^2 - \rho)$; by the contracted second Bianchi identity and $\alpha \neq 0$, every nonempty Hausdorff example satisfies $\dim M = 1$ and $\lambda = 0$ (`IsSteadySoliton`), while algebraically for $m > 1$ the sign of $\lambda = -(m - 1)\Delta$ is opposite to the sign of $\Delta$.
- **Theorem 3.3** (`einstein_and_killing_of_antiInvariant_ricciSoliton`): Every Hausdorff anti-invariant submanifold $M$ of an $(LCS)_n$-manifold carrying a Levi-Civita Ricci soliton $(g_M, \xi^\top, \lambda)$ is Einstein and $\xi^\top$ is a Killing vector field (establishing $\xi \in TM$ automatically via `isXiTangent_of_antiInvariant` whenever $\dim M \ge 1$).
- **Theorem 3.4** (`isSteadySoliton_of_antiInvariant_ricciSoliton`): Every Levi-Civita Ricci soliton $(g_M, \xi^\top, \lambda)$ on a nonempty positive-dimensional Hausdorff anti-invariant submanifold of an $(LCS)_n$-manifold is steady ($\lambda = 0$).
- **Theorem 4.1** (`etaEinstein_of_invariant_qsmc_ricciSoliton` & `ricciTensor_of_invariant_qsmc_ricciSoliton`): Every Hausdorff invariant submanifold $M$ of an $(LCS)_n$-manifold carrying a Ricci soliton $(g_M, \xi^\top, \lambda)$ with respect to the induced quarter-symmetric metric connection is $\eta$-Einstein with respect to its Levi-Civita connection (witnessed in $\dim M = 3$ on flat-sliced de Sitter slices by `isRicciSolitonFor_qsmc_deSitterSlice_two`).
- **Theorem 4.2** (`etaEinstein_of_antiInvariant_qsmc_ricciSoliton` & `isEinsteinWith_of_antiInvariant_qsmc_ricciSoliton`): Every Hausdorff anti-invariant submanifold $M$ of an $(LCS)_n$-manifold carrying a Ricci soliton $(g_M, \xi^\top, \lambda)$ with respect to the induced quarter-symmetric metric connection is Einstein (and hence $\eta$-Einstein) with respect to its Levi-Civita connection.
- **Theorem 5.1** (`submanifold_ricciSoliton_summary`): Unified four-case classification table combining Theorems 3.1, 3.3, 4.1, and 4.2.
