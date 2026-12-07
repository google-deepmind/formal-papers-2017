# Invariant Submanifolds of $(LCS)_n$-Manifolds with Respect to Quarter-Symmetric Metric Connection

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:1706.09159v1` using Lean with standard axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

Four minor typographical and hypothesis discrepancies in `arXiv:1706.09159v1` are documented in
detail below, each accompanied by a verified counterexample on smooth connected
`(LCS)_n`-manifolds (`n > 2`, `m < n`) and a sharp amended theorem:

1. **Eq. `(2.21)`**: sign before $(\alpha^2 - \rho)$ repaired from $+$ to $-$.
2. **Eq. `(2.39)`**: dimension factor in the submanifold Ricci formula repaired from
   ambient $(n - 1)$ to submanifold $(m - 1)$.
3. **Theorem 4.3, Eqs. `(4.12)`–`(4.13)`**: tangential curvature head
   $\mathrm{tan}(\widetilde{R}(X, Y)Z) = R(X, Y)Z + A_{\sigma(X, Z)}Y - A_{\sigma(Y, Z)}X$ and
   differentiated arguments $\phi Y$, $\phi X$ (in place of printed $\phi Z$) restored.
4. **Theorem 5.4, item `(1)`**: standing hypothesis $\alpha \neq 1$ (explicit in Theorem 5.1)
   restored across the five-way equivalence.

This note records four minor statement discrepancies encountered while formalizing Shyamal Kumar Hui,
Laurian-Ioan Piscoran, and Tanumoy Pal, *Invariant submanifolds of $(LCS)_n$-Manifolds with respect
to quarter symmetric metric connection* (`arXiv:1706.09159v1`, submitted 28 June 2017). Each item
cites the exact compiled location in `main.tex`, explains the
algebraic origin of the discrepancy, points to a Lean counterexample constructed on smooth connected
`(LCS)_n`-manifolds satisfying all standing assumptions ($n > 2$, $m < n$), and identifies the
amended theorem proved in the formalization.

---

### 1. Sign of the $(\alpha^2 - \rho)\,\xi$ Term in the $\phi$-Projected Curvature Formula — Section 2, Eq. `(2.21)` (`main.tex:275–278`)

- **Compiled statement (`arXiv:1706.09159v1`, `main.tex:275–278`)**:
  $$\widetilde{R}(X, Y) Z = \phi\,\widetilde{R}(X, Y) Z + (\alpha^2 - \rho)\,\{g(Y, Z)\eta(X) - g(X, Z)\eta(Y)\}\,\xi.$$
- **Note**: On an $(LCS)_n$-manifold, Eq. `(2.12)` (`main.tex:219–221`,
  derived from Eq. `(2.9)` and Eq. `(2.11)`) states $\phi U = U + \eta(U)\,\xi$, i.e.
  $$U = \phi U - \eta(U)\,\xi.$$
  Applying this to $U = \widetilde{R}(X, Y) Z$ and substituting
  $$\eta(\widetilde{R}(X, Y) Z) = g(\widetilde{R}(X, Y) Z, \xi) = -g(\widetilde{R}(X, Y)\xi, Z) = (\alpha^2 - \rho)\,\{g(Y, Z)\eta(X) - g(X, Z)\eta(Y)\}$$
  from Eq. `(2.17)` shows that the sign before $(\alpha^2 - \rho)$ is $-$ rather
  than $+$:
  $$\widetilde{R}(X, Y) Z = \phi\,\widetilde{R}(X, Y) Z - (\alpha^2 - \rho)\,\{g(Y, Z)\eta(X) - g(X, Z)\eta(Y)\}\,\xi.$$
  (Evaluating both sides of the printed $+$ equation against $\eta$ using $\eta \circ \phi = 0$ and
  $\eta(\xi) = -1$ yields $\eta(\widetilde{R}(X, Y) Z) = -\eta(\widetilde{R}(X, Y) Z)$, forcing
  $\alpha^2 - \rho = 0$.)
- **Lean counterexample**: `Papers.arxiv_1706_09159.exists_counterexample_printed_curvature_φ_add`
  (`Papers/arxiv_1706_09159/Preliminaries.lean`), evaluated on the connected $4$-dimensional
  $(LCS)_4$-manifold `expGrwLorentzianConcircularStructure 2` ($n = 4 > 2$, $\alpha = 2$, $\rho = 0$,
  $\alpha^2 - \rho = 4 \neq 0$).
- **Formalized statement**: `Papers.arxiv_1706_09159.curvatureTensor_eq_φ_sub_ξ`
  (`Papers/arxiv_1706_09159/Preliminaries.lean`).

---

### 2. Submanifold vs. Ambient Dimension in the Intrinsic Ricci Formula — Section 2, Eq. `(2.39)` (`main.tex:420–422`)

- **Compiled statement (`arXiv:1706.09159v1`, `main.tex:420–422`)**: For an $m$-dimensional invariant
  submanifold $M$ of an $(LCS)_n$-manifold $\widetilde{M}$ ($m < n$),
  $$S(X, \xi) = (n - 1)(\alpha^2 - \rho)\eta(X), \qquad Q\xi = (n - 1)(\alpha^2 - \rho)\xi.$$
- **Note**: Because $S$ and $Q$ in Eqs. `(2.38)`–`(2.39)` denote the intrinsic Ricci tensor and
  Ricci operator of the $m$-dimensional submanifold $M$ (tracing $Y \mapsto R(Y, X)\xi = (\alpha^2 - \rho)(\eta(X)Y - \eta(Y)X)$
  over the $m$-dimensional tangent space $T_p M$), the trace equals $(m - 1)(\alpha^2 - \rho)\eta(X)$,
  matching Eq. `(3.4)` of the cited source Shaikh, Matsuyama, and Hui (*J. Egyptian
  Math. Soc.* **24** (2016), 263–269). When $m < n$ and $\alpha^2 \neq \rho$, $(m - 1) \neq (n - 1)$.
- **Lean counterexample**: `Papers.arxiv_1706_09159.exists_counterexample_printed_submanifold_ricci_ambient_dim`
  (`Papers/arxiv_1706_09159/Example.lean`), evaluated at $q_0 = (1, 0, 0)$ on the paper's own
  connected $3$-dimensional invariant submanifold $M = \mathbb{R}^3 \setminus \{0\}$ inside the
  connected $5$-dimensional $(LCS)_5$-manifold $\widetilde{M} = \mathbb{R}^5 \setminus \{0\}$ of
  Example 4.1 ($m = 3 < n = 5$, $\alpha(q_0) = 1$, $\rho(q_0) = 2$, where $S(\xi, \xi) = 2 \neq 4$).
- **Amended theorems**: `Papers.arxiv_1706_09159.IsInvariantSubmanifold.ricciTensor_ξ_right`
  and `Papers.arxiv_1706_09159.IsInvariantSubmanifold.ricciOp_ξ`
  (`Papers/arxiv_1706_09159/Preliminaries.lean`).

---

### 3. Tangential Head and Differentiated $\phi$-Arguments in the QSMC Gauss–Codazzi Formulas — Section 4, Theorem 4.3, Eqs. `(4.12)`–`(4.13)` (`main.tex:679–694`)

- **Compiled statement (`arXiv:1706.09159v1`, `main.tex:679–694`)**: Eq. `(4.12)` writes
  $$\begin{aligned}
  \mathrm{tan}(\overline{\widetilde{R}}(X, Y) Z) &= \widetilde{R}(X, Y) Z + \eta(\nabla_Y Z)\phi X - \eta(\nabla_X Z)\phi Y - g(\phi X, \nabla_Y Z)\xi \\
  &\quad + g(\phi Y, \nabla_X Z)\xi - A_{\sigma(Y, Z)} X + A_{\sigma(X, Z)} Y + X(\eta(Z))\phi Y \\
  &\quad - Y(\eta(Z))\phi X + \eta(Z)\nabla_X \phi Z - \eta(Z)\nabla_Y \phi Z - X(g(\phi Y, Z))\xi \\
  &\quad + Y(g(\phi X, Z))\xi - (\alpha - 1)g(\phi Y, Z)\phi X + (\alpha - 1)g(\phi X, Z)\phi Y \\
  &\quad - \eta(Z)\phi[X, Y] + g(\phi[X, Y], Z)\xi,
  \end{aligned}$$
  and Eq. `(4.13)` writes
  $$\begin{aligned}
  \mathrm{nor}(\overline{\widetilde{R}}(X, Y) Z) &= \sigma(X, \nabla_Y Z) - \sigma(Y, \nabla_X Z) + \nabla_X^\perp \sigma(Y, Z) \\
  &\quad - \nabla_Y^\perp \sigma(X, Z) + \eta(Z)\sigma(X, \phi Z) - \eta(Z)\sigma(Y, \phi Z) - \sigma([X, Y], Z).
  \end{aligned}$$
  (In addition, Eq. `(4.14)` at `main.tex:699` has a minor typographical repetition
  $\overline{\widetilde{\nabla}}_X\overline{\widetilde{\nabla}}_Y Z - \overline{\widetilde{\nabla}}_X\overline{\widetilde{\nabla}}_Y Z$
  where the second term is intended to be $\overline{\widetilde{\nabla}}_Y\overline{\widetilde{\nabla}}_X Z$,
  which the proof immediately uses at `main.tex:706–711`.)
- **Note**:
  1. In Eq. `(4.12)`, the Levi-Civita tangential curvature contribution is
     $\mathrm{tan}(\widetilde{R}(X, Y) Z) = R(X, Y) Z + A_{\sigma(X, Z)} Y - A_{\sigma(Y, Z)} X$
     (by the Levi-Civita Gauss equation `(2.34)`): writing $\widetilde{R}(X, Y) Z$
     together with $-A_{\sigma(Y, Z)} X + A_{\sigma(X, Z)} Y$ either leaves an ambient vector with a
     normal component or double-counts the shape-operator terms if $\widetilde{R}(X, Y) Z$ is read via
     `main.tex:393` as already denoting the tangential part. Replacing the leading $\widetilde{R}(X, Y) Z$
     by the intrinsic curvature $R(X, Y) Z$ gives the exact tangential part.
  2. In $\overline{\widetilde{\nabla}}_X(\overline{\widetilde{\nabla}}_Y Z)$ and
     $-\overline{\widetilde{\nabla}}_Y(\overline{\widetilde{\nabla}}_X Z)$, differentiating
     $+\eta(Z)\,\phi Y$ along $X$ and $-\eta(Z)\,\phi X$ along $Y$ produces tangential terms
     $+\eta(Z)\nabla_X(\phi Y) - \eta(Z)\nabla_Y(\phi X)$ and normal terms
     $+\eta(Z)\sigma(X, \phi Y) - \eta(Z)\sigma(Y, \phi X)$, whereas Eqs. `(4.12)`–`(4.13)` print
     $\phi Z$ in place of $\phi Y$ and $\phi X$. Moreover, on an invariant submanifold, Eq. `(2.41)`
     gives $\sigma(X, \phi Y) = \sigma(X, Y) = \sigma(Y, X) = \sigma(Y, \phi X)$, so
     the true normal $\eta(Z)$-terms cancel identically and $\mathrm{nor}(\overline{\widetilde{R}}(X, Y) Z)$
     equals the classical Levi-Civita Codazzi expression $(\widetilde{\nabla}_X \sigma)(Y, Z) - (\widetilde{\nabla}_Y \sigma)(X, Z)$.
- **Lean counterexamples**:
  - Tangential Eq. `(4.12)`: `Papers.arxiv_1706_09159.exists_counterexample_printed_qsmc_gauss_tan`
    (`Papers/arxiv_1706_09159/InvariantSubmanifold.lean`) on a connected $2$-dimensional totally
    geodesic invariant submanifold of the connected $4$-dimensional $(LCS)_4$-manifold
    `expGrwLorentzianConcircularStructure 2` ($m = 2 < n = 4$, $\alpha = 2$, where $\sigma = 0$ removes
    any ambiguity in the $A_\sigma$ terms and setting $Z = \xi$, $Y = \xi$, $X \perp \xi$ makes
    $+\eta(\xi)\nabla_X(\phi Y) - \eta(\xi)\nabla_Y(\phi X) = \nabla_\xi X \neq 0$ while
    $\phi Z = \phi \xi = 0$).
  - Normal Eq. `(4.13)`: `Papers.arxiv_1706_09159.exists_counterexample_printed_qsmc_gauss_nor`
    (`Papers/arxiv_1706_09159/CylinderCounterexamples.lean`) on a connected $2$-dimensional curved
    circular cylinder immersed in a connected $4$-dimensional $(LCS)_4$-manifold ($m = 2 < n = 4$,
    where at $Z = \xi$, $\phi Z = 0$ makes the printed residue vanish while evaluating at a spacelike
    $Z = X \perp \xi$ and $Y = \xi$ makes $+\eta(Z)\sigma(X, \phi Z) - \eta(Z)\sigma(Y, \phi Z)$ and
    the printed expression disagree whenever $Z$ has both $\xi$- and $\phi$-components: specifically,
    at $Z = \xi + X$, $\eta(Z) = -1$ and $\sigma(X, \phi Z) - \sigma(\xi, \phi Z) = \sigma(X, X) \neq 0$).
- **Amended theorems**:
  `Papers.arxiv_1706_09159.IsInvariantSubmanifold.tanPull_curvatureTensor_qsmcConnection_eq`
  and `Papers.arxiv_1706_09159.IsInvariantSubmanifold.norProj_curvatureTensor_qsmcConnection_eq`
  (`Papers/arxiv_1706_09159/InvariantSubmanifold.lean`).

---

### 4. Omission of $\alpha \neq 1$ in Item `(1)` of the Recurrence Equivalence — Section 5, Theorem 5.4 (`main.tex:828–830`)

- **Compiled statement (`arXiv:1706.09159v1`, `main.tex:828–830`)**: Theorem 5.4 states that on an
  invariant submanifold $M$ of an $(LCS)_n$-manifold $\widetilde{M}$ admitting a quarter-symmetric
  metric connection, the following five conditions are equivalent:
  1. $\sigma$ is recurrent;
  2. $\sigma$ is $2$-recurrent with $\alpha \neq 1$;
  3. $\sigma$ is generalized $2$-recurrent with $\alpha \neq 1$;
  4. $M$ has parallel third fundamental form, with $\alpha \neq 1$;
  5. $M$ is totally geodesic with respect to the Levi-Civita connection.
- **Note**: Theorem 5.1 (`main.tex:730–732`) proves `(1) ↔ (5)` under the explicit hypothesis
  $\alpha \neq 1$, because evaluating $(\overline{\widetilde{\nabla}}_X \sigma)(Y, \xi) = \pi(X)\sigma(Y, \xi)$
  gives $(\alpha - 1)\sigma(X, Y) = 0$ (`main.tex:746`), which vanishes identically when $\alpha = 1$
  (the LP-Sasakian case). In Theorem 5.4, item `(1)` omits $\alpha \neq 1$, so `(1) → (5)` fails when
  $\alpha = 1$ on any non-totally-geodesic invariant submanifold whose second fundamental form is
  parallel/recurrent; symmetrically, placing "with $\alpha \neq 1$" inside clauses `(2)`–`(4)` rather
  than as a common hypothesis on the theorem makes `(5) → (2)` fail on totally geodesic submanifolds of
  LP-Sasakian ($\alpha = 1$) manifolds. Placing $\forall x \in M,\; \alpha(f(x)) \neq 1$ as the shared
  standing hypothesis restores the full five-way equivalence.
- **Lean counterexample**: `Papers.arxiv_1706_09159.exists_counterexample_printed_thm54_alpha_eq_one`
  (`Papers/arxiv_1706_09159/CylinderCounterexamples.lean`), constructing a connected $2$-dimensional
  invariant circular cylinder in the connected $4$-dimensional LP-Sasakian $(LCS)_4$-manifold
  `expGrwLorentzianConcircularStructure 1` ($m = 2 < n = 4$, $\alpha = 1$ everywhere) whose second
  fundamental form is QSMC-recurrent (with recurrence $1$-form $\eta_M$, satisfying
  $(\overline{\widetilde{\nabla}}_X \sigma)(Y, Z) = \eta_M(X)\,\sigma(Y, Z)$) while $\sigma \neq 0$.
- **Amended theorem & non-vacuity witness**:
  `Papers.arxiv_1706_09159.IsInvariantSubmanifold.tfae_qsmc_recurrent_invariantSubmanifold`
  (`Papers/arxiv_1706_09159/RecurrentSubmanifold.lean`), accompanied by the two-sided connected
  $m = 2 < n = 4$, $\alpha = 2 \neq 1$ witness
  `Papers.arxiv_1706_09159.exists_nonvacuity_qsmc_recurrent_dichotomy`
  (`Papers/arxiv_1706_09159/CylinderCounterexamples.lean`).

## Source & Attribution

- **Title**: *Invariant submanifolds of $(LCS)_n$-Manifolds with respect to quarter symmetric metric connection*
- **Authors**: Shyamal Kumar Hui, Laurian-Ioan Piscoran, and Tanumoy Pal
- **Copyright**: Copyright © 2017 Shyamal Kumar Hui, Laurian-Ioan Piscoran, and Tanumoy Pal (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/1706.09159 — formalized from `arXiv:1706.09159v1` (submitted 28 June 2017; `math.DG`, MSC 2000: `53C15`, `53C25`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The source preprint is licensed without warranties of any kind, as set forth in Section 5 of the CC BY 4.0 legal code (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_1706_09159/*.lean`) and companion documentation (`README.md`) constitute an AI-generated formalization adapted from `arXiv:1706.09159v1`. Mathematical definitions, examples, theorem statements, and proofs have been translated and verified in Lean 4, with four minor statement discrepancies documented and repaired in [Formalization Notes](#formalization-notes). No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all five sections of `arXiv:1706.09159v1` in **Lean with standard axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with zero `megatheorem` axioms and zero open-conjecture
hypotheses:

- **Ambient Lorentzian concircular geometry**: Smooth `C^∞` manifolds equipped with smooth
  nondegenerate Lorentzian metrics (`ContMDiffNondegenerateMetric`, `IsLorentzianMetric`), smooth
  linear connections (`CovariantDerivative`), Yano concircular vector fields
  (`IsConcircularVectorField`), and Shaikh's `(LCS)_n` structures (`LorentzianConcircularStructure`),
  together with generalized Robertson–Walker warped-product models (`grwLorentzianConcircularStructure`,
  `expGrwLorentzianConcircularStructure`).
- **Quarter-symmetric metric connections (Sections 1 & 3)**: Golab–Hayden characterization and
  uniqueness (`IsQuarterSymmetricMetricConnection`, `qsmcConnection`,
  `eq_qsmcConnection_of_isQuarterSymmetricMetric`) of the quarter-symmetric metric connection
  $$\overline{\nabla}_X Y = \nabla_X Y + \eta(Y)\,\phi X - g(\phi X, Y)\,\xi,$$
  its curvature tensor $\overline{R}$, Ricci tensor $\overline{S}$, scalar curvature $\overline{r}$,
  Ricci operator $\overline{Q}$, Reeb contractions, and algebraic curvature symmetries (Theorem 3.1).
- **Pseudo-Riemannian & invariant submanifold theory (Sections 2 & 4)**: Smooth pseudo-isometric
  immersions (`IsPseudoIsometricImmersion`) with nondegenerate induced metric, orthogonal
  tangent-normal splitting, Gauss and Weingarten formulas, shape operator, normal connection, first
  and second van der Waerden–Bortolotti covariant derivatives of the second fundamental form $\sigma$
  (`secondCovDerivSFF` formalizes the standard tensorial expansion of $(\nabla_X \nabla_Y \sigma)(Z, W)$
  in Eqs. `(2.27)` and `(5.2)` with $-(\nabla_Y \sigma)(Z, \nabla_X W)$ in place of the printed
  $X, Y$-transposed $-(\nabla_X \sigma)(Z, \nabla_Y W)$),
  mean curvature $H$, Deszcz–Tachibana and Yano–Kon extrinsic curvature operators, and
  Bejancu–Papaghiuc invariant submanifolds (`IsInvariantSubmanifold`). On any invariant submanifold,
  the induced connection of the ambient quarter-symmetric metric connection coincides with the
  intrinsic quarter-symmetric metric connection, the second fundamental forms satisfy
  $\overline{\sigma} = \sigma$ (Theorem 4.1), the mean curvature vectors coincide
  ($\overline{H} = H$, Theorem 4.2), minimality and total umbilicity are preserved (Corollaries 4.1
  and 4.2), and the tangential and normal Gauss–Codazzi decompositions hold for $\overline{\widetilde{R}}$
  (amended Theorem 4.3).
- **Explicit `(LCS)_5` submanifold example (Section 4, Example 4.1)**: The punctured `5`-dimensional
  manifold $\widetilde{M} = \mathbb{R}^5 \setminus \{0\}$ with frame
  $e_1 = e^{-z}\partial_x$, $e_2 = e^{-z}\partial_y$, $e_3 = \xi = e^{-2z}\partial_z$,
  $e_4 = e^{-z}\partial_u$, $e_5 = e^{-z}\partial_v$, concircular scalars $\alpha = e^{-2z}$ and
  $\rho = 2e^{-4z}$, and isometric inclusion $f(x, y, z) = (x, y, z, 0, 0)$ of the connected
  `3`-dimensional invariant submanifold $M = \mathbb{R}^3 \setminus \{0\}$. (In Example 4.1's display
  `(4.9)`, `main.tex:636`, a tangent vector $X = x_1 e_1 + x_2 e_2 + x_3 e_3 \in TM$ has normal
  components $x_4 = x_5 = 0$, so $e^{-2z}(x_4 y_3 e_4 + x_5 y_3 e_5) = 0$; this matches the paper's
  immediately following conclusion at `main.tex:655–656` that $\overline{\sigma} = \sigma = 0$,
  $\overline{H} = H = 0$, and $M$ is minimal and totally umbilical with respect to both connections.)
- **Recurrent invariant submanifolds (Section 5)**: Equivalence of recurrence (Theorem 5.1),
  parallel third fundamental form $\overline{\widetilde{\nabla}}^2 \sigma = 0$ (Theorem 5.2),
  `2`-recurrence (Corollary 5.1), generalized `2`-recurrence (Theorem 5.3), and Levi-Civita total
  geodesicity ($\sigma = 0$) whenever $\alpha \neq 1$ along $M$ (amended Theorem 5.4, formalized for
  both smooth `1`-form/`(0, 2)`-tensor recurrence and Roter's general bilinear-product formulation), together with
  explicit connected `m = 2 < n = 4` cylinder witnesses demonstrating both branches of the
  $\alpha = 2 \neq 1$ dichotomy and sharpness at $\alpha = 1$.

## Module Structure & Section Mapping

| Paper section (`arXiv:1706.09159v1`) | Module(s) | Key contents |
|:--- |:--- |:--- |
| General `(LCS)_n` & QSMC foundations (Sections 1–3) | `PaperLib/Geometry/Lorentzian/ConcircularStructure.lean` | `LorentzianConcircularStructure`, `(LCS)_n` curvature/Ricci identities, `IsQuarterSymmetricMetricConnection`, `qsmcConnection`, uniqueness, QSMC curvature/Ricci/scalar curvature, warped-product `(LCS)_n` models |
| General pseudo-Riemannian submanifolds (Section 2) | `PaperLib/Geometry/PseudoRiemannian/SubmanifoldExt.lean`, `PaperLib/Geometry/PseudoRiemannian/SubmanifoldCurvature.lean` | `IsPseudoIsometricImmersion`, `tanProj`/`norProj`, `inducedConn`, `secondFundForm`, `submanifoldShapeOp`, `normalConn`, `meanCurvature`, `IsTotallyGeodesic`, `IsMinimal`, `IsTotallyUmbilical`, `covDerivSFF`, `secondCovDerivSFF`, Gauss–Codazzi equations |
| Sections 2 & 3 (`Definitions 2.1–2.2`, `Theorem 3.1`, Eqs. `(2.6)`–`(2.41)`, `(3.1)`–`(3.14)`) | `Papers/arxiv_1706_09159/Preliminaries.lean` | `IsConcircularVectorField`, `isConcircularVectorField_ξ`, `mvfderiv_ρ_eq`, repaired Eq. `(2.21)` (`curvatureTensor_eq_φ_sub_ξ`) & counterexample, `wedgeEndo`, `tachibanaSFF`, `curvDerivSFF`, `IsInvariantSubmanifold`, `inducedLCS`, Shaikh–Matsuyama–Hui submanifold identities, `qsmcCurvatureSymmetries` |
| Section 4 (`Theorems 4.1–4.3`, `Corollaries 4.1–4.2`, Eqs. `(4.1)`–`(4.5)`, `(4.10)`–`(4.15)`) | `Papers/arxiv_1706_09159/InvariantSubmanifold.lean` | QSMC Gauss & Weingarten formulas, `invariantSubmanifold_qsmc_and_secondFundForm`, `meanCurvature_qsmcConnection_eq`, `isMinimal_qsmcConnection_iff`, `isTotallyUmbilical_qsmcConnection_iff`, repaired QSMC Gauss–Codazzi (`tanPull_curvatureTensor_qsmcConnection_eq`, `norProj_curvatureTensor_qsmcConnection_eq`) & tangential counterexample |
| Section 4 (`Example 4.1`, Eqs. `(4.6)`–`(4.9)`) & Eq. `(2.39)` counterexample | `Papers/arxiv_1706_09159/Example.lean` | Smooth `(LCS)_5` structure on $\mathbb{R}^5 \setminus \{0\}$ (`exampleAmbientLCS`), inclusion of $\mathbb{R}^3 \setminus \{0\}$ (`exampleImmersion`), frame Gram/connection tables, `exampleIsInvariantSubmanifold`, `example_isTotallyGeodesic`, `exists_counterexample_printed_submanifold_ricci_ambient_dim` |
| Section 5 (`Theorems 5.1–5.4`, `Corollary 5.1`, Eqs. `(2.1)`–`(2.5)`, `(5.1)`–`(5.11)`) | `Papers/arxiv_1706_09159/RecurrentSubmanifold.lean` | `IsRecurrentSFF`, `IsRoterRecurrentSFF`, `HasParallelThirdFundForm`, `IsTwoRecurrentSFF`, `IsGeneralizedTwoRecurrentSFF`, QSMC Reeb contractions of $\overline{\widetilde{\nabla}}\sigma$ and $\overline{\widetilde{\nabla}}^2\sigma$, Theorems 5.1–5.3, Corollary 5.1, amended Theorem 5.4 (`tfae_qsmc_recurrent_invariantSubmanifold`) |
| Curved cylinder counterexamples & non-vacuity (`m = 2 < n = 4`) | `Papers/arxiv_1706_09159/CylinderCounterexamples.lean` | Non-totally-geodesic `2`-dimensional circular cylinder in `4`-dimensional warped `(LCS)_4`, normal QSMC Codazzi counterexample (`exists_counterexample_printed_qsmc_gauss_nor`), LP-Sasakian $\alpha = 1$ counterexample (`exists_counterexample_printed_thm54_alpha_eq_one`), joint $\alpha = 2 \neq 1$ non-vacuity (`exists_nonvacuity_qsmc_recurrent_dichotomy`) |
