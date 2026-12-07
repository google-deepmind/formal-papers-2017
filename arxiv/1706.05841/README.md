# Some Results on $\varphi$-Convex Functions and Geodesic $\varphi$-Convex Functions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

- **Title**: *Some results on $\varphi$--convex functions and geodesic $\varphi$-convex functions*
- **Authors**: Absos Ali Shaikh, Akhlad Iqbal, and Chandan Kumar Mondal
- **Preprint**: `arXiv:1706.05841v1` (https://arxiv.org/abs/1706.05841)
- **Journal**: *Differential Geometry - Dynamical Systems*, 20 (2018), 159–170

## Formalization Notes

The notes below record mathematical discrepancies encountered while formalizing the compiled LaTeX
source of:

- Absos Ali Shaikh, Akhlad Iqbal, and Chandan Kumar Mondal, *"Some results on $\varphi$--convex
  functions and geodesic $\varphi$-convex functions"*, `arXiv:1706.05841v1`
  (https://arxiv.org/abs/1706.05841), *Differential Geometry - Dynamical Systems*, 20 (2018),
  159–170.

Entries 1–7 cite the compiled location in `main.tex`
(`arXiv:1706.05841v1`), explain the mathematical discrepancy under the paper's standing
assumptions, point to a compiling Lean 4 counterexample on genuine carriers in
`Papers/arxiv_1706_05841/ErrataWitnesses.lean`, and identify the corresponding amended statement
proved in the formalization. Section 8 records formalization and notation notes for statements
with domain/symbol typos or proof repairs.

---

### Statement Discrepancies (with Lean 4 Counterexamples)

#### 1. Section 2, Remark after Definition 2.8 (`main.tex`, lines 114–117)

- **Compiled statement (`arXiv:1706.05841v1`)**: For a differentiable function $f: A \to
  \mathbb{R}$ on a totally convex set $A \subseteq M$, "$f$ is called geodesic $\varphi$-convex if
  and only if $df_x \dot{\alpha}_{xy} \le \varphi(f(y), f(x))$".
- **Note**: The forward implication ($\Rightarrow$) holds by differentiating
  $f(\alpha_{xy}(t)) \le f(x) + t \varphi(f(y), f(x))$ at $t = 0^+$. However, unlike the classical
  case $\varphi(u, v) = u - v$, the converse implication ($\Leftarrow$) does not hold for arbitrary
  bifunctions $\varphi$: the first-order bound at the endpoints does not control interior values
  when $\varphi$ is nonlinear. For example, on $M = \mathbb{R}$ ($I = [0, 1]$), $f(x) = x^2$ and
  $\varphi(u, v) = 2\sqrt{v}(\sqrt{u} - \sqrt{v})$ satisfy $f'(x)(y - x) = 2x(y - x) =
  \varphi(f(y), f(x))$ for all $x, y \in [0, 1]$, yet at $x = 1, y = 0, t = 1/2$,
  $f(1/2) = 1/4 > 0 = f(0) + \frac{1}{2}\varphi(f(1), f(0))$.
- **Lean counterexample**: `Papers.arxiv_1706_05841.not_remark_mvfderiv_imp_phiConvexOn` and
  `Papers.arxiv_1706_05841.not_remark_mvfderiv_imp_geodesicPhiConvexOn`
  (`Papers/arxiv_1706_05841/ErrataWitnesses.lean`).
- **Formalized statement**: The valid forward implication is proved for arbitrary smooth Riemannian
  manifolds as `Papers.arxiv_1706_05841.GeodesicPhiConvexOn.mvfderiv_le`
  (`Papers/arxiv_1706_05841/GeodesicPhiConvex.lean`).

#### 2. Section 2, Example 2.1 (`main.tex`, lines 124–133)

- **Compiled statement (`arXiv:1706.05841v1`)**: On the cylinder $M = \mathbb{R} \times
  \mathbb{S}^1$, $f(x, s) = x^3$ is not geodesically convex, and for $\varphi(u, v) = u^3 - v^3$,
  $(t x + (1 - t) y)^3 \le y^3 + t(x^3 - y^3) = f(y, s_2) + t \varphi(f(x, s_1), f(y, s_2))$,
  proving $f$ is geodesic $\varphi$-convex on $M$.
- **Note**: In the final line of the display, $\varphi(f(x, s_1), f(y, s_2))$ equals
  $(x^3)^3 - (y^3)^3 = x^9 - y^9$, not $x^3 - y^3$ (which would correspond to $\varphi(u, v) =
  u - v$, i.e., ordinary geodesic convexity, which fails for $x^3$). Moreover, for the printed
  $\varphi(u, v) = u^3 - v^3$, $f(x, s) = x^3$ is not geodesic $\varphi$-convex on $\mathbb{R}
  \times \mathbb{S}^1$: along the axial geodesic from $(0, 1)$ to $(1/2, 1)$ at $t = 1/2$,
  $f(\alpha(1/2)) = (1/4)^3 = 1/64$, whereas $f(0, 1) + \frac{1}{2}((1/8)^3 - 0^3) = 1/1024 <
  1/64$.
- **Lean counterexample**: `Papers.arxiv_1706_05841.cylinderCube_not_geodesicPhiConvexOn_cube_sub`
  on the genuine product Riemannian cylinder `Papers.arxiv_1706_05841.CylinderManifold`
  (`Papers/arxiv_1706_05841/ErrataWitnesses.lean`).
- **Formalized statement**: `Papers.arxiv_1706_05841.cylinderCube_not_geodesicConvexOn` verifies
  the first claim ($f(x, s) = x^3$ is not geodesically convex on $\mathbb{R} \times \mathbb{S}^1$),
  and `Papers.arxiv_1706_05841.cylinderCube_geodesicPhiConvexOn_all` proves that for $\varphi(u,
  v) = 6(|u| + |v|)$, $f(x, s) = x^3$ is geodesic $\varphi$-convex on all of $\mathbb{R} \times
  \mathbb{S}^1$, establishing the intended separation between geodesic $\varphi$-convexity and
  geodesic convexity on $M = \mathbb{R} \times \mathbb{S}^1$.

#### 3. Section 3, Converse of Inequality `(3.1)` (`main.tex`, lines 158–168)

- **Compiled statement (`arXiv:1706.05841v1`)**: "Rearranging the above terms we get
  $\frac{f(x_2) - f(x)}{x_2 - x} \ge \frac{\varphi(f(x_1), f(x_2))}{x_1 - x_2}$ for
  $x_1 < x < x_2$ in $I$ `(3.1)`. So, a function $f$ is $\varphi$-convex if it satisfies the
  inequality `(3.1)`."
- **Note**: Inequality `(3.1)` is stated only for ordered pairs $x_1 < x < x_2$ and $t \in
  (0, 1)$, so it neither controls the endpoint $t = 1$ ($f(x_1) \le f(x_2) + \varphi(f(x_1),
  f(x_2))$) nor covers the reversed ordering $x_2 < x < x_1$ (evaluating $\varphi(f(x_1), f(x_2))$
  with $x_1 > x_2$). Even when $f(x_1) \le f(x_2) + \varphi(f(x_1), f(x_2))$ holds for all $x_1,
  x_2 \in I$, `(3.1)` for $x_1 < x < x_2$ alone does not imply $\varphi$-convexity: on $I = [0,
  1]$ with $f(x) = -x^2$ and $\varphi(u, v) = \max(2 + 3(u - v), u - v)$, both the $t = 1$ bound
  and `(3.1)` hold everywhere on $I$, yet at $x = 1, y = 0, t = 1/2$, $f(1/2) = -1/4 > -1/2 =
  f(0) + \frac{1}{2}\varphi(f(1), f(0))$.
- **Lean counterexample**: `Papers.arxiv_1706_05841.not_div_le_slope_imp_phiConvexOn`
  (`Papers/arxiv_1706_05841/ErrataWitnesses.lean`).
- **Formalized statement**: `Papers.arxiv_1706_05841.phiConvexOn_of_div_le_slope`
  (`Papers/arxiv_1706_05841/PhiConvexBasic.lean`) includes the $t = 1$ endpoint bound together with
  both ordered secant inequalities $x_1 < x < x_2$ and $x_2 < x < x_1$.

#### 4. Section 3, Theorem 3.1 (`main.tex`, lines 170–190)

- **Compiled statement (`arXiv:1706.05841v1`)**: If $f : I \to \mathbb{R}$ is differentiable and
  $\varphi$-convex on $I$ and $f(x_1) \ne f(x_2)$ (with $x_1 < x_2$ in $I$), then there exist
  $\xi, \eta \in (x_1, x_2)$ such that
  $$f'(\xi) \ge \frac{\varphi(f(x_1), f(x_2))}{f(x_1) - f(x_2)} f'(\eta) \ge f'(\eta).$$
- **Note**: The first inequality `(3.2)` holds as stated. However, in the second inequality
  `(3.3)`, because $f'(\eta) = \frac{f(x_2) - f(x_1)}{x_2 - x_1}$, the middle product equals
  $\frac{\varphi(f(x_1), f(x_2))}{x_1 - x_2}$. Since $\varphi(f(x_1), f(x_2)) \ge f(x_1) - f(x_2)$
  and $x_1 - x_2 < 0$, dividing by the negative quantity $x_1 - x_2$ reverses the inequality:
  $$\frac{\varphi(f(x_1), f(x_2))}{f(x_1) - f(x_2)} f'(\eta) =
    \frac{\varphi(f(x_1), f(x_2))}{x_1 - x_2} \le \frac{f(x_1) - f(x_2)}{x_1 - x_2} = f'(\eta).$$
  For instance, on $I = [0, 1]$ with $f(x) = x$, $\varphi(u, v) = (u - v) + 1$, $x_1 = 0$, and
  $x_2 = 1$, $f'(\eta) = 1$ everywhere while the middle expression is $\frac{0}{-1} \cdot 1 = 0 <
  1$.
- **Lean counterexample**: `Papers.arxiv_1706_05841.not_thm31_second_ineq`
  (`Papers/arxiv_1706_05841/ErrataWitnesses.lean`).
- **Formalized statement**: `Papers.arxiv_1706_05841.PhiConvexOn.exists_deriv_ge_mul_deriv` (first
  inequality `(3.2)`), `Papers.arxiv_1706_05841.PhiConvexOn.exists_deriv_ge_mul_deriv_le_deriv`
  (sharp reversed second inequality), and
  `Papers.arxiv_1706_05841.PhiConvexOn.exists_deriv_ge_mul_deriv_ge_deriv_of_eq` (the equality
  case $\varphi(f(x_1), f(x_2)) = f(x_1) - f(x_2)$) in `Papers/arxiv_1706_05841/PhiConvexBasic.lean`.

#### 5. Section 3, Theorem 3.2 (`main.tex`, lines 192–208)

- **Compiled statement (`arXiv:1706.05841v1`)**: For a differentiable $\varphi$-convex function
  $f : I \to \mathbb{R}$ and $x < y < z$ in $I$,
  $$f'(y) + f'(z) \le \frac{\varphi(f(x), f(y)) + \varphi(f(y), f(z))}{x - z}.$$
- **Note**: The proof establishes the valid intermediate inequality
  $f'(y)(x - y) + f'(z)(y - z) \le \varphi(f(x), f(y)) + \varphi(f(y), f(z))$. It then deduces
  $(x - z)(f'(y) + f'(z)) \le f'(y)(x - y) + f'(z)(y - z)$ from $x - z < x - y$ and $x - z < y - z$
  (which requires $f'(y) \ge 0$ and $f'(z) \ge 0$), and divides by $x - z < 0$ without reversing
  the inequality sign. Even for the linear convex function $f(t) = t$ on $[0, 2]$ with
  $\varphi(u, v) = u - v$ at $(x, y, z) = (0, 1, 2)$, $f'(1) + f'(2) = 2$ while the right-hand
  side is $(-1 - 1)/(-2) = 1$.
- **Lean counterexample**: `Papers.arxiv_1706_05841.not_thm32_printed_ineq`
  (`Papers/arxiv_1706_05841/ErrataWitnesses.lean`).
- **Formalized statement**: Both the unconditional intermediate inequality
  `Papers.arxiv_1706_05841.PhiConvexOn.deriv_mul_sub_add_deriv_mul_sub_le` and the sign-corrected
  quotient inequality `Papers.arxiv_1706_05841.PhiConvexOn.div_le_deriv_add_deriv` (under
  $f'(y), f'(z) \ge 0$) are proved in `Papers/arxiv_1706_05841/PhiConvexBasic.lean`.

#### 6. Section 4, Remark after Theorem 4.2 (`main.tex`, line 245)

- **Compiled statement (`arXiv:1706.05841v1`)**: "In Theorem 4.2, if $g$ is strictly
  $\varphi$-convex, then $g \circ f$ is also strictly geodesic $\varphi$-convex."
- **Note**: If $f : A \to \mathbb{R}$ is constant (for example $f \equiv 0$, which is
  geodesically convex) and $g(u) = u^2$ on $[0, \infty)$ (non-decreasing and strictly convex), then
  $g \circ f \equiv 0$ is constant and therefore not strictly geodesic $\varphi$-convex for
  $\varphi(u, v) = u - v$. Strictness requires $f(x) \ne f(y)$ whenever $x \ne y$ (injectivity of
  $f$ on $A$).
- **Lean counterexample**: `Papers.arxiv_1706_05841.not_thm42_remark_const`
  (`Papers/arxiv_1706_05841/ErrataWitnesses.lean`).
- **Formalized statement**: `Papers.arxiv_1706_05841.GeodesicConvexOn.comp_strictPhiConvexOn` in
  `Papers/arxiv_1706_05841/GeodesicPhiConvex.lean` adds `InjOn f A`.

#### 7. Section 4, Example 4.1 (`main.tex`, lines 309–311)

- **Compiled statement (`arXiv:1706.05841v1`)**: Both $\varphi(x, y) = x + y$ and
  $\psi(x, y) = xy$ on $\mathbb{R}^2$ are sequentially upper bounded functions.
- **Note**: On all of $\mathbb{R}^2$, $\psi(x, y) = xy$ is not sequentially upper bounded on
  bounded negative sequences: taking $x = y = (-2, -1, -1, \dots)$ gives $\sup_n x_n = \sup_n y_n =
  -1$ so $\psi(\sup_n x_n, \sup_n y_n) = 1$, whereas $\sup_n \psi(x_n, y_n) = (-2)(-2) = 4 > 1$.
  (Multiplication is sequentially upper bounded on $[0, \infty)^2$, whereas $\varphi(x, y) = x + y$
  is sequentially upper bounded on all of $\mathbb{R}^2$.)
- **Lean counterexample**: `Papers.arxiv_1706_05841.not_isSequentiallyUpperBounded_mul`
  (`Papers/arxiv_1706_05841/ErrataWitnesses.lean`).
- **Formalized statement**: `Papers.arxiv_1706_05841.isSequentiallyUpperBounded_add` proves
  sequential upper boundedness of $\varphi(x, y) = x + y$ on $\mathbb{R}^2$
  (`Papers/arxiv_1706_05841/PhiConvexBasic.lean`).

---

### Formalization and Notation Notes

#### 8. Section 4, Theorem 4.12 (`main.tex`, lines 380–392) and Theorem 4.8 (`main.tex`, lines 336–341)

- **Theorem 4.12 (`main.tex`, lines 380–392)**: Line 381 states that $S \subseteq M$ is a
  geodesic invex set with respect to $\eta$, writes "$f : S \to \mathbb{R}$ is geodesic
  $\varphi$-convex", "$g : I \to \mathbb{R}$ is a non-decreasing $G$-preinvex function with respect
  to $\phi$ and $\psi$", and concludes "$g \circ f : I \to \mathbb{R}$ is a geodesic $\psi$-convex
  function", while the proof uses the geodesic invex curve $\alpha_{xy}$ of $S$ (Definition 2.11,
  geodesic $\varphi$-preinvexity) and evaluates $g(f(y) + t\varphi(f(x), f(y)))$ on $x, y \in S$.
  In `Papers.arxiv_1706_05841.GeodesicPhiPreinvexOn.comp_gPreinvexOn`
  (`Papers/arxiv_1706_05841/GeodesicPhiConvex.lean`), the domain of $g \circ f$ is $S$, $\phi$ and
  $\varphi$ are unified as $\varphi$, and $f$ and $g \circ f$ are typed with
  `GeodesicPhiPreinvexOn` matching the proof and assumption on $S$.
- **Theorem 4.8 (`main.tex`, lines 336–341)**: The compiled proof applies Theorem 4.4 to an
  arbitrary coordinate chart $(U, \psi)$ and invokes Theorem 4.5 on
  $f \circ \psi^{-1}$, overlooking that the pushed-forward connection $\psi_* \nabla$ need not have
  Euclidean straight lines as geodesics. The theorem statement itself holds unconditionally on any
  smooth Hausdorff boundaryless Riemannian manifold and is proved intrinsically via normal
  exponential balls in `Papers.arxiv_1706_05841.GeodesicPhiConvexOn.continuousOn_interior`
  (`Papers/arxiv_1706_05841/GeodesicPhiConvexAnalysis.lean`).

## Source & Attribution

- **Title**: *Some results on $\varphi$--convex functions and geodesic $\varphi$-convex functions*
- **Authors / Creators**: Absos Ali Shaikh, Akhlad Iqbal, and Chandan Kumar Mondal
- **Copyright**: Copyright © 2017 Absos Ali Shaikh, Akhlad Iqbal, and Chandan Kumar Mondal, retained
  under the Creative Commons Attribution 4.0 International license.
- **Source**: https://arxiv.org/abs/1706.05841 (`arXiv:1706.05841v1`), published in *Differential
  Geometry - Dynamical Systems*, 20 (2018), 159–170.
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  https://creativecommons.org/licenses/by/4.0/ (legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: The original paper is provided under `CC BY 4.0` without warranties
  of any kind, as set forth in Section 5 of `CC BY 4.0`
  (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_1706_05841/`, together
  with `README.md`, constitute an
  AI-generated formalization adapted from `arXiv:1706.05841v1`, translating and formalizing its
  mathematical definitions, theorems, examples, and proofs in Lean 4 (with statement repairs and
  counterexamples documented in `## Formalization Notes`). No endorsement by or affiliation with the original
  authors or copyright holders is implied.

## Mathematical Scope & Foundations

All definitions, propositions, theorems, corollaries, remarks, and examples from Sections 2–5 of
`arXiv:1706.05841v1` are formalized under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero custom axioms:

- **Genuine Riemannian manifold carriers**: Riemannian manifolds $(M, g)$, Levi-Civita geodesics
  $\nabla_{\dot\alpha} \dot\alpha = 0$, Riemannian isometries, pullback/pushforward metrics along
  diffeomorphisms, and Hopf–Rinow minimizing geodesics on complete Riemannian manifolds are modeled
  directly via `Mathlib` and `TauCeti` (`TauCeti.Manifold.IsGeodesicCurveOn`,
  `Bundle.ContMDiffRiemannianMetric`, `TauCeti.WithMetric`,
  `TauCeti.Manifold.exists_riemannianExp_eq_and_norm_eq_dist`).
- **Source discrepancies & repairs**: Mathematical discrepancies in the compiled preprint (the
  converse of the Section 2 differential remark, the cubic formula in Example 2.1 on $\mathbb{R}
  \times \mathbb{S}^1$, the one-sided `(3.1)` converse, the second inequality direction in Theorem
  3.1, the sign/monotonicity step in Theorem 3.2, the constant-$f$ edge case in the Remark after
  Theorem 4.2, the negative-sequence counterexample to $\psi(x, y) = xy$ in Example 4.1, and the
  preinvex domain typing in Theorem 4.12) are documented in `## Formalization Notes` with compiling
  counterexamples in `ErrataWitnesses.lean` and sharp amended theorems.

## Section-to-Module Mapping

All declarations live inside `namespace Papers.arxiv_1706_05841`:

| Source section (`arXiv:1706.05841v1`) | Lean module | Key declarations (`Papers.arxiv_1706_05841.*`) |
|:--- |:--- |:--- |
| Section 2 (Defs. 2.1–2.5) & Section 3 (ineq. `(3.1)`, Thms. 3.1–3.2) | `Papers/arxiv_1706_05841/PhiConvexBasic.lean` | `PhiConvexOn`, `StrictPhiConvexOn`, `IsNonnegHomogeneous`, `IsAdditiveBifunction`, `IsNonnegLinear`, `IsInvexSet`, `IsGPreinvexOn`, `PhiConvexOn.div_le_slope`, `phiConvexOn_of_div_le_slope`, `PhiConvexOn.exists_deriv_ge_mul_deriv`, `PhiConvexOn.exists_deriv_ge_mul_deriv_le_deriv`, `PhiConvexOn.div_le_deriv_add_deriv` |
| Section 2 (Defs. 2.6–2.11, Remark) & Section 4 (Thms. 4.1–4.3, 4.11–4.12) | `Papers/arxiv_1706_05841/GeodesicPhiConvex.lean` | `IsTotallyConvex`, `GeodesicConvexOn`, `GeodesicPhiConvexOn`, `StrictGeodesicPhiConvexOn`, `IsGeodesicInvexSet`, `GeodesicPhiPreinvexOn`, `GeodesicPhiConvexOn.mvfderiv_le`, `geodesicPhiConvexOn_iff_comp_phiConvexOn`, `GeodesicConvexOn.comp_phiConvexOn`, `GeodesicConvexOn.comp_strictPhiConvexOn`, `geodesicPhiConvexOn_sum`, `StrictGeodesicPhiConvexOn.mvfderiv_ne_of_antisymmetric`, `GeodesicPhiPreinvexOn.comp_gPreinvexOn` |
| Section 4 (Thms. 4.4–4.5, Prop. 4.6, Thms. 4.7–4.8, Props. 4.9–4.10) | `Papers/arxiv_1706_05841/GeodesicPhiConvexAnalysis.lean` | `pushforwardMetric`, `pushforwardRiemannianIsometry`, `GeodesicPhiConvexOn.comp_symm_pushforwardMetric`, `GeodesicPhiConvexOn.continuousOn_interior_euclidean`, `geodesicPhiConvexOn_iSup_of_sequentiallyUpperBounded`, `GeodesicPhiConvexOn.phi_nonneg_of_isLocalMin`, `GeodesicPhiConvexOn.continuousOn_interior`, `geodesicPhiConvexOn_of_tendsto`, `geodesicPhiConvexOn_of_hasSum` |
| Section 5 (Def. 5.1, Remark, Def. 5.2, Thms. 5.1–5.2, Corollary) | `Papers/arxiv_1706_05841/PhiEpigraphs.lean` | `IsGeodesicPhiConvexSet`, `phiEpigraph`, `IsTotallyConvex.prod_isGeodesicPhiConvexSet`, `geodesicPhiConvexOn_iff_isGeodesicPhiConvexSet_phiEpigraph`, `isGeodesicPhiConvexSet_iInter`, `geodesicPhiConvexOn_iSup_of_nonDecreasing` |
| Section 2 (Ex. 2.1), Section 4 (Ex. 4.1), counterexamples & joint witnesses | `Papers/arxiv_1706_05841/ErrataWitnesses.lean` | `CylinderManifold`, `cylinderCube_not_geodesicConvexOn`, `cylinderCube_not_geodesicPhiConvexOn_cube_sub`, `cylinderCube_geodesicPhiConvexOn_all`, `not_remark_mvfderiv_imp_phiConvexOn`, `not_remark_mvfderiv_imp_geodesicPhiConvexOn`, `not_div_le_slope_imp_phiConvexOn`, `not_thm31_second_ineq`, `not_thm32_printed_ineq`, `not_thm42_remark_const`, `not_isSequentiallyUpperBounded_mul`, `intended_domain_joint_witness`, `intended_domain_preinvex_witness` |
