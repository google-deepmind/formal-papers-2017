# A note on $p^\lambda$-convex set in a complete Riemannian manifold (`arXiv:1710.05361v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Absos Ali Shaikh, Chandan Kumar Mondal, and Akhlad Iqbal**, *"A note on $p^\lambda$-convex set in a complete Riemannian manifold"*, `arXiv:1710.05361v2`.

## Formalization Notes

The notes below record statement clarifications in `arXiv:1710.05361v2` (`p_lambda_function.tex`), together with the corresponding Lean 4 counterexamples and amended theorems in `namespace Papers.arxiv_1710_05361`.

---

### 1. Proposition 2.2 (`p_lambda_function.tex`, lines 125–130) and Example 2.2 (lines 132–134)

- **Source (`arXiv:1710.05361v2`)**:
  - Proposition 2.2 (lines 125–127) states: *"In $\mathbb{R}^n$, a subset $A$ is $p^\lambda$-convex for some $p \in A$ and $\lambda \in (0, 1]$ if and only if $C_p^\lambda(A)$ is $p^{\lambda_1}$-convex for some $\lambda_1 \in (0, 1]$."*
  - Example 2.2 (lines 132–134) considers $M = \mathbb{S}^2$, two equatorial points $x, y$, the north pole $p$, and $A = \{\gamma_{xy}(t) : t \in [0, 1]\} \cup \{p\}$, stating that $A$ is $p$-convex while $\eta_p C^{1/2}(A)$ is not $p^\lambda$-convex for any $\lambda \in (0, 1]$.
- **Clarification**:
  1. In $\mathbb{R}^n$, for any $\lambda \neq 0$, the Euclidean radial contraction $C_p^\lambda(z) = \lambda z + (1 - \lambda) p$ is an affine bijection fixing $p$ and commuting with $C_p^{\lambda_1}$. Consequently, $C_p^\lambda(A)$ is $p^{\lambda_1}$-convex if and only if $A$ itself is $p^{\lambda_1}$-convex (`isPLambdaConvex_euclideanRadialContractionSet_iff`). If $p \in A$ and $\lambda \in (0, 1]$ are fixed across both sides while $\lambda_1 \in (0, 1]$ is existentially quantified on the right, taking $p = 0$, $\lambda = 1$, $\lambda_1 = \frac{1}{4}$, and $A = \overline{B}(0, 1) \cup \{4 e_0\} \subseteq \mathbb{R}^n$ ($n \ge 1$) gives $C_0^1(A) = A$, which is $0^{1/4}$-convex even though $A$ is not $0^1$-convex (`exists_euclidean_contraction_isPLambdaConvex_not_self` in `Results.lean`). Both natural readings — matching exponents $\lambda_1 = \lambda$ (`isPLambdaConvex_iff_euclideanRadialContractionSet`, `isPLambdaConvex_iff_euclideanRadialContractionSet_euclidean`) and quantifying existentially over the exponent in $(0, 1]$ on both sides (`exists_isPLambdaConvex_iff_exists_euclideanRadialContractionSet`, `mem_and_exists_isPLambdaConvex_iff_euclideanRadialContractionSet`) — hold unconditionally.
  2. In Example 2.2 on the unit round 2-sphere `RoundTwoSphere`, adjoining the isolated north pole $p$ to the equatorial arc $\gamma_{xy}([0, 1])$ produces $A = \gamma_{xy}([0, 1]) \cup \{p\}$ (`equatorArcWithNorthPole`), which is not $p^\mu$-convex for any $\mu \in (0, 1]$ (`not_isPLambdaConvex_equatorArcWithNorthPole`, `not_isTotallyPConvex_equatorArcWithNorthPole` in `SphereExamples.lean`), because the unique minimizing meridian from $p = \eta_p C^\mu(p)$ to $\eta_p C^\mu(x)$ passes through intermediate latitudes outside $A$ (its $\frac{1}{2}$-radial contraction likewise fails $p^{\lambda_1}$-convexity via `not_isPLambdaConvex_radialContractionSet_equatorArcWithNorthPole`). Omitting $\{p\}$ gives the equatorial arc $A_0 = \gamma_{xy}([0, 1])$ (`equatorArcSet`), which is geodesically convex and $p^1$-convex (`isGeodesicallyConvex_equatorArcSet`, `isPLambdaConvex_one_equatorArcSet`), while $\eta_p C^{1/2}(A_0)$ is not $p^{\lambda_1}$-convex for any $\lambda_1 \in (0, 1]$ (`not_isPLambdaConvex_radialContractionSet_equatorArcSet`), witnessing the intended curved-manifold contrast with Proposition 2.2.

---

### 2. Proposition 2.3 (`p_lambda_function.tex`, lines 136–141)

- **Source (`arXiv:1710.05361v2`)**: *"If a subset $A \subset M$ contains an interior point $p$ then $\exists\, \zeta \in (0, 1]$ such that $A$ is $p^\lambda$-convex $\forall \lambda \in (0, \zeta]$."* The proof defines $\lambda_x = \inf\{\lambda \in (0, 1] : \eta_p C^\lambda(x) \in V_p\}$ for a small geodesically convex neighborhood $V_p \subseteq A$ of $p$ and sets $\zeta = \inf\{\lambda_x : x \in A\}$.
- **Clarification**: Each individual $\lambda_x$ is strictly positive, but when $A$ is unbounded in a non-compact complete Riemannian manifold, the infimum $\inf_{x \in A} \lambda_x$ can be $0$. In $M = \mathbb{R}^2$, taking $p = 0$ and $A = B(0, 1) \cup (\mathbb{R} \times \{0\}) \cup (\{0\} \times \mathbb{R})$ satisfies $0 \in \mathrm{int}(A)$, yet for every $\lambda \in (0, 1]$ the points $(4/\lambda, 0), (0, 4/\lambda) \in A$ contract to $(4, 0)$ and $(0, 4)$, whose midpoint $(2, 2)$ lies outside $A$ (`exists_interior_mem_forall_not_isPLambdaConvex_euclidean` in `Results.lean`).
- **Amended statements**: When $A$ is metrically bounded (`Bornology.IsBounded A`), there exists $\zeta \in (0, 1]$ such that $A$ is $p^\lambda$-convex with respect to every direction function at $p$ for all $\lambda \in (0, \zeta]$ (`exists_zeta_forall_isPLambdaConvexWith_of_isBounded` and `exists_zeta_forall_isPLambdaConvex_of_isBounded` in `Results.lean`, proved from locally geodesically convex metric balls `exists_isGeodesicallyConvex_ball`). On any compact Riemannian manifold, boundedness holds automatically, so the statement holds as written (`exists_zeta_forall_isPLambdaConvex_of_compactSpace`).

---

### 3. Theorem 2.6 (`p_lambda_function.tex`, lines 152–157)

- **Source (`arXiv:1710.05361v2`)**: *"Let $\{A_i\}_{i \in \Lambda}$ be an arbitrary collection of $p^\lambda$-convex sets and $\bigcap_{i \in \Lambda} A_i$ is nonempty. Then $\bigcap_{i \in \Lambda} A_i$ is also $p^\lambda$-convex."*
- **Clarification**: Definition 2.4 (`IsPLambdaConvexWith`) requires that for each pair $x, y \in A$ *there exists* a length-minimizing geodesic joining $\eta_p C^\lambda(x)$ and $\eta_p C^\lambda(y)$ inside $A$. When contracted points are joined by multiple minimizing geodesics (for instance, antipodal points on $\mathbb{S}^2$), different sets $A_i$ can contain different minimizing geodesics between the same endpoints. On `RoundTwoSphere`, three closed hemispheres $H_0, H_1, H_2$ whose normal vectors are $(1, 0, 0)$, $(0, 1, 0)$, and $(-\sqrt{2}/2, -\sqrt{2}/2, 0)$ are each $p^1$-convex with respect to every direction function at the north pole $p = (0, 0, 1)$, yet their intersection $\bigcap_{i=0}^2 H_i = \{p, -p\}$ is a two-point antipodal set containing $p$ that is not path-connected and therefore not $p^1$-convex (`exists_sphere_iInter_not_isPLambdaConvex` and `not_isPLambdaConvex_iInter_sphereHemisphereFamily` in `SphereExamples.lean`).
- **Amended statements**: Nonempty intersections preserve $p^\lambda$-convexity whenever minimizing geodesics are unique up to `Set.EqOn` on $[0, 1]$ (`isPLambdaConvexWith_iInter_of_unique_minimizingGeodesic` and `isPLambdaConvex_iInter_of_unique_minimizingGeodesic` in `Results.lean`, instantiated on curved spherical cap sectors in `isPLambdaConvex_iInter_sphereCapSector`, and holding unconditionally in finite-dimensional real inner-product spaces via `isPLambdaConvex_iInter_model_space`), as well as under the strong variant requiring *every* minimizing geodesic between contracted points to remain in $A_i$ (`IsStronglyPLambdaConvexWith`, `isStronglyPLambdaConvexWith_iInter`).

---

### 4. Theorem 2.7 (`p_lambda_function.tex`, lines 158–163)

- **Source (`arXiv:1710.05361v2`)**: *"For any $p^\lambda$-convex set $A \subset M$ there exists a geodesically convex subset $V$ containing $p$ such that $V \subset A$."* The proof defines $V$ as the union of minimizing geodesic segments between $C_p^\lambda(x)$ and $C_p^\lambda(y)$ over all $x, y \in A$.
- **Clarification**:
  1. Definition 2.4 allows $p \in M$ without requiring $p \in A$; if $p \notin A$ (for example, $A = [1, 2] \subseteq \mathbb{R}$, $p = 0$, $\lambda = 1$), $A$ is $0^1$-convex while no subset $V \subseteq A$ can contain $p$ (`exists_isPLambdaConvex_not_exists_subset_mem` in `Results.lean`).
  2. Even when $p \in A$, the union of pairwise geodesic segments between contracted points need not be geodesically convex: in $\mathbb{R}^2$ with $p = 0$, $\lambda = \frac{1}{2}$, and $A = \{u \mid u_0 \ge 0,\; u_1 \ge 0,\; u_0 + u_1 \le 2\} \cup \{(4, 0), (0, 4)\}$, the set $A$ is $0^{1/2}$-convex and $0 \in A$, while the union of contracted pairwise segments contains $(\frac{9}{5}, 0)$ and $(0, \frac{9}{5})$ but omits their midpoint $(\frac{9}{10}, \frac{9}{10})$ (`exists_isPLambdaConvex_mem_not_convex_pairwiseSegmentUnion` in `Results.lean`).
- **Amended statements**: Assuming $p \in A$, choosing any $x \in A$ and taking the image $V = \gamma([0, 1])$ of a minimizing geodesic $\gamma$ in $A$ from $p = \eta_p C^\lambda(p)$ to $\eta_p C^\lambda(x)$ gives a geodesically convex subset $V \subseteq A$ with $p \in V$ (`exists_isGeodesicallyConvex_subset_of_isPLambdaConvex`), which satisfies $1 < V.\mathrm{encard}$ whenever $\lambda \in (0, 1]$ and $A$ contains at least one point $x \neq p$ (`exists_nontrivial_isGeodesicallyConvex_subset_of_isPLambdaConvex` in `Results.lean`, instantiated on `RoundTwoSphere` in `exists_nontrivial_isGeodesicallyConvex_subset_sphereCapSector₁`).

## Source & Attribution

- **Title**: *A note on $p^\lambda$-convex set in a complete Riemannian manifold*
- **Author(s)**: Absos Ali Shaikh, Chandan Kumar Mondal, Akhlad Iqbal
- **Copyright**: Copyright © 2017 Absos Ali Shaikh, Chandan Kumar Mondal, Akhlad Iqbal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1710.05361 (`arXiv:1710.05361v2`); Bulletin of the Transilvania University of Brasov, Vol 11(60), No. 2 - 2018, Series III: Mathematics, Informatics, Physics, 119-124
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, theorems, propositions, corollaries, examples, and mathematical remarks of `arXiv:1710.05361v2` (`p_lambda_function.tex`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero external megatheorems, and zero conditional open-conjecture hypotheses. All paper declarations reside in `namespace Papers.arxiv_1710_05361` across `Defs.lean`, `Results.lean`, and `SphereExamples.lean`.

Smooth boundaryless Riemannian manifolds are modeled using Mathlib's `ChartedSpace`/`IsManifold` hierarchy equipped with smooth Riemannian metrics and intrinsic path-length distances (`IsRiemannianManifold`), Euclidean spaces are modeled on finite-dimensional real inner-product spaces and `EuclideanSpace ℝ (Fin n)`, and spherical examples are constructed on the complete round unit 2-sphere `RoundTwoSphere` carrying its intrinsic great-circle Riemannian metric.

Where four statements and one spherical example in `arXiv:1710.05361v2` require mild additional hypotheses or quantifier clarifications (Proposition 2.2 / Example 2.2, boundedness in Proposition 2.3, geodesic uniqueness in Theorem 2.6, and base-point membership $p \in A$ together with segment-witness selection in Theorem 2.7), both explicit Lean counterexamples on Euclidean spaces or `RoundTwoSphere` and sharp amended theorems are proved; see `## Formalization Notes` for details.

## Section-to-Module Mapping

| Source item (`p_lambda_function.tex`) | Module | Main Lean declarations |
|:--- |:--- |:--- |
| Section 2, lines 59–61: minimizing geodesics $\gamma_{xy}$, initial velocities $G_p^x$, direction functions $\eta_p$ | `Defs.lean` | `IsMinimizingGeodesic`, `exists_isMinimizingGeodesic`, `minimizingInitialVelocities`, `DirectionFunction`, `instNonemptyDirectionFunction` |
| Definition 2.1 (lines 62–64) & line 135: geodesic convexity and path-connectedness | `Defs.lean` | `IsGeodesicallyConvex`, `IsMinimizingGeodesic.isGeodesicallyConvex_image_Icc`, `IsGeodesicallyConvex.isPathConnected` |
| Definitions 2.2–2.3 (lines 65–83): Riemannian and Euclidean $\lambda$-radial contractions | `Defs.lean` | `radialContraction`, `radialContractionSet`, `IsGeodesicCurveOnFrom.apply_eq_radialContraction`, `euclideanRadialContraction`, `euclideanRadialContractionSet`, `euclideanRadialContractionSet_segment` |
| Example 2.1 (lines 84–86): $\frac{1}{2}$-radial contraction of an equatorial geodesic on $\mathbb{S}^2$ is not a geodesic | `SphereExamples.lean` | `RoundTwoSphere`, `equatorArc`, `isMinimizingGeodesic_equatorArc`, `not_isGeodesicCurveOn_radialContraction_equatorArc`, `not_image_radialContraction_equatorArc_subset_range_geodesic` |
| Definitions 2.4–2.5 (lines 100–106): $p^\lambda$-convexity and total $p$-convexity | `Defs.lean` | `IsPLambdaConvexWith`, `IsPLambdaConvex`, `IsTotallyPConvexWith`, `IsTotallyPConvex`, `isPLambdaConvex_one_iff`, `isPLambdaConvex_model_space_iff` |
| Theorem 2.1 & Corollary 2.1.1 (lines 107–121): geodesic convexity $\leftrightarrow$ total $p$-convexity | `Results.lean` | `isGeodesicallyConvex_iff_forall_exists_directionFunction`, `isGeodesicallyConvex_iff_forall_isTotallyPConvex` (plus `A.Nonempty` versions) |
| Proposition 2.2 (lines 125–130): Euclidean radial contraction and $p^\lambda$-convexity | `Results.lean` | `exists_euclidean_contraction_isPLambdaConvex_not_self`, `isPLambdaConvex_euclideanRadialContractionSet_iff`, `isPLambdaConvex_iff_euclideanRadialContractionSet_euclidean`, `exists_isPLambdaConvex_iff_exists_euclideanRadialContractionSet` |
| Example 2.2 (lines 131–134): failure of radial-contraction invariance on $\mathbb{S}^2$ | `SphereExamples.lean` | `not_isPLambdaConvex_equatorArcWithNorthPole`, `isPLambdaConvex_one_equatorArcSet`, `not_isPLambdaConvex_radialContractionSet_equatorArcSet` |
| Section 2, line 135 remarks: disconnected $p^\lambda$-convex set on $\mathbb{S}^2$ and finite sets in $\mathbb{R}^n$ | `SphereExamples.lean`, `Results.lean` | `disconnectedSphereSet`, `not_isPathConnected_disconnectedSphereSet`, `isPLambdaConvex_disconnectedSphereSet`, `not_isPLambdaConvex_of_finite_of_two_lt_encard` |
| Proposition 2.3 (lines 136–141): interior point $p \in \mathrm{int}(A)$ implies $p^\lambda$-convexity on $(0, \zeta]$ | `Results.lean` | `exists_interior_mem_forall_not_isPLambdaConvex_euclidean`, `exists_isGeodesicallyConvex_ball`, `exists_zeta_forall_isPLambdaConvexWith_of_isBounded`, `exists_zeta_forall_isPLambdaConvex_of_compactSpace` |
| Proposition 2.4 (lines 142–145): composition law $C_p^\lambda(C_p^\beta(x)) = C_p^{\lambda\beta}(x)$ | `Results.lean` | `DirectionFunction.apply_radialContraction`, `radialContraction_comp`, `radialContractionSet_comp` |
| Proposition 2.5 (lines 146–151): $p^\lambda$-convexity implies $p^{\lambda^n}$-convexity for $n \ge 1$ | `Results.lean` | `IsPLambdaConvexWith.pow`, `IsPLambdaConvex.pow`, `exists_isPLambdaConvex_not_pow_zero` |
| Theorem 2.6 (lines 152–157): intersections of $p^\lambda$-convex sets | `Results.lean`, `SphereExamples.lean` | `exists_sphere_iInter_not_isPLambdaConvex`, `isPLambdaConvexWith_iInter_of_unique_minimizingGeodesic`, `isPLambdaConvex_iInter_of_unique_minimizingGeodesic`, `isPLambdaConvex_iInter_model_space`, `IsStronglyPLambdaConvexWith`, `isStronglyPLambdaConvexWith_iInter` |
| Theorem 2.7 (lines 158–163): geodesically convex subsets containing $p$ | `Results.lean` | `exists_isPLambdaConvex_not_exists_subset_mem`, `exists_isPLambdaConvex_mem_not_convex_pairwiseSegmentUnion`, `exists_isGeodesicallyConvex_subset_of_isPLambdaConvex`, `exists_nontrivial_isGeodesicallyConvex_subset_of_isPLambdaConvex` |
