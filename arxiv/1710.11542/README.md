# Shell Curvature in Geometric Algebra (`arXiv:1710.11542v1`)

This Lean 4 formalization covers the sound mathematical definitions, shell-kinematic identities,
`Spin(3)` rotor curvature decomposition, and scaling analysis of Gregory–Agarwal–Lasenby under
**standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), while formally **refuting**
three compiled Section 2 bivector-derivative formulas (`Bending.tex:357,364,374`,
`arXiv:1710.11542v1`) via an explicit smooth immersion counterexample (`parabolicPlate`) and
omitting their strictly dependent downstream formulas (see `## Refuted Key Results` and
`## Formalization Notes` below). Experimental apparatus, stereographic camera triangulation,
empirical trace plots, and heuristic `~` order-of-magnitude fits in Sections 3, 4.1, and 4.2 are
outside formalization scope.

## Source & Attribution

- **Title**: *Using geometric algebra to represent curvature in shell theory with applications to Starling resistors*
- **Author(s)**: Alastair L Gregory, Anurag Agarwal, Joan Lasenby
- **Copyright**: Copyright © 2017 Alastair L Gregory, Anurag Agarwal, Joan Lasenby (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1710.11542 (`arXiv:1710.11542v1`); Royal Society Open Science, 4, 171212 (2017)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

Three compiled Section 2 display equations (`arXiv:1710.11542v1`, stated in prose rather than
`\newtheorem` environments — specifically the prose rotor-derivative proposition 10 (Bending.tex:357),
i.e., Eq. (10), and its curvature-representation consequences Eqs. (11)–(12)) fail in general when
the rotation plane varies over the shell, even under all standing and local hypotheses of Section 2:

- Eq. (10) (Bending.tex:357, arXiv:1710.11542v1): $Y \cdot \partial R = -\frac{1}{2}(Y \cdot \partial A) R$ — refuted by `Papers.arxiv_1710_11542.refute_eq10_rotor_deriv`.
- Eq. (11) (Bending.tex:364, arXiv:1710.11542v1): commutator representation $\mathsf{H}(Y) = (\mathsf{U} - \mathsf{G}) \mathsf{B}(Y) - \bar{\mathsf{F}}((R E_3 \tilde{R}) \times (Y \cdot \partial A))$ — refuted by `Papers.arxiv_1710_11542.refute_eq11_commutator_repr`.
- Eq. (12) (`\label{HRepresentation}`, Bending.tex:374, arXiv:1710.11542v1): $\mathsf{H}(Y) = (\mathsf{U} - \mathsf{G}) \mathsf{B}(Y) - \bar{\mathsf{F}}((R E_3 \tilde{R}) \cdot (Y \cdot \partial A))$ — refuted by `Papers.arxiv_1710_11542.refute_eq12_HRepresentation`.

Downstream results not formalized (depend on refuted Eq. (12) / `HRepresentation`): Eq. (19) (Bending.tex:740, $\mathsf{H}_{ij} = \partial_j \theta_i - \theta_k \gamma^k_{ji}$), the bivector symmetry condition $\partial_i \theta_j = \partial_j \theta_i$ (Bending.tex:743-745), and its use $\partial_1\theta_2 = \partial_2\theta_1$ in the scaling table (Bending.tex:772).

## Standing-Hypothesis Witness and Commuting-Axis Case

The standing and local Section 2 hypotheses are jointly inhabited on the smooth
`planeImmersion`/`parabolicPlate` surface pair by
`Papers.arxiv_1710_11542.section2_hypotheses_nonvacuous`. When $A(u)$ and $(Y \cdot \partial A)(u)$
commute (for instance, along a fixed rotation plane), the exponential derivative identity and
corresponding change-of-curvature decomposition hold and are proved positively in
`Papers.arxiv_1710_11542.fderiv_exp_neg_half_of_commute`,
`Papers.arxiv_1710_11542.fderiv_exp_neg_half_const_axis`, and
`Papers.arxiv_1710_11542.changeOfCurvature_exp_rotor_decomp`.

## Formalization Notes

### 1. Rotor Derivative and Exponential Bivector Representation (Eqs. 10–12, Refuted)

- **Source location**: `Bending.tex:357` (Eq. 10), `Bending.tex:364` (Eq. 11), and
  `Bending.tex:374` (`\label{HRepresentation}`, Eq. 12) in `arXiv:1710.11542v1`.
- **Mathematical observation**: Writing the rotor $R = \exp(-A/2) = \exp(-\hat{A}\theta/2)$ with
  $\theta \ge 0$ and $\hat{A}^2 = -1$, the paper writes
  $Y \cdot \partial R = -\frac{1}{2}(Y \cdot \partial A) R$ and substitutes this into Eq. (9) to
  obtain Eqs. (11)–(12). Because bivectors in $\mathrm{Cl}(3, 0)$ do not in general commute with
  their directional derivatives ($[A, Y \cdot \partial A] \neq 0$ when the plane of rotation varies
  spatially), the exponential derivative does not factor as $-\frac{1}{2}(Y \cdot \partial A) R$;
  Duhamel's formula introduces a non-vanishing commutator correction.
- **Formal witness and refutations (standard Lean axioms)**:
  - `Papers.arxiv_1710_11542.section2_hypotheses_nonvacuous` exhibits the smooth polynomial
    immersion pair `planeImmersion` $X(u_0, u_1) = (u_0, u_1, 0)$ and `parabolicPlate`
    $x(u_0, u_1) = (-u_1, u_0, \frac{1}{2} u_0^2)$ with global unit normals, smooth rotor
    `parabolicRotor` $R(u) = R_{\mathrm{tilt}}(\arctan u_0) R_{90}$, angle $\theta(u) \in (0, \pi)$,
    pure unit bivector $\hat{A}(u)^2 = -1$, and $R(u) = \exp(-A(u)/2)$ satisfying all standing and
    local Section 2 hypotheses globally on $\mathbb{R}^2$ with nontrivial change of curvature.
  - At $u = (0, 0)$ in direction $v = (1, 0)$,
    `Papers.arxiv_1710_11542.refute_eq10_rotor_deriv` refutes Eq. (10)
    ($(Y \cdot \partial R)_0 = \frac{1}{2\sqrt{2}}(e_2 e_0 - e_1 e_2)$ vs.
    $-\frac{1}{2}(Y \cdot \partial A)_0 R(0) = \frac{\pi}{4\sqrt{2}} e_2 e_0$), and
    `Papers.arxiv_1710_11542.refute_eq11_commutator_repr` and
    `Papers.arxiv_1710_11542.refute_eq12_HRepresentation` refute Eqs. (11)–(12)
    ($\mathsf{H}(E_1) = (1, 0, 0)$ vs. $(\pi/4, -\pi/4, 0)$).
  - Under the commuting-axis hypothesis $\mathrm{Commute}\,(A(u))\,(Y \cdot \partial A)_u$ (e.g.,
    fixed rotation plane $A(y) = \theta(y) B_0$), Eqs. (10) and (12) hold and are proved in
    `Papers.arxiv_1710_11542.fderiv_exp_neg_half_of_commute`,
    `Papers.arxiv_1710_11542.fderiv_exp_neg_half_const_axis`, and
    `Papers.arxiv_1710_11542.changeOfCurvature_exp_rotor_decomp`.
- **Omitted downstream dependents**: Eq. (19) (`Bending.tex:740`) and the deduced symmetry
  condition $\partial_i \theta_j = \partial_j \theta_i$ (`Bending.tex:743-745`, used at
  `Bending.tex:772`) rely directly on Eq. (12) and are omitted.

### 2. Dual-Frame Index Range in Eq. (18) (Clarified and Repaired)

- **Source location**: `Bending.tex:729-733` (Eq. 18) with index conventions at `Bending.tex:717-726`
  in `arXiv:1710.11542v1`.
- **Mathematical observation and repair**: Expanding $A = \theta_j e^j \wedge e_3$ ($j = 1, 2$) in
  the extended 3D moving frame $\{e_a\}, \{e^a\}$ ($a, b = 1, 2, 3$), the paper writes
  $\bar{\mathsf{F}}(e_3 \cdot (Y \cdot \partial A)) = Y^i \bar{\mathsf{F}}(-\partial_i(\theta_j) e^j + \theta_j \gamma^j_{ik} e^k) = -Y^i \partial_i(\theta_j) E^j + Y^i \theta_j \gamma^j_{ik} E^k$,
  where $E^k$ is defined on the reference tangent space only for tangential indices $k \in \{1, 2\}$.
  Contracting $e_3$ with $\partial_i(e^j \wedge e_3)$ yields
  $e_3 \cdot (\partial_i e^j \wedge e_3) = (e_3 \cdot \partial_i e^j) e_3 - \partial_i e^j$, so in
  the expansion $-\partial_i e^j = \sum_{k=1}^3 \gamma^j_{ik} e^k$ (with $e^3 = e_3$) the $k = 3$
  term $\gamma^j_{i3} e^3 = -(e_3 \cdot \partial_i e^j) e_3$ cancels $(e_3 \cdot \partial_i e^j) e_3$
  algebraically **before** $\bar{\mathsf{F}}$ is applied.
- **Formal witness and repaired theorems**:
  - `Papers.arxiv_1710_11542.christoffel_tangent_normal_nonzero_witness` exhibits a smooth
    orthonormal cylindrical moving frame satisfying all 3D frame hypotheses globally with
    $\gamma^1_{13} = 1 \neq 0$, showing that the $k = 3$ term drops by algebraic cancellation rather
    than vanishing of $\gamma^j_{i3}$.
  - `Papers.arxiv_1710_11542.normal_dot_fderiv_rotBivector_coord` and
    `Papers.arxiv_1710_11542.eq18_adjoint_normal_dot_rotBivector` prove the sharp tangential
    (`Fin 2`) identity.

### 3. Minor Typographical Note

- At `Bending.tex:672` (`arXiv:1710.11542v1`), the text prints $\mathsf{W}_2$ where the principal
  stretch unit eigenvector $\hat{W}_2$ introduced at `Bending.tex:655` is intended; the Lean
  formalization (`Papers.arxiv_1710_11542.stretch_sub_id_rankOne_eq_zero_of_aligned` and
  `Papers.arxiv_1710_11542.norm_stretch_sub_id_rankOne_le`) uses the orthonormal eigenvector basis
  `w : OrthonormalBasis (Fin 2) ℝ W`.

## Formalized Modules

All declarations live in `namespace Papers.arxiv_1710_11542` and are verified under **standard
Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`):

| Module | Contents |
| :--- | :--- |
| [`Papers/arxiv_1710_11542.lean`](Papers/arxiv_1710_11542/) | Root export importing all eight modules below. |
| [`Defs.lean`](Papers/arxiv_1710_11542/Defs.lean) | `E2`, `E3`, `Cl3 = CliffordAlgebra (TauCeti.realCliffordForm 3 0)`, canonical `EuclideanSpace.cross3`, `ιE3`, `bivectorE3`, `commProd`, `IsPureBivector`, `vecDotBivector`, `pseudoscalar3`, `spinAct`, Koiter energies, `defGrad`, `surfShapeOp`, `changeOfCurvature`, `strainTensor`, `stretchTensor`, `polarRotOp`, `adjointAmb`. |
| [`CliffordAlgebra3D.lean`](Papers/arxiv_1710_11542/CliffordAlgebra3D.lean) | `Cl(3, 0)` vector, bivector, commutator, contraction, pseudoscalar, duality (`ιE3 (a × b) = -I₃ (a ∧ b)`), `Spin(3)` conjugation and `det_spinAct`, Euler exponential formula (`exp_smul_of_sq_eq_neg_one`), and pure-bivector squaring (`isPureBivector_div_sq`). |
| [`ShellKinematics.lean`](Papers/arxiv_1710_11542/ShellKinematics.lean) | Section 2 kinematics: Koiter energy decomposition and nonnegativity (Eq. 1, with `koiter_energy_nonneg_nonvacuous`), Weingarten formula (Eq. 2), symmetry and strain–stretch relations (Eqs. 3–4), cross-product preservation and `Spin(3)` polar lift (Eq. 5). |
| [`CurvatureDecomp.lean`](Papers/arxiv_1710_11542/CurvatureDecomp.lean) | Section 2 rotor calculus: rotor reverse and transport derivatives (Eqs. 6a–6b, `transport_normal_defGrad`), normal derivative, tangency, pullback identity, and exact rotor curvature decomposition (Eqs. 7–9), constant-rotor/inflating-sphere (`inflating_sphere_witness`) and flat-plate specializations, and commuting-axis exponential theorems (`commuting_axis_cylinder_witness`). |
| [`ParabolicPlate.lean`](Papers/arxiv_1710_11542/ParabolicPlate.lean) | Smooth `planeImmersion`/`parabolicPlate` immersion pair, global unit normals, `parabolicRotor`, polar compatibility, and smooth bivector representation `parabolicRotor u = exp(-½ parabolicBivector u)`. |
| [`BivectorCounterexample.lean`](Papers/arxiv_1710_11542/BivectorCounterexample.lean) | Explicit derivatives and curvature at `u = 0`, standing-hypothesis non-vacuity witness (`section2_hypotheses_nonvacuous`), and Case-2 refutations (`refute_eq10_rotor_deriv`, `refute_eq11_commutator_repr`, `refute_eq12_HRepresentation`). |
| [`FrameChristoffel.lean`](Papers/arxiv_1710_11542/FrameChristoffel.lean) | Dual-frame adjoint property (Footnote 2), Christoffel coefficients and `γ³ᵢ₃ = 0`, normal-aligned vanishing, and repaired `Fin 2` contraction identity (Eq. 18) with nonzero `γ¹₁₃` cylindrical-frame witnesses (`christoffel_tangent_normal_nonzero_witness`, `eq18_hypotheses_nonvacuous`). |
| [`ScalingAnalysis.lean`](Papers/arxiv_1710_11542/ScalingAnalysis.lean) | Section 4.1 proofs: 2D eigenbasis trace formulas, uniaxial pre-strain trace values (`λ = 1.3`), rank-one `(U - I) B` formulas and norm stability bound (Eqs. 15–16) with cylinder `surfShapeOp` witness (`cylinder_rankOne_curvature_witness`), `tan θ`/`arctan x` 10% small-angle bounds up to `30°`, aspect-ratio gradient bounds, and Starling-resistor stretching-vs-bending energy comparison (`starling_energy_scaling_nonvacuous`). |

### Extracted `PaperLib` Library Modules

Paper-independent carriers and general mathematical identities extracted into `PaperLib/` (each paired 1-to-1 with an English `.tex` blueprint in `PaperLib/`):

- [`PaperLib/LinearAlgebra/CliffordAlgebra/EuclideanThreeDuality.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/LinearAlgebra/CliffordAlgebra/EuclideanThreeDuality.lean): 3D Euclidean Clifford algebra vectors, bivectors, commutator product, contraction, pseudoscalar duality, `Spin(3)` conjugation, and Euler exponential formula.
- [`PaperLib/Geometry/Riemannian/SurfaceWeingarten.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Geometry/Riemannian/SurfaceWeingarten.lean): Inner-product surface immersion tangent equivalence, deformation gradient, shape operator and Weingarten symmetry, Green–Lagrange strain, right stretch tensor, polar rotation factor, and biorthogonal dual-frame adjoints.
- [`PaperLib/Analysis/InnerProductSpace/EigenbasisTrace.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/InnerProductSpace/EigenbasisTrace.lean): 2D symmetric endomorphism eigenbasis trace identities, uniaxial trace evaluations, and rank-one alignment/norm bounds.

## Verification Scope

- Experimental apparatus and image processing (`Bending.tex:390-624`) as well as high-speed video
  empirical data plots (`Bending.tex:833-859`) are experimental descriptions rather than
  mathematical theorems; in Section 4.1 (`Bending.tex:769-807`), the algebraic identities,
  small-angle bounds, gradient inequalities, and normal-aligned Christoffel vanishing are formalized
  in `ScalingAnalysis` and `FrameChristoffel`, while physical `~` order-of-magnitude modeling
  approximations from tube geometry are empirical modeling assumptions.
- To build and inspect the formalization:
  ```bash
  lake build
  lake exe runLinter --no-build
  lake exe module-system 'Papers.arxiv_1710_11542'
  ```
