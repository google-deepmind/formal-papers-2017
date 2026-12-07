# Lean 4 Formalization of *Geodesic intersections and isoxial Fuchsian groups* (`arXiv:1709.08958v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record statement clarifications, scope alignments, and local slip repairs
encountered while formalizing Greg McShane, *Geodesic intersections and isoxial Fuchsian groups*
(`arXiv:1709.08958v1`, `axes_mondal.tex`) in Lean 4.

### 1. Non-Elementary and Convex-Cocompact Hypotheses in Theorem 2.1.1 [Mess] (Section 2.1)

- **Source location**: Section 2.1 ("Fuchsian groups of the second kind"), `axes_mondal.tex:421-425`
  (`arXiv:1709.08958v1`), Theorem 2.1.1 [Mess]:
  *"If $\Gamma_1$ and $\Gamma_2$ are isoaxial Fuchsian groups of the second kind then they are
  commensurable."*
- **Note**: The theorem statement omits the non-elementary and convex-cocompact hypotheses, although
  the paper's proof explicitly invokes convex cocompactness (`axes_mondal.tex:431` and
  `axes_mondal.tex:458-462`, using compactness of the double of $C(\Lambda)/\Gamma$ and discreteness
  of its length spectrum). Without non-elementarity, discrete elementary (cyclic hyperbolic)
  Fuchsian groups of the second kind sharing a single axis need not be commensurable (for example,
  two hyperbolic translations along the same axis whose translation lengths have an irrational
  ratio).
- **Lean 4 formalization** ([`AxesAndArithmetic.lean`](Papers/arxiv_1709_08958/AxesAndArithmetic.lean), proved under
  standard Lean axioms):
  - `Papers.arxiv_1709_08958.mess_rigidity_secondKind`: formalizes Theorem 2.1.1 with explicit
    `IsNonElementary` and `IsConvexCocompact` hypotheses, concluding discreteness of `autAxes Γ`,
    finite index `[autAxes Γ : Γ] < ∞`, and commensurability of isoaxial non-elementary
    convex-cocompact Fuchsian groups.
  - `Papers.arxiv_1709_08958.mess_elementary_counterexample`: exhibits an explicit pair of discrete,
    elementary, convex-cocompact Fuchsian groups of the second kind that are isoaxial yet not
    commensurable.

### 2. Finite-Volume Lower Bound and Closed-Surface Teichmüller Carrier for Proposition 3.1.2 (Section 3.1)

- **Source location**: Section 3.1 ("Geodesic length — Characterization of simple geodesics"),
  `axes_mondal.tex:670-674` (`arXiv:1709.08958v1`), Proposition 3.1.2:
  *"Let $\Sigma$ be a finite volume hyperbolic surface. Then a closed geodesic $\alpha \subset \Sigma$
  is simple if and only if the infimum over $\mathcal{T}(\Sigma)$ of the geodesic length function
  $\ell_\alpha$ is zero."*
- **Note**: While the paper's standing setting from Section 1 (`axes_mondal.tex:125`, and Section 3,
  `axes_mondal.tex:599`) is a closed orientable hyperbolic surface $\Sigma$ of genus $g \ge 2$,
  Proposition 3.1.2 is stated for finite-volume hyperbolic surfaces (including cusped surfaces such
  as the three-punctured sphere in the proof at `axes_mondal.tex:717-746`).
- **Lean 4 formalization** ([`LengthAndAngles.lean`](Papers/arxiv_1709_08958/LengthAndAngles.lean)):
  - `Papers.arxiv_1709_08958.prop_characterise_simple_nonSimple_lower_bound_fuchsian` (proved under
    standard Lean axioms): proves the reverse direction—the uniform lower bound
    $\ell_\alpha \ge 2\,\mathrm{arsinh}\,1 > 0$ for every non-simple closed geodesic—in full
    generality for every discrete torsion-free Fuchsian group $\Gamma \le \mathrm{PSL}(2, \mathbb{R})$,
    covering all finite-volume closed and cusped hyperbolic surfaces (including the three-punctured
    sphere $\Sigma_{0,3}$).
  - `Papers.arxiv_1709_08958.prop_characterise_simple_sInf_lengthFn`: establishes the complete
    biconditional $\inf_{X \in \mathcal{T}(\Sigma_g)} \ell_\alpha(X) = 0 \iff \alpha\text{ simple}$,
    together with the uniform lower bound $2\,\mathrm{arsinh}\,1$ and unboundedness above, over the
    closed-surface Teichmüller space `TeichmullerSpace hg` ($g \ge 2$) used throughout the paper's
    main theorems.

### 3. Limit-Set Domain and Complement Guard in Lemma 4.2.1 (Section 4.2)

- **Source location**: Section 4.2 ("The lift of the twist to $\mathbb{H}$"),
  `axes_mondal.tex:878-892` (`arXiv:1709.08958v1`), Lemma 4.2.1:
  part (1) prints *"For any $w \in \Gamma^P$ one has $\hat{\tau}_\alpha^t(w) = w$"*, and part (2)
  states *"For any $w \in \partial\mathbb{H}$ one has $\lim_{t \to \pm\infty} \hat{\tau}_\alpha^t(w) \in \Lambda^P$ and further this is an endpoint of an edge of $\partial\overline{P}$."*
- **Note**: Two local slips appear in the statement:
  1. In part (1), $w \in \Gamma^P$ is a typographical slip for the limit set
     $w \in \Lambda^P \subset \partial\mathbb{H}$ (matching the proof at `axes_mondal.tex:906`,
     which uses density of the fixed endpoints of edges of $\partial\overline{P}$ in $\Lambda^P$).
  2. In part (2), every $w \in \Lambda^P$ is fixed for all $t$ by part (1)—and the Cantor set
     $\Lambda^P$ contains uncountably many limit points that are not endpoints of edges of
     $\partial\overline{P}$—so convergence to an edge endpoint holds for
     $w \in \partial\mathbb{H} \setminus \Lambda^P$ (matching the proof at `axes_mondal.tex:909`,
     which explicitly restricts to points outside $\partial\overline{P}$).
- **Lean 4 formalization** ([`TwistAndMainTheorems.lean`](Papers/arxiv_1709_08958/TwistAndMainTheorems.lean), proved under
  standard Lean axioms):
  - `Papers.arxiv_1709_08958.lemma_4_2_1_converge_to_limitSet`: formalizes the repaired boundary
    extension, fixing `limitSet (regionStabilizer r P)` pointwise in part (1) and proving
    convergence as $t \to \pm\infty$ to the two ideal endpoints of a boundary edge of $P$ for every
    `w ∉ limitSet (regionStabilizer r P)` in part (2), uniformly for both separating and
    non-separating simple closed geodesics.

### 4. Sign Omission in the Poincaré-Disc Cross-Ratio Display (Section 5.1, Equation `(5)`)

- **Source location**: Section 5.1 ("Cross ratio formula"), `axes_mondal.tex:1145-1152`
  (`arXiv:1709.08958v1`), Equation `(5)`:
  $$\left(\frac{\alpha^+ - \beta^+}{\alpha^+ - \beta^-}\right)\left(\frac{\alpha^- - \beta^-}{\alpha^- - \beta^+}\right) = \left(\frac{1 - e^{i\theta}}{1 + e^{i\theta}}\right)\left(\frac{-1 + e^{i\theta}}{-1 - e^{i\theta}}\right) = \left(\frac{1 - e^{i\theta}}{1 + e^{i\theta}}\right)^2 = \tan^2(\theta/2).$$
- **Note**: For $\theta \in (0, \pi)$, one has
  $$\frac{1 - e^{i\theta}}{1 + e^{i\theta}} = -i \tan(\theta/2),$$
  so its square as a complex number is **$-\tan^2(\theta/2)$** rather than $+\tan^2(\theta/2)$.
  In Section 6.1 (`axes_mondal.tex:1377-1381`), the paper subsequently takes complex moduli on each
  factor:
  $$\tan^2(\theta/2) = \left|\frac{\beta_1^+ - \beta_2^+}{\beta_1^+ - \beta_2^-}\right|\left|\frac{\beta_1^- - \beta_2^-}{\beta_1^- - \beta_2^+}\right|,$$
  where the sign disappears and all downstream oscillation estimates in Section 6 remain unaffected.
- **Lean 4 formalization** ([`LengthAndAngles.lean`](Papers/arxiv_1709_08958/LengthAndAngles.lean), proved under standard
  Lean axioms):
  - `Papers.arxiv_1709_08958.crossRatio_formula_corrected`: establishes both the signed complex
    identity $= -\tan^2(\theta/2)$ and the modulus identity $\lVert \cdot \rVert = \tan^2(\theta/2)$
    for all $\theta \in \mathbb{R}$ with $\cos\theta \neq -1$.
  - `Papers.arxiv_1709_08958.crossRatio_formula_sign_disproof`: proves under standard Lean axioms
    that for every $\theta \in (0, \pi)$ (non-vacuously witnessed e.g. at $\theta = \pi/2$),
    `((1 - Complex.exp (θ * Complex.I)) / (1 + Complex.exp (θ * Complex.I))) ^ 2 ≠ (Real.tan (θ / 2) : ℂ) ^ 2`.

### 5. Curve-Ordering / Orientation Dichotomy in Theorem 6.1.3 (Section 6.1)

- **Source location**: Section 6.1 ("Variation of angles"), `axes_mondal.tex:1299-1307`
  (`arXiv:1709.08958v1`), Theorem 6.1.3:
  *"Let $\beta_1, \beta_2$ a pair of closed geodesics and $y \in \beta_1 \cap \beta_2$. Then for any
  simple closed geodesic $\alpha$, different from both $\beta_1$ and $\beta_2$, the angle function
  $\beta_1 \angle_y \beta_2$ is bounded away from $\pi$ along the Fenchel-Nielsen orbit of
  $\rho \in \mathcal{T}(\Sigma)$."*
- **Note**: Reversing the ordered pair $(\beta_1, \beta_2) \mapsto (\beta_2, \beta_1)$ replaces the
  counter-clockwise intersection angle $\theta$ by $\pi - \theta$. In the 2-edge and 3-edge
  configurations (`axes_mondal.tex:1401-1429`), one ordering stays uniformly bounded away from $\pi$
  (equivalently $\tan(\theta/2) \le 2/\delta$), while the reversed ordering stays uniformly bounded
  away from $0$—equivalently, the image of the angle function along the twist orbit is a proper
  subinterval of $(0, \pi)$, matching the overview in Section 1.3 (`axes_mondal.tex:351-352`) and
  fully supporting Corollary 6.1.4.
- **Lean 4 formalization** ([`TwistAndMainTheorems.lean`](Papers/arxiv_1709_08958/TwistAndMainTheorems.lean)):
  - `Papers.arxiv_1709_08958.thm_6_1_3_generic_intersection`: states the exact disjunction over the
    two orderings `(b₁, b₂)` and `(b₂, b₁)` for `ccwAngleFn` (and over orientations `b₂` vs `b₂⁻¹`
    for `unorientedAngleFn`).

### 6. Cofinite-Fuchsian Scope in `IsDeterminedByAxes` (Section 1.1 & Lemma 1.2.1)

- **Source location**: Section 1.1 ("Isoaxial groups"), `axes_mondal.tex:173-190`, and Section 1.2,
  `axes_mondal.tex:247-256` (`arXiv:1709.08958v1`), Lemma 1.2.1 and Main Theorem 1.1.1.
- **Note**: The paper's standing context in Sections 1–2 is cofinite (in particular, cocompact
  surface) Fuchsian groups, and the deduction of commensurability from Lemma 1.2.1
  ($[\mathrm{Aut}(\mathcal{A}_\Gamma) : \Gamma] < \infty$) uses that any isoaxial Fuchsian group
  $\Delta \le \mathrm{Aut}(\mathcal{A}_\Gamma)$ of finite covolume also has finite index in the
  discrete group $\mathrm{Aut}(\mathcal{A}_\Gamma)$.
- **Lean 4 formalization** ([`Defs.lean`](Papers/arxiv_1709_08958/Defs.lean),
  [`AxesAndArithmetic.lean`](Papers/arxiv_1709_08958/AxesAndArithmetic.lean)):
  - `Papers.arxiv_1709_08958.IsDeterminedByAxes`: explicitly quantifies over discrete cofinite
    subgroups `Δ ≤ PSL(2, ℝ)` (`DiscreteTopology Δ → Δ.IsCofinite → IsIsoaxial Γ Δ → Commensurable Γ Δ`).

## Source & Attribution

- **Title**: *Geodesic intersections and isoxial Fuchsian groups*
- **Author(s)**: Greg McShane
- **Copyright**: Copyright © 2017 Greg McShane (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1709.08958 (`arXiv:1709.08958v1`); arXiv math.GT
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Mathematical Overview & Foundational Scope

This package formalizes Greg McShane's paper *Geodesic intersections and isoxial Fuchsian groups*
(`arXiv:1709.08958v1`), which studies when a Fuchsian group $\Gamma \le \mathrm{PSL}(2, \mathbb{R})$
is determined up to commensurability by its set of hyperbolic axes $\mathcal{A}_\Gamma$ ("isoaxial
rigidity") via the multiplicity of intersection angles in its angle spectrum.

### Foundational Status and Imported Published Megatheorems

All definitions and proofs in `Papers.arxiv_1709_08958` compile with zero `sorry` under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), together with **two peer-reviewed
published external theorems** declared as `megatheorem`s in reusable `PaperLib` background modules:

1. **Quaternion-order characterization of arithmetic Fuchsian groups**
   (`PaperLib.NumberTheory.Automorphic.ArithmeticHyperbolic.FuchsianCommensurator`):
   - `PaperLib.Fuchsian.exists_quaternionOrder_commensurable_of_isArithmetic` — K. Takeuchi,
     *A characterization of arithmetic Fuchsian groups*, J. Math. Soc. Japan **27** (1975),
     600–612; A. Borel, *Commensurability classes and volumes of hyperbolic 3-manifolds*, Ann.
     Scuola Norm. Sup. Pisa (4) **8** (1981), 1–33: every discrete cofinite arithmetic Fuchsian
     group is commensurable with the norm-one unit group of an order in a quaternion algebra over
     a totally real number field split at a unique real place. From this single pillar, `PaperLib`
     derives as `@[megatheorem_corollary]` consequences the Long–Reid commensurator theorem
     (`PaperLib.Fuchsian.longReid_commensurator_eq_autAxes`), isoaxial commensurability of
     arithmetic Fuchsian groups
     (`PaperLib.Fuchsian.longReid_commensurable_of_isIsoaxial_of_isArithmetic`), and Borel
     density of the commensurator (`PaperLib.Fuchsian.borel_dense_commensurator_of_isArithmetic`).
2. **Global real-analytic Fenchel–Nielsen coordinates for simple multicurves**
   (`PaperLib.LowDimTopology.MappingClassGroup.FenchelNielsenCoordinates`):
   - `PaperLib.Fuchsian.TeichmullerSpace.wolpert_abikoff_fenchelNielsen_multicurve` — S. Wolpert,
     *The Fenchel–Nielsen deformation*, Ann. of Math. (2) **115** (1982), 501–528; W. Abikoff,
     *The Real Analytic Theory of Teichmüller Space*, LNM **820** (1980), Ch. II.3; P. Buser,
     *Geometry and Spectra of Compact Riemann Surfaces*, Birkhäuser (1992), Ch. 6: global
     Fenchel–Nielsen coordinate homeomorphism
     $\mathcal{T}(\Sigma_g) \cong (\mathbb{R}_{>0})^{3g-3} \times \mathbb{R}^{3g-3}$ ($g \ge 2$)
     adapted to any simple multicurve, recording its lengths in the first $m$ coordinates and
     making every squared trace function real-analytic on the parameter domain. From this single
     pillar, `PaperLib` derives standard-cuff Fenchel–Nielsen coordinates
     (`PaperLib.Fuchsian.TeichmullerSpace.wolpert_fenchelNielsenHomeomorph`) and simple-curve
     length realization
     (`PaperLib.Fuchsian.TeichmullerSpace.abikoff_exists_teichmuller_lengthFn_eq_of_isSimpleElt`).

All remaining components of the paper—including the existence of transversely intersecting simple
closed geodesics (`PaperLib.Fuchsian.TeichmullerSpace.buser_exists_simpleElt_axesIntersect_of_ne_one`),
the Kerckhoff–Wolpert Fenchel–Nielsen twist deformation theorem
(`Fuchsian.TeichmullerSpace.kerckhoff_fenchelNielsenTwist`), Lemma 1.2.1, Mess's second-kind
rigidity theorem (Theorem 2.1.1, Section 2.1) and its elementary counterexample, discreteness and
finite multiplicity of the hyperbolic length spectrum for cocompact Fuchsian groups (Section 3.1),
Buser's collar inequality (Equation `(3)`) and the universal non-simple length lower bound for
arbitrary discrete torsion-free Fuchsian groups (Proposition 3.1.2), the commutator-trace and
cosine-trace angle formulas (Equation `(4)`), the Poincaré-disc cross-ratio formula (Equation `(5)`)
and its sign correction, Lebesgue zero-measure and Baire-density complements of real-analytic zero
loci, the derivation of infinite angle multiplicity for arithmetic Fuchsian groups from Long–Reid +
Borel density (with an explicit $\mathrm{PSL}(2, \mathbb{Z})$ witness), and the deduction of
Theorem 1.2.2 and Main Theorem 1.1.1—are proved directly in Lean 4 under standard Lean axioms.

---

## Module Structure

- [`Defs.lean`](Papers/arxiv_1709_08958/Defs.lean): Core definitions and basic symmetries in
  `namespace Papers.arxiv_1709_08958` (proved under standard Lean axioms): `axisSet`, `IsIsoaxial`,
  `autAxes`, `IsDeterminedByAxes`, `modPiAngle`, `IsIntersectingGeodesicLines`, `ccwLineAngle`,
  `IntersectingAxisPair`, `AxisIntersectionQuot`, `quotAngle`, `angleSpectrumSet`,
  `angleMultiplicity`, and `simpleLengthSpectrum`.
- [`AxesAndArithmetic.lean`](Papers/arxiv_1709_08958/AxesAndArithmetic.lean): Sections 1.1–1.2 and Section 2:
  commensurability vs. isoaxiality, an explicit index-$2$ commensurable pair with distinct length
  spectra (`exists_commensurable_index_two_ne_lengthSpectrum`), Lemma 1.2.1
  (`lemma_1_2_1_autAxes_finiteIndex`), Theorem 2.1.1 [Mess] (`mess_rigidity_secondKind`) and its
  elementary counterexample (`mess_elementary_counterexample`, proved under standard Lean axioms),
  Theorem 2.2.1 [Long–Reid] and Corollary 2.2.2 on arithmetic isoaxial commensurability, Lemma 2.2.3
  and Corollary 2.2.4 on density of $\mathrm{Aut}(\mathcal{A}_\Gamma)$ and infinite angle
  multiplicity for cofinite arithmetic Fuchsian groups
  (`corollary_infinite_angleMultiplicity_of_isArithmetic`), and a concrete $\mathrm{PSL}(2, \mathbb{Z})$
  witness (`exists_psl2z_angle_infinite_multiplicity`).
- [`LengthAndAngles.lean`](Papers/arxiv_1709_08958/LengthAndAngles.lean): Sections 1.3, 3.1, and 5.1: trace–length formula
  (`lengthFormula_pslAbsTrace`, `lengthFormula_teichmuller`), discreteness and finite
  conjugacy-class multiplicity of the length spectrum for cocompact Fuchsian groups
  (`finite_conjClasses_translationLength_le`, `finite_lengthSpectrum_inter_Iic`,
  `finite_conjClasses_translationLength_eq`, proved under standard Lean axioms), analyticity of
  geodesic lengths (`fact_analyticOnNhd_lengthFn`), Buser's collar inequality
  (`collarInequality_fuchsian`, `collarInequality_teichmuller`, `collarInequality_thinPart`),
  simple-geodesic length characterizations (`fact_1_3_1_range_lengthFn_iff_isSimpleElt`,
  `prop_characterise_simple_nonSimple_lower_bound_fuchsian`,
  `prop_characterise_simple_sInf_lengthFn`), Teichmüller counter-clockwise angles (`ccwAngleFn`),
  trace–angle identities (`traceAngleRelation_cos`, `traceAngleRelation_sin_sq`), real-analyticity
  of angle functions (`prop_analyticOnNhd_angles_fnChart`), and the corrected Poincaré-disc
  cross-ratio formula (`crossRatio_formula_corrected`) with its sign-discrepancy witness
  (`crossRatio_formula_sign_disproof`).
- [`TwistAndMainTheorems.lean`](Papers/arxiv_1709_08958/TwistAndMainTheorems.lean): Sections 4 and 6, Theorem 1.2.2, and
  Main Theorem 1.1.1: complementary-region limit-set convergence under Fenchel–Nielsen twisting
  (`lemma_4_2_1_converge_to_limitSet`), divergence of separated geodesics—both for lifts of closed
  geodesics (`lemma_4_3_1_separated_geodesics_diverge`) and for arbitrary separated geodesics in
  $\mathbb{H}$ (`lemma_4_3_1_separated_geodesics_diverge_general`), full $(0, \pi)$ angle range
  along twists (`fact_6_1_1_full_range_simple`, `lemma_6_1_2_full_range_fnTwist`) and non-simple
  sharpness (`sharpness_lemma_full_range_not_isSimpleElt`), generic oscillation bounds
  (`thm_6_1_3_generic_intersection`), constant angle-difference rigidity
  (`cor_6_1_4_constant_angle_diff`), generic angle multiplicity $1$
  (`thm_1_2_2_generic_angleMultiplicity_eq_one`), generic isoaxial rigidity of cocompact surface
  groups (`main_theorem_generic_determinedByAxes`), and non-vacuous existence for every genus
  $g \ge 2$ (`exists_cocompact_surface_group_determinedByAxes`).

---

## Paper-to-Lean Correspondence Table

| Paper Reference (`axes_mondal.tex`) | Mathematical Statement | Lean 4 Declaration (`Papers.arxiv_1709_08958.*`) | Module |
|:--- |:--- |:--- |:--- |
| §1.1, Eq. `(1)` | $\mathcal{A}_{g\Gamma g^{-1}} = g \cdot \mathcal{A}_\Gamma$ | `axisSet_conj_eq` | `AxesAndArithmetic` |
| §1.1 | Commensurable Fuchsian groups are isoaxial; distinct length spectra witness | `isIsoaxial_of_commensurable_groups`, `exists_commensurable_index_two_ne_lengthSpectrum` | `AxesAndArithmetic` |
| **Theorem 1.1.1** | Generic cocompact surface group ($g \ge 2$, a.e. and dense in $\mathcal{T}(\Sigma_g)$) has discrete $\mathrm{Aut}(\mathcal{A}_\Gamma)$, $[\mathrm{Aut}(\mathcal{A}_\Gamma):\Gamma] < \infty$, and is determined up to commensurability by its axes | `main_theorem_generic_determinedByAxes`, `exists_cocompact_surface_group_determinedByAxes` | `TwistAndMainTheorems` |
| §1.2 | Angle spectrum $\Theta(\Gamma)$, multiplicity, isoaxial invariance | `angleSpectrumSet`, `angleMultiplicity`, `angleSpectrumSet_eq_of_isIsoaxial` | `Defs`, `AxesAndArithmetic` |
| **Lemma 1.2.1** | Finite multiplicity of one angle in $\Theta(\Gamma)$ implies $\mathrm{Aut}(\mathcal{A}_\Gamma)$ discrete, $[\mathrm{Aut}(\mathcal{A}_\Gamma):\Gamma] < \infty$, and `IsDeterminedByAxes Γ` | `lemma_1_2_1_autAxes_finiteIndex`, `finiteIndex_and_isDeterminedByAxes_of_discrete_autAxes` | `AxesAndArithmetic` |
| **Theorem 1.2.2** | Generic point in $\mathcal{T}(\Sigma_g)$ ($g \ge 2$, a.e. and dense) has an angle in $\Theta(\Gamma)$ of multiplicity $1$ | `thm_1_2_2_generic_angleMultiplicity_eq_one` | `TwistAndMainTheorems` |
| **Fact 1.3.1** | $\ell_\gamma : \mathcal{T}(\Sigma_g) \to \mathbb{R}_{>0}$ has image $(0, \infty)$ iff $\gamma$ is simple | `fact_1_3_1_range_lengthFn_iff_isSimpleElt` | `LengthAndAngles` |
| §2 | Subgroup chain $\Gamma \le \mathrm{Comm}(\Gamma) \le \mathrm{Aut}(\mathcal{A}_\Gamma)$ | `subgroup_chain_commensurator_autAxes` | `AxesAndArithmetic` |
| **Theorem 2.1.1** [Mess] | Second-kind non-elementary convex-cocompact rigidity & elementary counterexample | `mess_rigidity_secondKind`, `mess_elementary_counterexample` | `AxesAndArithmetic` |
| **Theorem 2.2.1** [Long–Reid] & **Corollary 2.2.2** | Long–Reid $\mathrm{Comm}(\Gamma) = \mathrm{Aut}(\mathcal{A}_\Gamma)$ and commensurability of isoaxial arithmetic Fuchsian groups | `longReid_commensurator_eq_autAxes_thm`, `isoaxial_le_commensurator_of_isArithmetic`, `longReid_arithmetic_isoaxial_commensurable` | `AxesAndArithmetic` |
| **Lemma 2.2.3** & **Corollary 2.2.4** | Density of $\mathrm{Aut}(\mathcal{A}_\Gamma)$, $[\mathrm{Aut}(\mathcal{A}_\Gamma):\Gamma] = \infty$, infinite multiplicity of every angle in $\Theta(\Gamma)$ for cofinite arithmetic $\Gamma$, and $\mathrm{PSL}(2,\mathbb{Z})$ witness | `dense_autAxes_and_infinite_index_of_isArithmetic`, `corollary_infinite_angleMultiplicity_of_isArithmetic`, `arithmetic_commensurator_inter_in_open`, `exists_psl2z_angle_infinite_multiplicity` | `AxesAndArithmetic` |
| §3.1, Eq. `(2)` | Trace–cosh formula $2\cosh(\ell(\gamma)/2) = |\mathrm{tr}(\gamma)|$, discreteness & finite multiplicity of length spectrum | `lengthFormula_pslAbsTrace`, `lengthFormula_teichmuller`, `finite_conjClasses_translationLength_le`, `finite_lengthSpectrum_inter_Iic`, `finite_conjClasses_translationLength_eq` | `LengthAndAngles` |
| **Fact 3.1.1** | Real-analyticity and nonconstancy of geodesic length functions on $\mathcal{T}(\Sigma_g)$ | `fact_analyticOnNhd_lengthFn` | `LengthAndAngles` |
| §3.1, Eq. `(3)` | Buser's collar inequality $1 \le \sinh(\ell_1/2)\sinh(\ell_2/2)$ and $\varepsilon$-thin-part consequence | `collarInequality_fuchsian`, `collarInequality_teichmuller`, `collarInequality_thinPart` | `LengthAndAngles` |
| **Proposition 3.1.2** | Universal lower bound $2\,\mathrm{arsinh}\,1$ for non-simple geodesics in arbitrary discrete torsion-free Fuchsian groups (all finite-volume closed/cusped surfaces); $\inf_{\mathcal{T}(\Sigma_g)} \ell_\gamma = 0 \iff \gamma$ is simple and unboundedness above on closed $\Sigma_g$ ($g \ge 2$) | `prop_characterise_simple_nonSimple_lower_bound_fuchsian`, `prop_characterise_simple_sInf_lengthFn` | `LengthAndAngles` |
| **Lemma 4.2.1** | Boundary extension of lifted Fenchel–Nielsen twist, fixation of $\Lambda(\Gamma^P)$, and endpoint convergence for $w \notin \Lambda(\Gamma^P)$ | `lemma_4_2_1_converge_to_limitSet` | `TwistAndMainTheorems` |
| **Lemma 4.3.1** | Divergence of hyperbolic distance between geodesics separated by a lift of $\alpha$ under twisting (both closed-geodesic lifts and arbitrary geodesics in $\mathbb{H}$) | `lemma_4_3_1_separated_geodesics_diverge`, `lemma_4_3_1_separated_geodesics_diverge_general` | `TwistAndMainTheorems` |
| **Proposition 5.1.1** & Eq. `(4)` | Commutator-trace $\sin^2$ and trace-square $\cos$ formulas; real-analyticity of geodesic angle functions on $\mathcal{T}(\Sigma_g)$ | `traceAngleRelation_cos`, `traceAngleRelation_sin_sq`, `prop_analyticOnNhd_angles_fnChart` | `LengthAndAngles` |
| §5.1, Eq. `(5)` | Poincaré-disc cross-ratio formula (corrected $-\tan^2(\theta/2)$ & modulus $+\tan^2(\theta/2)$, plus sign witness) | `crossRatio_formula_corrected`, `crossRatio_formula_sign_disproof` | `LengthAndAngles` |
| **Fact 6.1.1** & **Lemma 6.1.2** | Full $(0, \pi)$ angle range and $\{0, \pi\}$ limits along Fenchel–Nielsen twist around a simple curve; non-simple sharpness | `fact_6_1_1_full_range_simple`, `lemma_6_1_2_full_range_fnTwist`, `sharpness_lemma_full_range_not_isSimpleElt` | `TwistAndMainTheorems` |
| **Theorem 6.1.3** | Uniform bound away from $\pi$ (up to ordering/orientation) along Fenchel–Nielsen twist around an unrelated simple closed geodesic | `thm_6_1_3_generic_intersection` | `TwistAndMainTheorems` |
| **Corollary 6.1.4** | Constant angle difference with a single-intersection simple pair implies $C = 0$ and simultaneous conjugacy | `cor_6_1_4_constant_angle_diff` | `TwistAndMainTheorems` |
