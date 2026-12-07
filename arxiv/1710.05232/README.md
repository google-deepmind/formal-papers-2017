# Curved $\mathcal{O}$-Operator Systems (`arXiv:1710.05232v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Tianshui Ma, Abdenacer Makhlouf, and Sergei Silvestrov**, *Curved
$\mathcal{O}$-operator systems*, `arXiv:1710.05232v2` (*Comm. Algebra* 52(12) (2024), 5186–5202).

## Formalization Notes

The notes below record five minor statement discrepancies observed while formalizing Tianshui Ma,
Abdenacer Makhlouf, and Sergei Silvestrov, *Curved $\mathcal{O}$-operator systems*,
`arXiv:1710.05232v2` (*Comm. Algebra* 52(12) (2024), 5186–5202; staged source file
`CurvedOoperatorSystemsSubmCARev3.tex`). For each item, the Lean 4 formalization provides the
amended statement together with a compiling separation or counterexample theorem over an arbitrary
field $K$.

---

### 1. Definition 2.1, Equation (1) (`CurvedOoperatorSystemsSubmCARev3.tex`, lines 208–214): Weight Term $+\lambda ab$ Inside $R(\cdot)$

- **Source statement (`arXiv:1710.05232v2`, Definition 2.1, Equation (1))**: Definition 2.1 recalls
  a Rota–Baxter operator $R : A \to A$ of weight $\lambda \in K$ via the displayed equation
  $$
  R(a) R(b) = R(a R(b)) + R(R(a) b) + \lambda a b.
  $$
- **Note**: In the standard definition of a Rota–Baxter operator of weight $\lambda$ — and
  everywhere else in the paper itself (Example 3.2(b), Remark 5.4(a), and Remark 5.7(a)) — the
  weight term $\lambda a b$ lies *inside* the operator $R$:
  $$
  R(a) R(b) = R(a R(b) + R(a) b + \lambda a b) = R(a R(b)) + R(R(a) b) + \lambda R(a b).
  $$
  Under the literal unprojected formula in Equation (1), Example 3.2(b) and Remark 5.4(a) fail:
  for $R = 0$ and $\lambda = 1$ on $A = K$, $(K, K, 0, 0, 1 \cdot \mu)$ is a curved
  $\mathcal{O}$-operator system and a weight-$1$ Rota–Baxter operator, whereas Equation (1) at
  $a = b = 1$ reads $0 = 0 + 0 + 1$.
- **Formalization & counterexample (`Papers/arxiv_1710_05232/Preliminaries.lean`,
  `CurvedOOperator.lean`)**:
  - Weight-$\lambda$ Rota–Baxter operators are represented by `IsRotaBaxterOperator` and
    `RotaBaxterOperator` (`R(x) R(y) = R(R(x) y + x R(y) + w • (x y))`), matching Example 3.2(b)
    (`isCurvedOOperator_adjoint_smul_mul_iff`), Remark 5.4(a) (`isGenRotaBaxterOp_smul_mul_iff`),
    and Remark 5.7(a) (`isDendriformPair_rotaBaxter`, `isTridendriformTriple_rotaBaxter`,
    `isLeftSymmetric_rotaBaxter`, `isAssociative_rotaBaxter`).
  - `rotaBaxter_unprojected_weight_counterexample` proves over any field $K$ that $R = 0 : K \to_K K$
    with weight $1$ satisfies both `IsRotaBaxterOperator` and `IsCurvedOOperator` on the adjoint
    bimodule while violating $R(a) R(b) = R(a R(b)) + R(R(a) b) + 1 \cdot (a b)$ at $a = b = 1$.

---

### 2. Definition 3.1 (`CurvedOoperatorSystemsSubmCARev3.tex`, line 268): Morphism Intertwining Conditions

- **Source statement (`arXiv:1710.05232v2`, Definition 3.1)**: A morphism of curved
  $\mathcal{O}$-operator systems from $(A, M, R, S, \omega)$ to $(B, N, P, T, \nu)$ is defined as a
  pair $(f, g)$ with algebra map $f : A \to B$ and $A$-bimodule map $g : M \to N$ satisfying all
  four operator equations
  $$
  f \circ R = P \circ g, \quad f \circ R = T \circ g, \quad
  f \circ S = P \circ g, \quad f \circ S = T \circ g,
  $$
  together with $g \circ \omega = \nu \circ (g \otimes g)$.
- **Note**: Including the two cross-intertwining equations $f \circ R = T \circ g$ and
  $f \circ S = P \circ g$ forces $f \circ R = f \circ S$. In particular, for the identity pair
  $(\mathrm{id}_A, \mathrm{id}_M)$ on $(A, M, R, S, \omega)$, the four-equation condition reduces
  to $R = S$, so curved $\mathcal{O}$-operator systems with $R \ne S$ (such as the families in
  Example 3.4) do not admit identity morphisms under the four-equation reading.
- **Formalization & separation witness (`Papers/arxiv_1710_05232/CurvedOOperator.lean`,
  `TwoDimExamples.lean`)**:
  - `IsCurvedOOperatorHom` and `CurvedOOperatorHom` formalize the natural componentwise
    intertwining $f \circ R = P \circ g$ and $f \circ S = T \circ g$, which forms a category with
    identities (`CurvedOOperatorHom.id`) and composition (`CurvedOOperatorHom.comp`).
  - `IsStrictCurvedOOperatorHom` formalizes the literal four-equation condition;
    `isStrictCurvedOOperatorHom_id_iff_eq` proves that $(\mathrm{id}_A, \mathrm{id}_M)$ satisfies
    `IsStrictCurvedOOperatorHom` if and only if $R = S$.
  - `ex23_id_hom_not_strict` exhibits a curved $\mathcal{O}$-operator system from Example 3.4
    (`ex23Bimodule₁ K` with $R = 0$, $S(1) = e_1$, $\omega(x, y) = x y$) on which
    $(\mathrm{id}_A, \mathrm{id}_K)$ satisfies `IsCurvedOOperatorHom` while failing
    `IsStrictCurvedOOperatorHom` over any field $K$.

---

### 3. Example 3.2(e) (`CurvedOoperatorSystemsSubmCARev3.tex`, line 288): Projected vs. Unprojected Curvature for Reynolds Operators

- **Source statement (`arXiv:1710.05232v2`, Example 3.2(e))**: On the adjoint bimodule
  $(M, \triangleright, \triangleleft) = (A, \cdot_\ell, \cdot_r)$ with $R = S$ and
  $\omega_1 = \omega_2 = -\cdot \circ (R \otimes R)$, the curved $\mathcal{O}$-operator system
  $(A, A, R, R, \omega)$ is stated to be a Reynolds algebra in the sense of Uchino
  ($R(x) R(y) = R(R(x) y + x R(y) - R(x) R(y))$).
- **Note**: In Definition 3.1, Equations (6)–(7), $\omega_1 = R \circ \omega$ is the projected
  curvature outside $R$:
  $$
  R(x) R(y) = R(R(x) y + x R(y) + \omega(x \otimes y)) = R(R(x) y + x R(y)) + \omega_1(x \otimes y).
  $$
  Setting the *unprojected* curvature $\omega(x \otimes y) = -R(x) R(y)$ yields Uchino's Reynolds
  identity $R(x) R(y) = R(R(x) y + x R(y) - R(x) R(y))$ (with $\omega_1 = -R \circ \cdot \circ
  (R \otimes R)$). By contrast, setting $\omega_1(x \otimes y) = -R(x) R(y)$ outside $R$ yields
  $2 R(x) R(y) = R(R(x) y + x R(y))$.
- **Formalization & counterexample (`Papers/arxiv_1710_05232/CurvedOOperator.lean`)**:
  - `isCurvedOOperator_reynoldsCurv_iff` proves that $(A, A, R, R, \omega)$ with unprojected
    curvature $\omega(x, y) = -(R(x) R(y))$ (`reynoldsCurv R`) is equivalent to Uchino's Reynolds
    identity `IsReynoldsOperator R`.
  - `projected_reynolds_eq_iff` proves that the projected equation with
    $\omega_1(x, y) = -(R(x) R(y))$ is equivalent to $2 R(x) R(y) = R(R(x) y + x R(y))$.
  - `reynolds_projected_counterexample` constructs, over any field $K$, the $K$-linear operator
    $R(X) = X_{0,1} E_{1,1}$ on the unital associative $K$-algebra $M_2(K)$, proves
    `IsReynoldsOperator R`, and verifies that at $X = Y = E_{0,1}$ one has
    $R(E_{0,1}) R(E_{0,1}) = E_{1,1} \ne 0 = R(R(E_{0,1}) E_{0,1} + E_{0,1} R(E_{0,1})) -
    R(E_{0,1}) R(E_{0,1})$.

---

### 4. Example 5.10 (`CurvedOoperatorSystemsSubmCARev3.tex`, lines 977–1002): Projected vs. Unprojected Curvatures in the 2D Double Curved Family

- **Source statement (`arXiv:1710.05232v2`, Example 5.10)**: On the two-dimensional algebra $A$
  with basis $\{e_1, e_2\}$ ($e_1^2 = e_1$, $e_1 e_2 = e_2 e_1 = e_2^2 = e_2$), the linear maps
  $R, S, \omega_1, \omega_2$ given in lines 987–1000 (in particular $S(e_1) = 0$,
  $S(e_2) = (c_{1,1}^2 - c_{1,2}^2) e_2$, and $\omega_2(e_2, e_1) = e_1 + e_2$) are stated to form
  a double curved Rota–Baxter system $(A, R, S, \omega_1, \omega_2)$ in the sense of Definition 5.8
  (Equations (52)–(53), $R(a) R(b) = R(R(a) b + a S(b)) + \omega_1(a \otimes b)$ and
  $S(a) S(b) = S(R(a) b + a S(b)) + \omega_2(a \otimes b)$).
- **Note**: Both $R$ and $S$ map into $\mathrm{span}_K\{e_2\}$, so in Equation (53) at
  $(a, b) = (e_2, e_1)$ we have $S(e_2) S(e_1) = 0$ and
  $S(R(e_2) e_1 + e_2 S(e_1)) = S(-e_2) = -(c_{1,1}^2 - c_{1,2}^2) e_2 \in K e_2$, whereas
  $\omega_2(e_2, e_1) = e_1 + e_2$ has $e_1$-coordinate $1 \ne 0$. Applying $R$ and $S$ to
  $\omega_1$ and $\omega_2$ (matching the curvature convention $R \circ \omega, S \circ \omega$ of
  Definition 3.1) annihilates the free $e_1$-components and satisfies Equations (52)–(53)
  identically for all parameter values.
- **Formalization & counterexample (`Papers/arxiv_1710_05232/CompatiblePairsPseudotwistors.lean`)**:
  - `isDoubleCurvedRotaBaxter_ex310_comp` (and `ex310DoubleCurvedAlgebra`) proves that
    $(A, R, S, R \circ \omega_1, S \circ \omega_2)$ is a double curved Rota–Baxter system for all
    parameters $c_{1,1}^1, c_{1,1}^2, c_{1,2}^1, c_{1,2}^2, b_{2,1}^1, b_{2,2}^1 \in K$.
  - `not_isDoubleCurvedRotaBaxter_ex310_raw` proves that the unprojected tuple
    $(A, R, S, \omega_1, \omega_2)$ fails `IsDoubleCurvedRotaBaxter` at $(e_2, e_1)$ over every
    nontrivial commutative ring (and hence every field $K$) for all choices of parameters.

---

### 5. Corollary 5.14 (`CurvedOoperatorSystemsSubmCARev3.tex`, lines 1112–1122): Double Curved Pre-Lie Criterion

- **Source statement (`arXiv:1710.05232v2`, Corollary 5.14)**: For a double curved Rota–Baxter
  system $(A, R, S, \omega_1, \omega_2)$, the operation $a \circ b = R(a) b - b S(a)$ is stated to
  define a pre-Lie algebra on $A$ if and only if $\omega_1(a \otimes b) - \omega_2(b \otimes a)$
  lies in the center $Z(A)$ for all $a, b \in A$.
- **Note**: Expanding the left-symmetry defect of $a \circ b = R(a) b - b S(a)$ using
  Equations (52) and (53) gives, for all $x, y, z \in A$,
  $$
  ((x \circ y) \circ z - x \circ (y \circ z)) - ((y \circ x) \circ z - y \circ (x \circ z))
    = (\omega_1(y \otimes x) - \omega_1(x \otimes y)) z
      + z (\omega_2(x \otimes y) - \omega_2(y \otimes x)).
  $$
  Consequently, $(A, \circ)$ is a left pre-Lie algebra if and only if
  $$
  (\omega_1(x \otimes y) - \omega_1(y \otimes x)) z
    = z (\omega_2(x \otimes y) - \omega_2(y \otimes x)) \quad (\forall x, y, z \in A).
  $$
  When $\omega_1 = \omega_2$ (as in Brzeziński's single-curvature Rota–Baxter systems), this
  identity reduces to $\omega_1(x \otimes y) - \omega_2(y \otimes x) \in Z(A)$. When
  $\omega_1 \ne \omega_2$, neither implication of the center condition holds in general:
  1. On the commutative algebra $A = K \times K$ (where $Z(A) = A$, so every element is central),
     $R(x_1, x_2) = (x_1 + x_2, 0)$, $S = 0$, $\omega_1(x, y) = ((x_1 + x_2) y_2, 0)$, and
     $\omega_2 = 0$ form a double curved Rota–Baxter system with
     $\omega_1(a, b) - \omega_2(b, a) \in Z(A)$ for all $a, b$, yet $\circ$ fails left-symmetry at
     $x = (1, 0), y = (0, 1), z = (1, 0)$.
  2. On the matrix algebra $A = M_2(K)$, $R(X) = X_{0,1} E_{1,1}$, $S = 0$,
     $\omega_1(X, Y) = X_{0,1} Y_{0,1} E_{1,1}$, and $\omega_2 = 0$ form a double curved
     Rota–Baxter system whose curvatures $\omega_1, \omega_2$ are symmetric, so $(A, \circ)$ is a
     pre-Lie algebra, yet $\omega_1(E_{0,1}, E_{0,1}) - \omega_2(E_{0,1}, E_{0,1}) = E_{1,1} \notin
     Z(M_2(K))$.
- **Formalization & counterexamples (`Papers/arxiv_1710_05232/CompatiblePairsPseudotwistors.lean`)**:
  - `IsDoubleCurvedRotaBaxter.mulAssociator_sub_swap_doubleCurvedPreLieOp` proves the exact
    associator-symmetry defect formula.
  - `IsDoubleCurvedRotaBaxter.isLeftSymmetric_doubleCurvedPreLieOp_iff` proves the sharp general
    equivalence $(\omega_1(x, y) - \omega_1(y, x)) z = z (\omega_2(x, y) - \omega_2(y, x))$.
  - `IsDoubleCurvedRotaBaxter.isLeftSymmetric_doubleCurvedPreLieOp_iff_center_of_eq` recovers the
    center characterization whenever $\omega_1 = \omega_2$.
  - `isDoubleCurvedRotaBaxter_ceLeft`, `ceLeft_curv_mem_center`, and `not_isLeftSymmetric_ceLeft`
    verify the $K \times K$ counterexample over any field $K$;
    `isDoubleCurvedRotaBaxter_ceRight`, `isLeftSymmetric_ceRight`, and
    `not_forall_ceRight_curv_mem_center` verify the $M_2(K)$ counterexample over any field $K$.

## Source & Attribution

- **Title**: *Curved $\mathcal{O}$-operator systems*
- **Author(s)**: Tianshui Ma, Abdenacer Makhlouf, Sergei Silvestrov
- **Copyright**: Copyright © 2017 Tianshui Ma, Abdenacer Makhlouf, Sergei Silvestrov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1710.05232v2 (`arXiv:1710.05232v2`); *Comm. Algebra* 52(12) (2024), 5186–5202
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

Every definition, proposition, theorem, corollary, lemma, remark, and concrete algebraic family in
Sections 2–5 of `arXiv:1710.05232v2` is formalized directly on top of Mathlib under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero custom axioms, and
zero external megatheorems or conditional conjecture assumptions.

While the paper works over a base field $K$, all algebraic definitions and structural theorems are
formulated over general commutative semirings or commutative rings $K$ and arbitrary (not
necessarily commutative, not necessarily finite-dimensional, and not necessarily unital unless
explicitly stated) associative algebras and bimodules, specializing cleanly to vector spaces and
algebras over any field $K$. In particular, the tensor-dual equivalences in Section 4 hold for
arbitrary free $K$-module algebras (`[Module.Free K A]`), which includes every finite- and
infinite-dimensional associative algebra over any field $K$.

Five minor statement discrepancies in `arXiv:1710.05232v2` are documented in `## Formalization Notes`,
each accompanied by the amended theorem and a compiling separation or counterexample witness over
any field $K$.

## Section-to-Module Mapping

All declarations reside in `namespace Papers.arxiv_1710_05232` across the seven Lean modules below:

| Paper section | Source items (`CurvedOoperatorSystemsSubmCARev3.tex`) | Lean module | Highlights |
|:--- |:--- |:--- |:--- |
| Section 2 | Definitions 2.1–2.3, Equations (1)–(3) | `Papers/arxiv_1710_05232/Preliminaries.lean` | Rota–Baxter operators (`IsRotaBaxterOperator`, `RotaBaxterOperator`), associative bimodules and faithfulness (`AssocBimodule`, `AssocBimodule.IsFaithful`, `IsNonDegenerateAlg`), relative Rota–Baxter and Nijenhuis operators, bilinear associativity/left-symmetry bridged to Mathlib (`BilinAlg`, `LeftPreLieRing`, `LeftPreLieAlgebra`), and Loday–Ronco (tri)dendriform algebras. |
| Section 3.1 | Definition 3.1, Examples 3.2(a)–(g) & 3.3, Proposition 3.5, Equations (6)–(11) | `Papers/arxiv_1710_05232/CurvedOOperator.lean` | Bimodule homomorphisms and pullbacks (`IsBimoduleHom`, `BimoduleHom`, `pullbackBimodule`); curved $\mathcal{O}$-operator systems and morphisms (`IsCurvedOOperator`, `IsTensorCurvedOOperator`, `CurvedOOperator`, `IsCurvedOOperatorHom`, `IsStrictCurvedOOperatorHom`); all seven specializations in Example 3.2 (including one-sided systems in Example 3.2(d)); $\sigma$-twisted $\mathcal{O}$-operator algebras (Example 3.3); and the bimodule-map orthogonality criterion $R(x) S(y) = 0$ (Proposition 3.5). |
| Section 3.1 | Example 3.4 | `Papers/arxiv_1710_05232/TwoDimExamples.lean` | The 2-dimensional commutative associative algebra `TwoDimAlg K`, all three bimodules (`ex23Bimodule₁`–`ex23Bimodule₃`), all 15 curved and 8 uncurved parametrized operator families with non-uncurvedness proofs, nontrivial morphisms, and the morphism separation witness `ex23_id_hom_not_strict`. |
| Section 3.2 | Definitions 3.6, 3.13–3.14, Remarks 3.7, 3.10, 3.12, 3.18, Theorem 3.8, Corollaries 3.9, 3.15, 3.17, Propositions 3.11, 3.16, Equations (12)–(23) | `Papers/arxiv_1710_05232/ExtendedBimoduleAlgebras.lean` | Associative bimodule algebras and extended bimodule algebras (`IsBimoduleAlgebra`, `IsExtBimoduleAlgebra`), deformed associative products (`extStarMul`, `singleStarMul`, `uncurvedDiamondMul`, `uncurvedOdotMul`), symmetrizer/antisymmetrizer (`symmetrizerOp`, `antisymmetrizerOp`), balanced linear maps of arbitrary mass $k$ (`IsBalancedOpOfMass`, `IsBalancedOp`), and joint non-vacuity witnesses. |
| Section 3.3 | Definitions 3.19, 3.27, Remarks 3.20, 3.22, 3.28, Theorems 3.21, 3.30, Corollaries 3.23, 3.25–3.26, 3.31, Proposition 3.24, Lemma 3.29, Equations (24)–(43) | `Papers/arxiv_1710_05232/DendriformPreLie.lean` | Dendriform and tridendriform systems (`IsDendriformBimodule`, `DendriformBimodule`, `IsTridendriformBimodule`, `TridendriformBimodule`) and their induced bimodules (`toAssocBimodule`); constructions from curved, weighted, and uncurved $\mathcal{O}$-operators including the non-degenerate/faithful converse (Proposition 3.24), $(M, \star')$-bimodule and algebra homomorphisms $R, S$ (Corollary 3.25), uncurved and curved left pre-Lie algebras (Corollary 3.26, `curvedPreLieOp`), and tridendriform folding (Lemma 3.29). |
| Section 2 & Section 4 | Definition 2.4, Equations (4)–(5) & (44)–(48), Theorem 4.1(a)–(b), Corollaries 4.2(a)–(b) & 4.3 | `Papers/arxiv_1710_05232/YangBaxterBialgebras.lean` | Dual bimodules (`dualBimodule`, `dualAdjointBimodule`), tensor-to-operator maps and skew-symmetry (`tensorToMap`, `tensorToMapTranspose`, `IsSkewSymmetricTensor`), associative Yang–Baxter pairs and the Frobenius–separability equation (`IsAssocYangBaxterPair`, `IsAssocYangBaxter`, `IsFrobeniusSeparability`), dual-equation and $\mathcal{O}$-operator equivalences (Theorem 4.1, Corollary 4.2), Brzeziński's covariant and quasitriangular covariant bialgebras (`coboundaryMap`, `IsCovariantBialgebra`, `IsQuasitriangularCovariantBialgebra`, Corollary 4.3), and concrete witnesses on 2D and 3D algebras. |
| Section 5 | Definitions 5.1, 5.3, 5.8, 5.11, Remarks 5.2, 5.4, 5.7, Examples 5.5, 5.10, Propositions 5.6, 5.12–5.13, Corollaries 5.9, 5.14, Equations (49)–(57) | `Papers/arxiv_1710_05232/CompatiblePairsPseudotwistors.lean` | Totally compatible associative dialgebras (`IsAssocCompatiblePair`, `IsTensorAssocCompatiblePair`), generalized Rota–Baxter algebras and 11 families on `CompatTwoDimAlg K`, induced splittings and unital central-element theorem, double curved Rota–Baxter systems and the 2D family, double curved weak pseudotwistors (`IsDoubleCurvedWeakPseudotwistorWith`, `rbTwistor`, `rbWeakCompanion`), and the sharp double curved pre-Lie criterion with counterexamples in both directions. |
