module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gen Wang, "On the non-Abelian Lie bracket
   and the generalized covariant Hamilton system", arXiv:1711.04629 (v4),
   https://arxiv.org/abs/1711.04629. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Manifold.CartanCalculus
public import PaperLib.Geometry.Manifold.JacobiManifold.Basic
public import PaperLib.Geometry.Manifold.PoissonManifold.Basic
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.LinearAlgebra.Basis.Defs
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Liouville
public import TauCeti.RingTheory.Derivation.FirstOrder

/-!
# Core Definitions for Non-Abelian Lie Brackets and Generalized Covariant Hamilton Systems

This module establishes the foundational mathematical definitions and `@[simp]` / `_def` rewriting
APIs for the formalization of Gen Wang's manuscript *"On the non-Abelian Lie bracket and the
generalized covariant Hamilton system"* (`.source/main.tex` in the `arXiv:1711.04629v4` source
package), built on Mathlib, TauCeti, and PaperLib carriers:

1. **Section 1.1 (Non-Abelian Lie algebra)**: `IsLieAlgebraDe1` (Definition 1, `main.tex:56-74`),
   `structureConstants` (Theorem 1, `main.tex:76-82`).
2. **Section 1.2 (Generalized geometric Lie bracket)**: `geomBracket` (`main.tex:87`),
   `genGeomLieBracket` (`main.tex:95, 116`), `IsGenGeomLieAlgebraDe2` (Definition 2,
   `main.tex:94-114`).
3. **Section 2 (Generalized structural Poisson bracket)**: `gpbFromMatrix` (`main.tex:136`),
   `xChiPairing` (`main.tex:144`), `gpwb` (Definition 3, `main.tex:143, 169-171`),
   `potentialVectorField`, `structuralOp`, `structuralCoeffB`, `structuralCoeffC`
   (Definition 4, `main.tex:175-178`).
4. **Section 3 (Generalized covariant Hamilton system)**: `wDynamics` (`main.tex:187`),
   `nghsTimeDeriv` (`main.tex:186`), `covariantTimeDeriv` (`main.tex:185`),
   `covariantTimeOp` (Eq. (3.1), `main.tex:188, 200-202`), `structuralDeriv` (`main.tex:148`),
   `covariantDerivOp` (`main.tex:148`), `generalizedForce` (Eq. (3.2), `main.tex:218-220`),
   `curvatureMatrix` (`main.tex:255`), `secondOrderBeta`, `alphaHatOp` (`main.tex:262`).
5. **Supplementary preserved API definitions**: `canonicalCotangentSymplecticForm`,
   `nonSymplecticVectorField`, `fHatOperator`, `fHatPairing`, `curvatureOp`, `qsuCoeff`, `qsuOp`,
   `qsuForceScalar`, `reciprocalCurlForce`, `reciprocalStructureForce`, `anticommutatorForceOp`,
   `angularMomentumDerivOp`, and `reciprocalTensor`.

## Formalization notes

None in definitions — statement discrepancies in Theorem 2 item 3 and Theorem 3 are documented in
`README.md` (`## Formalization Notes`).
-/

public section

open Bundle Manifold TauCeti
open scoped ContDiff Manifold

namespace Papers.arxiv_1711_04629

attribute [local instance] LieRing.ofAssociativeRing

/-! ### Section 1.1: Non-Abelian Lie Algebra Axioms and Structure Constants -/

section LieAlgebraDefs

/-- Lie algebra axioms (**Definition 1**, `main.tex:56-74`) for a vector space `g`
over a field `F` equipped with a binary bracket operation: (i) left and right bilinearity,
(ii) alternativity `⁅x, x⁆ = 0`, (iii) the cyclic Jacobi identity, and (iv) anticommutativity. -/
@[expose] def IsLieAlgebraDe1 (F g : Type*) [Field F] [AddCommGroup g] [Module F g]
    [Bracket g g] : Prop :=
  (∀ (a b : F) (x y z : g), ⁅a • x + b • y, z⁆ = a • ⁅x, z⁆ + b • ⁅y, z⁆) ∧
    (∀ (a b : F) (x y z : g), ⁅z, a • x + b • y⁆ = a • ⁅z, x⁆ + b • ⁅z, y⁆) ∧
    (∀ x : g, ⁅x, x⁆ = 0) ∧
    (∀ x y z : g, ⁅x, ⁅y, z⁆⁆ + ⁅z, ⁅x, y⁆⁆ + ⁅y, ⁅z, x⁆⁆ = 0) ∧
    (∀ x y : g, ⁅x, y⁆ = -⁅y, x⁆)

/-- Unfolding characterization of `IsLieAlgebraDe1`. -/
@[simp, grind =] theorem isLieAlgebraDe1_iff (F g : Type*) [Field F] [AddCommGroup g] [Module F g]
    [Bracket g g] :
    IsLieAlgebraDe1 F g ↔
      (∀ (a b : F) (x y z : g), ⁅a • x + b • y, z⁆ = a • ⁅x, z⁆ + b • ⁅y, z⁆) ∧
        (∀ (a b : F) (x y z : g), ⁅z, a • x + b • y⁆ = a • ⁅z, x⁆ + b • ⁅z, y⁆) ∧
        (∀ x : g, ⁅x, x⁆ = 0) ∧
        (∀ x y z : g, ⁅x, ⁅y, z⁆⁆ + ⁅z, ⁅x, y⁆⁆ + ⁅y, ⁅z, x⁆⁆ = 0) ∧
        (∀ x y : g, ⁅x, y⁆ = -⁅y, x⁆) :=
  Iff.rfl

/-- Structure constants `c_{ij}^k` (**Theorem 1**, `main.tex:76-82`) of a Lie algebra `G` over a
commutative ring `R` with respect to a basis `b`, defined by
`[b i, b j] = ∑ k, structureConstants b i j k • b k`. -/
@[expose] noncomputable def structureConstants {R G ι : Type*} [CommRing R] [LieRing G]
    [LieAlgebra R G] (b : Module.Basis ι R G) (i j k : ι) : R :=
  b.repr ⁅b i, b j⁆ k

/-- Definitional characterization of `structureConstants`. -/
theorem structureConstants_def {R G ι : Type*} [CommRing R] [LieRing G] [LieAlgebra R G]
    (b : Module.Basis ι R G) (i j k : ι) :
    structureConstants b i j k = b.repr ⁅b i, b j⁆ k :=
  rfl

/-- Evaluation formula for `structureConstants`. -/
@[simp, grind =] theorem structureConstants_apply {R G ι : Type*} [CommRing R] [LieRing G]
    [LieAlgebra R G] (b : Module.Basis ι R G) (i j k : ι) :
    structureConstants b i j k = b.repr ⁅b i, b j⁆ k :=
  rfl

/-- Expansion of `[b i, b j]` in terms of `structureConstants`. -/
theorem lie_eq_sum_structureConstants {R G ι : Type*} [CommRing R] [LieRing G] [LieAlgebra R G]
    [Fintype ι] (b : Module.Basis ι R G) (i j : ι) :
    ⁅b i, b j⁆ = ∑ k : ι, structureConstants b i j k • b k :=
  (b.sum_repr ⁅b i, b j⁆).symm

end LieAlgebraDefs

/-! ### Section 1.2: Generalized Geometric Lie Bracket -/

section GenGeomLieAlgebraDefs

/-- Geometric bracket `G(ξ, x, y) = x * [ξ, y]_{cr} - y * [ξ, x]_{cr}` (`main.tex:87`) on an
associative ring `L` equipped with the commutator bracket `⁅a, b⁆ = a * b - b * a`. -/
@[expose] def geomBracket {L : Type*} [Ring L] (ξ x y : L) : L :=
  x * ⁅ξ, y⁆ - y * ⁅ξ, x⁆

/-- Definitional formula for `geomBracket`. -/
theorem geomBracket_def {L : Type*} [Ring L] (ξ x y : L) :
    geomBracket ξ x y = x * ⁅ξ, y⁆ - y * ⁅ξ, x⁆ :=
  rfl

/-- Evaluation formula for `geomBracket`. -/
@[simp, grind =] theorem geomBracket_apply {L : Type*} [Ring L] (ξ x y : L) :
    geomBracket ξ x y = x * (ξ * y - y * ξ) - y * (ξ * x - x * ξ) :=
  rfl

/-- Generalized geometric Lie bracket `[x, y] = [x, y]_{cr} + G(ξ, x, y)` (`main.tex:95, 116`)
on an associative ring `L`. -/
@[expose] def genGeomLieBracket {L : Type*} [Ring L] (ξ x y : L) : L :=
  ⁅x, y⁆ + geomBracket ξ x y

/-- Definitional formula for `genGeomLieBracket`. -/
theorem genGeomLieBracket_def {L : Type*} [Ring L] (ξ x y : L) :
    genGeomLieBracket ξ x y = ⁅x, y⁆ + geomBracket ξ x y :=
  rfl

/-- Generalized geometric Lie algebra axioms (**Definition 2**, `main.tex:94-114`) for a vector
space `g` over a field `F` equipped with a binary bracket operation: (i) left and right
bilinearity, (ii) alternativity `⁅x, x⁆ = 0`, (iii) the generalized Jacobi identity, and
(iv) anticommutativity. -/
@[expose] def IsGenGeomLieAlgebraDe2 (F g : Type*) [Field F] [AddCommGroup g] [Module F g]
    [Bracket g g] : Prop :=
  (∀ (a b : F) (x y z : g), ⁅a • x + b • y, z⁆ = a • ⁅x, z⁆ + b • ⁅y, z⁆) ∧
    (∀ (a b : F) (x y z : g), ⁅z, a • x + b • y⁆ = a • ⁅z, x⁆ + b • ⁅z, y⁆) ∧
    (∀ x : g, ⁅x, x⁆ = 0) ∧
    (∀ x y z : g, ⁅x, ⁅y, z⁆⁆ + ⁅z, ⁅x, y⁆⁆ + ⁅y, ⁅z, x⁆⁆ = 0) ∧
    (∀ x y : g, ⁅x, y⁆ = -⁅y, x⁆)

/-- Unfolding characterization of `IsGenGeomLieAlgebraDe2`. -/
@[simp, grind =] theorem isGenGeomLieAlgebraDe2_iff (F g : Type*) [Field F] [AddCommGroup g]
    [Module F g] [Bracket g g] :
    IsGenGeomLieAlgebraDe2 F g ↔
      (∀ (a b : F) (x y z : g), ⁅a • x + b • y, z⁆ = a • ⁅x, z⁆ + b • ⁅y, z⁆) ∧
        (∀ (a b : F) (x y z : g), ⁅z, a • x + b • y⁆ = a • ⁅z, x⁆ + b • ⁅z, y⁆) ∧
        (∀ x : g, ⁅x, x⁆ = 0) ∧
        (∀ x y z : g, ⁅x, ⁅y, z⁆⁆ + ⁅z, ⁅x, y⁆⁆ + ⁅y, ⁅z, x⁆⁆ = 0) ∧
        (∀ x y : g, ⁅x, y⁆ = -⁅y, x⁆) :=
  Iff.rfl

end GenGeomLieAlgebraDefs

/-! ### Section 2: Generalized Poisson Bracket, GSPB, and Potential Vector Field -/

section PoissonWManifoldDefs

section StructuralMatrixGPB

/-- Generalized Poisson bracket `{f, g}_{GPB} = ∑ i, ∑ j, J_{ij} * X_i(f) * X_j(g)`
(`main.tex:136`) associated to derivations `X : ι → Derivation ℝ A A` and a structural tensor
`J : ι → ι → A`. -/
@[expose] def gpbFromMatrix {A ι : Type*} [CommRing A] [Algebra ℝ A] [Fintype ι]
    (X : ι → Derivation ℝ A A) (J : ι → ι → A) : A →ₗ[ℝ] A →ₗ[ℝ] A where
  toFun f :=
    { toFun := fun g ↦ ∑ i : ι, ∑ j : ι, J i j * X i f * X j g
      map_add' := fun g₁ g₂ ↦ by
        simp only [map_add, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r g ↦ by
        rw [RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Derivation.map_smul, Algebra.smul_def, Algebra.smul_def]
        ring }
  map_add' f₁ f₂ := by
    refine LinearMap.ext fun g ↦ ?_
    simp only [map_add, mul_add, add_mul, Finset.sum_add_distrib, LinearMap.coe_mk,
      AddHom.coe_mk, LinearMap.add_apply]
  map_smul' r f := by
    refine LinearMap.ext fun g ↦ ?_
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply]
    rw [RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Derivation.map_smul, Algebra.smul_def, Algebra.smul_def]
    ring

/-- Definitional formula for `gpbFromMatrix`. -/
theorem gpbFromMatrix_def {A ι : Type*} [CommRing A] [Algebra ℝ A] [Fintype ι]
    (X : ι → Derivation ℝ A A) (J : ι → ι → A) (f g : A) :
    gpbFromMatrix X J f g = ∑ i : ι, ∑ j : ι, J i j * X i f * X j g :=
  rfl

/-- Evaluation formula for `gpbFromMatrix`. -/
@[simp, grind =] theorem gpbFromMatrix_apply {A ι : Type*} [CommRing A] [Algebra ℝ A] [Fintype ι]
    (X : ι → Derivation ℝ A A) (J : ι → ι → A) (f g : A) :
    gpbFromMatrix X J f g = ∑ i : ι, ∑ j : ι, J i j * X i f * X j g :=
  rfl

end StructuralMatrixGPB

section AlgebraicGPWB

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- Antisymmetric geometric bracket `G(s, f, g) = f * B s g - g * B s f` (`main.tex:144`)
induced by a geometric potential function `s` on a Poisson manifold. -/
@[expose] noncomputable def xChiPairing (B : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯)
    (s : C^∞⟮I, M; ℝ⟯) :
    C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ where
  toFun f := f • (B s) - LinearMap.mulRight ℝ (B s f)
  map_add' f₁ f₂ := by
    refine LinearMap.ext fun g ↦ ?_
    simp only [map_add, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.mulRight_apply, smul_eq_mul]
    ring
  map_smul' r f := by
    refine LinearMap.ext fun g ↦ ?_
    simp only [RingHom.id_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.mulRight_apply, smul_eq_mul, map_smul]
    rw [smul_mul_assoc, mul_smul_comm, smul_sub]

/-- Definitional formula for `xChiPairing`. -/
theorem xChiPairing_def (B : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯)
    (s f g : C^∞⟮I, M; ℝ⟯) :
    xChiPairing B s f g = f * B s g - g * B s f :=
  rfl

/-- Evaluation formula for `xChiPairing`. -/
@[simp, grind =] theorem xChiPairing_apply
    (B : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯)
    (s f g : C^∞⟮I, M; ℝ⟯) :
    xChiPairing B s f g = f * B s g - g * B s f :=
  rfl

variable {B : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯}

/-- Generalized structural Poisson bracket (GSPB) `{f, g} = {f, g}_{GPB} + f * {s, g}_{GPB} -
g * {s, f}_{GPB}` (**Definition 3**, `main.tex:143, 169-171`), realized via
`LinearMap.jacobiOfBiderivationReeb`. -/
@[expose] noncomputable def gpwb (hB : B.IsPoissonBracket) (s : C^∞⟮I, M; ℝ⟯) :
    C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ :=
  LinearMap.jacobiOfBiderivationReeb B (hB.hamiltonianDerivation s)

/-- Definitional characterization of `gpwb`. -/
theorem gpwb_def (hB : B.IsPoissonBracket) (s : C^∞⟮I, M; ℝ⟯) :
    gpwb hB s = LinearMap.jacobiOfBiderivationReeb B (hB.hamiltonianDerivation s) :=
  rfl

/-- Expanded evaluation formula `gpwb hB s f g = B f g + f * B s g - g * B s f`. -/
@[simp, grind =] theorem gpwb_apply (hB : B.IsPoissonBracket) (s f g : C^∞⟮I, M; ℝ⟯) :
    gpwb hB s f g = B f g + f * B s g - g * B s f := by
  simp only [gpwb_def, LinearMap.jacobiOfBiderivationReeb_apply, hB.hamiltonianDerivation_apply]

/-- Decomposition `gpwb hB s f g = B f g + xChiPairing B s f g`. -/
theorem gpwb_eq_add_xChiPairing (hB : B.IsPoissonBracket) (s f g : C^∞⟮I, M; ℝ⟯) :
    gpwb hB s f g = B f g + xChiPairing B s f g := by
  rw [gpwb_apply, xChiPairing_apply, add_sub_assoc]

/-- S-dynamics scalar `w = {s, H}_{GPB} = {1, H}` (`main.tex:187`) of a Hamiltonian `H` on a
generalized Poisson manifold `(M, s, gpwb hB s)`. -/
@[expose] noncomputable def wDynamics (hB : B.IsPoissonBracket) (s H : C^∞⟮I, M; ℝ⟯) :
    C^∞⟮I, M; ℝ⟯ :=
  gpwb hB s 1 H

/-- Definitional formula for `wDynamics`. -/
theorem wDynamics_def (hB : B.IsPoissonBracket) (s H : C^∞⟮I, M; ℝ⟯) :
    wDynamics hB s H = gpwb hB s 1 H :=
  rfl

/-- Evaluation formula `wDynamics hB s H = B s H` (`main.tex:187`). -/
@[simp, grind =] theorem wDynamics_eq_bracket_s (hB : B.IsPoissonBracket) (s H : C^∞⟮I, M; ℝ⟯) :
    wDynamics hB s H = B s H := by
  rw [wDynamics_def, gpwb_apply, hB.apply_one_left, zero_add, one_mul, hB.apply_one_right,
    mul_zero, sub_zero]

/-- Preserved alias for `wDynamics_eq_bracket_s` (`wDynamics hB χ H = B χ H`). -/
theorem wDynamics_eq_bracket_chi (hB : B.IsPoissonBracket) (χ H : C^∞⟮I, M; ℝ⟯) :
    wDynamics hB χ H = B χ H :=
  wDynamics_eq_bracket_s hB χ H

/-- Covariant time derivative `Df/dt = {f, H}` (`main.tex:185`) on a generalized Poisson
manifold. -/
@[expose] noncomputable def covariantTimeDeriv (hB : B.IsPoissonBracket) (s H : C^∞⟮I, M; ℝ⟯) :
    Module.End ℝ C^∞⟮I, M; ℝ⟯ :=
  (gpwb hB s).flip H

/-- Definitional formula for `covariantTimeDeriv`. -/
theorem covariantTimeDeriv_def (hB : B.IsPoissonBracket) (s H : C^∞⟮I, M; ℝ⟯) :
    covariantTimeDeriv hB s H = (gpwb hB s).flip H :=
  rfl

/-- Evaluation formula `covariantTimeDeriv hB s H f = B f H + f * B s H - H * B s f`
(`main.tex:185`). -/
@[simp, grind =] theorem covariantTimeDeriv_apply (hB : B.IsPoissonBracket)
    (s H f : C^∞⟮I, M; ℝ⟯) :
    covariantTimeDeriv hB s H f = B f H + f * B s H - H * B s f := by
  rw [covariantTimeDeriv_def, LinearMap.flip_apply, gpwb_apply]

end AlgebraicGPWB

section PreservedSymplecticAndVFDefs

/-- Canonical symplectic two-form `Ω = dλ` on the cotangent bundle `TauCeti.CotangentBundle I Q`,
defined as the exterior derivative of the Liouville one-form
`TauCeti.CotangentBundle.liouvilleForm I Q`. -/
@[expose] noncomputable def canonicalCotangentSymplecticForm
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) (Q : Type*) [TopologicalSpace Q] [ChartedSpace H Q]
    [IsManifold I ∞ Q] :
    SmoothTwoForm (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (TauCeti.CotangentBundle I Q) :=
  mextDerivₗ (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 1 (TauCeti.CotangentBundle.liouvilleForm I Q)

/-- Definitional formula for `canonicalCotangentSymplecticForm`. -/
theorem canonicalCotangentSymplecticForm_def
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) (Q : Type*) [TopologicalSpace Q] [ChartedSpace H Q]
    [IsManifold I ∞ Q] :
    canonicalCotangentSymplecticForm I Q =
      mextDerivₗ (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 1 (TauCeti.CotangentBundle.liouvilleForm I Q) :=
  rfl

/-- Relationship between `canonicalCotangentSymplecticForm` and
`TauCeti.CotangentBundle.symplecticForm`. -/
@[simp, grind =] theorem canonicalCotangentSymplecticForm_eq_neg_symplecticForm
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) (Q : Type*) [TopologicalSpace Q] [ChartedSpace H Q]
    [IsManifold I ∞ Q] :
    canonicalCotangentSymplecticForm I Q =
      -TauCeti.CotangentBundle.symplecticForm I Q := by
  rw [canonicalCotangentSymplecticForm_def,
    TauCeti.CotangentBundle.symplecticForm_eq_neg_mextDerivₗ, neg_neg]

section NonSymplecticAndFHat

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {B : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯}

/-- Supplementary non-symplectic smooth vector field `X_f^M = X_f + f • X_χ` bundled as an
`ℝ`-linear map in `f`. -/
@[expose] noncomputable def nonSymplecticVectorField (hB : B.IsPoissonBracket)
    (χ : C^∞⟮I, M; ℝ⟯) :
    C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ where
  toFun f := hB.hamiltonianVectorField f + f • hB.hamiltonianVectorField χ
  map_add' f₁ f₂ := by
    rw [map_add, add_smul]
    abel
  map_smul' r f := by
    rw [map_smul, smul_add, smul_assoc]
    rfl

/-- Definitional formula for `nonSymplecticVectorField`. -/
theorem nonSymplecticVectorField_def (hB : B.IsPoissonBracket) (χ f : C^∞⟮I, M; ℝ⟯) :
    nonSymplecticVectorField hB χ f =
      hB.hamiltonianVectorField f + f • hB.hamiltonianVectorField χ :=
  rfl

/-- Evaluation formula for `nonSymplecticVectorField` as a smooth vector field. -/
@[simp, grind =] theorem nonSymplecticVectorField_apply (hB : B.IsPoissonBracket)
    (χ f : C^∞⟮I, M; ℝ⟯) :
    nonSymplecticVectorField hB χ f =
      hB.hamiltonianVectorField f + f • hB.hamiltonianVectorField χ :=
  rfl

/-- Pointwise tangent vector value of `nonSymplecticVectorField hB χ f` at `x : M`. -/
theorem nonSymplecticVectorField_apply_apply (hB : B.IsPoissonBracket)
    (χ f : C^∞⟮I, M; ℝ⟯) (x : M) :
    nonSymplecticVectorField hB χ f x =
      hB.hamiltonianVectorField f x + f x • hB.hamiltonianVectorField χ x := by
  rw [nonSymplecticVectorField_apply, ContMDiffSection.coe_add, Pi.add_apply,
    ContMDiffSection.smul_apply]

end NonSymplecticAndFHat

section BracketOps

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- Supplementary differential operator `fHatOperator B χ H w = w • B χ + B w + (B χ).comp (B H)`
appearing in commutator expansions. -/
@[expose] noncomputable def fHatOperator
    (B : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯)
    (χ H w : C^∞⟮I, M; ℝ⟯) : Module.End ℝ C^∞⟮I, M; ℝ⟯ :=
  w • (B χ) + B w + (B χ).comp (B H)

/-- Definitional formula for `fHatOperator`. -/
theorem fHatOperator_def (B : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯)
    (χ H w : C^∞⟮I, M; ℝ⟯) :
    fHatOperator B χ H w = w • (B χ) + B w + (B χ).comp (B H) :=
  rfl

/-- Evaluation formula `fHatOperator B χ H w u = w * B χ u + B w u + B χ (B H u)`. -/
@[simp, grind =] theorem fHatOperator_apply
    (B : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯)
    (χ H w u : C^∞⟮I, M; ℝ⟯) :
    fHatOperator B χ H w u = w * B χ u + B w u + B χ (B H u) :=
  rfl

/-- Antisymmetric pairing `f * fHatOperator g - g * fHatOperator f`. -/
@[expose] noncomputable def fHatPairing
    (B : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯)
    (χ H w f g : C^∞⟮I, M; ℝ⟯) : C^∞⟮I, M; ℝ⟯ :=
  f * fHatOperator B χ H w g - g * fHatOperator B χ H w f

/-- Definitional formula for `fHatPairing`. -/
theorem fHatPairing_def (B : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯)
    (χ H w f g : C^∞⟮I, M; ℝ⟯) :
    fHatPairing B χ H w f g = f * fHatOperator B χ H w g - g * fHatOperator B χ H w f :=
  rfl

/-- Evaluation formula for `fHatPairing`. -/
theorem fHatPairing_apply (B : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯)
    (χ H w f g : C^∞⟮I, M; ℝ⟯) :
    fHatPairing B χ H w f g = f * fHatOperator B χ H w g - g * fHatOperator B χ H w f :=
  rfl

end BracketOps

end PreservedSymplecticAndVFDefs

section PotentialVectorFieldDefs

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {B : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯}

/-- Geometric potential vector field `X_s` (**Definition 4**, `main.tex:175-177`) satisfying
`X_s(f) = {f, s}_{GPB}`. Since `TauCeti`'s `hamiltonianVectorField` acts by `{s, f}_{GPB}`, we
set `X_s = -hB.hamiltonianVectorField s`. -/
@[expose] noncomputable def potentialVectorField (hB : B.IsPoissonBracket) (s : C^∞⟮I, M; ℝ⟯) :
    Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
  -hB.hamiltonianVectorField s

/-- Definitional formula for `potentialVectorField`. -/
theorem potentialVectorField_def (hB : B.IsPoissonBracket) (s : C^∞⟮I, M; ℝ⟯) :
    potentialVectorField hB s = -hB.hamiltonianVectorField s :=
  rfl

/-- Structural operator `S_hat = -X_s` (**Definition 4**, `main.tex:176-177`) acting on smooth
functions by `S_hat f = {s, f}_{GPB}`. -/
@[expose] noncomputable def structuralOp (hB : B.IsPoissonBracket) (s : C^∞⟮I, M; ℝ⟯) :
    Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
  hB.hamiltonianVectorField s

/-- Definitional formula for `structuralOp`. -/
theorem structuralOp_def (hB : B.IsPoissonBracket) (s : C^∞⟮I, M; ℝ⟯) :
    structuralOp hB s = hB.hamiltonianVectorField s :=
  rfl

/-- Relationship `potentialVectorField hB s = -structuralOp hB s` (`main.tex:176`). -/
theorem potentialVectorField_eq_neg_structuralOp (hB : B.IsPoissonBracket) (s : C^∞⟮I, M; ℝ⟯) :
    potentialVectorField hB s = -structuralOp hB s :=
  rfl

/-- Thorough generalized Hamiltonian system (TGHS) time derivation
`df/dt = {f, H}_{GPB} - H * {s, f}_{GPB}` (`main.tex:186`) along the smooth vector field
`-X_H + H • X_s = -(X_H + H • X_s)` (accounting for `TauCeti`'s sign
`vectorFieldDerivation (hamiltonianVectorField f) g = B f g`). -/
@[expose] noncomputable def nghsTimeDeriv (hB : B.IsPoissonBracket) (s H : C^∞⟮I, M; ℝ⟯) :
    Derivation ℝ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯ :=
  TauCeti.vectorFieldDerivation (-(hB.hamiltonianVectorField H + H • hB.hamiltonianVectorField s))

/-- Definitional formula for `nghsTimeDeriv`. -/
theorem nghsTimeDeriv_def (hB : B.IsPoissonBracket) (s H : C^∞⟮I, M; ℝ⟯) :
    nghsTimeDeriv hB s H =
      TauCeti.vectorFieldDerivation
        (-(hB.hamiltonianVectorField H + H • hB.hamiltonianVectorField s)) :=
  rfl

/-- Evaluation formula `nghsTimeDeriv hB s H f = B f H - H * B s f` (`main.tex:186`). -/
@[simp, grind =] theorem nghsTimeDeriv_apply (hB : B.IsPoissonBracket) (s H f : C^∞⟮I, M; ℝ⟯) :
    nghsTimeDeriv hB s H f = B f H - H * B s f := by
  ext x
  rw [nghsTimeDeriv_def, ContMDiffSection.vectorFieldDerivation_apply_apply,
    ContMDiffSection.coe_neg, Pi.neg_apply, ContMDiffSection.coe_add, Pi.add_apply,
    ContMDiffSection.smul_apply, map_neg, map_add, map_smul,
    hB.mvfderiv_hamiltonianVectorField, hB.mvfderiv_hamiltonianVectorField, smul_eq_mul,
    hB.skew f H]
  simp only [ContMDiffMap.coe_sub, ContMDiffMap.coe_neg, ContMDiffMap.coe_mul, Pi.sub_apply,
    Pi.neg_apply, Pi.mul_apply]
  ring

end PotentialVectorFieldDefs

end PoissonWManifoldDefs

/-! ### Section 3: Covariant Time Operators, Structural Derivatives, and Curvature -/

section CovariantAndGaugeOperators

section AlgebraTimeAndGauge

variable {A : Type*} [CommRing A] [Algebra ℝ A]

/-- Covariant time operator `D_t = d/dt + M_w` (**Eq. (3.1)**, `main.tex:188, 200-202`) on a
commutative `ℝ`-algebra `A` equipped with a time-evolution derivation `dt` and S-dynamics
scalar `w`. -/
@[expose] def covariantTimeOp (dt : Derivation ℝ A A) (w : A) : Module.End ℝ A :=
  dt.toLinearMap + LinearMap.mulLeft ℝ w

/-- Definitional formula for `covariantTimeOp`. -/
theorem covariantTimeOp_def (dt : Derivation ℝ A A) (w : A) :
    covariantTimeOp dt w = dt.toLinearMap + LinearMap.mulLeft ℝ w :=
  rfl

/-- Evaluation formula `covariantTimeOp dt w f = dt f + w * f` (**Eq. (3.1)**, `main.tex:200`). -/
@[simp, grind =] theorem covariantTimeOp_apply (dt : Derivation ℝ A A) (w f : A) :
    covariantTimeOp dt w f = dt f + w * f :=
  rfl

/-- Second-order covariant time scalar `β = w^2 + dw/dt` (`main.tex:262`). -/
@[expose] def secondOrderBeta (dt : Derivation ℝ A A) (w : A) : A :=
  w ^ 2 + dt w

/-- Definitional formula for `secondOrderBeta`. -/
theorem secondOrderBeta_def (dt : Derivation ℝ A A) (w : A) :
    secondOrderBeta dt w = w ^ 2 + dt w :=
  rfl

/-- Evaluation formula `secondOrderBeta dt w = w^2 + dt w`. -/
@[simp, grind =] theorem secondOrderBeta_apply (dt : Derivation ℝ A A) (w : A) :
    secondOrderBeta dt w = w ^ 2 + dt w :=
  rfl

/-- Second-order first-derivative operator `alpha_hat = 2 w d/dt + dw/dt` (`main.tex:262`). -/
@[expose] def alphaHatOp (dt : Derivation ℝ A A) (w : A) : Module.End ℝ A :=
  (2 * w) • dt.toLinearMap + LinearMap.mulLeft ℝ (dt w)

/-- Definitional formula for `alphaHatOp`. -/
theorem alphaHatOp_def (dt : Derivation ℝ A A) (w : A) :
    alphaHatOp dt w = (2 * w) • dt.toLinearMap + LinearMap.mulLeft ℝ (dt w) :=
  rfl

/-- Evaluation formula `alphaHatOp dt w f = 2 * w * dt f + dt w * f` (`main.tex:262`). -/
@[simp, grind =] theorem alphaHatOp_apply (dt : Derivation ℝ A A) (w f : A) :
    alphaHatOp dt w f = 2 * w * dt f + dt w * f := by
  simp only [alphaHatOp_def, LinearMap.add_apply, LinearMap.smul_apply, Derivation.coeFn_coe,
    LinearMap.mulLeft_apply, smul_eq_mul, mul_assoc]

variable {ι : Type*}

/-- Structural derivative `A_i = X_i s` (`main.tex:148`) of a geometric potential function `s`
along a derivation `X_i`. -/
@[expose] def structuralDeriv (X : ι → Derivation ℝ A A) (s : A) (i : ι) : A :=
  X i s

/-- Definitional formula for `structuralDeriv`. -/
theorem structuralDeriv_def (X : ι → Derivation ℝ A A) (s : A) (i : ι) :
    structuralDeriv X s i = X i s :=
  rfl

/-- Evaluation formula for `structuralDeriv`. -/
@[simp, grind =] theorem structuralDeriv_apply (X : ι → Derivation ℝ A A) (s : A) (i : ι) :
    structuralDeriv X s i = X i s :=
  rfl

/-- Generalized gradient / gauge-covariant differential operator `D_i = X_i + M_{A_i}`
(`main.tex:148`) acting on `A`. -/
@[expose] def covariantDerivOp (X : ι → Derivation ℝ A A) (s : A) (i : ι) : Module.End ℝ A :=
  (X i).toLinearMap + LinearMap.mulLeft ℝ (structuralDeriv X s i)

/-- Definitional formula for `covariantDerivOp`. -/
theorem covariantDerivOp_def (X : ι → Derivation ℝ A A) (s : A) (i : ι) :
    covariantDerivOp X s i = (X i).toLinearMap + LinearMap.mulLeft ℝ (structuralDeriv X s i) :=
  rfl

/-- Evaluation formula `covariantDerivOp X s i f = X i f + X i s * f` (`main.tex:148`). -/
@[simp, grind =] theorem covariantDerivOp_apply (X : ι → Derivation ℝ A A) (s : A) (i : ι)
    (f : A) :
    covariantDerivOp X s i f = X i f + X i s * f :=
  rfl

/-- `covariantDerivOp X s i` belongs to `TauCeti.firstOrderOperators ℝ A`. -/
theorem covariantDerivOp_mem_firstOrderOperators (X : ι → Derivation ℝ A A) (s : A) (i : ι) :
    covariantDerivOp X s i ∈ TauCeti.firstOrderOperators ℝ A :=
  (X i).add_mulLeft_mem_firstOrderOperators (structuralDeriv X s i)

/-- Structural operator coefficient `b_j = ∑ i, J_{ij} A_i` (`main.tex:178`) associated to a
structural matrix `J` and potential `s`. -/
@[expose] def structuralCoeffB [Fintype ι] (J : ι → ι → A) (X : ι → Derivation ℝ A A)
    (s : A) (j : ι) : A :=
  ∑ i : ι, J i j * structuralDeriv X s i

/-- Definitional formula for `structuralCoeffB`. -/
theorem structuralCoeffB_def [Fintype ι] (J : ι → ι → A) (X : ι → Derivation ℝ A A)
    (s : A) (j : ι) :
    structuralCoeffB J X s j = ∑ i : ι, J i j * structuralDeriv X s i :=
  rfl

/-- Potential vector field coefficient `c_j = ∑ i, J_{ji} A_i` (`main.tex:178`) associated to a
structural matrix `J` and potential `s`. -/
@[expose] def structuralCoeffC [Fintype ι] (J : ι → ι → A) (X : ι → Derivation ℝ A A)
    (s : A) (j : ι) : A :=
  ∑ i : ι, J j i * structuralDeriv X s i

/-- Definitional formula for `structuralCoeffC`. -/
theorem structuralCoeffC_def [Fintype ι] (J : ι → ι → A) (X : ι → Derivation ℝ A A)
    (s : A) (j : ι) :
    structuralCoeffC J X s j = ∑ i : ι, J j i * structuralDeriv X s i :=
  rfl

/-- Geometric potential curvature matrix `B_{kl} = D_l A_k = X_l A_k + A_k A_l`
(`main.tex:255`). -/
@[expose] def curvatureMatrix (X : ι → Derivation ℝ A A) (s : A) (k l : ι) : A :=
  covariantDerivOp X s l (structuralDeriv X s k)

/-- Definitional formula for `curvatureMatrix`. -/
theorem curvatureMatrix_def (X : ι → Derivation ℝ A A) (s : A) (k l : ι) :
    curvatureMatrix X s k l = covariantDerivOp X s l (structuralDeriv X s k) :=
  rfl

/-- Generalized covariant force component `F_k = -D_k V` (**Eq. (3.2)**, `main.tex:218-220`)
derived from a scalar potential `V`. -/
@[expose] def generalizedForce (X : ι → Derivation ℝ A A) (s V : A) (k : ι) : A :=
  -covariantDerivOp X s k V

/-- Definitional formula for `generalizedForce`. -/
theorem generalizedForce_def (X : ι → Derivation ℝ A A) (s V : A) (k : ι) :
    generalizedForce X s V k = -covariantDerivOp X s k V :=
  rfl

/-- Evaluation formula `generalizedForce X s V k = -covariantDerivOp X s k V`. -/
theorem generalizedForce_apply (X : ι → Derivation ℝ A A) (s V : A) (k : ι) :
    generalizedForce X s V k = -covariantDerivOp X s k V :=
  rfl

/-- Curvature operator `F_{ij} = [D_i, D_j]` of the gauge-covariant operators `D_i`. -/
@[expose] def curvatureOp (X : ι → Derivation ℝ A A) (χ : A) (i j : ι) : Module.End ℝ A :=
  ⁅covariantDerivOp X χ i, covariantDerivOp X χ j⁆

/-- Definitional formula for `curvatureOp`. -/
theorem curvatureOp_def (X : ι → Derivation ℝ A A) (χ : A) (i j : ι) :
    curvatureOp X χ i j = ⁅covariantDerivOp X χ i, covariantDerivOp X χ j⁆ :=
  rfl

/-- Evaluation formula `curvatureOp X χ i j f = D_i (D_j f) - D_j (D_i f)`. -/
theorem curvatureOp_apply (X : ι → Derivation ℝ A A) (χ : A) (i j : ι) (f : A) :
    curvatureOp X χ i j f =
      covariantDerivOp X χ i (covariantDerivOp X χ j f) -
        covariantDerivOp X χ j (covariantDerivOp X χ i f) :=
  rfl

/-- Qsu operator `q_i = ∑ j, v^j • F_{ij}`. -/
@[expose] def qsuOp [Fintype ι] (X : ι → Derivation ℝ A A) (χ : A) (v : ι → A) (i : ι) :
    Module.End ℝ A :=
  ∑ j : ι, v j • curvatureOp X χ i j

/-- Definitional formula for `qsuOp`. -/
theorem qsuOp_def [Fintype ι] (X : ι → Derivation ℝ A A) (χ : A) (v : ι → A) (i : ι) :
    qsuOp X χ v i = ∑ j : ι, v j • curvatureOp X χ i j :=
  rfl

/-- Evaluation formula for `qsuOp`. -/
theorem qsuOp_apply [Fintype ι] (X : ι → Derivation ℝ A A) (χ : A) (v : ι → A)
    (i : ι) (f : A) :
    qsuOp X χ v i f = ∑ j : ι, v j * curvatureOp X χ i j f := by
  simp only [qsuOp_def, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]

/-- Scalar Qsu force quantity `t_k = q_k H`. -/
@[expose] def qsuForceScalar [Fintype ι] (X : ι → Derivation ℝ A A) (χ : A) (v : ι → A) (H : A)
    (k : ι) : A :=
  qsuOp X χ v k H

/-- Definitional formula for `qsuForceScalar`. -/
theorem qsuForceScalar_def [Fintype ι] (X : ι → Derivation ℝ A A) (χ : A) (v : ι → A) (H : A)
    (k : ι) :
    qsuForceScalar X χ v H k = qsuOp X χ v k H :=
  rfl

/-- Evaluation formula for `qsuForceScalar`. -/
theorem qsuForceScalar_apply [Fintype ι] (X : ι → Derivation ℝ A A) (χ : A)
    (v : ι → A) (H : A) (k : ι) :
    qsuForceScalar X χ v H k = qsuOp X χ v k H :=
  rfl

/-- Covariant curl of the generalized force `D_j F_k - D_k F_j`. -/
@[expose] def reciprocalCurlForce (X : ι → Derivation ℝ A A) (χ H : A) (k j : ι) : A :=
  covariantDerivOp X χ j (generalizedForce X χ H k) -
    covariantDerivOp X χ k (generalizedForce X χ H j)

/-- Definitional formula for `reciprocalCurlForce`. -/
theorem reciprocalCurlForce_def (X : ι → Derivation ℝ A A) (χ H : A) (k j : ι) :
    reciprocalCurlForce X χ H k j =
      covariantDerivOp X χ j (generalizedForce X χ H k) -
        covariantDerivOp X χ k (generalizedForce X χ H j) :=
  rfl

/-- Evaluation formula for `reciprocalCurlForce`. -/
theorem reciprocalCurlForce_apply (X : ι → Derivation ℝ A A) (χ H : A)
    (k j : ι) :
    reciprocalCurlForce X χ H k j =
      covariantDerivOp X χ j (generalizedForce X χ H k) -
        covariantDerivOp X χ k (generalizedForce X χ H j) :=
  rfl

/-- Structure-constant contraction with generalized force `∑ i, c_{kj}^i F_i`. -/
@[expose] def reciprocalStructureForce [Fintype ι] (X : ι → Derivation ℝ A A) (χ : A)
    (c : ι → ι → ι → A) (H : A) (k j : ι) : A :=
  ∑ i : ι, c k j i * generalizedForce X χ H i

/-- Definitional formula for `reciprocalStructureForce`. -/
theorem reciprocalStructureForce_def [Fintype ι] (X : ι → Derivation ℝ A A) (χ : A)
    (c : ι → ι → ι → A) (H : A) (k j : ι) :
    reciprocalStructureForce X χ c H k j = ∑ i : ι, c k j i * generalizedForce X χ H i :=
  rfl

/-- Evaluation formula for `reciprocalStructureForce`. -/
theorem reciprocalStructureForce_apply [Fintype ι] (X : ι → Derivation ℝ A A)
    (χ : A) (c : ι → ι → ι → A) (H : A) (k j : ι) :
    reciprocalStructureForce X χ c H k j = ∑ i : ι, c k j i * generalizedForce X χ H i :=
  rfl

/-- Anticommutator differential operator `∂_{kj} = D_k ∘ M_{F_j} + M_{F_j} ∘ D_k`. -/
@[expose] def anticommutatorForceOp (X : ι → Derivation ℝ A A) (χ H : A) (k j : ι) :
    Module.End ℝ A :=
  covariantDerivOp X χ k * LinearMap.mulLeft ℝ (generalizedForce X χ H j) +
    LinearMap.mulLeft ℝ (generalizedForce X χ H j) * covariantDerivOp X χ k

/-- Definitional formula for `anticommutatorForceOp`. -/
theorem anticommutatorForceOp_def (X : ι → Derivation ℝ A A) (χ H : A) (k j : ι) :
    anticommutatorForceOp X χ H k j =
      covariantDerivOp X χ k * LinearMap.mulLeft ℝ (generalizedForce X χ H j) +
        LinearMap.mulLeft ℝ (generalizedForce X χ H j) * covariantDerivOp X χ k :=
  rfl

/-- Evaluation formula for `anticommutatorForceOp`. -/
theorem anticommutatorForceOp_apply (X : ι → Derivation ℝ A A) (χ H : A)
    (k j : ι) (g : A) :
    anticommutatorForceOp X χ H k j g =
      covariantDerivOp X χ k (generalizedForce X χ H j * g) +
        generalizedForce X χ H j * covariantDerivOp X χ k g :=
  rfl

/-- Angular-momentum-type differential operator `L_{kj} = p_k X_j - p_j X_k`. -/
@[expose] def angularMomentumDerivOp (X : ι → Derivation ℝ A A) (p : ι → A) (k j : ι) :
    Derivation ℝ A A :=
  p k • X j - p j • X k

/-- Definitional formula for `angularMomentumDerivOp`. -/
theorem angularMomentumDerivOp_def (X : ι → Derivation ℝ A A) (p : ι → A) (k j : ι) :
    angularMomentumDerivOp X p k j = p k • X j - p j • X k :=
  rfl

/-- Evaluation formula `angularMomentumDerivOp X p k j g = p k * X j g - p j * X k g`. -/
@[simp, grind =] theorem angularMomentumDerivOp_apply (X : ι → Derivation ℝ A A) (p : ι → A)
    (k j : ι) (g : A) :
    angularMomentumDerivOp X p k j g = p k * X j g - p j * X k g :=
  rfl

/-- Reciprocal tensor `f_{kj} = D_j (D_t p_k) - D_k (D_t p_j)` built from the covariant
derivatives of the momentum evolution `D_t p_k`. -/
@[expose] def reciprocalTensor (dt : Derivation ℝ A A) (w : A) (p : ι → A)
    (X : ι → Derivation ℝ A A) (χ : A) (k j : ι) : A :=
  covariantDerivOp X χ j (covariantTimeOp dt w (p k)) -
    covariantDerivOp X χ k (covariantTimeOp dt w (p j))

/-- Definitional formula for `reciprocalTensor`. -/
theorem reciprocalTensor_def (dt : Derivation ℝ A A) (w : A) (p : ι → A)
    (X : ι → Derivation ℝ A A) (χ : A) (k j : ι) :
    reciprocalTensor dt w p X χ k j =
      covariantDerivOp X χ j (covariantTimeOp dt w (p k)) -
        covariantDerivOp X χ k (covariantTimeOp dt w (p j)) :=
  rfl

/-- Evaluation formula for `reciprocalTensor`. -/
theorem reciprocalTensor_apply (dt : Derivation ℝ A A) (w : A) (p : ι → A)
    (X : ι → Derivation ℝ A A) (χ : A) (k j : ι) :
    reciprocalTensor dt w p X χ k j =
      covariantDerivOp X χ j (covariantTimeOp dt w (p k)) -
        covariantDerivOp X χ k (covariantTimeOp dt w (p j)) :=
  rfl

end AlgebraTimeAndGauge

section QsuCoeffSection

variable {A ι : Type*} [CommRing A] [Fintype ι]

/-- Qsu tensor coefficient `w_i^k = ∑ j, v^j * c_{ij}^k`. -/
@[expose] def qsuCoeff (v : ι → A) (c : ι → ι → ι → A) (i k : ι) : A :=
  ∑ j : ι, v j * c i j k

/-- Definitional formula for `qsuCoeff`. -/
theorem qsuCoeff_def (v : ι → A) (c : ι → ι → ι → A) (i k : ι) :
    qsuCoeff v c i k = ∑ j : ι, v j * c i j k :=
  rfl

/-- Evaluation formula for `qsuCoeff`. -/
@[simp, grind =] theorem qsuCoeff_apply (v : ι → A) (c : ι → ι → ι → A) (i k : ι) :
    qsuCoeff v c i k = ∑ j : ι, v j * c i j k :=
  rfl

end QsuCoeffSection

end CovariantAndGaugeOperators

end Papers.arxiv_1711_04629

end
