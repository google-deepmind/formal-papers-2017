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
APIs for the formalization of Gen Wang's paper *"On non-Abelian Lie Bracket of Generalized
Covariant Hamilton Systems"* (`arXiv:1711.04629v4`), built on Mathlib, TauCeti, and PaperLib
carriers:

1. **Lie algebra axioms and structure constants**: `IsLieAlgebraDe1`, `structureConstants`.
2. **Canonical cotangent symplectic form**: `canonicalCotangentSymplecticForm` on
   `TauCeti.CotangentBundle`.
3. **Non-symplectic vector fields and generalized Poisson-W bracket (GPWB)**:
   `nonSymplecticVectorField`, `xChiPairing`, `gpwb`, `wDynamics`, `nghsTimeDeriv`,
   `covariantTimeOp`, `secondOrderBeta`, `covariantTimeDeriv`, `fHatOperator`, `fHatPairing`.
4. **Non-Abelian gauge-covariant operators**: `structuralDeriv`, `covariantDerivOp`,
   `curvatureOp`, `qsuCoeff`, `qsuOp`, `generalizedForce`, `qsuForceScalar`,
   `reciprocalCurlForce`, `reciprocalStructureForce`, `anticommutatorForceOp`,
   `angularMomentumDerivOp`, `reciprocalTensor`.

## Source correspondence

- `main.tex` (`arXiv:1711.04629v4`):
  - Section 1.1: `\label{de1}` (`IsLieAlgebraDe1`), `\label{le1}` (`structureConstants`).
  - Section 1.2: `\eqref{e2}` (`canonicalCotangentSymplecticForm`), `\eqref{eq1}`, `\eqref{e1}`
    (`wDynamics`, `nghsTimeDeriv`, `covariantTimeOp`,
    `secondOrderBeta`, `covariantTimeDeriv`, `generalizedForce`).
  - Section 1.3: `\label{d6}`, `\label{t4}`
    (`nonSymplecticVectorField`, `xChiPairing`, `gpwb`, `fHatOperator`, `fHatPairing`).
  - Section 2: Claim 1, Corollary 3, Theorem 6 (`main.tex` line 266,
    reciprocal force equations), Theorem 7, Corollary 4, Theorem 8, and Theorem 9 (`main.tex`
    line 351, reciprocal tensor) (`structuralDeriv`,
    `covariantDerivOp`, `curvatureOp`, `qsuCoeff`, `qsuOp`, `qsuForceScalar`,
    `reciprocalCurlForce`, `reciprocalStructureForce`, `anticommutatorForceOp`,
    `angularMomentumDerivOp`, `reciprocalTensor`).

## Formalization notes

None in definitions — statement discrepancies in derived propositions are documented in
`Papers/arxiv_1711_04629/README.md` (`## Formalization Notes`).
-/

@[expose] public section

open Bundle Manifold TauCeti
open scoped ContDiff Manifold

namespace Papers.arxiv_1711_04629

attribute [local instance] LieRing.ofAssociativeRing

/-! ### Section 1.1: Lie Algebra Axioms and Structure Constants -/

section LieAlgebraDefs

/-- Lie algebra axioms for a vector space `g` over a field `F` equipped with a binary bracket
operation: left bilinearity, the cyclic Jacobi identity, and anticommutativity. -/
def IsLieAlgebraDe1 (F g : Type*) [Field F] [AddCommGroup g] [Module F g] [Bracket g g] : Prop :=
  (∀ (a b : F) (x y z : g), ⁅a • x + b • y, z⁆ = a • ⁅x, z⁆ + b • ⁅y, z⁆) ∧
    (∀ x y z : g, ⁅x, ⁅y, z⁆⁆ + ⁅z, ⁅x, y⁆⁆ + ⁅y, ⁅z, x⁆⁆ = 0) ∧
    (∀ x y : g, ⁅x, y⁆ = -⁅y, x⁆)

/-- Unfolding characterization of `IsLieAlgebraDe1`. -/
@[simp, grind =] theorem isLieAlgebraDe1_iff (F g : Type*) [Field F] [AddCommGroup g] [Module F g]
    [Bracket g g] :
    IsLieAlgebraDe1 F g ↔
      (∀ (a b : F) (x y z : g), ⁅a • x + b • y, z⁆ = a • ⁅x, z⁆ + b • ⁅y, z⁆) ∧
        (∀ x y z : g, ⁅x, ⁅y, z⁆⁆ + ⁅z, ⁅x, y⁆⁆ + ⁅y, ⁅z, x⁆⁆ = 0) ∧
        (∀ x y : g, ⁅x, y⁆ = -⁅y, x⁆) :=
  Iff.rfl

/-- Structure constants `c_{ij}^k` of a Lie algebra `G` over a commutative ring `R` with respect
to a basis `b`, defined by `[b i, b j] = ∑ k, structureConstants b i j k • b k`. -/
noncomputable def structureConstants {R G ι : Type*} [CommRing R] [LieRing G] [LieAlgebra R G]
    (b : Module.Basis ι R G) (i j k : ι) : R :=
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

/-! ### Section 1.2: Canonical Symplectic Form on the Cotangent Bundle -/

section CotangentSymplectic

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (Q : Type*) [TopologicalSpace Q] [ChartedSpace H Q]
  [IsManifold I ∞ Q]

/-- Canonical symplectic two-form `Ω = dλ = ∑ dp_i ∧ dq^i` on the cotangent bundle
`TauCeti.CotangentBundle I Q`, defined as the exterior derivative of the tautological Liouville
one-form `TauCeti.CotangentBundle.liouvilleForm I Q`. -/
noncomputable def canonicalCotangentSymplecticForm :
    SmoothTwoForm (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (TauCeti.CotangentBundle I Q) :=
  mextDerivₗ (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 1 (TauCeti.CotangentBundle.liouvilleForm I Q)

/-- Definitional formula for `canonicalCotangentSymplecticForm`. -/
theorem canonicalCotangentSymplecticForm_def :
    canonicalCotangentSymplecticForm I Q =
      mextDerivₗ (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 1 (TauCeti.CotangentBundle.liouvilleForm I Q) :=
  rfl

/-- Relationship between `canonicalCotangentSymplecticForm` and
`TauCeti.CotangentBundle.symplecticForm`. -/
@[simp, grind =] theorem canonicalCotangentSymplecticForm_eq_neg_symplecticForm :
    canonicalCotangentSymplecticForm I Q =
      -TauCeti.CotangentBundle.symplecticForm I Q := by
  rw [canonicalCotangentSymplecticForm_def,
    TauCeti.CotangentBundle.symplecticForm_eq_neg_mextDerivₗ, neg_neg]

end CotangentSymplectic

/-! ### Section 1.3: Non-Symplectic Vector Fields and Generalized Poisson-W Bracket -/

section PoissonWManifoldDefs

section NonSymplecticVF

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {B : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯}

/-- Non-symplectic smooth vector field `X_f^M = X_f + f • X_χ` on a Poisson-W manifold `(M, B, χ)`,
bundled as an `ℝ`-linear map in `f`. -/
noncomputable def nonSymplecticVectorField (hB : B.IsPoissonBracket) (χ : C^∞⟮I, M; ℝ⟯) :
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

/-- Non-Hamiltonian time derivation `df/dt = X_H^M(f)` along the non-symplectic vector field
`X_H^M = X_H + H • X_χ`. -/
noncomputable def nghsTimeDeriv (hB : B.IsPoissonBracket) (χ H : C^∞⟮I, M; ℝ⟯) :
    Derivation ℝ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯ :=
  TauCeti.vectorFieldDerivation (nonSymplecticVectorField hB χ H)

/-- Definitional formula for `nghsTimeDeriv`. -/
theorem nghsTimeDeriv_def (hB : B.IsPoissonBracket) (χ H : C^∞⟮I, M; ℝ⟯) :
    nghsTimeDeriv hB χ H = TauCeti.vectorFieldDerivation (nonSymplecticVectorField hB χ H) :=
  rfl

/-- Evaluation formula `nghsTimeDeriv hB χ H f = B H f + H * B χ f`. -/
@[simp, grind =] theorem nghsTimeDeriv_apply (hB : B.IsPoissonBracket) (χ H f : C^∞⟮I, M; ℝ⟯) :
    nghsTimeDeriv hB χ H f = B H f + H * B χ f := by
  ext x
  rw [nghsTimeDeriv_def, ContMDiffSection.vectorFieldDerivation_apply_apply,
    nonSymplecticVectorField_apply_apply, map_add, map_smul, hB.mvfderiv_hamiltonianVectorField,
    hB.mvfderiv_hamiltonianVectorField, smul_eq_mul]
  rfl

end NonSymplecticVF

section AlgebraicGPWB

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- Antisymmetric pairing `X_χ(f, g) = f * B χ g - g * B χ f` induced by a structural function
`χ` on a Poisson manifold. -/
noncomputable def xChiPairing (B : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯)
    (χ : C^∞⟮I, M; ℝ⟯) :
    C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ where
  toFun f := f • (B χ) - LinearMap.mulRight ℝ (B χ f)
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
    (χ f g : C^∞⟮I, M; ℝ⟯) :
    xChiPairing B χ f g = f * B χ g - g * B χ f :=
  rfl

/-- Evaluation formula for `xChiPairing`. -/
@[simp, grind =] theorem xChiPairing_apply
    (B : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯)
    (χ f g : C^∞⟮I, M; ℝ⟯) :
    xChiPairing B χ f g = f * B χ g - g * B χ f :=
  rfl

variable {B : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯}

/-- Generalized Poisson-W bracket (GPWB) `{f, g} = B f g + f * B χ g - g * B χ f` associated to a
Poisson bracket `B` and structural function `χ`, realized via
`LinearMap.jacobiOfBiderivationReeb`. -/
noncomputable def gpwb (hB : B.IsPoissonBracket) (χ : C^∞⟮I, M; ℝ⟯) :
    C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ :=
  LinearMap.jacobiOfBiderivationReeb B (hB.hamiltonianDerivation χ)

/-- Definitional characterization of `gpwb`. -/
theorem gpwb_def (hB : B.IsPoissonBracket) (χ : C^∞⟮I, M; ℝ⟯) :
    gpwb hB χ = LinearMap.jacobiOfBiderivationReeb B (hB.hamiltonianDerivation χ) :=
  rfl

/-- Expanded evaluation formula `gpwb hB χ f g = B f g + f * B χ g - g * B χ f`. -/
@[simp, grind =] theorem gpwb_apply (hB : B.IsPoissonBracket) (χ f g : C^∞⟮I, M; ℝ⟯) :
    gpwb hB χ f g = B f g + f * B χ g - g * B χ f := by
  simp only [gpwb_def, LinearMap.jacobiOfBiderivationReeb_apply, hB.hamiltonianDerivation_apply]

/-- Decomposition `gpwb hB χ f g = B f g + xChiPairing B χ f g`. -/
theorem gpwb_eq_add_xChiPairing (hB : B.IsPoissonBracket) (χ f g : C^∞⟮I, M; ℝ⟯) :
    gpwb hB χ f g = B f g + xChiPairing B χ f g := by
  rw [gpwb_apply, xChiPairing_apply, add_sub_assoc]

/-- W-dynamics scalar `w = {H, 1} = B H χ` of a Hamiltonian `H` on a Poisson-W manifold. -/
noncomputable def wDynamics (hB : B.IsPoissonBracket) (χ H : C^∞⟮I, M; ℝ⟯) : C^∞⟮I, M; ℝ⟯ :=
  gpwb hB χ H 1

/-- Definitional formula for `wDynamics`. -/
theorem wDynamics_def (hB : B.IsPoissonBracket) (χ H : C^∞⟮I, M; ℝ⟯) :
    wDynamics hB χ H = gpwb hB χ H 1 :=
  rfl

/-- Evaluation formula `wDynamics hB χ H = B H χ`. -/
@[simp, grind =] theorem wDynamics_eq_bracket_chi (hB : B.IsPoissonBracket) (χ H : C^∞⟮I, M; ℝ⟯) :
    wDynamics hB χ H = B H χ := by
  rw [wDynamics_def, gpwb_apply, hB.apply_one_right, hB.apply_one_right, mul_zero, add_zero,
    one_mul, zero_sub, ← hB.skew H χ]

/-- Covariant time derivative `Df/dt = {H, f}` on a Poisson-W manifold. -/
noncomputable def covariantTimeDeriv (hB : B.IsPoissonBracket) (χ H : C^∞⟮I, M; ℝ⟯) :
    Module.End ℝ C^∞⟮I, M; ℝ⟯ :=
  gpwb hB χ H

/-- Definitional formula for `covariantTimeDeriv`. -/
theorem covariantTimeDeriv_def (hB : B.IsPoissonBracket) (χ H : C^∞⟮I, M; ℝ⟯) :
    covariantTimeDeriv hB χ H = gpwb hB χ H :=
  rfl

/-- Evaluation formula for `covariantTimeDeriv`. -/
@[simp, grind =] theorem covariantTimeDeriv_apply (hB : B.IsPoissonBracket)
    (χ H f : C^∞⟮I, M; ℝ⟯) :
    covariantTimeDeriv hB χ H f = B H f + H * B χ f - f * B χ H := by
  rw [covariantTimeDeriv_def, gpwb_apply]

end AlgebraicGPWB

section BracketOperators

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- Differential operator `fHatOperator B χ H w = w * X_χ + X_w + X_χ ∘ X_H` appearing in the
Hamiltonian commutator expansion. -/
noncomputable def fHatOperator (B : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯)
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
noncomputable def fHatPairing (B : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯)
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

end BracketOperators

end PoissonWManifoldDefs

/-! ### Algebraic Covariant Time Operators and Non-Abelian Gauge Operators -/

section CovariantAndGaugeOperators

section AlgebraTimeAndGauge

variable {A : Type*} [CommRing A] [Algebra ℝ A]

/-- Covariant time operator `D_t = d/dt + M_w` on a commutative `ℝ`-algebra `A` equipped with a
time-evolution derivation `dt` and W-dynamics scalar `w`. -/
def covariantTimeOp (dt : Derivation ℝ A A) (w : A) : Module.End ℝ A :=
  dt.toLinearMap + LinearMap.mulLeft ℝ w

/-- Definitional formula for `covariantTimeOp`. -/
theorem covariantTimeOp_def (dt : Derivation ℝ A A) (w : A) :
    covariantTimeOp dt w = dt.toLinearMap + LinearMap.mulLeft ℝ w :=
  rfl

/-- Evaluation formula `covariantTimeOp dt w f = dt f + w * f`. -/
@[simp, grind =] theorem covariantTimeOp_apply (dt : Derivation ℝ A A) (w f : A) :
    covariantTimeOp dt w f = dt f + w * f :=
  rfl

/-- Second-order covariant time scalar `β = w^2 + dw/dt`. -/
def secondOrderBeta (dt : Derivation ℝ A A) (w : A) : A :=
  w ^ 2 + dt w

/-- Definitional formula for `secondOrderBeta`. -/
theorem secondOrderBeta_def (dt : Derivation ℝ A A) (w : A) :
    secondOrderBeta dt w = w ^ 2 + dt w :=
  rfl

/-- Evaluation formula `secondOrderBeta dt w = w ^ 2 + dt w`. -/
@[simp, grind =] theorem secondOrderBeta_apply (dt : Derivation ℝ A A) (w : A) :
    secondOrderBeta dt w = w ^ 2 + dt w :=
  rfl

variable {ι : Type*}

/-- Structural derivative `A_i = X_i χ` of a structural function `χ` along a derivation `X_i`. -/
def structuralDeriv (X : ι → Derivation ℝ A A) (χ : A) (i : ι) : A :=
  X i χ

/-- Definitional formula for `structuralDeriv`. -/
theorem structuralDeriv_def (X : ι → Derivation ℝ A A) (χ : A) (i : ι) :
    structuralDeriv X χ i = X i χ :=
  rfl

/-- Evaluation formula for `structuralDeriv`. -/
@[simp, grind =] theorem structuralDeriv_apply (X : ι → Derivation ℝ A A) (χ : A) (i : ι) :
    structuralDeriv X χ i = X i χ :=
  rfl

/-- Gauge-covariant differential operator `D_i = X_i + M_{A_i}` acting on `A`. -/
def covariantDerivOp (X : ι → Derivation ℝ A A) (χ : A) (i : ι) : Module.End ℝ A :=
  (X i).toLinearMap + LinearMap.mulLeft ℝ (structuralDeriv X χ i)

/-- Definitional formula for `covariantDerivOp`. -/
theorem covariantDerivOp_def (X : ι → Derivation ℝ A A) (χ : A) (i : ι) :
    covariantDerivOp X χ i = (X i).toLinearMap + LinearMap.mulLeft ℝ (structuralDeriv X χ i) :=
  rfl

/-- Evaluation formula `covariantDerivOp X χ i f = X i f + X i χ * f`. -/
@[simp, grind =] theorem covariantDerivOp_apply (X : ι → Derivation ℝ A A) (χ : A) (i : ι)
    (f : A) :
    covariantDerivOp X χ i f = X i f + X i χ * f :=
  rfl

/-- `covariantDerivOp X χ i` belongs to `TauCeti.firstOrderOperators ℝ A`. -/
theorem covariantDerivOp_mem_firstOrderOperators (X : ι → Derivation ℝ A A) (χ : A) (i : ι) :
    covariantDerivOp X χ i ∈ TauCeti.firstOrderOperators ℝ A :=
  (X i).add_mulLeft_mem_firstOrderOperators (structuralDeriv X χ i)

/-- Curvature operator `F_{ij} = [D_i, D_j]` of the gauge-covariant operators `D_i`. -/
def curvatureOp (X : ι → Derivation ℝ A A) (χ : A) (i j : ι) : Module.End ℝ A :=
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
def qsuOp [Fintype ι] (X : ι → Derivation ℝ A A) (χ : A) (v : ι → A) (i : ι) :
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

/-- Generalized covariant force component `F_k = -D_k H` of a Hamiltonian `H`. -/
def generalizedForce (X : ι → Derivation ℝ A A) (χ H : A) (k : ι) : A :=
  -covariantDerivOp X χ k H

/-- Definitional formula for `generalizedForce`. -/
theorem generalizedForce_def (X : ι → Derivation ℝ A A) (χ H : A) (k : ι) :
    generalizedForce X χ H k = -covariantDerivOp X χ k H :=
  rfl

/-- Evaluation formula `generalizedForce X χ H k = -covariantDerivOp X χ k H`. -/
theorem generalizedForce_apply (X : ι → Derivation ℝ A A) (χ H : A) (k : ι) :
    generalizedForce X χ H k = -covariantDerivOp X χ k H :=
  rfl

/-- Scalar Qsu force quantity `t_k = q_k H`. -/
def qsuForceScalar [Fintype ι] (X : ι → Derivation ℝ A A) (χ : A) (v : ι → A) (H : A)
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
def reciprocalCurlForce (X : ι → Derivation ℝ A A) (χ H : A) (k j : ι) : A :=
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
def reciprocalStructureForce [Fintype ι] (X : ι → Derivation ℝ A A) (χ : A)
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
def anticommutatorForceOp (X : ι → Derivation ℝ A A) (χ H : A) (k j : ι) : Module.End ℝ A :=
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
def angularMomentumDerivOp (X : ι → Derivation ℝ A A) (p : ι → A) (k j : ι) :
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
derivatives of the covariant force components `D_t p_k`. -/
def reciprocalTensor (dt : Derivation ℝ A A) (w : A) (p : ι → A) (X : ι → Derivation ℝ A A)
    (χ : A) (k j : ι) : A :=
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
def qsuCoeff (v : ι → A) (c : ι → ι → ι → A) (i k : ι) : A :=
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
