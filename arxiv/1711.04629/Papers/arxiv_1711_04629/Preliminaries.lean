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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperLib.Geometry.Manifold.PoissonManifold.Symplectic
public import Papers.arxiv_1711_04629.Defs
public import TauCeti.Geometry.Manifold.DifferentialForm.Poincare
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.DifferentialForm.Poincare
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz

/-!
# Preliminaries on Non-Abelian Lie Algebras, Generalized Geometric Brackets, and Covariant Dynamics

This module formalizes Sections 1.1, 1.2, and the operator/time-evolution/second-order equations of
Section 3 of Gen Wang's manuscript *"On the non-Abelian Lie bracket and the generalized covariant
Hamilton system"* (`.source/main.tex` in the `arXiv:1711.04629v4` source package):

1. **Section 1.1 (Non-Abelian Lie algebras and structure constants)**: equivalence between
   `IsLieAlgebraDe1` (**Definition 1**, `main.tex:56-74`) and Mathlib's `LieAlgebra` over arbitrary
   fields (`associative_commutator_isLieAlgebraDe1`, `isLieAlgebraDe1_of_lieAlgebra`,
   `apply_self_eq_zero_of_isLieAlgebraDe1`, `lieRingOfIsLieAlgebraDe1`,
   `lieAlgebraOfIsLieAlgebraDe1`), antisymmetry and Jacobi identities for structure constants
   (**Theorem 1**, `main.tex:76-82`: `structureConstants_antisymm`, `structureConstants_jacobi`,
   `structureConstants_eq_zero_of_commute`), and commuting Euclidean coordinate derivations
   (`lineDerivation_commute`, `main.tex:83`).
2. **Section 1.2 (Generalized geometric Lie bracket)**: skew-symmetry and vanishing at `ξ = 0` for
   `geomBracket` and `genGeomLieBracket` (`main.tex:86-90`), and the `LieRing`/`LieAlgebra`
   equivalence for `IsGenGeomLieAlgebraDe2` (**Definition 2**, `main.tex:94-114`).
3. **Section 3 (Generalized covariant Hamilton system & second-order equations)**: decomposition,
   energy conservation, and vector-field form of `covariantTimeDeriv` (`main.tex:185-197`),
   generalized conservative force and momentum pairing (**Eq. (3.2)**, `main.tex:218-228`),
   second-order covariant time derivative `D_t^2 = d^2/dt^2 + w^2 + alpha_hat`, the operator
   identity `alpha_hat (w^(-1/2)) = 0` (`main.tex:261-264`), general geodesic equations, and the
   `β = 0` special solution `w(t) = 1 / (t + C_1)` (`main.tex:266-275`).
4. **Supplementary preserved API results**: derivation/Lie-derivative helpers
   (`lie_derivation_apply_structuralDeriv`, `lieDeriv_ofFunction_eq`,
   `lieAlgebroid_tangent_bracket_eq_mlieBracket`), Poincaré lemmas (`poincare_ball_lemma`,
   `poincare_manifold_lemma`), and canonical cotangent symplectic properties
   (`isClosed_canonicalCotangentSymplecticForm`, `isSymplectic_canonicalCotangentSymplecticForm`,
   `canonicalCotangentSymplecticForm_eval₂_apply`, `symplectic_nonSymplecticVectorField_pairing`,
   `interior_nonSymplecticVectorField_symplectic`, `lieDeriv_nonSymplecticVectorField_symplectic`).

## Formalization notes

None — all statements in this module match `.source/main.tex` verbatim.
-/

public section

open Manifold TauCeti
open scoped ContDiff Manifold

namespace Papers.arxiv_1711_04629

/-! ### Section 1.1: Non-Abelian Lie Algebras and Structure Constants -/

section LieAlgebraTheory

section AssocComm
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

/-- Any associative algebra `L` over a field `F` equipped with the commutator bracket
`⁅a, b⁆ = a * b - b * a` satisfies `IsLieAlgebraDe1 F L` (`main.tex:53`). -/
theorem associative_commutator_isLieAlgebraDe1 {F L : Type*} [Field F] [Ring L] [Algebra F L] :
    IsLieAlgebraDe1 F L := by
  refine ⟨fun a b x y z ↦ ?_, fun a b x y z ↦ ?_, fun x ↦ ?_, fun x y z ↦ ?_, fun x y ↦ ?_⟩
  · change (a • x + b • y) * z - z * (a • x + b • y) =
      a • (x * z - z * x) + b • (y * z - z * y)
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_sub]
    abel
  · change z * (a • x + b • y) - (a • x + b • y) * z =
      a • (z * x - x * z) + b • (z * y - y * z)
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_sub]
    abel
  · simp only [LieRing.of_associative_ring_bracket, sub_self]
  · simp only [LieRing.of_associative_ring_bracket]
    noncomm_ring
  · simp only [LieRing.of_associative_ring_bracket, neg_sub]

end AssocComm

/-- Every Mathlib `LieAlgebra F g` over a field `F` satisfies `IsLieAlgebraDe1 F g`
(**Definition 1**, `main.tex:56-74`). -/
theorem isLieAlgebraDe1_of_lieAlgebra {F g : Type*} [Field F] [LieRing g] [LieAlgebra F g] :
    IsLieAlgebraDe1 F g := by
  refine ⟨fun a b x y z ↦ ?_, fun a b x y z ↦ ?_, lie_self, fun x y z ↦ ?_,
    fun x y ↦ (lie_skew x y).symm⟩
  · rw [add_lie, smul_lie, smul_lie]
  · rw [lie_add, lie_smul, lie_smul]
  · rw [add_assoc, add_comm ⁅z, ⁅x, y⁆⁆ ⁅y, ⁅z, x⁆⁆, ← add_assoc]
    exact lie_jacobi x y z

/-- Over a field `F` with `(2 : F) ≠ 0`, anticommutativity in `IsLieAlgebraDe1 F g` already
implies alternating diagonal vanishing `⁅x, x⁆ = 0`. -/
theorem apply_self_eq_zero_of_isLieAlgebraDe1 {F g : Type*} [Field F] [AddCommGroup g]
    [Module F g] [Bracket g g] (h2 : (2 : F) ≠ 0) (hg : IsLieAlgebraDe1 F g) (x : g) :
    ⁅x, x⁆ = 0 := by
  have hskew := ((isLieAlgebraDe1_iff F g).mp hg).2.2.2.2 x x
  have htwo : (2 : F) • ⁅x, x⁆ = 0 := by
    rw [two_smul, eq_neg_iff_add_eq_zero.mp hskew]
  exact (smul_eq_zero.mp htwo).resolve_left h2

/-- Construct a `LieRing g` instance directly from `IsLieAlgebraDe1 F g`
(**Definition 1**, `main.tex:56-74`) over an arbitrary field `F`. -/
@[instance_reducible, expose] def lieRingOfIsLieAlgebraDe1 {F g : Type*} [Field F] [AddCommGroup g]
    [Module F g] [Bracket g g] (hg : IsLieAlgebraDe1 F g) :
    LieRing g where
  add_lie x y z := by
    have h := ((isLieAlgebraDe1_iff F g).mp hg).1 1 1 x y z
    simpa only [one_smul] using h
  lie_add x y z := by
    have h := ((isLieAlgebraDe1_iff F g).mp hg).2.1 1 1 y z x
    simpa only [one_smul] using h
  lie_self := ((isLieAlgebraDe1_iff F g).mp hg).2.2.1
  leibniz_lie x y z := by
    have hbilin := ((isLieAlgebraDe1_iff F g).mp hg).1
    have hjac := ((isLieAlgebraDe1_iff F g).mp hg).2.2.2.1 x y z
    have hskew := ((isLieAlgebraDe1_iff F g).mp hg).2.2.2.2
    have h1 : ⁅z, ⁅x, y⁆⁆ = -⁅⁅x, y⁆, z⁆ := hskew z ⁅x, y⁆
    have h2 : ⁅y, ⁅z, x⁆⁆ = -⁅y, ⁅x, z⁆⁆ := by
      rw [hskew z x, hskew y (-⁅x, z⁆), hskew y ⁅x, z⁆]
      have h := hbilin (-1) 0 ⁅x, z⁆ y y
      simp only [neg_one_smul, zero_smul, add_zero] at h
      rw [h, neg_neg]
    rw [h1, h2] at hjac
    refine eq_of_sub_eq_zero ?_
    rw [sub_add_eq_sub_sub, sub_eq_add_neg, sub_eq_add_neg]
    exact hjac

/-- Construct a `LieAlgebra F g` instance directly from `IsLieAlgebraDe1 F g`
(**Definition 1**, `main.tex:56-74`) over an arbitrary field `F`. -/
@[instance_reducible, expose] def lieAlgebraOfIsLieAlgebraDe1 {F g : Type*} [Field F]
    [AddCommGroup g] [Module F g] [Bracket g g] (hg : IsLieAlgebraDe1 F g) :
    @LieAlgebra F g _ (lieRingOfIsLieAlgebraDe1 hg) :=
  @LieAlgebra.mk F g _ (lieRingOfIsLieAlgebraDe1 hg) ‹Module F g› fun t x y ↦ by
    have hbilinR := ((isLieAlgebraDe1_iff F g).mp hg).2.1
    change ⁅x, t • y⁆ = t • ⁅x, y⁆
    have h := hbilinR t 0 y y x
    simpa only [zero_smul, add_zero] using h

/-- Antisymmetry `c_{ij}^k + c_{ji}^k = 0` (**Theorem 1**, item 1, `main.tex:76-82`) of Lie
algebra structure constants. -/
theorem structureConstants_antisymm {R G ι : Type*} [CommRing R] [LieRing G] [LieAlgebra R G]
    (b : Module.Basis ι R G) (i j k : ι) :
    structureConstants b i j k + structureConstants b j i k = 0 := by
  simp only [structureConstants_apply, ← lie_skew (b i) (b j), map_neg, Finsupp.coe_neg,
    Pi.neg_apply, neg_add_cancel]

/-- Jacobi identity (**Theorem 1**, item 2, `main.tex:76-82`) for Lie algebra structure constants:
`∑ r, (c_{ij}^r c_{rk}^s + c_{jk}^r c_{ri}^s + c_{ki}^r c_{rj}^s) = 0`. -/
theorem structureConstants_jacobi {R G ι : Type*} [CommRing R] [LieRing G] [LieAlgebra R G]
    [Fintype ι] (b : Module.Basis ι R G) (i j k s : ι) :
    ∑ r : ι, (structureConstants b i j r * structureConstants b r k s +
      structureConstants b j k r * structureConstants b r i s +
      structureConstants b k i r * structureConstants b r j s) = 0 := by
  have hsum : ∀ (f : ι → G) (y : G), ⁅∑ r : ι, f r, y⁆ = ∑ r : ι, ⁅f r, y⁆ := fun f y ↦
    map_sum (AddMonoidHom.mk' (fun x : G ↦ ⁅x, y⁆) fun x₁ x₂ ↦ add_lie x₁ x₂ y) f Finset.univ
  have hsum_repr : ∀ (f : ι → ι →₀ R), (∑ r : ι, f r) s = ∑ r : ι, f r s := fun f ↦
    map_sum (Finsupp.applyAddHom s) f Finset.univ
  have hterm : ∀ u v w : ι,
      b.repr ⁅b u, ⁅b v, b w⁆⁆ s =
        -∑ r : ι, structureConstants b v w r * structureConstants b r u s := by
    intro u v w
    rw [← lie_skew (b u) ⁅b v, b w⁆, lie_eq_sum_structureConstants b v w, hsum]
    simp only [smul_lie, map_neg, map_sum, map_smul, Finsupp.coe_neg, Pi.neg_apply, hsum_repr,
      Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, structureConstants_apply]
  have hjac := congrArg (fun x : G ↦ b.repr x s) (lie_jacobi (b i) (b j) (b k))
  simp only [map_add, map_zero, Finsupp.coe_add, Finsupp.coe_zero, Pi.add_apply,
    Pi.zero_apply] at hjac
  rw [hterm i j k, hterm j k i, hterm k i j] at hjac
  have hsum_neg :
      -(∑ r : ι, (structureConstants b i j r * structureConstants b r k s +
        structureConstants b j k r * structureConstants b r i s +
        structureConstants b k i r * structureConstants b r j s)) = 0 := by
    simp only [Finset.sum_add_distrib, neg_add]
    linear_combination hjac
  exact neg_eq_zero.mp hsum_neg

/-- Structure constants vanish identically on an Abelian basis where `[b i, b j] = 0`
(**Theorem 1** note, `main.tex:83`). -/
theorem structureConstants_eq_zero_of_commute {R G ι : Type*} [CommRing R] [LieRing G]
    [LieAlgebra R G] (b : Module.Basis ι R G)
    (h : ∀ i j : ι, ⁅b i, b j⁆ = 0) (i j k : ι) :
    structureConstants b i j k = 0 := by
  rw [structureConstants_apply, h i j, map_zero, Finsupp.coe_zero, Pi.zero_apply]

attribute [local instance] LieRing.ofAssociativeRing in
/-- Coordinate partial derivations `TauCeti.lineDerivation ℝ (b i)` on `EuclideanSpace ℝ (Fin n)`
commute (`[X_i, X_j] = 0`, `main.tex:83`). -/
theorem lineDerivation_commute (n : ℕ) (b : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (i j : Fin n) :
    ⁅TauCeti.lineDerivation ℝ (b i), TauCeti.lineDerivation ℝ (b j)⁆ = 0 := by
  refine Derivation.ext fun f ↦ ?_
  rw [Derivation.commutator_apply, zero_apply]
  exact sub_eq_zero.mpr
    (LinearMap.congr_fun (TauCeti.commute_lineDerivation (𝕜 := ℝ) (b i) (b j)).eq f)

end LieAlgebraTheory

/-! ### Section 1.2: Generalized Geometric Lie Bracket -/

section GenGeomLieAlgebraTheory

attribute [local instance] LieRing.ofAssociativeRing

/-- Antisymmetry `G(ξ, x, y) = -G(ξ, y, x)` (`main.tex:88`) of the geometric bracket. -/
theorem geomBracket_skew {L : Type*} [Ring L] (ξ x y : L) :
    geomBracket ξ x y = -geomBracket ξ y x := by
  rw [geomBracket_def, geomBracket_def, neg_sub]

/-- Vanishing `G(0, x, y) = 0` (`main.tex:88`) of the geometric bracket when `ξ = 0`. -/
theorem geomBracket_zero {L : Type*} [Ring L] (x y : L) :
    geomBracket (0 : L) x y = 0 := by
  simp only [geomBracket_apply, zero_mul, mul_zero, sub_self]

/-- Diagonal vanishing `G(ξ, x, x) = 0` of the geometric bracket. -/
theorem geomBracket_self {L : Type*} [Ring L] (ξ x : L) :
    geomBracket ξ x x = 0 := by
  rw [geomBracket_def, sub_self]

/-- Left additivity of the geometric bracket `geomBracket ξ`. -/
theorem geomBracket_add_left {L : Type*} [Ring L] (ξ x₁ x₂ y : L) :
    geomBracket ξ (x₁ + x₂) y = geomBracket ξ x₁ y + geomBracket ξ x₂ y := by
  simp only [geomBracket_apply]
  noncomm_ring

/-- Right additivity of the geometric bracket `geomBracket ξ`. -/
theorem geomBracket_add_right {L : Type*} [Ring L] (ξ x y₁ y₂ : L) :
    geomBracket ξ x (y₁ + y₂) = geomBracket ξ x y₁ + geomBracket ξ x y₂ := by
  simp only [geomBracket_apply]
  noncomm_ring

/-- Left `R`-homogeneity of the geometric bracket `geomBracket ξ` on an associative `R`-algebra. -/
theorem geomBracket_smul_left {R L : Type*} [CommRing R] [Ring L] [Algebra R L]
    (r : R) (ξ x y : L) :
    geomBracket ξ (r • x) y = r • geomBracket ξ x y := by
  simp only [geomBracket_apply, mul_sub, smul_mul_assoc, mul_smul_comm, ← smul_sub]

/-- Right `R`-homogeneity of the geometric bracket `geomBracket ξ` on an associative `R`-algebra. -/
theorem geomBracket_smul_right {R L : Type*} [CommRing R] [Ring L] [Algebra R L]
    (r : R) (ξ x y : L) :
    geomBracket ξ x (r • y) = r • geomBracket ξ x y := by
  simp only [geomBracket_apply, mul_sub, smul_mul_assoc, mul_smul_comm, ← smul_sub]

/-- Antisymmetry `[x, y] = -[y, x]` of `genGeomLieBracket ξ` (`main.tex:95, 108`). -/
theorem genGeomLieBracket_skew {L : Type*} [Ring L] (ξ x y : L) :
    genGeomLieBracket ξ x y = -genGeomLieBracket ξ y x := by
  rw [genGeomLieBracket_def, genGeomLieBracket_def, ← lie_skew x y, geomBracket_skew]
  abel

/-- Alternativity `[x, x] = 0` of `genGeomLieBracket ξ` (`main.tex:102`). -/
theorem genGeomLieBracket_self {L : Type*} [Ring L] (ξ x : L) :
    genGeomLieBracket ξ x x = 0 := by
  rw [genGeomLieBracket_def, lie_self, geomBracket_self, add_zero]

/-- At `ξ = 0`, `genGeomLieBracket 0 x y` reduces to the commutator bracket `⁅x, y⁆`
(`main.tex:88, 116`). -/
theorem genGeomLieBracket_zero_param {L : Type*} [Ring L] (x y : L) :
    genGeomLieBracket (0 : L) x y = ⁅x, y⁆ := by
  rw [genGeomLieBracket_def, geomBracket_zero, add_zero]

/-- Equivalence between `IsGenGeomLieAlgebraDe2 F g` (**Definition 2**, `main.tex:94-114`) and
`IsLieAlgebraDe1 F g`. -/
theorem isGenGeomLieAlgebraDe2_iff_isLieAlgebraDe1 (F g : Type*) [Field F] [AddCommGroup g]
    [Module F g] [Bracket g g] :
    IsGenGeomLieAlgebraDe2 F g ↔ IsLieAlgebraDe1 F g :=
  Iff.rfl

/-- Construct a `LieRing g` instance from `IsGenGeomLieAlgebraDe2 F g` (**Definition 2**,
`main.tex:94-114`). -/
@[instance_reducible, expose] def lieRingOfIsGenGeomLieAlgebraDe2 {F g : Type*} [Field F]
    [AddCommGroup g] [Module F g] [Bracket g g] (hg : IsGenGeomLieAlgebraDe2 F g) :
    LieRing g :=
  lieRingOfIsLieAlgebraDe1 ((isGenGeomLieAlgebraDe2_iff_isLieAlgebraDe1 F g).mp hg)

/-- Construct a `LieAlgebra F g` instance from `IsGenGeomLieAlgebraDe2 F g` (**Definition 2**,
`main.tex:94-114`). -/
@[instance_reducible, expose] def lieAlgebraOfIsGenGeomLieAlgebraDe2 {F g : Type*} [Field F]
    [AddCommGroup g] [Module F g] [Bracket g g] (hg : IsGenGeomLieAlgebraDe2 F g) :
    @LieAlgebra F g _ (lieRingOfIsGenGeomLieAlgebraDe2 hg) :=
  lieAlgebraOfIsLieAlgebraDe1 ((isGenGeomLieAlgebraDe2_iff_isLieAlgebraDe1 F g).mp hg)

/-- Realization of **Definition 2** (`main.tex:94-116`) on any associative algebra `L` over a field
`F` at `ξ = 0`, where `genGeomLieBracket 0 x y = ⁅x, y⁆ + G(0, x, y)`. -/
theorem associative_zero_isGenGeomLieAlgebraDe2 {F L : Type*} [Field F] [Ring L] [Algebra F L] :
    @IsGenGeomLieAlgebraDe2 F L _ _ _ ⟨fun x y ↦ genGeomLieBracket 0 x y⟩ := by
  have h := associative_commutator_isLieAlgebraDe1 (F := F) (L := L)
  rw [isGenGeomLieAlgebraDe2_iff]
  simpa only [isLieAlgebraDe1_iff, genGeomLieBracket_zero_param] using h

end GenGeomLieAlgebraTheory

/-! ### Section 3: Generalized Covariant Hamilton Systems and Second-Order Equations -/

section CovariantTimeAndForce

/-- Diagonal vanishing `covariantTimeDeriv hB s H H = 0` (`main.tex:185`: `{H, H} = 0`,
energy conservation along the generalized covariant Hamilton system). -/
theorem covariantTimeDeriv_self
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {B : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯}
    (hB : B.IsPoissonBracket) (s H : C^∞⟮I, M; ℝ⟯) :
    covariantTimeDeriv hB s H H = 0 := by
  rw [covariantTimeDeriv_apply, hB.apply_self, zero_add, mul_comm H (B s H), sub_self]

/-- Evaluating the covariant time derivative on `1` yields S-dynamics
`covariantTimeDeriv hB s H 1 = wDynamics hB s H` (`main.tex:187`: `{1, H} = w`). -/
theorem covariantTimeDeriv_one
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {B : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯}
    (hB : B.IsPoissonBracket) (s H : C^∞⟮I, M; ℝ⟯) :
    covariantTimeDeriv hB s H 1 = wDynamics hB s H := by
  rw [covariantTimeDeriv_def, LinearMap.flip_apply, wDynamics_def]

section ManifoldCovariantTime

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]

/-- Decomposition of the covariant time derivative (`main.tex:185-188`):
`Df/dt = df/dt + w * f`, where `df/dt = nghsTimeDeriv hB s H f` and `w = wDynamics hB s H`. -/
theorem covariantTimeDeriv_eq_nghs_add_wDynamics
    {B : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯}
    (hB : B.IsPoissonBracket) (s H f : C^∞⟮I, M; ℝ⟯) :
    covariantTimeDeriv hB s H f = nghsTimeDeriv hB s H f + wDynamics hB s H * f := by
  rw [covariantTimeDeriv_apply, nghsTimeDeriv_apply, wDynamics_eq_bracket_s]
  ring

/-- The covariant time derivative operator `covariantTimeDeriv hB s H` equals the algebraic
covariant time operator `covariantTimeOp (nghsTimeDeriv hB s H) (wDynamics hB s H)`
(`main.tex:188`). -/
theorem covariantTimeDeriv_eq_covariantTimeOp
    {B : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯}
    (hB : B.IsPoissonBracket) (s H : C^∞⟮I, M; ℝ⟯) :
    covariantTimeDeriv hB s H = covariantTimeOp (nghsTimeDeriv hB s H) (wDynamics hB s H) :=
  LinearMap.ext fun f ↦ covariantTimeDeriv_eq_nghs_add_wDynamics hB s H f

/-- Vector-field and structural-operator representation of the generalized covariant Hamilton
system (`main.tex:191-197`):
`Df/dt = {f, H}_{GPB} + H * X_s(f) - f * X_s(H) = {f, H}_{GPB} + f * S_hat(H) - H * S_hat(f)`. -/
theorem covariantTimeDeriv_eq_vectorField_form
    {B : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯}
    (hB : B.IsPoissonBracket) (s H f : C^∞⟮I, M; ℝ⟯) :
    covariantTimeDeriv hB s H f =
        B f H + H * TauCeti.vectorFieldDerivation (potentialVectorField hB s) f -
          f * TauCeti.vectorFieldDerivation (potentialVectorField hB s) H ∧
      covariantTimeDeriv hB s H f =
        B f H + f * TauCeti.vectorFieldDerivation (structuralOp hB s) H -
          H * TauCeti.vectorFieldDerivation (structuralOp hB s) f := by
  have hpot : ∀ g, TauCeti.vectorFieldDerivation (potentialVectorField hB s) g = B g s := fun g ↦ by
    ext x
    rw [potentialVectorField_def, ContMDiffSection.vectorFieldDerivation_apply_apply,
      ContMDiffSection.coe_neg, Pi.neg_apply, map_neg, hB.mvfderiv_hamiltonianVectorField,
      hB.skew s g, ContMDiffMap.coe_neg, Pi.neg_apply, neg_neg]
  have hst : ∀ g, TauCeti.vectorFieldDerivation (structuralOp hB s) g = B s g := fun g ↦ by
    ext x
    rw [structuralOp_def, ContMDiffSection.vectorFieldDerivation_apply_apply,
      hB.mvfderiv_hamiltonianVectorField]
  refine ⟨?_, ?_⟩
  · rw [covariantTimeDeriv_apply, hpot f, hpot H, hB.skew f s, hB.skew H s]
    ring
  · rw [covariantTimeDeriv_apply, hst H, hst f]

end ManifoldCovariantTime

end CovariantTimeAndForce

/-! ### Generalized Conservative Force, Momentum Pairing, and Second-Order Equations -/

section AlgebraicDynamics

/-- Expansion `generalizedForce X s V k = -(X k V + structuralDeriv X s k * V)` (**Eq. (3.2)**,
`main.tex:218-220`) of the generalized conservative force component. -/
theorem generalizedForce_eq {A ι : Type*} [CommRing A] [Algebra ℝ A]
    (X : ι → Derivation ℝ A A) (s V : A) (k : ι) :
    generalizedForce X s V k = -(X k V + structuralDeriv X s k * V) := by
  rw [generalizedForce_apply, covariantDerivOp_apply, structuralDeriv_apply]

section FiniteSumIdentities

variable {A ι : Type*} [CommRing A] [Algebra ℝ A] [Fintype ι]

/-- Rewriting the GCHS pairing `∑ i j, J_{ij} D_i H D_j f` in terms of the generalized force
`F_i = -D_i H`. -/
theorem gchs_force_pairing (J : ι → ι → A) (hJ : ∀ i j : ι, J i j = -J j i)
    (X : ι → Derivation ℝ A A) (s H f : A) :
    ∑ i : ι, ∑ j : ι, J i j * covariantDerivOp X s i H * covariantDerivOp X s j f =
      ∑ i : ι, ∑ j : ι, generalizedForce X s H i * J j i * covariantDerivOp X s j f := by
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [generalizedForce_apply, hJ i j]
  ring

/-- Energy conservation sum identity `∑ i j, J_{ij} D_i H D_j H = 0` for an antisymmetric
structure tensor `J`. -/
theorem gchs_energy_conservation_sum (J : ι → ι → A) (hJ : ∀ i j : ι, J i j = -J j i)
    (X : ι → Derivation ℝ A A) (s H : A) :
    ∑ i : ι, ∑ j : ι, J i j * covariantDerivOp X s i H * covariantDerivOp X s j H = 0 := by
  have hneg :
      ∑ i : ι, ∑ j : ι, J i j * covariantDerivOp X s i H * covariantDerivOp X s j H =
        -(∑ i : ι, ∑ j : ι, J i j * covariantDerivOp X s i H * covariantDerivOp X s j H) := by
    calc ∑ i : ι, ∑ j : ι, J i j * covariantDerivOp X s i H * covariantDerivOp X s j H
        = ∑ j : ι, ∑ i : ι, J i j * covariantDerivOp X s i H * covariantDerivOp X s j H :=
          Finset.sum_comm
      _ = ∑ j : ι, ∑ i : ι, -(J j i * covariantDerivOp X s j H * covariantDerivOp X s i H) := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hJ i j]
          ring
      _ = -(∑ j : ι, ∑ i : ι, J j i * covariantDerivOp X s j H * covariantDerivOp X s i H) := by
          simp only [Finset.sum_neg_distrib]
  have h2 :
      (∑ i : ι, ∑ j : ι, J i j * covariantDerivOp X s i H * covariantDerivOp X s j H) +
        (∑ i : ι, ∑ j : ι, J i j * covariantDerivOp X s i H * covariantDerivOp X s j H) = 0 :=
    eq_neg_iff_add_eq_zero.mp hneg
  exact eq_zero_of_add_self_eq_zero h2
where
  eq_zero_of_add_self_eq_zero {x : A} (hx : x + x = 0) : x = 0 := by
    have h2 : (2 : ℝ) • x = 0 := by rwa [two_smul]
    have hinv := congrArg ((2 : ℝ)⁻¹ • ·) h2
    simpa [smul_smul] using hinv

/-- Force form of the energy conservation sum identity `∑ i j, J_{ij} F_i F_j = 0`. -/
theorem gchs_force_energy_conservation_sum (J : ι → ι → A) (hJ : ∀ i j : ι, J i j = -J j i)
    (X : ι → Derivation ℝ A A) (s H : A) :
    ∑ i : ι, ∑ j : ι, J i j * generalizedForce X s H i * generalizedForce X s H j = 0 := by
  have h := gchs_energy_conservation_sum J hJ X s H
  simpa only [generalizedForce_apply, mul_neg, neg_mul, neg_neg] using h

/-- Velocity-force identity `∑ j, J_{ij} D_j H = ∑ j, J_{ji} F_j` for an antisymmetric
structure tensor `J`. -/
theorem gchs_velocity_force (J : ι → ι → A) (hJ : ∀ i j : ι, J i j = -J j i)
    (X : ι → Derivation ℝ A A) (s H : A) (i : ι) :
    ∑ j : ι, J i j * covariantDerivOp X s j H =
      ∑ j : ι, J j i * generalizedForce X s H j := by
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [generalizedForce_apply, hJ i j]
  ring

end FiniteSumIdentities

/-- Generalized structural Poisson bracket pairing `{p_j, V}` of canonical momentum `p_j` with
potential energy `V` (`main.tex:225-228`), and specialization when `{s, p_j}_{GPB} = A_j`. -/
theorem gpwb_momentum_potential
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {B : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯}
    (hB : B.IsPoissonBracket) {ι : Type*} (s V : C^∞⟮I, M; ℝ⟯)
    (p : ι → C^∞⟮I, M; ℝ⟯) (j : ι) :
    gpwb hB s (p j) V = B (p j) V - V * B s (p j) + p j * B s V := by
  rw [gpwb_apply]
  ring

/-- Momentum-potential specialization when `B s (p j) = structuralDeriv X s j` (`main.tex:228`:
`A_j = {s, p_j}_{GPB}`). -/
theorem gpwb_momentum_potential_of_structuralDeriv
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {B : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯}
    (hB : B.IsPoissonBracket) {ι : Type*}
    (X : ι → Derivation ℝ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯)
    (s V : C^∞⟮I, M; ℝ⟯) (p : ι → C^∞⟮I, M; ℝ⟯) (j : ι)
    (hp : B s (p j) = structuralDeriv X s j) :
    gpwb hB s (p j) V = B (p j) V - V * structuralDeriv X s j + p j * B s V := by
  rw [gpwb_momentum_potential hB s V p j, hp]

/-- Second-order covariant time operator expansion (`main.tex:262`):
`(d/dt + w)^2 f = d^2 f / dt^2 + 2 w (df/dt) + (w^2 + dw/dt) f`. -/
theorem covariantTimeOp_sq_apply {A : Type*} [CommRing A] [Algebra ℝ A]
    (dt : Derivation ℝ A A) (w f : A) :
    covariantTimeOp dt w (covariantTimeOp dt w f) =
      dt (dt f) + 2 * w * dt f + secondOrderBeta dt w * f := by
  rw [covariantTimeOp_apply, covariantTimeOp_apply, map_add, dt.leibniz w f,
    smul_eq_mul, smul_eq_mul, secondOrderBeta_apply]
  ring

/-- Operator form of the second-order covariant time derivative (`main.tex:263-264`):
`D_t^2 f = d^2 f / dt^2 + w^2 f + alpha_hat f` where `alpha_hat = 2 w d/dt + dw/dt`. -/
theorem covariantTimeOp_sq_eq_alphaHat {A : Type*} [CommRing A] [Algebra ℝ A]
    (dt : Derivation ℝ A A) (w f : A) :
    covariantTimeOp dt w (covariantTimeOp dt w f) =
      dt (dt f) + w ^ 2 * f + alphaHatOp dt w f := by
  rw [covariantTimeOp_sq_apply, secondOrderBeta_apply, alphaHatOp_apply]
  ring

/-- Second-order covariant time derivative on a generalized Poisson manifold (`main.tex:262`):
`D_t^2 f = d^2 f / dt^2 + 2 w (df/dt) + β f` where `d/dt = nghsTimeDeriv hB s H` and
`w = wDynamics hB s H`. -/
theorem covariantTimeDeriv_twice_eq
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
    {B : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯}
    (hB : B.IsPoissonBracket) (s H f : C^∞⟮I, M; ℝ⟯) :
    covariantTimeDeriv hB s H (covariantTimeDeriv hB s H f) =
      nghsTimeDeriv hB s H (nghsTimeDeriv hB s H f) +
        2 * wDynamics hB s H * nghsTimeDeriv hB s H f +
        secondOrderBeta (nghsTimeDeriv hB s H) (wDynamics hB s H) * f := by
  rw [covariantTimeDeriv_eq_covariantTimeOp, covariantTimeOp_sq_apply]

/-- Operator identity `alpha_hat (w^(-1/2)) = 0` (`main.tex:264`) for a differentiable
positive scalar function `w : ℝ → ℝ`: `2 w(t) d/dt(w(t)^(-1/2)) + w'(t) w(t)^(-1/2) = 0`. -/
theorem alphaHatOp_rpow_neg_half {w : ℝ → ℝ} {t : ℝ} (hw_diff : DifferentiableAt ℝ w t)
    (hw_pos : 0 < w t) :
    2 * w t * deriv (fun τ ↦ (w τ) ^ (-(1 / 2 : ℝ))) t +
      deriv w t * (w t) ^ (-(1 / 2 : ℝ)) = 0 := by
  have hderiv :
      HasDerivAt (fun τ ↦ (w τ) ^ (-(1 / 2 : ℝ)))
        (deriv w t * (-(1 / 2 : ℝ)) * (w t) ^ (-(1 / 2 : ℝ) - 1)) t :=
    hw_diff.hasDerivAt.rpow_const (Or.inl hw_pos.ne')
  have hpow : w t * (w t) ^ (-(1 / 2 : ℝ) - 1) = (w t) ^ (-(1 / 2 : ℝ)) := by
    calc w t * (w t) ^ (-(1 / 2 : ℝ) - 1)
        = (w t) ^ (1 : ℝ) * (w t) ^ (-(1 / 2 : ℝ) - 1) := by rw [Real.rpow_one]
      _ = (w t) ^ ((1 : ℝ) + (-(1 / 2 : ℝ) - 1)) := (Real.rpow_add hw_pos _ _).symm
      _ = (w t) ^ (-(1 / 2 : ℝ)) := by norm_num
  rw [hderiv.deriv]
  calc 2 * w t * (deriv w t * (-(1 / 2 : ℝ)) * (w t) ^ (-(1 / 2 : ℝ) - 1)) +
        deriv w t * (w t) ^ (-(1 / 2 : ℝ))
      = -(deriv w t * (w t * (w t) ^ (-(1 / 2 : ℝ) - 1))) +
          deriv w t * (w t) ^ (-(1 / 2 : ℝ)) := by ring
    _ = 0 := by rw [hpow, neg_add_cancel]

/-- Special solution `w(t) = 1 / (t + C₁)` (`main.tex:274`) of `β = w^2 + dw/dt = 0`. -/
theorem secondOrderBeta_inv_linear (C₁ t : ℝ) (ht : t + C₁ ≠ 0) :
    ((t + C₁)⁻¹) ^ 2 + deriv (fun τ : ℝ ↦ (τ + C₁)⁻¹) t = 0 := by
  have hderiv : HasDerivAt (fun τ : ℝ ↦ (τ + C₁)⁻¹) (-1 / (t + C₁) ^ 2) t :=
    ((hasDerivAt_id t).add_const C₁).inv ht
  rw [hderiv.deriv]
  field_simp
  ring

/-- Covariant canonical momentum equation `D_t p_k = -D_k V + p_k w` under
`dp_k/dt = -D_k V` (**Eq. (3.2)**, `main.tex:218-220`). -/
theorem covariantMomentum_eq {A ι : Type*} [CommRing A] [Algebra ℝ A]
    (dt : Derivation ℝ A A) (w : A) (p : ι → A) (X : ι → Derivation ℝ A A)
    (s V : A) (k : ι) (hp : dt (p k) = -covariantDerivOp X s k V) :
    covariantTimeOp dt w (p k) = -covariantDerivOp X s k V + p k * w := by
  rw [covariantTimeOp_apply, hp, mul_comm w (p k)]

/-- Second-order covariant canonical momentum equation: applying the covariant time operator to
`-D_k V + p_k w` yields `d^2 p_k / dt^2 + 2 w (dp_k/dt) + β p_k` (`main.tex:218-220, 262`). -/
theorem covariantMomentum_second_order {A ι : Type*} [CommRing A] [Algebra ℝ A]
    (dt : Derivation ℝ A A) (w : A) (p : ι → A) (X : ι → Derivation ℝ A A)
    (s V : A) (k : ι) (hp : dt (p k) = -covariantDerivOp X s k V) :
    covariantTimeOp dt w (-covariantDerivOp X s k V + p k * w) =
      dt (dt (p k)) + 2 * w * dt (p k) + secondOrderBeta dt w * p k := by
  rw [← covariantMomentum_eq dt w p X s V k hp, covariantTimeOp_sq_apply]

/-- Second-order invariant form of the general geodesic equation (`main.tex:266-271`) and
covariant canonical equations in coordinates `x` and momenta `p`, including the explicit form with
`w = ∑ j, A_j * dt x_j`. -/
theorem general_geodesic_equations {A ι : Type*} [CommRing A] [Algebra ℝ A]
    (dt : Derivation ℝ A A) (w : A) (x p : ι → A) :
    (∀ i : ι, covariantTimeOp dt w (covariantTimeOp dt w (x i)) =
      dt (dt (x i)) + 2 * w * dt (x i) + secondOrderBeta dt w * x i) ∧
    (∀ k : ι, covariantTimeOp dt w (covariantTimeOp dt w (p k)) =
      dt (dt (p k)) + 2 * w * dt (p k) + secondOrderBeta dt w * p k) :=
  ⟨fun i ↦ covariantTimeOp_sq_apply dt w (x i), fun k ↦ covariantTimeOp_sq_apply dt w (p k)⟩

/-- Coordinate geodesic equation (`main.tex:270-273`) when `w = ∑ j, A_j * dt x_j`, and its
`a_i = 0` reduction `dt (dt x_i) + 2 * (∑ j, A_j * dt x_j) * dt x_i = -β * x_i`. -/
theorem general_geodesic_equations_with_pairing {A ι : Type*} [CommRing A] [Algebra ℝ A]
    [Fintype ι] (dt : Derivation ℝ A A) (X : ι → Derivation ℝ A A) (s w : A) (x : ι → A)
    (hw : w = ∑ j : ι, structuralDeriv X s j * dt (x j)) (i : ι) :
    covariantTimeOp dt w (covariantTimeOp dt w (x i)) =
      dt (dt (x i)) + 2 * (∑ j : ι, structuralDeriv X s j * dt (x j)) * dt (x i) +
        secondOrderBeta dt w * x i := by
  rw [covariantTimeOp_sq_apply, hw]

end AlgebraicDynamics

/-! ### Supplementary Preserved Symplectic, Lie-Derivative, and Poincaré Theorems -/

section PreservedSymplecticAndPoincare

open scoped Topology

/-- Expanding the commutator `[X_i, X_j] χ` of derivations in terms of structure constants and
structural derivatives `structuralDeriv X χ r`. -/
theorem lie_derivation_apply_structuralDeriv {A ι : Type*} [CommRing A] [Algebra ℝ A]
    [Fintype ι] (X : ι → Derivation ℝ A A) (c : ι → ι → ι → A) (χ : A) (i j : ι)
    (hX : ⁅X i, X j⁆ = ∑ r : ι, c i j r • X r) :
    ⁅X i, X j⁆ χ = ∑ r : ι, c i j r * structuralDeriv X χ r := by
  have hsum : (∑ r : ι, c i j r • X r) χ = ∑ r : ι, (c i j r • X r) χ :=
    map_sum (AddMonoidHom.mk' (fun D : Derivation ℝ A A ↦ D χ) fun _ _ ↦ rfl) _ Finset.univ
  rw [hX, hsum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, structuralDeriv_apply]

/-- The Lie derivative of a smooth `0`-form `SmoothForm.ofFunction f` along a smooth vector
field `X` equals `SmoothForm.ofFunction (TauCeti.vectorFieldDerivation X f)`. -/
theorem lieDeriv_ofFunction_eq
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (f : C^∞⟮I, M; ℝ⟯) :
    TauCeti.SmoothForm.lieDeriv X (TauCeti.SmoothForm.ofFunction f) =
      TauCeti.SmoothForm.ofFunction (TauCeti.vectorFieldDerivation X f) := by
  rw [TauCeti.SmoothForm.lieDeriv_zero_eq_interior_mextDeriv]
  apply Subtype.ext
  funext x
  ext v
  have hvec : Matrix.vecCons (X x) v = ![X x] := by
    ext i
    fin_cases i
    rfl
  rw [TauCeti.SmoothForm.interior_apply, hvec,
    ← TauCeti.SmoothForm.degreeOneEquiv_apply_apply_vec,
    TauCeti.SmoothForm.degreeOneEquiv_mextDeriv_ofFunction,
    TauCeti.SmoothForm.coe_ofFunction, TauCeti.RoughForm.ofFunction_apply,
    ContMDiffSection.vectorFieldDerivation_apply_apply]

/-- The Lie bracket of smooth vector fields in `TauCeti.LieAlgebroid.tangent` coincides with the
manifold Lie bracket `VectorField.mlieBracket`. -/
theorem lieAlgebroid_tangent_bracket_eq_mlieBracket
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ⇑((TauCeti.LieAlgebroid.tangent I M).bracket X Y) = VectorField.mlieBracket I X Y :=
  funext fun x ↦ TauCeti.LieAlgebroid.tangent_bracket_apply X Y x

/-- **Poincaré's lemma on an open ball**: every closed `C^r` (`1 ≤ r`) differential `(k + 1)`-form
`F` on `Metric.ball x₀ R` (`0 < R`) in a real normed/Banach space `E` is exact, admitting a `C^r`
primitive `g` vanishing at `x₀`. -/
theorem poincare_ball_lemma {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x₀ : E) {R : ℝ} (hR : 0 < R) {k : ℕ} {r : ℕ∞} (hr : 1 ≤ r)
    {F : E → E [⋀^Fin (k + 1)]→L[ℝ] ℝ} (hF : ContDiffOn ℝ r F (Metric.ball x₀ R))
    (hclosed : ∀ y ∈ Metric.ball x₀ R, extDeriv F y = 0) :
    ∃ g : E → E [⋀^Fin k]→L[ℝ] ℝ, ContDiffOn ℝ r g (Metric.ball x₀ R) ∧ g x₀ = 0 ∧
      ∀ x ∈ Metric.ball x₀ R, extDeriv g x = F x :=
  ((convex_ball x₀ R).starConvex (Metric.mem_ball_self hR)).exists_contDiffOn_forall_extDeriv_eq
    Metric.isOpen_ball hr hF hclosed

/-- **Local Poincaré lemma on manifolds**: every closed smooth `(k + 1)`-form `φ` on a
finite-dimensional Hausdorff smooth manifold `M` is locally exact on a neighborhood of any point
`x : M`. -/
theorem poincare_manifold_lemma
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [T2Space M] [IsManifold I ∞ M] {k : ℕ}
    (φ : SmoothForm I M ℝ (k + 1)) (hφ : φ.IsClosed) (x : M) :
    ∃ U ∈ 𝓝 x, ∃ ψ : SmoothForm I M ℝ k, ∀ y ∈ U, (mextDerivₗ I k ψ).1 y = φ.1 y := by
  obtain ⟨U, hU, ψ, hψ, hd⟩ := TauCeti.exists_mextDeriv_eq_nhds (I := I) (r := ⊤)
    (le_top : (1 : ℕ∞) ≤ ⊤) (φ.isSmoothForm.of_le (by exact_mod_cast le_top))
    (Filter.Eventually.of_forall fun y ↦ by
      rw [(TauCeti.SmoothForm.isClosed_def φ).mp hφ, Pi.zero_apply])
  exact ⟨U, hU, ⟨ψ, hψ.mem_smoothBundleForms⟩, fun y hy ↦
    (congrFun (mextDerivₗ_apply I k ⟨ψ, hψ.mem_smoothBundleForms⟩) y).trans (hd y hy)⟩

section CotangentSymplecticTheory

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (Q : Type*) [TopologicalSpace Q] [ChartedSpace H Q]
  [IsManifold I ∞ Q]

/-- The canonical cotangent symplectic two-form `canonicalCotangentSymplecticForm I Q` is closed. -/
theorem isClosed_canonicalCotangentSymplecticForm :
    (canonicalCotangentSymplecticForm I Q).IsClosed := by
  rw [canonicalCotangentSymplecticForm_eq_neg_symplecticForm]
  exact (TauCeti.CotangentBundle.isSymplectic_symplecticForm (I := I) (M := Q)).isClosed.neg

/-- The canonical cotangent symplectic two-form `canonicalCotangentSymplecticForm I Q` is
symplectic (closed and fiberwise nondegenerate). -/
theorem isSymplectic_canonicalCotangentSymplecticForm :
    (canonicalCotangentSymplecticForm I Q).IsSymplectic where
  isClosed := isClosed_canonicalCotangentSymplecticForm I Q
  isNondegenerate := by
    rw [canonicalCotangentSymplecticForm_eq_neg_symplecticForm]
    exact (TauCeti.CotangentBundle.isSymplectic_symplecticForm (I := I)
      (M := Q)).isNondegenerate.neg

end CotangentSymplecticTheory

/-- Pointwise evaluation of `canonicalCotangentSymplecticForm I Q` on two tangent vectors `v, w` at
`z : TauCeti.CotangentBundle I Q` equals `-TauCeti.strongDualCotangentSymplecticForm v w`. -/
theorem canonicalCotangentSymplecticForm_eval₂_apply
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q]
    [IsManifold I ∞ Q] (z : TauCeti.CotangentBundle I Q)
    (v w : TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z) :
    SmoothBundleForm.eval₂ (canonicalCotangentSymplecticForm I Q) z v w =
      -TauCeti.strongDualCotangentSymplecticForm (V := E) v w := by
  rw [canonicalCotangentSymplecticForm_eq_neg_symplecticForm, SmoothBundleForm.eval₂_apply,
    TauCeti.SmoothForm.neg_toRoughForm, Pi.neg_apply, ContinuousAlternatingMap.neg_apply,
    ← SmoothBundleForm.eval₂_apply, TauCeti.CotangentBundle.eval₂_symplecticForm]

section SymplecticNonSymplecticVF

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]

private theorem interior_symplectic_hamiltonianVectorField
    (σ : SmoothTwoForm I M) (hσ : σ.IsSymplectic) (g : C^∞⟮I, M; ℝ⟯) :
    σ.interior
      ((TauCeti.SmoothTwoForm.isPoissonBracket_symplecticPoissonBracket
        σ hσ.isClosed hσ.isNondegenerate).hamiltonianVectorField g) =
      -mextDerivₗ I 0 (TauCeti.SmoothForm.ofFunction g) := by
  apply Subtype.ext
  funext x
  ext v
  have hvec :
      Matrix.vecCons
        ((TauCeti.SmoothTwoForm.isPoissonBracket_symplecticPoissonBracket
          σ hσ.isClosed hσ.isNondegenerate).hamiltonianVectorField g x) v =
        ![(TauCeti.SmoothTwoForm.isPoissonBracket_symplecticPoissonBracket
          σ hσ.isClosed hσ.isNondegenerate).hamiltonianVectorField g x, v 0] := by
    ext i
    fin_cases i
    · rfl
    · rfl
  have hv0 : v = ![v 0] := by
    ext i
    fin_cases i
    rfl
  rw [TauCeti.SmoothForm.interior_apply, hvec,
    TauCeti.SmoothTwoForm.hamiltonianVectorField_symplecticPoissonBracket
      σ hσ.isClosed hσ.isNondegenerate g x,
    ← SmoothBundleForm.eval₂_apply, SmoothBundleForm.eval₂_neg_left,
    hσ.isNondegenerate.eval₂_hamiltonianVectorField g x (v 0),
    TauCeti.SmoothForm.neg_toRoughForm, Pi.neg_apply, ContinuousAlternatingMap.neg_apply]
  congr 1
  rw [hv0, ← TauCeti.SmoothForm.degreeOneEquiv_apply_apply_vec,
    TauCeti.SmoothForm.degreeOneEquiv_mextDeriv_ofFunction]
  rfl

/-- Symplectic pairing of non-symplectic vector fields: for a symplectic two-form `σ` and its
induced Poisson bracket `B`, `σ_x(X_H^M(x), X_f^M(x)) = gpwb hB χ H f x`. -/
theorem symplectic_nonSymplecticVectorField_pairing
    (σ : SmoothTwoForm I M) (hσ : σ.IsSymplectic) (χ H f : C^∞⟮I, M; ℝ⟯) (x : M) :
    SmoothBundleForm.eval₂ σ x
      (nonSymplecticVectorField
        (TauCeti.SmoothTwoForm.isPoissonBracket_symplecticPoissonBracket
          σ hσ.isClosed hσ.isNondegenerate) χ H x)
      (nonSymplecticVectorField
        (TauCeti.SmoothTwoForm.isPoissonBracket_symplecticPoissonBracket
          σ hσ.isClosed hσ.isNondegenerate) χ f x) =
      gpwb (TauCeti.SmoothTwoForm.isPoissonBracket_symplecticPoissonBracket
        σ hσ.isClosed hσ.isNondegenerate) χ H f x := by
  set hB := TauCeti.SmoothTwoForm.isPoissonBracket_symplecticPoissonBracket
    σ hσ.isClosed hσ.isNondegenerate
  set u : TangentSpace I x := nonSymplecticVectorField hB χ f x
  have heval : ∀ g : C^∞⟮I, M; ℝ⟯,
      SmoothBundleForm.eval₂ σ x (hB.hamiltonianVectorField g x) u = -mvfderiv I g x u := by
    intro g
    rw [TauCeti.SmoothTwoForm.hamiltonianVectorField_symplecticPoissonBracket
        σ hσ.isClosed hσ.isNondegenerate g x,
      SmoothBundleForm.eval₂_neg_left, hσ.isNondegenerate.eval₂_hamiltonianVectorField]
  have hmvf : ∀ g : C^∞⟮I, M; ℝ⟯,
      mvfderiv I g x u =
        TauCeti.SmoothTwoForm.symplecticPoissonBracket σ hσ.isNondegenerate f g x +
          f x * TauCeti.SmoothTwoForm.symplecticPoissonBracket σ hσ.isNondegenerate χ g x := by
    intro g
    rw [show u = hB.hamiltonianVectorField f x + f x • hB.hamiltonianVectorField χ x from
        nonSymplecticVectorField_apply_apply hB χ f x,
      map_add, map_smul, smul_eq_mul, hB.mvfderiv_hamiltonianVectorField,
      hB.mvfderiv_hamiltonianVectorField]
  rw [nonSymplecticVectorField_apply_apply hB χ H x, SmoothBundleForm.eval₂_add_left,
    SmoothBundleForm.eval₂_smul_left, heval H, heval χ, hmvf H, hmvf χ,
    hB.skew f H, hB.skew f χ, hB.apply_self χ, gpwb_apply]
  simp only [ContMDiffMap.coe_sub, ContMDiffMap.coe_add, ContMDiffMap.coe_mul,
    ContMDiffMap.coe_neg, ContMDiffMap.coe_zero, Pi.sub_apply, Pi.add_apply, Pi.mul_apply,
    Pi.neg_apply, Pi.zero_apply, smul_eq_mul]
  ring

/-- Interior product of a symplectic two-form `σ` with a non-symplectic vector field `X_f^M`:
`ι_{X_f^M} σ = -(df + f dχ)`. -/
theorem interior_nonSymplecticVectorField_symplectic
    (σ : SmoothTwoForm I M) (hσ : σ.IsSymplectic) (χ f : C^∞⟮I, M; ℝ⟯) :
    σ.interior
      (nonSymplecticVectorField
        (TauCeti.SmoothTwoForm.isPoissonBracket_symplecticPoissonBracket
          σ hσ.isClosed hσ.isNondegenerate) χ f) =
      -(mextDerivₗ I 0 (TauCeti.SmoothForm.ofFunction f) +
        f • mextDerivₗ I 0 (TauCeti.SmoothForm.ofFunction χ)) := by
  rw [nonSymplecticVectorField_apply, TauCeti.SmoothForm.interior_add_field,
    TauCeti.SmoothForm.interior_smul_contMDiffMap_field,
    interior_symplectic_hamiltonianVectorField σ hσ f,
    interior_symplectic_hamiltonianVectorField σ hσ χ, smul_neg, neg_add]

/-- Lie derivative of a symplectic two-form `σ` along a non-symplectic vector field `X_f^M`:
`L_{X_f^M} σ = -(df ∧ dχ)`. -/
theorem lieDeriv_nonSymplecticVectorField_symplectic
    (σ : SmoothTwoForm I M) (hσ : σ.IsSymplectic) (χ f : C^∞⟮I, M; ℝ⟯) :
    TauCeti.SmoothForm.lieDeriv
      (nonSymplecticVectorField
        (TauCeti.SmoothTwoForm.isPoissonBracket_symplecticPoissonBracket
          σ hσ.isClosed hσ.isNondegenerate) χ f) σ =
      -TauCeti.SmoothForm.wedge
        (mextDerivₗ I 0 (TauCeti.SmoothForm.ofFunction f))
        (mextDerivₗ I 0 (TauCeti.SmoothForm.ofFunction χ)) := by
  have hd0 :
      mextDerivₗ I 1 (mextDerivₗ I 0 (TauCeti.SmoothForm.ofFunction f)) = 0 :=
    LinearMap.congr_fun (mextDerivₗ_comp_mextDerivₗ I 0) (TauCeti.SmoothForm.ofFunction f)
  rw [TauCeti.SmoothForm.lieDeriv_eq_mextDeriv_interior_of_isClosed _ hσ.isClosed,
    interior_nonSymplecticVectorField_symplectic σ hσ χ f, map_neg, map_add, hd0, zero_add]
  congr 1
  apply Subtype.ext
  funext x
  ext v
  have hv : v = ![v 0, v 1] := by
    ext i
    fin_cases i
    · rfl
    · rfl
  have hd2 :
      mextDeriv (mextDerivₗ I 0 (TauCeti.SmoothForm.ofFunction χ)).1 x ![v 0, v 1] = 0 := by
    rw [mextDerivₗ_apply, TauCeti.SmoothForm.mextDeriv_mextDeriv, Pi.zero_apply,
      ContinuousAlternatingMap.coe_zero, Pi.zero_apply]
  rw [hv, mextDerivₗ_apply, TauCeti.SmoothForm.coe_smul_contMDiffMap,
    TauCeti.mextDeriv_fun_smul_apply (f.contMDiff.mdifferentiableAt (by simp))
      ((mextDerivₗ I 0 (TauCeti.SmoothForm.ofFunction χ)).mdifferentiableAt x) (v 0) (v 1),
    hd2, mul_zero, add_zero, TauCeti.SmoothForm.wedge_apply_one_one,
    ← TauCeti.SmoothForm.degreeOneEquiv_mextDeriv_ofFunction f x,
    TauCeti.SmoothForm.degreeOneEquiv_apply_apply_vec,
    TauCeti.SmoothForm.degreeOneEquiv_apply_apply_vec]

end SymplecticNonSymplecticVF

end PreservedSymplecticAndPoincare

end Papers.arxiv_1711_04629

end
