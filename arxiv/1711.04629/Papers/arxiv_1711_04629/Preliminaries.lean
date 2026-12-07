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

public import PaperLib.Geometry.Manifold.PoissonManifold.Symplectic
public import Papers.arxiv_1711_04629.Defs
public import TauCeti.Geometry.Manifold.DifferentialForm.Poincare
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Basic

import TauCeti.Analysis.Calculus.DifferentialForm.Poincare
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz

/-!
# Preliminaries on Non-Abelian Lie Algebras and Generalized Covariant Hamilton Systems

This module formalizes the preliminary algebraic and geometric results of Gen Wang's paper
*"On non-Abelian Lie Bracket of Generalized Covariant Hamilton Systems"* (`arXiv:1711.04629v4`):

1. **Non-Abelian Lie algebras and structure constants**: equivalence between `IsLieAlgebraDe1`
   and Mathlib's `LieAlgebra` (`isLieAlgebraDe1_of_lieAlgebra`,
   `apply_self_eq_zero_of_isLieAlgebraDe1`, `lieRingOfIsLieAlgebraDe1`,
   `lieAlgebraOfIsLieAlgebraDe1`), antisymmetry and Jacobi identities for structure constants
   (`structureConstants_antisymm`, `structureConstants_jacobi`,
   `structureConstants_eq_zero_of_commute`), derivation commutator contraction with structural
   derivatives (`lie_derivation_apply_structuralDeriv`), Lie derivatives of functions and vector
   fields (`lieDeriv_ofFunction_eq`, `lieAlgebroid_tangent_bracket_eq_mlieBracket`), and local
   Poincaré lemmas on balls (`poincare_ball_lemma`) and manifolds (`poincare_manifold_lemma`).
2. **Canonical cotangent symplectic form and covariant Hamilton dynamics**: closedness,
   nondegeneracy, and coordinate evaluation of `canonicalCotangentSymplecticForm`
   (`isClosed_canonicalCotangentSymplecticForm`, `isSymplectic_canonicalCotangentSymplecticForm`,
   `canonicalCotangentSymplecticForm_eval₂_apply`), decomposition and energy conservation of the
   covariant time derivative (`covariantTimeDeriv_eq_nghs_add_wDynamics`,
   `covariantTimeDeriv_self`), symplectic realization of non-symplectic vector fields
   (`symplectic_nonSymplecticVectorField_pairing`, `interior_nonSymplecticVectorField_symplectic`,
   `lieDeriv_nonSymplecticVectorField_symplectic`), generalized force and antisymmetric
   tensor sum identities (`generalizedForce_eq`, `gchs_force_pairing`,
   `gchs_energy_conservation_sum`, `gchs_velocity_force`), and second-order covariant time
   operators and canonical Hamilton/geodesic equations (`covariantTimeOp_sq_apply`,
   `covariantTimeDeriv_twice_eq`, `covariantMomentum_eq`, `covariantMomentum_second_order`,
   `general_geodesic_equations`).

## Source correspondence

- `main.tex` (`arXiv:1711.04629v4`):
  - Section 1.1: Definition 1, Lemma 1, Theorem 1,
    and Theorem 2 (`\label{t5}`, Poincaré's lemma).
  - Section 1.2: `\eqref{e2}`, `\eqref{eq1}`, Corollary 1, Corollary 2, and `\eqref{e1}`
    (canonical cotangent symplectic form, generalized covariant
    Hamilton systems, non-symplectic vector field pairing and Cartan formulas, generalized
    conservative force identities, second-order covariant time derivative invariance, and general
    geodesic equations).

## Formalization notes

Contraction of the canonical symplectic form with a non-symplectic vector field is a smooth
one-form `-(df + f dχ)` whose exterior derivative (Lie derivative) yields the wedge two-form
`-df ∧ dχ` (see `Papers/arxiv_1711_04629/README.md`).
-/

public section

open Bundle Filter Manifold TauCeti VectorField
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_1711_04629

/-! ### Section 1.1: Non-Abelian Lie Algebras, Structure Constants, and Poincaré's Lemma -/

section LieAlgebraTheory

/-- Every Mathlib `LieAlgebra F g` over a field `F` satisfies `IsLieAlgebraDe1 F g`. -/
theorem isLieAlgebraDe1_of_lieAlgebra {F g : Type*} [Field F] [LieRing g] [LieAlgebra F g] :
    IsLieAlgebraDe1 F g := by
  rw [isLieAlgebraDe1_iff]
  refine ⟨fun a b x y z ↦ ?_, fun x y z ↦ ?_, fun x y ↦ (lie_skew x y).symm⟩
  · rw [add_lie, smul_lie, smul_lie]
  · rw [add_assoc, add_comm ⁅z, ⁅x, y⁆⁆ ⁅y, ⁅z, x⁆⁆, ← add_assoc]
    exact lie_jacobi x y z

/-- Over a field `F` with `(2 : F) ≠ 0`, anticommutativity in `IsLieAlgebraDe1 F g` implies
alternating diagonal vanishing `⁅x, x⁆ = 0`. -/
theorem apply_self_eq_zero_of_isLieAlgebraDe1 {F g : Type*} [Field F] [AddCommGroup g]
    [Module F g] [Bracket g g] (h2 : (2 : F) ≠ 0) (hg : IsLieAlgebraDe1 F g) (x : g) :
    ⁅x, x⁆ = 0 := by
  have hskew := ((isLieAlgebraDe1_iff F g).mp hg).2.2 x x
  have hsum : (2 : F) • ⁅x, x⁆ = 0 := by
    rw [two_smul, eq_neg_iff_add_eq_zero.mp hskew]
  have hmul := congrArg ((2 : F)⁻¹ • ·) hsum
  simpa only [smul_zero, inv_smul_smul₀ h2] using hmul

/-- Construct a `LieRing g` instance from `IsLieAlgebraDe1 F g` and alternating diagonal
vanishing `∀ x : g, ⁅x, x⁆ = 0`. -/
@[instance_reducible, expose] def lieRingOfIsLieAlgebraDe1 {F g : Type*} [Field F] [AddCommGroup g]
    [Module F g] [Bracket g g] (hg : IsLieAlgebraDe1 F g) (hself : ∀ x : g, ⁅x, x⁆ = 0) :
    LieRing g where
  add_lie x y z := by
    have h := ((isLieAlgebraDe1_iff F g).mp hg).1 1 1 x y z
    simpa only [one_smul] using h
  lie_add x y z := by
    have hbilin := ((isLieAlgebraDe1_iff F g).mp hg).1
    have hskew := ((isLieAlgebraDe1_iff F g).mp hg).2.2
    rw [hskew x (y + z), hskew x y, hskew x z]
    have h := hbilin 1 1 y z x
    simp only [one_smul] at h
    rw [h, neg_add]
  lie_self := hself
  leibniz_lie x y z := by
    have hbilin := ((isLieAlgebraDe1_iff F g).mp hg).1
    have hjac := ((isLieAlgebraDe1_iff F g).mp hg).2.1 x y z
    have hskew := ((isLieAlgebraDe1_iff F g).mp hg).2.2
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

/-- Construct a `LieAlgebra F g` instance from `IsLieAlgebraDe1 F g` and alternating diagonal
vanishing `∀ x : g, ⁅x, x⁆ = 0`, without `letI`. -/
@[instance_reducible, expose] def lieAlgebraOfIsLieAlgebraDe1 {F g : Type*} [Field F]
    [AddCommGroup g] [Module F g] [Bracket g g] (hg : IsLieAlgebraDe1 F g)
    (hself : ∀ x : g, ⁅x, x⁆ = 0) :
    @LieAlgebra F g _ (lieRingOfIsLieAlgebraDe1 hg hself) :=
  @LieAlgebra.mk F g _ (lieRingOfIsLieAlgebraDe1 hg hself) ‹Module F g› fun t x y ↦ by
    have hbilin := ((isLieAlgebraDe1_iff F g).mp hg).1
    have hskew := ((isLieAlgebraDe1_iff F g).mp hg).2.2
    change ⁅x, t • y⁆ = t • ⁅x, y⁆
    rw [hskew x (t • y), hskew x y]
    have h := hbilin t 0 y y x
    simp only [zero_smul, add_zero] at h
    rw [h, smul_neg]

/-- Antisymmetry `c_{ij}^k + c_{ji}^k = 0` of Lie algebra structure constants. -/
theorem structureConstants_antisymm {R G ι : Type*} [CommRing R] [LieRing G] [LieAlgebra R G]
    (b : Module.Basis ι R G) (i j k : ι) :
    structureConstants b i j k + structureConstants b j i k = 0 := by
  simp only [structureConstants_apply, ← lie_skew (b i) (b j), map_neg, Finsupp.coe_neg,
    Pi.neg_apply, neg_add_cancel]

/-- Jacobi identity for Lie algebra structure constants:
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

/-- Structure constants vanish identically on an Abelian basis where `[b i, b j] = 0`. -/
theorem structureConstants_eq_zero_of_commute {R G ι : Type*} [CommRing R] [LieRing G]
    [LieAlgebra R G] (b : Module.Basis ι R G)
    (h : ∀ i j : ι, ⁅b i, b j⁆ = 0) (i j k : ι) :
    structureConstants b i j k = 0 := by
  rw [structureConstants_apply, h i j, map_zero, Finsupp.coe_zero, Pi.zero_apply]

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

end LieAlgebraTheory

/-! ### Section 1.2: Canonical Symplectic Form and Generalized Covariant Hamilton Systems -/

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

section CotangentSymplecticEval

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

end CotangentSymplecticEval

section CovariantTimeAndSymplectic

/-- Diagonal vanishing `covariantTimeDeriv hB χ H H = 0` (energy conservation along the
generalized covariant Hamilton system). -/
theorem covariantTimeDeriv_self
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {B : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯}
    (hB : B.IsPoissonBracket) (χ H : C^∞⟮I, M; ℝ⟯) :
    covariantTimeDeriv hB χ H H = 0 := by
  rw [covariantTimeDeriv_apply, hB.apply_self, zero_add, mul_comm H (B χ H), sub_self]

section ManifoldCovariantTime

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]

/-- Decomposition of the covariant time derivative into the non-Hamiltonian time derivation
`nghsTimeDeriv hB χ H` and the W-dynamics scalar multiplication `wDynamics hB χ H * f`. -/
theorem covariantTimeDeriv_eq_nghs_add_wDynamics
    {B : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯}
    (hB : B.IsPoissonBracket) (χ H f : C^∞⟮I, M; ℝ⟯) :
    covariantTimeDeriv hB χ H f = nghsTimeDeriv hB χ H f + wDynamics hB χ H * f := by
  rw [covariantTimeDeriv_apply, nghsTimeDeriv_apply, wDynamics_eq_bracket_chi,
    hB.skew χ H, mul_neg, sub_neg_eq_add, mul_comm f (B H χ), add_assoc]

/-- The covariant time derivative operator `covariantTimeDeriv hB χ H` equals the algebraic
covariant time operator `covariantTimeOp (nghsTimeDeriv hB χ H) (wDynamics hB χ H)`. -/
theorem covariantTimeDeriv_eq_covariantTimeOp
    {B : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯}
    (hB : B.IsPoissonBracket) (χ H : C^∞⟮I, M; ℝ⟯) :
    covariantTimeDeriv hB χ H = covariantTimeOp (nghsTimeDeriv hB χ H) (wDynamics hB χ H) := by
  ext1 f
  rw [covariantTimeOp_apply]
  exact covariantTimeDeriv_eq_nghs_add_wDynamics hB χ H f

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

end ManifoldCovariantTime

end CovariantTimeAndSymplectic

/-! ### Generalized Force, Antisymmetric Tensor Sums, and Second-Order Covariant Equations -/

section AlgebraicDynamics

/-- Expansion `generalizedForce X χ H k = -(X k H + structuralDeriv X χ k * H)` of the
generalized conservative force component. -/
theorem generalizedForce_eq {A ι : Type*} [CommRing A] [Algebra ℝ A]
    (X : ι → Derivation ℝ A A) (χ H : A) (k : ι) :
    generalizedForce X χ H k = -(X k H + structuralDeriv X χ k * H) := by
  rw [generalizedForce_apply, covariantDerivOp_apply, structuralDeriv_apply]

section FiniteSumIdentities

variable {A ι : Type*} [CommRing A] [Algebra ℝ A] [Fintype ι]

/-- Rewriting the GCHS pairing `∑ i j, J_{ij} D_i H D_j f` in terms of the generalized force
`F_i = -D_i H`: `∑ i j, J_{ij} D_i H D_j f = ∑ i j, F_i J_{ji} D_j f`. -/
theorem gchs_force_pairing (J : ι → ι → A) (hJ : ∀ i j : ι, J i j = -J j i)
    (X : ι → Derivation ℝ A A) (χ H f : A) :
    ∑ i : ι, ∑ j : ι, J i j * covariantDerivOp X χ i H * covariantDerivOp X χ j f =
      ∑ i : ι, ∑ j : ι, generalizedForce X χ H i * J j i * covariantDerivOp X χ j f := by
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [generalizedForce_apply, hJ i j]
  ring

/-- Energy conservation sum identity `∑ i j, J_{ij} D_i H D_j H = 0` for an antisymmetric
structure tensor `J`. -/
theorem gchs_energy_conservation_sum (J : ι → ι → A) (hJ : ∀ i j : ι, J i j = -J j i)
    (X : ι → Derivation ℝ A A) (χ H : A) :
    ∑ i : ι, ∑ j : ι, J i j * covariantDerivOp X χ i H * covariantDerivOp X χ j H = 0 := by
  set S : A := ∑ i : ι, ∑ j : ι, J i j * covariantDerivOp X χ i H * covariantDerivOp X χ j H
  have hswap : S = -S := by
    calc S
        = ∑ j : ι, ∑ i : ι, J i j * covariantDerivOp X χ i H * covariantDerivOp X χ j H :=
            Finset.sum_comm
      _ = ∑ i : ι, ∑ j : ι, J j i * covariantDerivOp X χ j H * covariantDerivOp X χ i H := rfl
      _ = ∑ i : ι, ∑ j : ι, -(J i j * covariantDerivOp X χ i H * covariantDerivOp X χ j H) := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hJ j i]
            ring
      _ = -S := by simp only [Finset.sum_neg_distrib, S]
  have h2 : (2 : ℝ) • S = 0 := by
    rw [two_smul, eq_neg_iff_add_eq_zero.mp hswap]
  have hmul := congrArg ((2 : ℝ)⁻¹ • ·) h2
  simpa only [smul_zero, inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)] using hmul

/-- Force form of the energy conservation sum identity `∑ i j, J_{ij} F_i F_j = 0`. -/
theorem gchs_force_energy_conservation_sum (J : ι → ι → A) (hJ : ∀ i j : ι, J i j = -J j i)
    (X : ι → Derivation ℝ A A) (χ H : A) :
    ∑ i : ι, ∑ j : ι, J i j * generalizedForce X χ H i * generalizedForce X χ H j = 0 := by
  have heq :
      ∑ i : ι, ∑ j : ι, J i j * generalizedForce X χ H i * generalizedForce X χ H j =
        ∑ i : ι, ∑ j : ι, J i j * covariantDerivOp X χ i H * covariantDerivOp X χ j H := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [generalizedForce_apply]
    ring
  rw [heq, gchs_energy_conservation_sum J hJ X χ H]

/-- Velocity-force identity `∑ j, J_{ij} D_j H = ∑ j, J_{ji} F_j` for an antisymmetric
structure tensor `J`. -/
theorem gchs_velocity_force (J : ι → ι → A) (hJ : ∀ i j : ι, J i j = -J j i)
    (X : ι → Derivation ℝ A A) (χ H : A) (i : ι) :
    ∑ j : ι, J i j * covariantDerivOp X χ j H =
      ∑ j : ι, J j i * generalizedForce X χ H j := by
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [generalizedForce_apply, hJ i j]
  ring

end FiniteSumIdentities

/-- Second-order covariant time operator expansion:
`(d/dt + w)^2 f = d^2 f / dt^2 + 2 w (df/dt) + (w^2 + dw/dt) f`. -/
theorem covariantTimeOp_sq_apply {A : Type*} [CommRing A] [Algebra ℝ A]
    (dt : Derivation ℝ A A) (w f : A) :
    covariantTimeOp dt w (covariantTimeOp dt w f) =
      dt (dt f) + 2 * w * dt f + secondOrderBeta dt w * f := by
  rw [covariantTimeOp_apply, covariantTimeOp_apply, map_add, dt.leibniz w f,
    smul_eq_mul, smul_eq_mul, secondOrderBeta_apply]
  ring

/-- Second-order covariant time derivative on a Poisson-W manifold:
`D_t^2 f = d^2 f / dt^2 + 2 w (df/dt) + β f` where `d/dt = nghsTimeDeriv hB χ H` and
`w = wDynamics hB χ H`. -/
theorem covariantTimeDeriv_twice_eq
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
    {B : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯}
    (hB : B.IsPoissonBracket) (χ H f : C^∞⟮I, M; ℝ⟯) :
    covariantTimeDeriv hB χ H (covariantTimeDeriv hB χ H f) =
      nghsTimeDeriv hB χ H (nghsTimeDeriv hB χ H f) +
        2 * wDynamics hB χ H * nghsTimeDeriv hB χ H f +
        secondOrderBeta (nghsTimeDeriv hB χ H) (wDynamics hB χ H) * f := by
  rw [covariantTimeDeriv_eq_covariantTimeOp, covariantTimeOp_sq_apply]

/-- Covariant canonical momentum equation `D_t p_k = -D_k H + p_k w` under `dp_k/dt = -D_k H`. -/
theorem covariantMomentum_eq {A ι : Type*} [CommRing A] [Algebra ℝ A]
    (dt : Derivation ℝ A A) (w : A) (p : ι → A) (X : ι → Derivation ℝ A A)
    (χ H : A) (k : ι) (hp : dt (p k) = -covariantDerivOp X χ k H) :
    covariantTimeOp dt w (p k) = -covariantDerivOp X χ k H + p k * w := by
  rw [covariantTimeOp_apply, hp, mul_comm w (p k)]

/-- Second-order covariant canonical momentum equation: applying the covariant time operator to
`-D_k H + p_k w` yields `d^2 p_k / dt^2 + 2 w (dp_k/dt) + β p_k`. -/
theorem covariantMomentum_second_order {A ι : Type*} [CommRing A] [Algebra ℝ A]
    (dt : Derivation ℝ A A) (w : A) (p : ι → A) (X : ι → Derivation ℝ A A)
    (χ H : A) (k : ι) (hp : dt (p k) = -covariantDerivOp X χ k H) :
    covariantTimeOp dt w (-covariantDerivOp X χ k H + p k * w) =
      dt (dt (p k)) + 2 * w * dt (p k) + secondOrderBeta dt w * p k := by
  rw [← covariantMomentum_eq dt w p X χ H k hp, covariantTimeOp_sq_apply]

/-- Second-order invariant form of the general geodesic equation and covariant canonical
Hamilton equations in coordinates `x` and momenta `p`. -/
theorem general_geodesic_equations {A ι : Type*} [CommRing A] [Algebra ℝ A]
    (dt : Derivation ℝ A A) (w : A) (x p : ι → A) :
    (∀ i : ι, covariantTimeOp dt w (covariantTimeOp dt w (x i)) =
      dt (dt (x i)) + 2 * w * dt (x i) + secondOrderBeta dt w * x i) ∧
    (∀ k : ι, covariantTimeOp dt w (covariantTimeOp dt w (p k)) =
      dt (dt (p k)) + 2 * w * dt (p k) + secondOrderBeta dt w * p k) :=
  ⟨fun i ↦ covariantTimeOp_sq_apply dt w (x i), fun k ↦ covariantTimeOp_sq_apply dt w (p k)⟩

end AlgebraicDynamics

end Papers.arxiv_1711_04629

end
