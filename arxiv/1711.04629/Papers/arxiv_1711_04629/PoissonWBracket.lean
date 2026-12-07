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

public import Papers.arxiv_1711_04629.Defs

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Generalized Poisson-W Bracket and Non-Symplectic Vector Fields

This module develops the algebraic and differential-geometric properties of the generalized
Poisson-W bracket (GPWB) and non-symplectic vector fields on a Poisson-W manifold `(M, B, χ)`,
formalizing Section 1.3 of Gen Wang's paper *"On non-Abelian Lie Bracket of Generalized Covariant
Hamilton Systems"* (`arXiv:1711.04629v4`).

## Main declarations

- **Non-symplectic vector fields**: `nonSymplecticVectorField_add`,
  `nonSymplecticVectorField_smul`, `nonSymplecticVectorField_one`.
- **Algebraic structure of the GPWB**: `gpwb_eq_ghs_add_xChiPairing`, `xChiPairing_skew`,
  `gpwb_skew`, `gpwb_bilinear_left`, `gpwb_bilinear_right`, `gpwb_jacobiator_eq`,
  `gpwb_isJacobiBracket_iff`, `gpwb_mul_left_eq_add_xChiPairing`, `gpwb_mul_right`,
  `gpwb_mul_left`, `gpwb_eq_zero_iff`.
- **Pointwise bivector, low-dimensional Jacobi identities, and Lie-derivative identities**:
  `gpwb_eq_bivectorAt_add_pointwise`, `gpwb_jacobi_of_finrank_eq_two`,
  `gpwb_isJacobiBracket_of_finrank_eq_two`, `gpwb_jacobi_of_finrank_le_three`,
  `gpwb_isJacobiBracket_of_finrank_le_three`, `gpwb_eq_vectorFieldDerivation_sub`,
  `gpwb_eq_lieDeriv_sub`, `lieDeriv_eq_of_gpwb_eq_zero`.
- **Lie bracket of non-symplectic vector fields**: `mlieBracket_nonSymplecticVectorField`,
  `mlieBracket_nonSymplecticVectorField_self`, `mlieBracket_nonSymplecticVectorField_skew`,
  `mlieBracket_nonSymplecticVectorField_apply_hamiltonian`, `hamiltonianBracket_sub_eq`.

## Source correspondence

- `main.tex` (`arXiv:1711.04629v4`), Section 1.3:
  - Definition 2: `nonSymplecticVectorField_add`, `nonSymplecticVectorField_smul`,
    `nonSymplecticVectorField_one`.
  - Analytic bivector expansion and Theorem 3: `gpwb_eq_bivectorAt_add_pointwise`,
    `gpwb_eq_ghs_add_xChiPairing`, `xChiPairing_skew`, `gpwb_skew`.
  - Lie-derivative identity: `gpwb_eq_vectorFieldDerivation_sub`, `gpwb_eq_lieDeriv_sub`,
    `lieDeriv_eq_of_gpwb_eq_zero`.
  - Theorem 4: `gpwb_bilinear_left`, `gpwb_bilinear_right`, `gpwb_jacobiator_eq`,
    `gpwb_jacobi_of_finrank_eq_two`, `gpwb_isJacobiBracket_of_finrank_eq_two`,
    `gpwb_jacobi_of_finrank_le_three`, `gpwb_isJacobiBracket_of_finrank_le_three`,
    `gpwb_isJacobiBracket_iff`, `gpwb_mul_left_eq_add_xChiPairing`, `gpwb_mul_left`,
    `gpwb_mul_right`, `gpwb_eq_zero_iff`.
  - Theorem 5 and Hamiltonian commutator expansion:
    `mlieBracket_nonSymplecticVectorField`, `mlieBracket_nonSymplecticVectorField_self`,
    `mlieBracket_nonSymplecticVectorField_skew`,
    `mlieBracket_nonSymplecticVectorField_apply_hamiltonian`, `hamiltonianBracket_sub_eq`.

## Formalization notes

- The cyclic Jacobi identity for the GPWB holds in general if and only if the Plücker-type term
  `B f g * B χ h + B g h * B χ f + B h f * B χ g` vanishes (in particular, unconditionally on
  manifolds of dimension at most three).
- In the difference of Hamiltonian and non-symplectic vector field commutators acting on a
  Hamiltonian `H`, the sign of `[X_f, X_g] H - [X_f^M, X_g^M] H` is positive (`+2w X_f g + ...`);
  see `Papers/arxiv_1711_04629/README.md`.
-/

public section

open Bundle Manifold VectorField TauCeti
open scoped ContDiff Manifold

namespace Papers.arxiv_1711_04629

/-! ### Non-Symplectic Vector Fields -/

section NonSymplecticVectorFields

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {B : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯}

/-- Additivity of the non-symplectic vector field map `f ↦ X_f + f • X_χ`. -/
theorem nonSymplecticVectorField_add (hB : B.IsPoissonBracket) (χ f g : C^∞⟮I, M; ℝ⟯) :
    nonSymplecticVectorField hB χ (f + g) =
      nonSymplecticVectorField hB χ f + nonSymplecticVectorField hB χ g :=
  (nonSymplecticVectorField hB χ).map_add f g

/-- Real scalar homogeneity of the non-symplectic vector field map `f ↦ X_f + f • X_χ`. -/
theorem nonSymplecticVectorField_smul (hB : B.IsPoissonBracket) (χ : C^∞⟮I, M; ℝ⟯) (r : ℝ)
    (f : C^∞⟮I, M; ℝ⟯) :
    nonSymplecticVectorField hB χ (r • f) = r • nonSymplecticVectorField hB χ f :=
  (nonSymplecticVectorField hB χ).map_smul r f

/-- The non-symplectic vector field of the unit constant function `1` is `X_χ`. -/
theorem nonSymplecticVectorField_one (hB : B.IsPoissonBracket) (χ : C^∞⟮I, M; ℝ⟯) :
    nonSymplecticVectorField hB χ 1 = hB.hamiltonianVectorField χ := by
  rw [nonSymplecticVectorField_apply, hB.hamiltonianVectorField_one, zero_add, one_smul]

end NonSymplecticVectorFields

/-! ### Algebraic Structure of the Generalized Poisson-W Bracket -/

section AlgebraicGPWBProperties

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- Skew-symmetry of the structural pairing `xChiPairing B χ f g = f * B χ g - g * B χ f`. -/
theorem xChiPairing_skew
    (B : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯)
    (χ f g : C^∞⟮I, M; ℝ⟯) :
    xChiPairing B χ f g = -xChiPairing B χ g f := by
  rw [xChiPairing_apply, xChiPairing_apply, neg_sub]

variable {B : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯}

/-- Decomposition of the generalized Poisson-W bracket into the underlying Poisson bracket plus
the antisymmetric structural pairing `xChiPairing B χ f g`. -/
theorem gpwb_eq_ghs_add_xChiPairing (hB : B.IsPoissonBracket) (χ f g : C^∞⟮I, M; ℝ⟯) :
    gpwb hB χ f g = B f g + xChiPairing B χ f g :=
  gpwb_eq_add_xChiPairing hB χ f g

/-- Skew-symmetry `gpwb hB χ f g = -gpwb hB χ g f` of the generalized Poisson-W bracket. -/
theorem gpwb_skew (hB : B.IsPoissonBracket) (χ f g : C^∞⟮I, M; ℝ⟯) :
    gpwb hB χ f g = -gpwb hB χ g f := by
  rw [gpwb_eq_ghs_add_xChiPairing, gpwb_eq_ghs_add_xChiPairing, hB.skew f g,
    xChiPairing_skew B χ f g, neg_add]

/-- Left `ℝ`-bilinearity of the generalized Poisson-W bracket. -/
theorem gpwb_bilinear_left (hB : B.IsPoissonBracket) (χ : C^∞⟮I, M; ℝ⟯) (a b : ℝ)
    (f g h : C^∞⟮I, M; ℝ⟯) :
    gpwb hB χ (a • f + b • g) h = a • gpwb hB χ f h + b • gpwb hB χ g h := by
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]

/-- Right `ℝ`-bilinearity of the generalized Poisson-W bracket. -/
theorem gpwb_bilinear_right (hB : B.IsPoissonBracket) (χ : C^∞⟮I, M; ℝ⟯) (a b : ℝ)
    (f g h : C^∞⟮I, M; ℝ⟯) :
    gpwb hB χ f (a • g + b • h) = a • gpwb hB χ f g + b • gpwb hB χ f h := by
  simp only [map_add, map_smul]

/-- Exact cyclic Jacobiator identity for the generalized Poisson-W bracket:
`{f, {g, h}} + {g, {h, f}} + {h, {f, g}} = B f g * B χ h + B g h * B χ f + B h f * B χ g`. -/
theorem gpwb_jacobiator_eq (hB : B.IsPoissonBracket) (χ f g h : C^∞⟮I, M; ℝ⟯) :
    gpwb hB χ f (gpwb hB χ g h) + gpwb hB χ g (gpwb hB χ h f) +
      gpwb hB χ h (gpwb hB χ f g) =
    B f g * B χ h + B g h * B χ f + B h f * B χ g := by
  have hj0 : B f (B g h) + B g (B h f) + B h (B f g) = 0 := hB.jacobi f g h
  have hj1 : B χ (B g h) + B g (B h χ) + B h (B χ g) = 0 := hB.jacobi χ g h
  have hj2 : B χ (B h f) + B h (B f χ) + B f (B χ h) = 0 := hB.jacobi χ h f
  have hj3 : B χ (B f g) + B f (B g χ) + B g (B χ f) = 0 := hB.jacobi χ f g
  have hs1 : B h χ = -B χ h := hB.skew h χ
  have hs2 : B f χ = -B χ f := hB.skew f χ
  have hs3 : B g χ = -B χ g := hB.skew g χ
  have hs4 : B f h = -B h f := hB.skew f h
  have hs5 : B g f = -B f g := hB.skew g f
  have hs6 : B h g = -B g h := hB.skew h g
  have hc1 : B χ (B g h) = B g (B χ h) - B h (B χ g) := by
    rw [hs1, map_neg] at hj1
    linear_combination hj1
  have hc2 : B χ (B h f) = B h (B χ f) - B f (B χ h) := by
    rw [hs2, map_neg] at hj2
    linear_combination hj2
  have hc3 : B χ (B f g) = B f (B χ g) - B g (B χ f) := by
    rw [hs3, map_neg] at hj3
    linear_combination hj3
  simp only [gpwb_apply, map_sub, map_add, hB.leibniz_right, hs4, hs5, hs6, hc1, hc2, hc3]
  linear_combination hj0

/-- Right modified Leibniz rule for the generalized Poisson-W bracket. -/
theorem gpwb_mul_right (hB : B.IsPoissonBracket) (χ f g h : C^∞⟮I, M; ℝ⟯) :
    gpwb hB χ f (g * h) =
      g * gpwb hB χ f h + h * gpwb hB χ f g - g * h * gpwb hB χ f 1 := by
  simp only [gpwb_apply, hB.leibniz_right, hB.apply_one_right]
  ring

/-- Left modified Leibniz rule for the generalized Poisson-W bracket. -/
theorem gpwb_mul_left (hB : B.IsPoissonBracket) (χ f g h : C^∞⟮I, M; ℝ⟯) :
    gpwb hB χ (f * g) h =
      f * gpwb hB χ g h + g * gpwb hB χ f h - f * g * gpwb hB χ 1 h := by
  rw [gpwb_skew hB χ (f * g) h, gpwb_mul_right hB χ h f g, gpwb_skew hB χ h g,
    gpwb_skew hB χ h f, gpwb_skew hB χ h 1]
  ring

/-- Characterization of when the generalized Poisson-W bracket defines an algebraic Jacobi
bracket: `gpwb hB χ` is a Jacobi bracket if and only if the cyclic Plücker-type expression
`B f g * B χ h + B g h * B χ f + B h f * B χ g` vanishes for all smooth functions `f, g, h`. -/
theorem gpwb_isJacobiBracket_iff (hB : B.IsPoissonBracket) (χ : C^∞⟮I, M; ℝ⟯) :
    (gpwb hB χ).IsJacobiBracket ↔
      ∀ f g h : C^∞⟮I, M; ℝ⟯, B f g * B χ h + B g h * B χ f + B h f * B χ g = 0 := by
  rw [LinearMap.isJacobiBracket_iff_leibniz]
  have hself : ∀ f : C^∞⟮I, M; ℝ⟯, gpwb hB χ f f = 0 := fun f ↦ by
    rw [gpwb_apply, hB.apply_self f, zero_add, sub_self]
  have hleib : ∀ f g h : C^∞⟮I, M; ℝ⟯, gpwb hB χ f (g * h) =
      g * gpwb hB χ f h + h * gpwb hB χ f g - g * h * gpwb hB χ f 1 :=
    fun f g h ↦ gpwb_mul_right hB χ f g h
  refine ⟨fun ⟨_, hjac, _⟩ f g h ↦ ?_, fun hpl ↦ ⟨hself, fun f g h ↦ ?_, hleib⟩⟩
  · rw [← gpwb_jacobiator_eq hB χ f g h]
    exact hjac f g h
  · rw [gpwb_jacobiator_eq hB χ f g h]
    exact hpl f g h

/-- Product-argument decomposition of the generalized Poisson-W bracket into the underlying Poisson
bracket and `xChiPairing`. -/
theorem gpwb_mul_left_eq_add_xChiPairing (hB : B.IsPoissonBracket) (χ f g h : C^∞⟮I, M; ℝ⟯) :
    gpwb hB χ (f * g) h = B (f * g) h + xChiPairing B χ (f * g) h :=
  gpwb_eq_ghs_add_xChiPairing hB χ (f * g) h

/-- Vanishing of the generalized Poisson-W bracket `{f, g} = 0` is equivalent to
`B f g = xChiPairing B χ g f`. -/
theorem gpwb_eq_zero_iff (hB : B.IsPoissonBracket) (χ f g : C^∞⟮I, M; ℝ⟯) :
    gpwb hB χ f g = 0 ↔ B f g = xChiPairing B χ g f := by
  rw [gpwb_eq_ghs_add_xChiPairing, xChiPairing_skew B χ f g, ← sub_eq_add_neg, sub_eq_zero]

end AlgebraicGPWBProperties

/-! ### Pointwise Bivector, Two-Dimensional Jacobi Identity, and Vector-Field Commutators -/

section GeometricGPWBProperties

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {B : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯}

/-- Pointwise evaluation of the generalized Poisson-W bracket in terms of the Poisson bivector
`hB.bivectorAt x` applied to the differentials of `f`, `g`, and `χ`. -/
theorem gpwb_eq_bivectorAt_add_pointwise (hB : B.IsPoissonBracket) (χ f g : C^∞⟮I, M; ℝ⟯)
    (x : M) :
    (gpwb hB χ f g) x =
      hB.bivectorAt x (mvfderiv I f x) (mvfderiv I g x) +
        f x * hB.bivectorAt x (mvfderiv I χ x) (mvfderiv I g x) -
        g x * hB.bivectorAt x (mvfderiv I χ x) (mvfderiv I f x) := by
  rw [gpwb_apply, ContMDiffMap.coe_sub, Pi.sub_apply, ContMDiffMap.coe_add, Pi.add_apply,
    ContMDiffMap.coe_mul, Pi.mul_apply, ContMDiffMap.coe_mul, Pi.mul_apply,
    hB.bivectorAt_mvfderiv f g x, hB.bivectorAt_mvfderiv χ g x, hB.bivectorAt_mvfderiv χ f x]

open Module in
/-- On a two-dimensional manifold (`finrank ℝ E = 2`), the generalized Poisson-W bracket satisfies
the cyclic Jacobi identity identically. -/
theorem gpwb_jacobi_of_finrank_eq_two (hdim : finrank ℝ E = 2)
    (hB : B.IsPoissonBracket) (χ f g h : C^∞⟮I, M; ℝ⟯) :
    gpwb hB χ f (gpwb hB χ g h) + gpwb hB χ g (gpwb hB χ h f) +
      gpwb hB χ h (gpwb hB χ f g) = 0 := by
  ext x
  rw [gpwb_jacobiator_eq, ContMDiffMap.coe_add, Pi.add_apply, ContMDiffMap.coe_add, Pi.add_apply,
    ContMDiffMap.coe_mul, Pi.mul_apply, ContMDiffMap.coe_mul, Pi.mul_apply,
    ContMDiffMap.coe_mul, Pi.mul_apply, ContMDiffMap.coe_zero, Pi.zero_apply]
  have hdim' : finrank ℝ (TangentSpace I x →L[ℝ] ℝ) = 2 := by
    have h1 : finrank ℝ (TangentSpace I x) = finrank ℝ (Dual ℝ (TangentSpace I x)) :=
      (Free.chooseBasis ℝ (TangentSpace I x)).toDualEquiv.finrank_eq
    have h2 : finrank ℝ (Dual ℝ (TangentSpace I x)) = finrank ℝ (TangentSpace I x →L[ℝ] ℝ) :=
      (LinearMap.toContinuousLinearMap :
        ((TangentSpace I x) →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (TangentSpace I x →L[ℝ] ℝ)).finrank_eq
    exact h2.symm.trans (h1.symm.trans hdim)
  let b := finBasisOfFinrankEq ℝ (TangentSpace I x →L[ℝ] ℝ) hdim'
  have hpair : ∀ u v : C^∞⟮I, M; ℝ⟯,
      B u v x = (b.repr (mvfderiv I u x) 0 * b.repr (mvfderiv I v x) 1 -
        b.repr (mvfderiv I u x) 1 * b.repr (mvfderiv I v x) 0) *
        hB.bivectorAt x (b 0) (b 1) := by
    intro u v
    conv_lhs =>
      rw [← hB.bivectorAt_mvfderiv u v x, ← b.sum_repr (mvfderiv I u x),
        ← b.sum_repr (mvfderiv I v x), Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
        hB.bivectorAt_self, hB.bivectorAt_skew x (b 1) (b 0)]
    ring
  rw [hpair f g, hpair χ h, hpair g h, hpair χ f, hpair h f, hpair χ g]
  ring

open Module in
/-- On a two-dimensional manifold (`finrank ℝ E = 2`), the generalized Poisson-W bracket is an
algebraic Jacobi bracket on `C^∞⟮I, M; ℝ⟯`. -/
theorem gpwb_isJacobiBracket_of_finrank_eq_two (hdim : finrank ℝ E = 2)
    (hB : B.IsPoissonBracket) (χ : C^∞⟮I, M; ℝ⟯) :
    (gpwb hB χ).IsJacobiBracket := by
  rw [gpwb_isJacobiBracket_iff]
  intro f g h
  rw [← gpwb_jacobiator_eq hB χ f g h]
  exact gpwb_jacobi_of_finrank_eq_two hdim hB χ f g h

open Module in
/-- On a manifold of dimension at most three (`finrank ℝ E ≤ 3`), the generalized Poisson-W
bracket satisfies the cyclic Jacobi identity identically. -/
theorem gpwb_jacobi_of_finrank_le_three (hdim : finrank ℝ E ≤ 3)
    (hB : B.IsPoissonBracket) (χ f g h : C^∞⟮I, M; ℝ⟯) :
    gpwb hB χ f (gpwb hB χ g h) + gpwb hB χ g (gpwb hB χ h f) +
      gpwb hB χ h (gpwb hB χ f g) = 0 := by
  ext x
  rw [gpwb_jacobiator_eq, ContMDiffMap.coe_add, Pi.add_apply, ContMDiffMap.coe_add, Pi.add_apply,
    ContMDiffMap.coe_mul, Pi.mul_apply, ContMDiffMap.coe_mul, Pi.mul_apply,
    ContMDiffMap.coe_mul, Pi.mul_apply, ContMDiffMap.coe_zero, Pi.zero_apply]
  set n := finrank ℝ (TangentSpace I x →L[ℝ] ℝ)
  have hdim' : n ≤ 3 := by
    have h1 : finrank ℝ (TangentSpace I x) = finrank ℝ (Dual ℝ (TangentSpace I x)) :=
      (Free.chooseBasis ℝ (TangentSpace I x)).toDualEquiv.finrank_eq
    have h2 : finrank ℝ (Dual ℝ (TangentSpace I x)) = n :=
      (LinearMap.toContinuousLinearMap :
        ((TangentSpace I x) →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (TangentSpace I x →L[ℝ] ℝ)).finrank_eq
    exact (h2.symm.trans h1.symm).trans_le hdim
  let b := finBasisOfFinrankEq ℝ (TangentSpace I x →L[ℝ] ℝ) rfl
  let coord (u : C^∞⟮I, M; ℝ⟯) (i : Fin 3) : ℝ :=
    if hi : i.1 < n then b.repr (mvfderiv I u x) ⟨i.1, hi⟩ else 0
  let biv (i j : Fin 3) : ℝ :=
    if hi : i.1 < n then
      if hj : j.1 < n then hB.bivectorAt x (b ⟨i.1, hi⟩) (b ⟨j.1, hj⟩) else 0
    else 0
  have hsum_ext : ∀ G : Fin 3 → ℝ, (∀ i : Fin 3, ¬ i.1 < n → G i = 0) →
      (∑ k : Fin n, G (Fin.castLE hdim' k)) = ∑ i : Fin 3, G i := by
    intro G hG
    rw [← Finset.sum_image (f := G) (s := Finset.univ) (g := Fin.castLE hdim')
      (fun a _ c _ hac ↦ Fin.castLE_injective hdim' hac)]
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ hG i fun hlt ↦ hi ?_
    exact Finset.mem_image.mpr ⟨⟨i.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
  have hbiv_self : ∀ i : Fin 3, biv i i = 0 := fun i ↦ by
    by_cases hi : i.1 < n
    · simp only [biv, hi, ↓reduceDIte, hB.bivectorAt_self]
    · simp only [biv, hi, ↓reduceDIte]
  have hbiv_skew : ∀ i j : Fin 3, biv j i = -biv i j := fun i j ↦ by
    by_cases hi : i.1 < n
    · by_cases hj : j.1 < n
      · simp only [biv, hi, hj, ↓reduceDIte]
        rw [hB.bivectorAt_skew]
      · simp only [biv, hi, hj, ↓reduceDIte, neg_zero]
    · by_cases hj : j.1 < n
      · simp only [biv, hi, hj, ↓reduceDIte, neg_zero]
      · simp only [biv, hi, hj, ↓reduceDIte, neg_zero]
  have hpair : ∀ u v : C^∞⟮I, M; ℝ⟯,
      B u v x =
        (coord u 0 * coord v 1 - coord u 1 * coord v 0) * biv 0 1 +
        (coord u 0 * coord v 2 - coord u 2 * coord v 0) * biv 0 2 +
        (coord u 1 * coord v 2 - coord u 2 * coord v 1) * biv 1 2 := by
    intro u v
    have hBuv : B u v x =
        ∑ i : Fin 3, ∑ j : Fin 3, coord u i * coord v j * biv i j := by
      rw [← hB.bivectorAt_mvfderiv u v x]
      conv_lhs =>
        rw [← b.sum_repr (mvfderiv I u x), ← b.sum_repr (mvfderiv I v x)]
      simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
        FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hsub :
          (∑ k : Fin n, ∑ l : Fin n,
            b.repr (mvfderiv I v x) l *
              (b.repr (mvfderiv I u x) k * hB.bivectorAt x (b k) (b l))) =
          ∑ k : Fin n, ∑ l : Fin n,
            coord u (Fin.castLE hdim' k) * coord v (Fin.castLE hdim' l) *
              biv (Fin.castLE hdim' k) (Fin.castLE hdim' l) := by
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
        simp only [coord, biv, Fin.val_castLE, Fin.is_lt, ↓reduceDIte, Fin.eta]
        ring
      rw [hsub]
      have hinner : ∀ i : Fin 3,
          (∑ l : Fin n,
            coord u i * coord v (Fin.castLE hdim' l) * biv i (Fin.castLE hdim' l)) =
          ∑ j : Fin 3, coord u i * coord v j * biv i j :=
        fun i ↦ hsum_ext (fun j ↦ coord u i * coord v j * biv i j)
          (fun j hj ↦ by
            dsimp only [coord]
            rw [dite_eq_right hj, mul_zero, zero_mul])
      rw [Finset.sum_congr rfl fun k _ ↦ hinner (Fin.castLE hdim' k)]
      exact hsum_ext (fun i ↦ ∑ j : Fin 3, coord u i * coord v j * biv i j)
        (fun i hi ↦ Finset.sum_eq_zero fun j _ ↦ by
          dsimp only [coord]
          rw [dite_eq_right hi, zero_mul, zero_mul])
    rw [hBuv, Fin.sum_univ_three]
    simp only [Fin.sum_univ_three, hbiv_self, hbiv_skew 1 0, hbiv_skew 2 0, hbiv_skew 2 1]
    ring
  rw [hpair f g, hpair χ h, hpair g h, hpair χ f, hpair h f, hpair χ g]
  ring

open Module in
/-- On a manifold of dimension at most three (`finrank ℝ E ≤ 3`), the generalized Poisson-W
bracket is an algebraic Jacobi bracket on `C^∞⟮I, M; ℝ⟯`. -/
theorem gpwb_isJacobiBracket_of_finrank_le_three (hdim : finrank ℝ E ≤ 3)
    (hB : B.IsPoissonBracket) (χ : C^∞⟮I, M; ℝ⟯) :
    (gpwb hB χ).IsJacobiBracket := by
  rw [gpwb_isJacobiBracket_iff]
  intro f g h
  rw [← gpwb_jacobiator_eq hB χ f g h]
  exact gpwb_jacobi_of_finrank_le_three hdim hB χ f g h

/-- Vector-field derivation representation of the generalized Poisson-W bracket:
`{f, g} = X_f^M(g) - (g • X_χ)(f)`. -/
theorem gpwb_eq_vectorFieldDerivation_sub (hB : B.IsPoissonBracket) (χ f g : C^∞⟮I, M; ℝ⟯) :
    gpwb hB χ f g =
      TauCeti.vectorFieldDerivation (nonSymplecticVectorField hB χ f) g -
        TauCeti.vectorFieldDerivation (g • hB.hamiltonianVectorField χ) f := by
  ext x
  rw [gpwb_apply, ContMDiffMap.coe_sub, Pi.sub_apply, ContMDiffMap.coe_sub, Pi.sub_apply,
    ContMDiffMap.coe_add, Pi.add_apply, ContMDiffMap.coe_mul, Pi.mul_apply,
    ContMDiffMap.coe_mul, Pi.mul_apply,
    ContMDiffSection.vectorFieldDerivation_apply_apply,
    ContMDiffSection.vectorFieldDerivation_apply_apply,
    nonSymplecticVectorField_apply_apply, ContMDiffSection.smul_apply,
    map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    hB.mvfderiv_hamiltonianVectorField, hB.mvfderiv_hamiltonianVectorField,
    hB.mvfderiv_hamiltonianVectorField]

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] in
private theorem lieDeriv_ofFunction_eq
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (u : C^∞⟮I, M; ℝ⟯) :
    TauCeti.SmoothForm.lieDeriv X (TauCeti.SmoothForm.ofFunction u) =
      TauCeti.SmoothForm.ofFunction (TauCeti.vectorFieldDerivation X u) := by
  have hvec : ∀ x (v : Fin 0 → TangentSpace I x), Matrix.vecCons (X x) v = ![X x] :=
    fun _ _ ↦ funext fun i ↦ by
      fin_cases i
      rfl
  ext x v
  rw [TauCeti.SmoothForm.lieDeriv_zero_eq_interior_mextDeriv,
    TauCeti.SmoothForm.interior_apply, TauCeti.mextDerivₗ_apply,
    TauCeti.SmoothForm.coe_ofFunction, hvec x v,
    TauCeti.mextDeriv_ofFunction_apply, ← mvfderiv_apply_eq_mfderiv_apply,
    ← ContMDiffSection.vectorFieldDerivation_apply_apply,
    TauCeti.SmoothForm.coe_ofFunction, TauCeti.RoughForm.ofFunction_apply]

/-- Lie-derivative representation of the generalized Poisson-W bracket on `0`-forms:
`{f, g} = L_{X_f^M}(g) - L_{g X_χ}(f)`. -/
theorem gpwb_eq_lieDeriv_sub (hB : B.IsPoissonBracket) (χ f g : C^∞⟮I, M; ℝ⟯) :
    TauCeti.SmoothForm.ofFunction (gpwb hB χ f g) =
      TauCeti.SmoothForm.lieDeriv (nonSymplecticVectorField hB χ f)
          (TauCeti.SmoothForm.ofFunction g) -
        TauCeti.SmoothForm.lieDeriv (g • hB.hamiltonianVectorField χ)
          (TauCeti.SmoothForm.ofFunction f) := by
  rw [gpwb_eq_vectorFieldDerivation_sub hB χ f g,
    ← TauCeti.SmoothForm.ofFunctionLinearMap_apply, map_sub,
    TauCeti.SmoothForm.ofFunctionLinearMap_apply, TauCeti.SmoothForm.ofFunctionLinearMap_apply,
    lieDeriv_ofFunction_eq, lieDeriv_ofFunction_eq]

/-- When `{f, g} = 0`, the Lie derivative of `g` along `X_f^M` equals the Lie derivative of `f`
along `g • X_χ`. -/
theorem lieDeriv_eq_of_gpwb_eq_zero (hB : B.IsPoissonBracket) (χ f g : C^∞⟮I, M; ℝ⟯)
    (hfg : gpwb hB χ f g = 0) :
    TauCeti.SmoothForm.lieDeriv (nonSymplecticVectorField hB χ f)
        (TauCeti.SmoothForm.ofFunction g) =
      TauCeti.SmoothForm.lieDeriv (g • hB.hamiltonianVectorField χ)
        (TauCeti.SmoothForm.ofFunction f) := by
  have hsub := gpwb_eq_lieDeriv_sub hB χ f g
  rw [hfg, ← TauCeti.SmoothForm.ofFunctionLinearMap_apply, map_zero] at hsub
  exact eq_of_sub_eq_zero hsub.symm

/-- Lie bracket expansion for two non-symplectic vector fields:
`[X_f^M, X_g^M] = [X_f, X_g] + f • [X_χ, X_g] + g • [X_f, X_χ] + (2 B(f, g) + X_χ(f, g)) • X_χ`. -/
theorem mlieBracket_nonSymplecticVectorField (hB : B.IsPoissonBracket) (χ f g : C^∞⟮I, M; ℝ⟯) :
    (TauCeti.LieAlgebroid.tangent I M).bracket
        (nonSymplecticVectorField hB χ f) (nonSymplecticVectorField hB χ g) =
      (TauCeti.LieAlgebroid.tangent I M).bracket
          (hB.hamiltonianVectorField f) (hB.hamiltonianVectorField g) +
        f • (TauCeti.LieAlgebroid.tangent I M).bracket
          (hB.hamiltonianVectorField χ) (hB.hamiltonianVectorField g) +
        g • (TauCeti.LieAlgebroid.tangent I M).bracket
          (hB.hamiltonianVectorField f) (hB.hamiltonianVectorField χ) +
        (2 • B f g + xChiPairing B χ f g) • hB.hamiltonianVectorField χ := by
  ext x
  set Xf := hB.hamiltonianVectorField f
  set Xg := hB.hamiltonianVectorField g
  set Xχ := hB.hamiltonianVectorField χ
  have hfD := f.contMDiff.mdifferentiable (by simp) x
  have hgD := g.contMDiff.mdifferentiable (by simp) x
  have hXfD := Xf.contMDiff.mdifferentiable (by simp) x
  have hXgD := Xg.contMDiff.mdifferentiable (by simp) x
  have hXχD := Xχ.contMDiff.mdifferentiable (by simp) x
  have hfXχ : ⇑(f • Xχ) = ⇑f • ⇑Xχ := funext (ContMDiffSection.smul_apply f Xχ)
  have hgXχ : ⇑(g • Xχ) = ⇑g • ⇑Xχ := funext (ContMDiffSection.smul_apply g Xχ)
  have hfXχD : MDiffAt (T% (⇑f • ⇑Xχ)) x := by
    simpa only [hfXχ] using (f • Xχ).contMDiff.mdifferentiable (by simp) x
  have hgXχD : MDiffAt (T% (⇑g • ⇑Xχ)) x := by
    simpa only [hgXχ] using (g • Xχ).contMDiff.mdifferentiable (by simp) x
  have hadd1 : mlieBracket I (⇑Xf + ⇑f • ⇑Xχ) (⇑Xg + ⇑g • ⇑Xχ) x =
      mlieBracket I ⇑Xf (⇑Xg + ⇑g • ⇑Xχ) x + mlieBracket I (⇑f • ⇑Xχ) (⇑Xg + ⇑g • ⇑Xχ) x :=
    mlieBracket_add_left hXfD hfXχD
  have hadd2 : mlieBracket I ⇑Xf (⇑Xg + ⇑g • ⇑Xχ) x =
      mlieBracket I ⇑Xf ⇑Xg x + mlieBracket I ⇑Xf (⇑g • ⇑Xχ) x :=
    mlieBracket_add_right hXgD hgXχD
  have hadd3 : mlieBracket I (⇑f • ⇑Xχ) (⇑Xg + ⇑g • ⇑Xχ) x =
      mlieBracket I (⇑f • ⇑Xχ) ⇑Xg x + mlieBracket I (⇑f • ⇑Xχ) (⇑g • ⇑Xχ) x :=
    mlieBracket_add_right hXgD hgXχD
  have hsmul1 : mlieBracket I ⇑Xf (⇑g • ⇑Xχ) x =
      B f g x • Xχ x + g x • mlieBracket I ⇑Xf ⇑Xχ x := by
    rw [mlieBracket_smul_right hgD hXχD, hB.mvfderiv_hamiltonianVectorField]
  have hsmul2 : mlieBracket I (⇑f • ⇑Xχ) ⇑Xg x =
      B f g x • Xχ x + f x • mlieBracket I ⇑Xχ ⇑Xg x := by
    rw [mlieBracket_smul_left hfD hXχD, hB.mvfderiv_hamiltonianVectorField, hB.skew g f,
      ContMDiffMap.coe_neg, Pi.neg_apply, neg_neg]
  have hsmul3 : mlieBracket I (⇑f • ⇑Xχ) (⇑g • ⇑Xχ) x =
      xChiPairing B χ f g x • Xχ x := by
    rw [mlieBracket_smul_right (V := ⇑f • ⇑Xχ) hgD hXχD,
      mlieBracket_smul_left (V := ⇑Xχ) hfD hXχD, mlieBracket_self, Pi.zero_apply, smul_zero,
      add_zero]
    simp only [Pi.smul_apply', map_smul, smul_eq_mul, xChiPairing_apply,
      ContMDiffMap.coe_sub, Pi.sub_apply, ContMDiffMap.coe_mul, Pi.mul_apply]
    rw [hB.mvfderiv_hamiltonianVectorField, hB.mvfderiv_hamiltonianVectorField]
    module
  rw [TauCeti.LieAlgebroid.tangent_bracket_apply, nonSymplecticVectorField_apply,
    nonSymplecticVectorField_apply, ContMDiffSection.coe_add, ContMDiffSection.coe_add,
    hfXχ, hgXχ, hadd1, hadd2, hadd3, hsmul1, hsmul2, hsmul3]
  simp only [ContMDiffSection.coe_add, Pi.add_apply, ContMDiffSection.smul_apply,
    TauCeti.LieAlgebroid.tangent_bracket_apply, two_smul, add_smul]
  abel

/-- Alternativity `[X_f^M, X_f^M] = 0` of the Lie bracket of non-symplectic vector fields. -/
theorem mlieBracket_nonSymplecticVectorField_self (hB : B.IsPoissonBracket)
    (χ f : C^∞⟮I, M; ℝ⟯) :
    (TauCeti.LieAlgebroid.tangent I M).bracket
        (nonSymplecticVectorField hB χ f) (nonSymplecticVectorField hB χ f) = 0 :=
  (TauCeti.LieAlgebroid.tangent I M).bracket_self _

/-- Skew-symmetry `[X_f^M, X_g^M] = -[X_g^M, X_f^M]` of the Lie bracket of non-symplectic
vector fields. -/
theorem mlieBracket_nonSymplecticVectorField_skew (hB : B.IsPoissonBracket)
    (χ f g : C^∞⟮I, M; ℝ⟯) :
    (TauCeti.LieAlgebroid.tangent I M).bracket
        (nonSymplecticVectorField hB χ f) (nonSymplecticVectorField hB χ g) =
      -(TauCeti.LieAlgebroid.tangent I M).bracket
        (nonSymplecticVectorField hB χ g) (nonSymplecticVectorField hB χ f) := by
  ext x
  rw [ContMDiffSection.coe_neg, Pi.neg_apply, TauCeti.LieAlgebroid.tangent_bracket_apply,
    TauCeti.LieAlgebroid.tangent_bracket_apply, mlieBracket_swap, Pi.neg_apply]

/-- Action of the Lie bracket `[X_f^M, X_g^M]` of two non-symplectic vector fields on a
Hamiltonian function `H` in terms of `[X_f, X_g] H`, `w = B H χ`, and `fHatPairing`. -/
theorem mlieBracket_nonSymplecticVectorField_apply_hamiltonian (hB : B.IsPoissonBracket)
    (χ f g H : C^∞⟮I, M; ℝ⟯) :
    TauCeti.vectorFieldDerivation
        ((TauCeti.LieAlgebroid.tangent I M).bracket
          (nonSymplecticVectorField hB χ f) (nonSymplecticVectorField hB χ g)) H =
      TauCeti.vectorFieldDerivation
        ((TauCeti.LieAlgebroid.tangent I M).bracket
          (hB.hamiltonianVectorField f) (hB.hamiltonianVectorField g)) H -
        2 • wDynamics hB χ H * B f g - fHatPairing B χ H (wDynamics hB χ H) f g := by
  ext x
  have hbr := congrArg (· x) (mlieBracket_nonSymplecticVectorField hB χ f g)
  simp only [TauCeti.LieAlgebroid.tangent_bracket_apply, ContMDiffSection.coe_add,
    Pi.add_apply, ContMDiffSection.smul_apply] at hbr
  rw [ContMDiffSection.vectorFieldDerivation_apply_apply,
    TauCeti.LieAlgebroid.tangent_bracket_apply, hbr]
  simp only [map_add, map_smul, smul_eq_mul]
  have h1 : mvfderiv I H x
      (mlieBracket I (hB.hamiltonianVectorField f) (hB.hamiltonianVectorField g) x) =
      TauCeti.vectorFieldDerivation
        ((TauCeti.LieAlgebroid.tangent I M).bracket
          (hB.hamiltonianVectorField f) (hB.hamiltonianVectorField g)) H x := by
    rw [ContMDiffSection.vectorFieldDerivation_apply_apply,
      TauCeti.LieAlgebroid.tangent_bracket_apply]
  have h2 : mvfderiv I H x
      (mlieBracket I (hB.hamiltonianVectorField χ) (hB.hamiltonianVectorField g) x) =
      -B (wDynamics hB χ H) g x - B χ (B H g) x := by
    rw [hB.mlieBracket_hamiltonianVectorField, hB.mvfderiv_hamiltonianVectorField,
      wDynamics_eq_bracket_chi]
    have hjac : B (B χ g) H = -B (B H χ) g - B χ (B H g) := by
      have hj := hB.jacobi H χ g
      rw [hB.skew H (B χ g), hB.skew g H, hB.skew g (B H χ), map_neg] at hj
      linear_combination -hj
    rw [hjac, ContMDiffMap.coe_sub, Pi.sub_apply, ContMDiffMap.coe_neg, Pi.neg_apply]
  have h3 : mvfderiv I H x
      (mlieBracket I (hB.hamiltonianVectorField f) (hB.hamiltonianVectorField χ) x) =
      B (wDynamics hB χ H) f x + B χ (B H f) x := by
    rw [mlieBracket_swap, Pi.neg_apply, map_neg, hB.mlieBracket_hamiltonianVectorField,
      hB.mvfderiv_hamiltonianVectorField, wDynamics_eq_bracket_chi]
    have hjac : -B (B χ f) H = B (B H χ) f + B χ (B H f) := by
      have hj := hB.jacobi H χ f
      rw [hB.skew H (B χ f), hB.skew f H, hB.skew f (B H χ), map_neg] at hj
      linear_combination hj
    have hjacx := congrArg (· x) hjac
    simp only [ContMDiffMap.coe_neg, Pi.neg_apply, ContMDiffMap.coe_add, Pi.add_apply] at hjacx
    exact hjacx
  have h4 : mvfderiv I H x (hB.hamiltonianVectorField χ x) = -wDynamics hB χ H x := by
    rw [hB.mvfderiv_hamiltonianVectorField, wDynamics_eq_bracket_chi, hB.skew χ H,
      ContMDiffMap.coe_neg, Pi.neg_apply]
  rw [h1, h2, h3, h4]
  simp only [ContMDiffMap.coe_sub, ContMDiffMap.coe_add, ContMDiffMap.coe_mul,
    Pi.sub_apply, Pi.add_apply, Pi.mul_apply,
    fHatPairing_apply, fHatOperator_apply, xChiPairing_apply, two_smul]
  ring

/-- Difference between the Hamiltonian vector field commutator `[X_f, X_g] H` and the
non-symplectic vector field commutator `[X_f^M, X_g^M] H` acting on a Hamiltonian `H`. -/
theorem hamiltonianBracket_sub_eq (hB : B.IsPoissonBracket) (χ f g H : C^∞⟮I, M; ℝ⟯) :
    TauCeti.vectorFieldDerivation
        ((TauCeti.LieAlgebroid.tangent I M).bracket
          (hB.hamiltonianVectorField f) (hB.hamiltonianVectorField g)) H -
      TauCeti.vectorFieldDerivation
        ((TauCeti.LieAlgebroid.tangent I M).bracket
          (nonSymplecticVectorField hB χ f) (nonSymplecticVectorField hB χ g)) H =
      2 • wDynamics hB χ H * B f g + fHatPairing B χ H (wDynamics hB χ H) f g := by
  rw [mlieBracket_nonSymplecticVectorField_apply_hamiltonian hB χ f g H]
  ring

end GeometricGPWBProperties

end Papers.arxiv_1711_04629

end
