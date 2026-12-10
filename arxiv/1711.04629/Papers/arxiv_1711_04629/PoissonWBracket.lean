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
public import Papers.arxiv_1711_04629.Defs

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Generalized Structural Poisson Bracket and Potential Vector Fields

This module formalizes Section 2 of Gen Wang's manuscript *"On the non-Abelian Lie bracket and
the generalized covariant Hamilton system"* (`.source/main.tex` in the `arXiv:1711.04629v4`
source package):

1. **Classical Poisson bracket (CPB, `main.tex:123-132`)**: `classicalPoissonBracket`,
   `isPoissonBracket_classicalPoissonBracket`, and canonical commutation relations
   `classicalPoissonBracket_q_p`, `classicalPoissonBracket_q_q`, `classicalPoissonBracket_p_p`.
2. **Generalized Poisson bracket (GPB, `main.tex:135-139`)**: `gpbFromMatrix_skew`,
   `gpbFromMatrix_coord`, `gpbFromMatrix_hamiltonian_coord`, `gpbFromMatrix_leibniz_left`,
   `gpbFromMatrix_leibniz_right`.
3. **Generalized structural Poisson bracket (GSPB, `main.tex:142-148`)**:
   `xChiPairing_skew`, `xChiPairing_self_left`, `gpwb_eq_ghs_add_xChiPairing`, and the analytic
   generalized-gradient expression `gpwb_analytic_covariantDeriv_eq`.
4. **Theorem 2 (`main.tex:151-165`) and Definition 3 (`main.tex:169-171`)**:
   `gpwb_skew`, `gpwb_bilinear_left`, `gpwb_bilinear_right`, `gpwb_jacobiator_eq`,
   `gpwb_isJacobiBracket_iff`, `gpwb_mul_left_eq_add_xChiPairing`, `gpwb_mul_left`,
   `gpwb_mul_right`, `gpwb_eq_zero_iff`, `gpwb_eq_zero_forall_iff`,
   `gpwb_eq_bivectorAt_add_pointwise`, `gpwb_jacobi_of_finrank_eq_two`,
   `gpwb_isJacobiBracket_of_finrank_eq_two`, `gpwb_jacobi_of_finrank_le_three`, and
   `gpwb_isJacobiBracket_of_finrank_le_three`.
5. **Definition 4 (`main.tex:175-178`)**: `potentialVectorField_apply`, `structuralOp_apply`,
   `potentialVectorField_apply_eq_neg_structuralOp`, and `structuralCoeffB_eq_neg_C`.

Additionally, the final section retains standalone supplementary identities for
`nonSymplecticVectorField`, Lie-derivative pairings, and tangent Lie-bracket commutators.

## Formalization notes

Theorem 2 item 3 claims the cyclic Jacobi identity unconditionally for the generalized structural
Poisson bracket; `gpwb_jacobiator_eq` and `gpwb_isJacobiBracket_iff` establish the exact Plücker
obstruction, proving it holds identically whenever `dim M ≤ 3` (`gpwb_jacobi_of_finrank_le_three`),
while `gpwb_jacobi_dim4_counterexample` in `Counterexamples.lean` refutes it in dimension `≥ 4`
(see `README.md`).
-/

public section

open Bundle Manifold VectorField TauCeti
open scoped ContDiff Manifold

namespace Papers.arxiv_1711_04629

/-! ### Classical Poisson Bracket (CPB) on `ℝ^{2n}` -/

section ClassicalPoissonBracket

/-- Classical Poisson bracket (CPB) `{f₁, f₂}_{CPB} = ∑ i, (∂_{q_i} f₁ ∂_{p_i} f₂ -
∂_{p_i} f₁ ∂_{q_i} f₂)` (`main.tex:123-124`) on `EuclideanSpace ℝ (Fin (n + n))`, where
`q_i = Fin.castAdd n i` and `p_i = Fin.natAdd n i`. -/
@[expose] noncomputable def classicalPoissonBracket (n : ℕ) :
    C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin (n + n))), EuclideanSpace ℝ (Fin (n + n)); ℝ⟯ →ₗ[ℝ]
      C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin (n + n))), EuclideanSpace ℝ (Fin (n + n)); ℝ⟯ →ₗ[ℝ]
        C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin (n + n))), EuclideanSpace ℝ (Fin (n + n)); ℝ⟯ :=
  let b := (EuclideanSpace.basisFun (Fin (n + n)) ℝ).toBasis
  ∑ i : Fin n,
    LinearMap.wedgeBiderivation
      (TauCeti.lineDerivation ℝ (b (Fin.natAdd n i)))
      (TauCeti.lineDerivation ℝ (b (Fin.castAdd n i)))

/-- Coordinate expansion of `classicalPoissonBracket n f₁ f₂` (`main.tex:124`). -/
theorem classicalPoissonBracket_apply (n : ℕ)
    (f₁ f₂ : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin (n + n))), EuclideanSpace ℝ (Fin (n + n)); ℝ⟯) :
    let b := (EuclideanSpace.basisFun (Fin (n + n)) ℝ).toBasis
    classicalPoissonBracket n f₁ f₂ =
      ∑ i : Fin n,
        (TauCeti.lineDerivation ℝ (b (Fin.castAdd n i)) f₁ *
            TauCeti.lineDerivation ℝ (b (Fin.natAdd n i)) f₂ -
          TauCeti.lineDerivation ℝ (b (Fin.natAdd n i)) f₁ *
            TauCeti.lineDerivation ℝ (b (Fin.castAdd n i)) f₂) := by
  simp only [classicalPoissonBracket, LinearMap.coe_sum, Finset.sum_apply,
    LinearMap.wedgeBiderivation_apply]

/-- `classicalPoissonBracket n` is a Poisson bracket on `EuclideanSpace ℝ (Fin (n + n))`
(`main.tex:123-124`). -/
theorem isPoissonBracket_classicalPoissonBracket (n : ℕ) :
    (classicalPoissonBracket n).IsPoissonBracket := by
  let b := (EuclideanSpace.basisFun (Fin (n + n)) ℝ).toBasis
  let d (k : Fin (n + n)) := TauCeti.lineDerivation ℝ (b k)
  let Bᵢ (i : Fin n) := LinearMap.wedgeBiderivation (d (Fin.natAdd n i)) (d (Fin.castAdd n i))
  have hcomm : ∀ k l : Fin (n + n), ∀ u, d k (d l u) = d l (d k u) :=
    fun k l u ↦ LinearMap.congr_fun (TauCeti.commute_lineDerivation (b k) (b l)) u
  have hcross : ∀ i j : Fin n, ∀ u v w,
      (Bᵢ i u (Bᵢ j v w) + Bᵢ i v (Bᵢ j w u) + Bᵢ i w (Bᵢ j u v)) +
        (Bᵢ j u (Bᵢ i v w) + Bᵢ j v (Bᵢ i w u) + Bᵢ j w (Bᵢ i u v)) = 0 := fun i j u v w ↦ by
    simp only [Bᵢ, LinearMap.wedgeBiderivation_apply, map_sub, Derivation.leibniz, smul_eq_mul,
      hcomm]
    ring
  rw [LinearMap.isPoissonBracket_iff]
  refine ⟨fun u ↦ ?_, fun u v w ↦ ?_, fun u v w ↦ ?_⟩
  · simp only [classicalPoissonBracket, LinearMap.sum_apply, LinearMap.wedgeBiderivation_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    ring
  · change (∑ i : Fin n, Bᵢ i) u ((∑ j : Fin n, Bᵢ j) v w) +
        (∑ i : Fin n, Bᵢ i) v ((∑ j : Fin n, Bᵢ j) w u) +
        (∑ i : Fin n, Bᵢ i) w ((∑ j : Fin n, Bᵢ j) u v) = 0
    have hexp : ∀ a c e : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin (n + n))),
        EuclideanSpace ℝ (Fin (n + n)); ℝ⟯,
        (∑ i : Fin n, Bᵢ i) a ((∑ j : Fin n, Bᵢ j) c e) =
          ∑ i : Fin n, ∑ j : Fin n, Bᵢ i a (Bᵢ j c e) := fun a c e ↦ by
      simp only [LinearMap.sum_apply, map_sum]
      exact Finset.sum_comm
    rw [hexp u v w, hexp v w u, hexp w u v]
    have hsum :
        (∑ i : Fin n, ∑ j : Fin n, Bᵢ i u (Bᵢ j v w)) +
          (∑ i : Fin n, ∑ j : Fin n, Bᵢ i v (Bᵢ j w u)) +
          (∑ i : Fin n, ∑ j : Fin n, Bᵢ i w (Bᵢ j u v)) =
        ∑ i : Fin n, ∑ j : Fin n,
          (Bᵢ i u (Bᵢ j v w) + Bᵢ i v (Bᵢ j w u) + Bᵢ i w (Bᵢ j u v)) := by
      simp only [← Finset.sum_add_distrib]
    rw [hsum]
    have h2S :
        (∑ i : Fin n, ∑ j : Fin n,
            (Bᵢ i u (Bᵢ j v w) + Bᵢ i v (Bᵢ j w u) + Bᵢ i w (Bᵢ j u v))) +
          (∑ i : Fin n, ∑ j : Fin n,
            (Bᵢ i u (Bᵢ j v w) + Bᵢ i v (Bᵢ j w u) + Bᵢ i w (Bᵢ j u v))) = 0 := by
      conv_lhs =>
        rhs
        rw [Finset.sum_comm]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun j _ ↦ hcross i j u v w
    have htwo :
        (2 : ℝ) • (∑ i : Fin n, ∑ j : Fin n,
          (Bᵢ i u (Bᵢ j v w) + Bᵢ i v (Bᵢ j w u) + Bᵢ i w (Bᵢ j u v))) = 0 := by
      rwa [two_smul]
    simpa [smul_smul] using congrArg ((2 : ℝ)⁻¹ • ·) htwo
  · simp only [classicalPoissonBracket, LinearMap.sum_apply, LinearMap.wedgeBiderivation_apply,
      Derivation.leibniz, smul_eq_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring

/-- Canonical commutation relation `{q_j, p_i}_{CPB} = δ_{ij}` (`main.tex:132`). -/
theorem classicalPoissonBracket_q_p (n : ℕ) (j i : Fin n) :
    let b := (EuclideanSpace.basisFun (Fin (n + n)) ℝ).toBasis
    classicalPoissonBracket n (b.smoothCoord (Fin.castAdd n j))
        (b.smoothCoord (Fin.natAdd n i)) =
      if j = i then 1 else 0 := by
  let b := (EuclideanSpace.basisFun (Fin (n + n)) ℝ).toBasis
  have hcast : ∀ k : Fin n, Fin.castAdd n k ≠ Fin.natAdd n i := fun k h ↦ by
    have hk := congrArg Fin.val h
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hk
    omega
  have hcast2 : ∀ k : Fin n, Fin.natAdd n k ≠ Fin.castAdd n j := fun k h ↦ by
    have hk := congrArg Fin.val h
    simp only [Fin.val_natAdd, Fin.val_castAdd] at hk
    omega
  dsimp only
  simp only [classicalPoissonBracket, LinearMap.sum_apply, LinearMap.wedgeBiderivation_apply]
  have hterm : ∀ k : Fin n,
      (TauCeti.lineDerivation ℝ (b (Fin.castAdd n k)) (b.smoothCoord (Fin.castAdd n j)) *
          TauCeti.lineDerivation ℝ (b (Fin.natAdd n k)) (b.smoothCoord (Fin.natAdd n i)) -
        TauCeti.lineDerivation ℝ (b (Fin.natAdd n k)) (b.smoothCoord (Fin.castAdd n j)) *
          TauCeti.lineDerivation ℝ (b (Fin.castAdd n k)) (b.smoothCoord (Fin.natAdd n i))) =
      if k = i ∧ k = j then 1 else 0 := fun k ↦ by
    rw [b.lineDerivation_smoothCoord (Fin.castAdd n k) (Fin.castAdd n j),
      b.lineDerivation_smoothCoord (Fin.natAdd n k) (Fin.natAdd n i),
      b.lineDerivation_smoothCoord (Fin.natAdd n k) (Fin.castAdd n j),
      b.lineDerivation_smoothCoord (Fin.castAdd n k) (Fin.natAdd n i),
      ite_eq_right (hcast2 k).symm, ite_eq_right (hcast k).symm]
    simp only [Fin.castAdd_inj, Fin.natAdd_inj, zero_mul, sub_zero]
    by_cases h1 : j = k
    · by_cases h2 : i = k
      · subst h1 h2; simp
      · simp [h1, h2, Ne.symm h2]
    · by_cases h2 : i = k
      · simp [h1, h2, Ne.symm h1]
      · simp [h1, h2, Ne.symm h2]
  trans ∑ k : Fin n, if k = i ∧ k = j then 1 else 0
  · exact Finset.sum_congr rfl fun k _ ↦ hterm k
  by_cases hji : j = i
  · subst hji
    simp only [and_self, ↓reduceIte, Finset.sum_ite_eq', Finset.mem_univ]
  · simp only [hji, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [ite_eq_right]
    rintro ⟨rfl, rfl⟩
    exact hji rfl

/-- Canonical commutation relation `{q_j, q_i}_{CPB} = 0` (`main.tex:132`). -/
theorem classicalPoissonBracket_q_q (n : ℕ) (j i : Fin n) :
    let b := (EuclideanSpace.basisFun (Fin (n + n)) ℝ).toBasis
    classicalPoissonBracket n (b.smoothCoord (Fin.castAdd n j))
        (b.smoothCoord (Fin.castAdd n i)) = 0 := by
  let b := (EuclideanSpace.basisFun (Fin (n + n)) ℝ).toBasis
  have hcast : ∀ k : Fin n, Fin.natAdd n k ≠ Fin.castAdd n i := fun k h ↦ by
    have hk := congrArg Fin.val h
    simp only [Fin.val_natAdd, Fin.val_castAdd] at hk
    omega
  have hcast' : ∀ k : Fin n, Fin.natAdd n k ≠ Fin.castAdd n j := fun k h ↦ by
    have hk := congrArg Fin.val h
    simp only [Fin.val_natAdd, Fin.val_castAdd] at hk
    omega
  dsimp only
  simp only [classicalPoissonBracket, LinearMap.sum_apply, LinearMap.wedgeBiderivation_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [b.lineDerivation_smoothCoord (Fin.natAdd n k) (Fin.castAdd n i),
    b.lineDerivation_smoothCoord (Fin.natAdd n k) (Fin.castAdd n j),
    ite_eq_right (hcast k).symm, ite_eq_right (hcast' k).symm]
  ring

/-- Canonical commutation relation `{p_j, p_i}_{CPB} = 0` (`main.tex:132`). -/
theorem classicalPoissonBracket_p_p (n : ℕ) (j i : Fin n) :
    let b := (EuclideanSpace.basisFun (Fin (n + n)) ℝ).toBasis
    classicalPoissonBracket n (b.smoothCoord (Fin.natAdd n j))
        (b.smoothCoord (Fin.natAdd n i)) = 0 := by
  let b := (EuclideanSpace.basisFun (Fin (n + n)) ℝ).toBasis
  have hcast : ∀ k : Fin n, Fin.castAdd n k ≠ Fin.natAdd n i := fun k h ↦ by
    have hk := congrArg Fin.val h
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hk
    omega
  have hcast' : ∀ k : Fin n, Fin.castAdd n k ≠ Fin.natAdd n j := fun k h ↦ by
    have hk := congrArg Fin.val h
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hk
    omega
  dsimp only
  simp only [classicalPoissonBracket, LinearMap.sum_apply, LinearMap.wedgeBiderivation_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [b.lineDerivation_smoothCoord (Fin.castAdd n k) (Fin.natAdd n i),
    b.lineDerivation_smoothCoord (Fin.castAdd n k) (Fin.natAdd n j),
    ite_eq_right (hcast k).symm, ite_eq_right (hcast' k).symm]
  ring

end ClassicalPoissonBracket

/-! ### Generalized Poisson Bracket (GPB) from Structural Matrix -/

section GeneralizedPoissonBracket

variable {A ι : Type*} [CommRing A] [Algebra ℝ A] [Fintype ι]

/-- Skew-symmetry of `gpbFromMatrix X J` when `J_{ij} = -J_{ji}` (`main.tex:136`). -/
theorem gpbFromMatrix_skew (X : ι → Derivation ℝ A A) (J : ι → ι → A)
    (hJ : ∀ i j : ι, J i j = -J j i) (f g : A) :
    gpbFromMatrix X J f g = -gpbFromMatrix X J g f := by
  rw [gpbFromMatrix_apply, gpbFromMatrix_apply, Finset.sum_comm]
  simp only [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hJ i j]
  ring

/-- Structural matrix identity `{x_i, x_j}_{GPB} = J_{ij}` (`main.tex:136`) for dual coordinate
functions satisfying `X_l x_k = δ_{lk}`. -/
theorem gpbFromMatrix_coord [DecidableEq ι] (X : ι → Derivation ℝ A A) (J : ι → ι → A)
    (x : ι → A) (hx : ∀ l k : ι, X l (x k) = if l = k then 1 else 0) (i j : ι) :
    gpbFromMatrix X J (x i) (x j) = J i j := by
  rw [gpbFromMatrix_apply]
  simp [hx]

/-- Coordinate Hamiltonian equation `{x_i, H}_{GPB} = ∑ j, J_{ij} X_j H` (`main.tex:138`). -/
theorem gpbFromMatrix_hamiltonian_coord [DecidableEq ι] (X : ι → Derivation ℝ A A) (J : ι → ι → A)
    (x : ι → A) (hx : ∀ l k : ι, X l (x k) = if l = k then 1 else 0) (H : A) (i : ι) :
    gpbFromMatrix X J (x i) H = ∑ j : ι, J i j * X j H := by
  rw [gpbFromMatrix_apply]
  simp [hx]

/-- Analytic generalized-gradient expression of the GSPB (`main.tex:147-148`):
`∑ i j, J_{ij} D_i f D_j g = {f, g}_{GPB} + G(s, f, g)` for an antisymmetric structural tensor
`J_{ij} = -J_{ji}`, where `D_i = X_i + A_i` and `A_i = X_i s`. -/
theorem gpwb_analytic_covariantDeriv_eq (X : ι → Derivation ℝ A A) (J : ι → ι → A)
    (hJ : ∀ i j : ι, J i j = -J j i) (s f g : A) :
    ∑ i : ι, ∑ j : ι, J i j * covariantDerivOp X s i f * covariantDerivOp X s j g =
      gpbFromMatrix X J f g + f * gpbFromMatrix X J s g - g * gpbFromMatrix X J s f := by
  have hAA : ∑ i : ι, ∑ j : ι, J i j * structuralDeriv X s i * structuralDeriv X s j = 0 := by
    have hneg :
        ∑ i : ι, ∑ j : ι, J i j * structuralDeriv X s i * structuralDeriv X s j =
          -(∑ i : ι, ∑ j : ι, J i j * structuralDeriv X s i * structuralDeriv X s j) := by
      calc ∑ i : ι, ∑ j : ι, J i j * structuralDeriv X s i * structuralDeriv X s j
          = ∑ j : ι, ∑ i : ι, J i j * structuralDeriv X s i * structuralDeriv X s j :=
            Finset.sum_comm
        _ = ∑ j : ι, ∑ i : ι, -(J j i * structuralDeriv X s j * structuralDeriv X s i) := by
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
            rw [hJ i j]
            ring
        _ = -(∑ j : ι, ∑ i : ι, J j i * structuralDeriv X s j * structuralDeriv X s i) := by
            simp only [Finset.sum_neg_distrib]
    have h2 :
        (∑ i : ι, ∑ j : ι, J i j * structuralDeriv X s i * structuralDeriv X s j) +
          (∑ i : ι, ∑ j : ι, J i j * structuralDeriv X s i * structuralDeriv X s j) = 0 :=
      eq_neg_iff_add_eq_zero.mp hneg
    have htwo :
        (2 : ℝ) • (∑ i : ι, ∑ j : ι,
          J i j * structuralDeriv X s i * structuralDeriv X s j) = 0 := by
      rwa [two_smul]
    simpa [smul_smul] using congrArg ((2 : ℝ)⁻¹ • ·) htwo
  have hflip : gpbFromMatrix X J f s = -gpbFromMatrix X J s f :=
    gpbFromMatrix_skew X J hJ f s
  have hstep :
      ∑ i : ι, ∑ j : ι, J i j * covariantDerivOp X s i f * covariantDerivOp X s j g =
        gpbFromMatrix X J f g + f * gpbFromMatrix X J s g + g * gpbFromMatrix X J f s +
          f * g * ∑ i : ι, ∑ j : ι, J i j * structuralDeriv X s i * structuralDeriv X s j := by
    have hexpand : ∀ i j : ι,
        J i j * covariantDerivOp X s i f * covariantDerivOp X s j g =
          J i j * X i f * X j g + f * (J i j * X i s * X j g) +
            g * (J i j * X i f * X j s) +
            f * g * (J i j * structuralDeriv X s i * structuralDeriv X s j) := fun i j ↦ by
      simp only [covariantDerivOp_apply, structuralDeriv_apply]
      ring
    simp_rw [hexpand, Finset.sum_add_distrib, gpbFromMatrix_apply, Finset.mul_sum]
  rw [hstep, hAA, mul_zero, add_zero, hflip]
  ring

end GeneralizedPoissonBracket

/-! ### Algebraic Structure of the Generalized Structural Poisson Bracket -/

section AlgebraicGPWBProperties

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- Skew-symmetry `G(s, f, g) = -G(s, g, f)` (`main.tex:144-145`) of the geometric bracket. -/
theorem xChiPairing_skew
    (B : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯)
    (s f g : C^∞⟮I, M; ℝ⟯) :
    xChiPairing B s f g = -xChiPairing B s g f := by
  rw [xChiPairing_apply, xChiPairing_apply, neg_sub]

/-- Structural operator identity `G(s, s, f) = -G(s, f, s) = s * {s, f}_{GPB}`
(`main.tex:178`). -/
theorem xChiPairing_self_left
    {B : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯}
    (hB : B.IsPoissonBracket) (s f : C^∞⟮I, M; ℝ⟯) :
    xChiPairing B s s f = -xChiPairing B s f s ∧ xChiPairing B s s f = s * B s f := by
  refine ⟨xChiPairing_skew B s s f, ?_⟩
  rw [xChiPairing_apply, hB.apply_self, mul_zero, sub_zero]

variable {B : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯}

/-- Decomposition of the generalized structural Poisson bracket into `{f, g}_{GPB} + G(s, f, g)`
(**Definition 3**, `main.tex:143, 169-171`). -/
theorem gpwb_eq_ghs_add_xChiPairing (hB : B.IsPoissonBracket) (s f g : C^∞⟮I, M; ℝ⟯) :
    gpwb hB s f g = B f g + xChiPairing B s f g :=
  gpwb_eq_add_xChiPairing hB s f g

/-- Skew-symmetry `gpwb hB s f g = -gpwb hB s g f` (**Theorem 2** item 1, `main.tex:151-154`). -/
theorem gpwb_skew (hB : B.IsPoissonBracket) (s f g : C^∞⟮I, M; ℝ⟯) :
    gpwb hB s f g = -gpwb hB s g f := by
  rw [gpwb_apply, gpwb_apply, hB.skew f g]
  ring

/-- Left `ℝ`-bilinearity of `gpwb` (**Theorem 2** item 2, `main.tex:151-156`). -/
theorem gpwb_bilinear_left (hB : B.IsPoissonBracket) (s : C^∞⟮I, M; ℝ⟯) (a b : ℝ)
    (f g h : C^∞⟮I, M; ℝ⟯) :
    gpwb hB s (a • f + b • g) h = a • gpwb hB s f h + b • gpwb hB s g h := by
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]

/-- Right `ℝ`-bilinearity of `gpwb` (**Theorem 2** item 2, `main.tex:151-156`). -/
theorem gpwb_bilinear_right (hB : B.IsPoissonBracket) (s : C^∞⟮I, M; ℝ⟯) (a b : ℝ)
    (f g h : C^∞⟮I, M; ℝ⟯) :
    gpwb hB s f (a • g + b • h) = a • gpwb hB s f g + b • gpwb hB s f h := by
  simp only [map_add, map_smul]

/-- Exact cyclic Jacobiator identity for the generalized structural Poisson bracket
(**Theorem 2** item 3, `main.tex:151-158`):
`{f, {g, h}} + {g, {h, f}} + {h, {f, g}} = B f g * B s h + B g h * B s f + B h f * B s g`. -/
theorem gpwb_jacobiator_eq (hB : B.IsPoissonBracket) (s f g h : C^∞⟮I, M; ℝ⟯) :
    gpwb hB s f (gpwb hB s g h) + gpwb hB s g (gpwb hB s h f) +
      gpwb hB s h (gpwb hB s f g) =
    B f g * B s h + B g h * B s f + B h f * B s g := by
  have hj0 : B f (B g h) + B g (B h f) + B h (B f g) = 0 := hB.jacobi f g h
  have hj1 : B s (B g h) + B g (B h s) + B h (B s g) = 0 := hB.jacobi s g h
  have hj2 : B s (B h f) + B h (B f s) + B f (B s h) = 0 := hB.jacobi s h f
  have hj3 : B s (B f g) + B f (B g s) + B g (B s f) = 0 := hB.jacobi s f g
  have hs1 : B h s = -B s h := hB.skew h s
  have hs2 : B f s = -B s f := hB.skew f s
  have hs3 : B g s = -B s g := hB.skew g s
  have hs4 : B f h = -B h f := hB.skew f h
  have hs5 : B g f = -B f g := hB.skew g f
  have hs6 : B h g = -B g h := hB.skew h g
  have hc1 : B s (B g h) = B g (B s h) - B h (B s g) := by
    rw [hs1, map_neg] at hj1
    linear_combination hj1
  have hc2 : B s (B h f) = B h (B s f) - B f (B s h) := by
    rw [hs2, map_neg] at hj2
    linear_combination hj2
  have hc3 : B s (B f g) = B f (B s g) - B g (B s f) := by
    rw [hs3, map_neg] at hj3
    linear_combination hj3
  simp only [gpwb_apply, map_sub, map_add, hB.leibniz_right, hs4, hs5, hs6, hc1, hc2, hc3]
  linear_combination hj0

/-- Right modified Leibniz rule for the generalized structural Poisson bracket
(**Theorem 2** item 4, `main.tex:151-160`). -/
theorem gpwb_mul_right (hB : B.IsPoissonBracket) (s f g h : C^∞⟮I, M; ℝ⟯) :
    gpwb hB s f (g * h) =
      g * gpwb hB s f h + h * gpwb hB s f g - g * h * gpwb hB s f 1 := by
  simp only [gpwb_apply, hB.leibniz_right, hB.apply_one_right]
  ring

/-- Left modified Leibniz rule for the generalized structural Poisson bracket
(**Theorem 2** item 4, `main.tex:151-160`). -/
theorem gpwb_mul_left (hB : B.IsPoissonBracket) (s f g h : C^∞⟮I, M; ℝ⟯) :
    gpwb hB s (f * g) h =
      f * gpwb hB s g h + g * gpwb hB s f h - f * g * gpwb hB s 1 h := by
  rw [gpwb_skew hB s (f * g) h, gpwb_mul_right hB s h f g, gpwb_skew hB s h g,
    gpwb_skew hB s h f, gpwb_skew hB s h 1]
  ring

/-- Product-argument decomposition `{fg, h} = {fg, h}_{GPB} + G(s, fg, h)`
(**Theorem 2** item 4, `main.tex:160`). -/
theorem gpwb_mul_left_eq_add_xChiPairing (hB : B.IsPoissonBracket) (s f g h : C^∞⟮I, M; ℝ⟯) :
    gpwb hB s (f * g) h = B (f * g) h + xChiPairing B s (f * g) h :=
  gpwb_eq_ghs_add_xChiPairing hB s (f * g) h

/-- Characterization of when the generalized structural Poisson bracket defines an algebraic Jacobi
bracket (**Definition 3**, `main.tex:169-171`; **Theorem 2**, `main.tex:151-165`):
`gpwb hB s` is a Jacobi bracket if and only if the cyclic Plücker-type expression
`B f g * B s h + B g h * B s f + B h f * B s g` vanishes for all `f, g, h`. -/
theorem gpwb_isJacobiBracket_iff (hB : B.IsPoissonBracket) (s : C^∞⟮I, M; ℝ⟯) :
    (gpwb hB s).IsJacobiBracket ↔
      ∀ f g h : C^∞⟮I, M; ℝ⟯, B f g * B s h + B g h * B s f + B h f * B s g = 0 := by
  rw [LinearMap.isJacobiBracket_iff_leibniz]
  have hself : ∀ f : C^∞⟮I, M; ℝ⟯, gpwb hB s f f = 0 := fun f ↦ by
    rw [gpwb_apply, hB.apply_self f, zero_add, sub_self]
  have hleib : ∀ f g h : C^∞⟮I, M; ℝ⟯, gpwb hB s f (g * h) =
      g * gpwb hB s f h + h * gpwb hB s f g - g * h * gpwb hB s f 1 :=
    fun f g h ↦ gpwb_mul_right hB s f g h
  refine ⟨fun ⟨_, hjac, _⟩ f g h ↦ ?_, fun hpl ↦ ⟨hself, fun f g h ↦ ?_, hleib⟩⟩
  · rw [← gpwb_jacobiator_eq hB s f g h]
    exact hjac f g h
  · rw [gpwb_jacobiator_eq hB s f g h]
    exact hpl f g h

/-- Vanishing `{f, g} = 0` is equivalent to `{f, g}_{GPB} = G(s, g, f)` (**Theorem 2** item 5,
`main.tex:162`). -/
theorem gpwb_eq_zero_iff (hB : B.IsPoissonBracket) (s f g : C^∞⟮I, M; ℝ⟯) :
    gpwb hB s f g = 0 ↔ B f g = xChiPairing B s g f := by
  rw [gpwb_eq_ghs_add_xChiPairing, xChiPairing_skew B s f g, ← sub_eq_add_neg, sub_eq_zero]

/-- Universal degeneracy criterion (`main.tex:166-167`): `{f, g} = 0` for all `f` if and only
if `{f, g}_{GPB} = g * {s, f}_{GPB} - f * {s, g}_{GPB}` for all `f`. -/
theorem gpwb_eq_zero_forall_iff (hB : B.IsPoissonBracket) (s g : C^∞⟮I, M; ℝ⟯) :
    (∀ f : C^∞⟮I, M; ℝ⟯, gpwb hB s f g = 0) ↔
      ∀ f : C^∞⟮I, M; ℝ⟯, B f g = g * B s f - f * B s g := by
  simp only [gpwb_eq_zero_iff, xChiPairing_apply]

end AlgebraicGPWBProperties

/-! ### Pointwise Bivector, Low-Dimensional Jacobi Identities, and Potential Vector Field -/

section GeometricGPWBProperties

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {B : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯}

/-- Pointwise evaluation of the generalized structural Poisson bracket in terms of the Poisson
bivector `hB.bivectorAt x` applied to the differentials of `f`, `g`, and `s`. -/
theorem gpwb_eq_bivectorAt_add_pointwise (hB : B.IsPoissonBracket) (s f g : C^∞⟮I, M; ℝ⟯)
    (x : M) :
    (gpwb hB s f g) x =
      hB.bivectorAt x (mvfderiv I f x) (mvfderiv I g x) +
        f x * hB.bivectorAt x (mvfderiv I s x) (mvfderiv I g x) -
        g x * hB.bivectorAt x (mvfderiv I s x) (mvfderiv I f x) := by
  rw [gpwb_apply, ContMDiffMap.coe_sub, Pi.sub_apply, ContMDiffMap.coe_add, Pi.add_apply,
    ContMDiffMap.coe_mul, Pi.mul_apply, ContMDiffMap.coe_mul, Pi.mul_apply,
    hB.bivectorAt_mvfderiv f g x, hB.bivectorAt_mvfderiv s g x, hB.bivectorAt_mvfderiv s f x]

open Module in
/-- On a two-dimensional manifold (`finrank ℝ E = 2`), the generalized structural Poisson bracket
satisfies the cyclic Jacobi identity identically (**Theorem 2** item 3). -/
theorem gpwb_jacobi_of_finrank_eq_two (hdim : finrank ℝ E = 2)
    (hB : B.IsPoissonBracket) (s f g h : C^∞⟮I, M; ℝ⟯) :
    gpwb hB s f (gpwb hB s g h) + gpwb hB s g (gpwb hB s h f) +
      gpwb hB s h (gpwb hB s f g) = 0 := by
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
  rw [hpair f g, hpair s h, hpair g h, hpair s f, hpair h f, hpair s g]
  ring

open Module in
/-- On a two-dimensional manifold (`finrank ℝ E = 2`), the generalized structural Poisson bracket
is an algebraic Jacobi bracket (**Definition 3**, `main.tex:169-171`). -/
theorem gpwb_isJacobiBracket_of_finrank_eq_two (hdim : finrank ℝ E = 2)
    (hB : B.IsPoissonBracket) (s : C^∞⟮I, M; ℝ⟯) :
    (gpwb hB s).IsJacobiBracket := by
  rw [gpwb_isJacobiBracket_iff]
  intro f g h
  rw [← gpwb_jacobiator_eq hB s f g h]
  exact gpwb_jacobi_of_finrank_eq_two hdim hB s f g h

open Module in
/-- On a manifold of dimension at most three (`finrank ℝ E ≤ 3`), the generalized structural Poisson
bracket satisfies the cyclic Jacobi identity identically (**Theorem 2** item 3). -/
theorem gpwb_jacobi_of_finrank_le_three (hdim : finrank ℝ E ≤ 3)
    (hB : B.IsPoissonBracket) (s f g h : C^∞⟮I, M; ℝ⟯) :
    gpwb hB s f (gpwb hB s g h) + gpwb hB s g (gpwb hB s h f) +
      gpwb hB s h (gpwb hB s f g) = 0 := by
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
  rw [hpair f g, hpair s h, hpair g h, hpair s f, hpair h f, hpair s g]
  ring

open Module in
/-- On a manifold of dimension at most three (`finrank ℝ E ≤ 3`), the generalized structural Poisson
bracket is an algebraic Jacobi bracket (**Definition 3**, `main.tex:169-171`). -/
theorem gpwb_isJacobiBracket_of_finrank_le_three (hdim : finrank ℝ E ≤ 3)
    (hB : B.IsPoissonBracket) (s : C^∞⟮I, M; ℝ⟯) :
    (gpwb hB s).IsJacobiBracket := by
  rw [gpwb_isJacobiBracket_iff]
  intro f g h
  rw [← gpwb_jacobiator_eq hB s f g h]
  exact gpwb_jacobi_of_finrank_le_three hdim hB s f g h

/-- Potential vector field evaluation `X_s(f) = {f, s}_{GPB}` (**Definition 4**,
`main.tex:175-177`). -/
@[simp, grind =] theorem potentialVectorField_apply (hB : B.IsPoissonBracket)
    (s f : C^∞⟮I, M; ℝ⟯) :
    TauCeti.vectorFieldDerivation (potentialVectorField hB s) f = B f s := by
  ext x
  rw [potentialVectorField_def, ContMDiffSection.vectorFieldDerivation_apply_apply,
    ContMDiffSection.coe_neg, Pi.neg_apply, map_neg, hB.mvfderiv_hamiltonianVectorField,
    hB.skew s f, ContMDiffMap.coe_neg, Pi.neg_apply, neg_neg]

/-- Structural operator evaluation `S_hat f = {s, f}_{GPB}` (**Definition 4**,
`main.tex:176-177`). -/
@[simp, grind =] theorem structuralOp_apply (hB : B.IsPoissonBracket)
    (s f : C^∞⟮I, M; ℝ⟯) :
    TauCeti.vectorFieldDerivation (structuralOp hB s) f = B s f := by
  ext x
  rw [structuralOp_def, ContMDiffSection.vectorFieldDerivation_apply_apply,
    hB.mvfderiv_hamiltonianVectorField]

/-- Potential vector field and structural operator relation `X_s(f) = -S_hat f`
(**Definition 4**, `main.tex:176-177`). -/
theorem potentialVectorField_apply_eq_neg_structuralOp (hB : B.IsPoissonBracket)
    (s f : C^∞⟮I, M; ℝ⟯) :
    TauCeti.vectorFieldDerivation (potentialVectorField hB s) f =
      -TauCeti.vectorFieldDerivation (structuralOp hB s) f := by
  rw [potentialVectorField_apply, structuralOp_apply, hB.skew f s]

/-- Structural operator coefficients satisfy `b_j = -c_j` (`main.tex:178`) when
`J_{ij} = -J_{ji}`. -/
theorem structuralCoeffB_eq_neg_C {A ι : Type*} [CommRing A] [Algebra ℝ A] [Fintype ι]
    (J : ι → ι → A) (hJ : ∀ i j : ι, J i j = -J j i) (X : ι → Derivation ℝ A A)
    (s : A) (j : ι) :
    structuralCoeffB J X s j = -structuralCoeffC J X s j := by
  rw [structuralCoeffB_def, structuralCoeffC_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hJ i j, neg_mul]

end GeometricGPWBProperties

/-! ### Supplementary Non-Symplectic Vector Field and Lie-Bracket Identities -/

section PreservedNonSymplecticAndLieBracket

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

/-- Vector-field derivation representation of `gpwb`:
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
private theorem lieDeriv_ofFunction_eq_local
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

/-- Lie-derivative representation of `gpwb` on `0`-forms:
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
    lieDeriv_ofFunction_eq_local, lieDeriv_ofFunction_eq_local]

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
`[X_f^M, X_g^M] = [X_f, X_g] + f • [X_χ, X_g] + g • [X_f, X_χ] + (2 B(f, g) + G(χ, f, g)) • X_χ`.
-/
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
Hamiltonian function `H` in terms of `[X_f, X_g] H`, `w = B χ H`, and `fHatPairing`. -/
theorem mlieBracket_nonSymplecticVectorField_apply_hamiltonian (hB : B.IsPoissonBracket)
    (χ f g H : C^∞⟮I, M; ℝ⟯) :
    TauCeti.vectorFieldDerivation
        ((TauCeti.LieAlgebroid.tangent I M).bracket
          (nonSymplecticVectorField hB χ f) (nonSymplecticVectorField hB χ g)) H =
      TauCeti.vectorFieldDerivation
        ((TauCeti.LieAlgebroid.tangent I M).bracket
          (hB.hamiltonianVectorField f) (hB.hamiltonianVectorField g)) H +
        2 • wDynamics hB χ H * B f g - fHatPairing B χ H (-wDynamics hB χ H) f g := by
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
      B (wDynamics hB χ H) g x - B χ (B H g) x := by
    rw [hB.mlieBracket_hamiltonianVectorField, hB.mvfderiv_hamiltonianVectorField,
      wDynamics_eq_bracket_chi]
    have hjac : B (B χ g) H = B (B χ H) g - B χ (B H g) := by
      have hj := hB.jacobi H χ g
      rw [hB.skew H (B χ g), hB.skew g H, hB.skew g (B H χ), hB.skew H χ] at hj
      simp only [LinearMap.map_neg, LinearMap.neg_apply] at hj
      linear_combination -hj
    rw [hjac, ContMDiffMap.coe_sub, Pi.sub_apply]
  have h3 : mvfderiv I H x
      (mlieBracket I (hB.hamiltonianVectorField f) (hB.hamiltonianVectorField χ) x) =
      -B (wDynamics hB χ H) f x + B χ (B H f) x := by
    rw [mlieBracket_swap, Pi.neg_apply, map_neg, hB.mlieBracket_hamiltonianVectorField,
      hB.mvfderiv_hamiltonianVectorField, wDynamics_eq_bracket_chi]
    have hjac : -B (B χ f) H = -B (B χ H) f + B χ (B H f) := by
      have hj := hB.jacobi H χ f
      rw [hB.skew H (B χ f), hB.skew f H, hB.skew f (B H χ), hB.skew H χ] at hj
      simp only [LinearMap.map_neg, LinearMap.neg_apply] at hj
      linear_combination hj
    have hjacx := congrArg (· x) hjac
    simp only [ContMDiffMap.coe_neg, Pi.neg_apply, ContMDiffMap.coe_add, Pi.add_apply] at hjacx
    exact hjacx
  have h4 : mvfderiv I H x (hB.hamiltonianVectorField χ x) = wDynamics hB χ H x := by
    rw [hB.mvfderiv_hamiltonianVectorField, wDynamics_eq_bracket_chi]
  rw [h1, h2, h3, h4]
  simp only [fHatPairing_apply, fHatOperator_apply, xChiPairing_apply, map_neg,
    LinearMap.neg_apply, ContMDiffMap.coe_sub, ContMDiffMap.coe_add, ContMDiffMap.coe_mul,
    ContMDiffMap.coe_neg, Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Pi.neg_apply, two_smul]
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
      -(2 • wDynamics hB χ H * B f g) + fHatPairing B χ H (-wDynamics hB χ H) f g := by
  rw [mlieBracket_nonSymplecticVectorField_apply_hamiltonian hB χ f g H]
  ring

end PreservedNonSymplecticAndLieBracket

end Papers.arxiv_1711_04629

end
