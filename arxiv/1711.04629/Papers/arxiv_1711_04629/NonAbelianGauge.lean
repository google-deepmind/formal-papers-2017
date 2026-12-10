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

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Coordinate GCHS, Covariant Divergence Identities, Curvature Matrix, and Section 3.1 Example

This module formalizes the coordinate equations, Theorem 3, the curvature identity `D_l w`, and
the worked 3D example in Sections 3 and 3.1 of Gen Wang's manuscript *"On the non-Abelian Lie
bracket and the generalized covariant Hamilton system"* (`.source/main.tex` in the
`arXiv:1711.04629v4` source package):

1. **Coordinate GCHS and S-dynamics equations (`main.tex:200-215`, Eq. (3.1))**:
   `gchs_coord_velocity`, `gchs_wDynamics_pairing`, `gchs_coord_covariantTimeDeriv`,
   `covariantTimeOp_eq_sum_covariantDerivOp`.
2. **Covariant divergence identity (Theorem 3 and Eq. (3.3), `main.tex:233-249`)**:
   `covariantDerivOp_covariantTimeOp_apply`, `covariantDerivOp_covariantTimeOp_coord`,
   `sum_covariantDerivOp_covariantTimeOp_coord` (general dimension `m`),
   `sum_covariantDerivOp_covariantTimeOp_coord_of_pairing` (yielding `(m + 1) • w` under
   `A ⋅ v = w`), `sum_covariantDerivOp_covariantTimeOp_coord_two`, and
   `sum_covariantDerivOp_covariantTimeOp_euclidean`.
3. **Curvature identity for `D_l w` (`main.tex:253-255`)**: `curvatureMatrix_eq` and
   `covariantDerivOp_pairing_eq`.
4. **Section 3.1 worked 3D example (`main.tex:277-318`)**: `ex3StructMatrix`,
   `ex3PoissonBracket`, `isPoissonBracket_ex3PoissonBracket`, `ex3Hamiltonian`,
   `ex3_unperturbed_velocity`, `ex3_structuralCoeffC_and_B`, `ex3_tghs_and_wDynamics`,
   `exists_smooth_ex3_log_potential`, and `ex3_log_potential_eval`.

Additionally, the final section retains standalone supplementary identities for
`curvatureOp`, `qsuOp`, `reciprocalCurlForce`, `anticommutatorForceOp`, and `reciprocalTensor`.

## Formalization notes

In Theorem 3 (`main.tex:233-248`), summing `δ_{kk}` over `k : Fin m` produces `(m : ℝ) • w` rather
than `1 • w`, so even under the GCHS pairing `A ⋅ v = w` the exact identity yields
`∇ ⋅ v + (x ⋅ D + (m + 1)) w` rather than `∇ ⋅ v + (x ⋅ D + 2) w` (see `README.md` and
`covariantDivergence_dim_and_connection_counterexample` in `Counterexamples.lean`).
-/

public section

open TauCeti
open scoped ContDiff Manifold

namespace Papers.arxiv_1711_04629

/-! ### Coordinate GCHS and S-Dynamics Equations (Section 3) -/

section CoordinateGCHS

variable {A ι : Type*} [CommRing A] [Algebra ℝ A] [Fintype ι]

/-- Coordinate TGHS velocity formula (`main.tex:206, 210-211`):
`{x_k, H}_{GPB} - H * {s, x_k}_{GPB} = ∑ j, J_{kj} * D_j H = (∑ j, J_{kj} * X_j H) + H * c_k`
for an antisymmetric structural matrix `J_{ij} = -J_{ji}` and dual coordinates
`X_l x_k = δ_{lk}`. -/
theorem gchs_coord_velocity [DecidableEq ι] (X : ι → Derivation ℝ A A) (J : ι → ι → A)
    (hJ : ∀ i j : ι, J i j = -J j i) (x : ι → A)
    (hx : ∀ l k : ι, X l (x k) = if l = k then 1 else 0) (s H : A) (k : ι) :
    gpbFromMatrix X J (x k) H - H * gpbFromMatrix X J s (x k) =
        ∑ j : ι, J k j * covariantDerivOp X s j H ∧
      gpbFromMatrix X J (x k) H - H * gpbFromMatrix X J s (x k) =
        (∑ j : ι, J k j * X j H) + H * structuralCoeffC J X s k := by
  have h1 : gpbFromMatrix X J (x k) H = ∑ j : ι, J k j * X j H := by
    rw [gpbFromMatrix_apply]
    simp [hx]
  have h2 : gpbFromMatrix X J s (x k) = ∑ i : ι, J i k * X i s := by
    rw [gpbFromMatrix_apply]
    simp [hx]
  have hneg : -H * (∑ i : ι, J i k * X i s) = H * structuralCoeffC J X s k := by
    rw [neg_mul, Finset.mul_sum, ← Finset.sum_neg_distrib, structuralCoeffC_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hJ i k, structuralDeriv_apply]
    ring
  have hcov : ∑ j : ι, J k j * covariantDerivOp X s j H =
      (∑ j : ι, J k j * X j H) + H * structuralCoeffC J X s k := by
    simp only [covariantDerivOp_apply, ← structuralDeriv_apply, mul_add, Finset.sum_add_distrib,
      structuralCoeffC_def, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  refine ⟨?_, ?_⟩
  · rw [hcov, h1, h2, sub_eq_add_neg, neg_mul_eq_neg_mul, hneg]
  · rw [h1, h2, sub_eq_add_neg, neg_mul_eq_neg_mul, hneg]

/-- S-dynamics pairing identity (`main.tex:207, 212`):
`w = {s, H}_{GPB} = ∑ k, A_k * (∑ j, J_{kj} * D_j H) = ∑ j, b_j * X_j H`. -/
theorem gchs_wDynamics_pairing (X : ι → Derivation ℝ A A) (J : ι → ι → A)
    (hJ : ∀ i j : ι, J i j = -J j i) (s H : A) :
    gpbFromMatrix X J s H =
        ∑ k : ι, structuralDeriv X s k * (∑ j : ι, J k j * covariantDerivOp X s j H) ∧
      gpbFromMatrix X J s H = ∑ j : ι, structuralCoeffB J X s j * X j H := by
  have hAA : ∑ k : ι, ∑ j : ι, J k j * structuralDeriv X s k * structuralDeriv X s j = 0 := by
    have hneg :
        ∑ k : ι, ∑ j : ι, J k j * structuralDeriv X s k * structuralDeriv X s j =
          -(∑ k : ι, ∑ j : ι, J k j * structuralDeriv X s k * structuralDeriv X s j) := by
      calc ∑ k : ι, ∑ j : ι, J k j * structuralDeriv X s k * structuralDeriv X s j
          = ∑ j : ι, ∑ k : ι, J k j * structuralDeriv X s k * structuralDeriv X s j :=
            Finset.sum_comm
        _ = ∑ j : ι, ∑ k : ι, -(J j k * structuralDeriv X s j * structuralDeriv X s k) := by
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
            rw [hJ k j]
            ring
        _ = -(∑ j : ι, ∑ k : ι, J j k * structuralDeriv X s j * structuralDeriv X s k) := by
            simp only [Finset.sum_neg_distrib]
    have h2 :
        (∑ k : ι, ∑ j : ι, J k j * structuralDeriv X s k * structuralDeriv X s j) +
          (∑ k : ι, ∑ j : ι, J k j * structuralDeriv X s k * structuralDeriv X s j) = 0 :=
      eq_neg_iff_add_eq_zero.mp hneg
    have htwo :
        (2 : ℝ) • (∑ k : ι, ∑ j : ι,
          J k j * structuralDeriv X s k * structuralDeriv X s j) = 0 := by
      rwa [two_smul]
    simpa [smul_smul] using congrArg ((2 : ℝ)⁻¹ • ·) htwo
  have hb : gpbFromMatrix X J s H = ∑ j : ι, structuralCoeffB J X s j * X j H := by
    rw [gpbFromMatrix_apply, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [structuralCoeffB_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [structuralDeriv_apply, mul_assoc]
  refine ⟨?_, hb⟩
  rw [hb]
  calc ∑ j : ι, structuralCoeffB J X s j * X j H
      = (∑ k : ι, ∑ j : ι, structuralDeriv X s k * (J k j * X j H)) +
          H * ∑ k : ι, ∑ j : ι, J k j * structuralDeriv X s k * structuralDeriv X s j := by
        rw [hAA, mul_zero, add_zero, Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [structuralCoeffB_def, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
    _ = ∑ k : ι, structuralDeriv X s k * (∑ j : ι, J k j * covariantDerivOp X s j H) := by
        rw [Finset.mul_sum]
        simp only [Finset.mul_sum]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [covariantDerivOp_apply, structuralDeriv_apply, structuralDeriv_apply]
        ring

/-- Coordinate covariant time derivative expansion (`main.tex:209`):
`D_t x_k = ∑ j, J_{kj} X_j H + H c_k + x_k w` whenever `dt (x_k) = ∑ j, J_{kj} D_j H`. -/
theorem gchs_coord_covariantTimeDeriv (X : ι → Derivation ℝ A A) (J : ι → ι → A)
    (dt : Derivation ℝ A A) (s H w : A) (x : ι → A)
    (hdt : ∀ k : ι, dt (x k) = ∑ j : ι, J k j * covariantDerivOp X s j H) (k : ι) :
    covariantTimeOp dt w (x k) =
      (∑ j : ι, J k j * X j H) + H * structuralCoeffC J X s k + x k * w := by
  rw [covariantTimeOp_apply, hdt k]
  simp only [covariantDerivOp_apply, ← structuralDeriv_apply, mul_add, Finset.sum_add_distrib,
    structuralCoeffC_def, Finset.mul_sum]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  · rw [mul_comm w (x k)]

/-- Covariant time operator as directional covariant derivative (`main.tex:214-215`):
when `dt = ∑ k, v_k • X_k` and `w = ∑ k, A_k * v_k`, `D_t f = ∑ k, v_k * D_k f`. -/
theorem covariantTimeOp_eq_sum_covariantDerivOp (X : ι → Derivation ℝ A A) (dt : Derivation ℝ A A)
    (s w : A) (v : ι → A) (hdt : dt = ∑ k : ι, v k • X k)
    (hw : w = ∑ k : ι, structuralDeriv X s k * v k) (f : A) :
    covariantTimeOp dt w f = ∑ k : ι, v k * covariantDerivOp X s k f := by
  have hsum_apply : ∀ (u : Finset ι) (D : ι → Derivation ℝ A A),
      (∑ k ∈ u, D k) f = ∑ k ∈ u, D k f := by
    classical
    intro u D
    refine Finset.induction_on u (by simp) fun a u ha ih ↦ ?_
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]
  rw [covariantTimeOp_apply, hdt, hw, hsum_apply, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_apply, smul_eq_mul, covariantDerivOp_apply, structuralDeriv_apply]
  ring

end CoordinateGCHS

/-! ### Covariant Time-Coordinate Divergence and Curvature Identities (Section 3) -/

section TimeCoordinateIdentities

/-- General covariant derivative `D_l (D_t f)` along an arbitrary derivation `X_l`. -/
theorem covariantDerivOp_covariantTimeOp_apply {A ι : Type*} [CommRing A] [Algebra ℝ A]
    (X : ι → Derivation ℝ A A) (s : A) (dt : Derivation ℝ A A) (w f : A) (l : ι) :
    covariantDerivOp X s l (covariantTimeOp dt w f) =
      X l (dt f) + structuralDeriv X s l * dt f +
        f * covariantDerivOp X s l w + w * X l f := by
  rw [covariantDerivOp_apply, covariantTimeOp_apply, map_add, (X l).leibniz w f,
    smul_eq_mul, smul_eq_mul, covariantDerivOp_apply, structuralDeriv_apply]
  ring

/-- Componentwise covariant derivative `D_l (D_t x_k)` (**Eq. (3.3)**, `main.tex:238-243`,
cf. **Eq. (3.1)**, `main.tex:200-202`) along dual coordinate derivations `X_l` satisfying
`X_l (x_k) = δ_{lk}`. -/
theorem covariantDerivOp_covariantTimeOp_coord {A ι : Type*} [CommRing A] [Algebra ℝ A]
    [DecidableEq ι] (X : ι → Derivation ℝ A A) (s : A) (dt : Derivation ℝ A A) (w : A)
    (x : ι → A) (hx : ∀ l k : ι, X l (x k) = if l = k then 1 else 0) (l k : ι) :
    covariantDerivOp X s l (covariantTimeOp dt w (x k)) =
      X l (dt (x k)) + structuralDeriv X s l * dt (x k) +
        x k * covariantDerivOp X s l w + (if l = k then w else 0) := by
  rw [covariantDerivOp_covariantTimeOp_apply, hx l k]
  split_ifs <;> ring

/-- General-dimension covariant divergence identity (**Theorem 3** and **Eq. (3.3)**,
`main.tex:233-248`):
`∑ k, D_k (D_t x_k) = ∑ k, X_k (dt x_k) + ∑ k, A_k * dt x_k + ∑ k, x_k * D_k w + m • w`
for `m` dual coordinates. -/
theorem sum_covariantDerivOp_covariantTimeOp_coord {A : Type*} [CommRing A] [Algebra ℝ A]
    (m : ℕ) (X : Fin m → Derivation ℝ A A) (s : A) (dt : Derivation ℝ A A) (w : A)
    (x : Fin m → A) (hx : ∀ l k : Fin m, X l (x k) = if l = k then 1 else 0) :
    ∑ k : Fin m, covariantDerivOp X s k (covariantTimeOp dt w (x k)) =
      (∑ k : Fin m, X k (dt (x k))) + (∑ k : Fin m, structuralDeriv X s k * dt (x k)) +
        (∑ k : Fin m, x k * covariantDerivOp X s k w) + (m : ℝ) • w := by
  have hterm : ∀ k : Fin m,
      covariantDerivOp X s k (covariantTimeOp dt w (x k)) =
        X k (dt (x k)) + structuralDeriv X s k * dt (x k) +
          x k * covariantDerivOp X s k w + w := fun k ↦ by
    rw [covariantDerivOp_covariantTimeOp_coord X s dt w x hx k k]
    simp only [↓reduceIte]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    Algebra.smul_def, map_natCast]

/-- Dimension-dependent specialization of **Theorem 3** (`main.tex:233-248`) when the
S-dynamics pairing `w = ∑ k, A_k * dt x_k` holds:
`∑ k, D_k (D_t x_k) = ∑ k, X_k (dt x_k) + ∑ k, x_k * D_k w + (m + 1) • w`. -/
theorem sum_covariantDerivOp_covariantTimeOp_coord_of_pairing {A : Type*} [CommRing A]
    [Algebra ℝ A] (m : ℕ) (X : Fin m → Derivation ℝ A A) (s : A) (dt : Derivation ℝ A A)
    (w : A) (x : Fin m → A) (hx : ∀ l k : Fin m, X l (x k) = if l = k then 1 else 0)
    (hw : w = ∑ k : Fin m, structuralDeriv X s k * dt (x k)) :
    ∑ k : Fin m, covariantDerivOp X s k (covariantTimeOp dt w (x k)) =
      (∑ k : Fin m, X k (dt (x k))) + (∑ k : Fin m, x k * covariantDerivOp X s k w) +
        ((m + 1 : ℕ) : ℝ) • w := by
  rw [sum_covariantDerivOp_covariantTimeOp_coord m X s dt w x hx, ← hw, Nat.cast_add,
    Nat.cast_one, add_smul, one_smul]
  ring_nf

/-- Two-dimensional specialization (`m = 2`) of **Theorem 3** (`main.tex:233-248`) retaining the
explicit connection-velocity term `∑ k, A_k * dt x_k` and trace `2 * w`. -/
theorem sum_covariantDerivOp_covariantTimeOp_coord_two {A : Type*} [CommRing A] [Algebra ℝ A]
    (X : Fin 2 → Derivation ℝ A A) (s : A) (dt : Derivation ℝ A A) (w : A)
    (x : Fin 2 → A) (hx : ∀ l k : Fin 2, X l (x k) = if l = k then 1 else 0) :
    ∑ k : Fin 2, covariantDerivOp X s k (covariantTimeOp dt w (x k)) =
      (∑ k : Fin 2, X k (dt (x k))) + (∑ k : Fin 2, structuralDeriv X s k * dt (x k)) +
        (∑ k : Fin 2, x k * covariantDerivOp X s k w) + 2 * w := by
  simpa [Algebra.smul_def, map_ofNat] using
    sum_covariantDerivOp_covariantTimeOp_coord 2 X s dt w x hx

/-- Concrete instantiation of **Theorem 3** (`main.tex:233-248`) on smooth functions on
`EuclideanSpace ℝ (Fin m)` along coordinate directional derivations `TauCeti.lineDerivation ℝ (b k)`
and coordinate functions `b.smoothCoord k`. -/
theorem sum_covariantDerivOp_covariantTimeOp_euclidean (m : ℕ)
    (b : Module.Basis (Fin m) ℝ (EuclideanSpace ℝ (Fin m)))
    (s : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin m)), EuclideanSpace ℝ (Fin m); ℝ⟯)
    (dt : Derivation ℝ
      C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin m)), EuclideanSpace ℝ (Fin m); ℝ⟯
      C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin m)), EuclideanSpace ℝ (Fin m); ℝ⟯)
    (w : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin m)), EuclideanSpace ℝ (Fin m); ℝ⟯) :
    ∑ k : Fin m,
        covariantDerivOp (fun i ↦ TauCeti.lineDerivation ℝ (b i)) s k
          (covariantTimeOp dt w (b.smoothCoord k)) =
      (∑ k : Fin m, TauCeti.lineDerivation ℝ (b k) (dt (b.smoothCoord k))) +
        (∑ k : Fin m,
          structuralDeriv (fun i ↦ TauCeti.lineDerivation ℝ (b i)) s k * dt (b.smoothCoord k)) +
        (∑ k : Fin m,
          b.smoothCoord k * covariantDerivOp (fun i ↦ TauCeti.lineDerivation ℝ (b i)) s k w) +
        (m : ℝ) • w :=
  sum_covariantDerivOp_covariantTimeOp_coord m (fun i ↦ TauCeti.lineDerivation ℝ (b i)) s dt w
    b.smoothCoord (fun l k ↦ by simpa only [eq_comm] using b.lineDerivation_smoothCoord l k)

/-- Explicit form of the geometric potential curvature matrix
`B_{kl} = D_l A_k = X_l A_k + A_k A_l` (`main.tex:255`). -/
theorem curvatureMatrix_eq {A ι : Type*} [CommRing A] [Algebra ℝ A]
    (X : ι → Derivation ℝ A A) (s : A) (k l : ι) :
    curvatureMatrix X s k l = X l (structuralDeriv X s k) + structuralDeriv X s k *
      structuralDeriv X s l := by
  simp only [curvatureMatrix_def, covariantDerivOp_apply, structuralDeriv_apply]
  ring

/-- Covariant derivative of the S-dynamics pairing `D_l w = D_l (∑ k, A_k v_k)`
(`main.tex:253-255`):
`D_l (∑ k, A_k * v_k) = ∑ k, v_k * B_{kl} + ∑ k, A_k * X_l v_k`. -/
theorem covariantDerivOp_pairing_eq {A ι : Type*} [CommRing A] [Algebra ℝ A] [Fintype ι]
    (X : ι → Derivation ℝ A A) (s : A) (v : ι → A) (l : ι) :
    covariantDerivOp X s l (∑ k : ι, structuralDeriv X s k * v k) =
      (∑ k : ι, v k * curvatureMatrix X s k l) +
        (∑ k : ι, structuralDeriv X s k * X l (v k)) := by
  rw [covariantDerivOp_apply, map_sum, Finset.mul_sum]
  simp_rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Derivation.leibniz, smul_eq_mul, curvatureMatrix_eq, structuralDeriv_apply]
  ring

end TimeCoordinateIdentities

/-! ### Section 3.1: Worked Three-Dimensional Example -/

section WorkedExample3D

private lemma ex3_lineDerivation_smoothCoord_self
    (b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) (i : Fin 3) :
    TauCeti.lineDerivation ℝ (b i) (b.smoothCoord i) = 1 := by
  simp [b.lineDerivation_smoothCoord]

private lemma ex3_lineDerivation_smoothCoord_ne
    (b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) {i j : Fin 3} (hij : j ≠ i) :
    TauCeti.lineDerivation ℝ (b i) (b.smoothCoord j) = 0 := by
  simp [b.lineDerivation_smoothCoord, hij]

/-- Structural matrix `J` of the worked 3D example (**Section 3.1**, `main.tex:287-291`):
`J = [[0, 1, 2 x₁], [-1, 0, 2 x₀], [-2 x₁, -2 x₀, 0]]` (in 0-based coordinates `(x₀, x₁, x₂)`
representing `(x₁, x₂, x₃)`). -/
@[expose] noncomputable def ex3StructMatrix :
    Fin 3 → Fin 3 → C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), EuclideanSpace ℝ (Fin 3); ℝ⟯ :=
  let c := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.smoothCoord
  ![![0, 1, 2 * c 1], ![-1, 0, 2 * c 0], ![-2 * c 1, -2 * c 0, 0]]

/-- Antisymmetry `J_{ij} = -J_{ji}` (`main.tex:287-291`) of `ex3StructMatrix`. -/
theorem ex3StructMatrix_skew (i j : Fin 3) :
    ex3StructMatrix i j = -ex3StructMatrix j i := by
  fin_cases i <;> fin_cases j <;> simp [ex3StructMatrix]

/-- Generalized Poisson bracket on `EuclideanSpace ℝ (Fin 3)` induced by `ex3StructMatrix`
(**Section 3.1**, `main.tex:287-291`). -/
@[expose] noncomputable def ex3PoissonBracket :
    C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), EuclideanSpace ℝ (Fin 3); ℝ⟯ →ₗ[ℝ]
      C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), EuclideanSpace ℝ (Fin 3); ℝ⟯ →ₗ[ℝ]
        C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), EuclideanSpace ℝ (Fin 3); ℝ⟯ :=
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let c := b.smoothCoord
  let d (i : Fin 3) := TauCeti.lineDerivation ℝ (b i)
  (LinearMap.wedgeBiderivation (d 1) (d 0)).restrictScalars ℝ +
    (2 * c 1) • (LinearMap.wedgeBiderivation (d 2) (d 0)).restrictScalars ℝ +
    (2 * c 0) • (LinearMap.wedgeBiderivation (d 2) (d 1)).restrictScalars ℝ

/-- Expansion of `ex3PoissonBracket f g` in coordinate directional derivations. -/
theorem ex3PoissonBracket_def
    (f g : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), EuclideanSpace ℝ (Fin 3); ℝ⟯) :
    let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    let c := b.smoothCoord
    let d (i : Fin 3) := TauCeti.lineDerivation ℝ (b i)
    ex3PoissonBracket f g =
      (d 0 f * d 1 g - d 1 f * d 0 g) +
        (2 * c 1) * (d 0 f * d 2 g - d 2 f * d 0 g) +
        (2 * c 0) * (d 1 f * d 2 g - d 2 f * d 1 g) := by
  simp only [ex3PoissonBracket, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.restrictScalars_apply, LinearMap.wedgeBiderivation_apply, smul_eq_mul]

/-- Identification of `ex3PoissonBracket` with `gpbFromMatrix _ ex3StructMatrix`. -/
theorem ex3PoissonBracket_eq_gpbFromMatrix
    (f g : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), EuclideanSpace ℝ (Fin 3); ℝ⟯) :
    let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    let d (i : Fin 3) := TauCeti.lineDerivation ℝ (b i)
    ex3PoissonBracket f g = gpbFromMatrix d ex3StructMatrix f g := by
  dsimp only
  rw [ex3PoissonBracket_def, gpbFromMatrix_apply, Fin.sum_univ_three]
  simp [Fin.sum_univ_three, ex3StructMatrix]
  ring

/-- `ex3PoissonBracket` is a genuine Poisson bracket on `EuclideanSpace ℝ (Fin 3)`
(**Section 3.1**, `main.tex:287-291`). -/
theorem isPoissonBracket_ex3PoissonBracket : ex3PoissonBracket.IsPoissonBracket := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have hcomm : ∀ i j : Fin 3, ∀ f,
      TauCeti.lineDerivation ℝ (b i) (TauCeti.lineDerivation ℝ (b j) f) =
        TauCeti.lineDerivation ℝ (b j) (TauCeti.lineDerivation ℝ (b i) f) :=
    fun i j f ↦ LinearMap.congr_fun (TauCeti.commute_lineDerivation (b i) (b j)) f
  have hdc : ∀ i j : Fin 3, TauCeti.lineDerivation ℝ (b i) (b.smoothCoord j) =
      if j = i then 1 else 0 := b.lineDerivation_smoothCoord
  have h2 : ∀ i : Fin 3, TauCeti.lineDerivation ℝ (b i) (2 :
      C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), EuclideanSpace ℝ (Fin 3); ℝ⟯) = 0 := fun i ↦ by
    rw [show (2 : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), EuclideanSpace ℝ (Fin 3); ℝ⟯) = 1 + 1
      from one_add_one_eq_two.symm, map_add, Derivation.map_one_eq_zero, add_zero]
  have hd2c : ∀ i j : Fin 3,
      TauCeti.lineDerivation ℝ (b i) (2 * b.smoothCoord j) = if j = i then 2 else 0 :=
    fun i j ↦ by
      rw [Derivation.leibniz, h2 i, hdc i j, smul_eq_mul, smul_eq_mul, mul_zero, add_zero]
      split_ifs <;> ring
  rw [LinearMap.isPoissonBracket_iff]
  refine ⟨fun f ↦ by rw [ex3PoissonBracket_def]; ring, fun f g h ↦ ?_, fun f g h ↦ ?_⟩
  · simp only [ex3PoissonBracket_def, show (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis = b from rfl,
      map_add, map_sub, Derivation.leibniz, smul_eq_mul, hd2c]
    simp only [↓reduceIte, Fin.isValue, Fin.zero_ne_one, one_ne_zero,
      show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide]
    simp only [hcomm 1 0, hcomm 2 0, hcomm 2 1]
    ring
  · simp only [ex3PoissonBracket_def, Derivation.leibniz, smul_eq_mul]
    ring

/-- Hamiltonian `H = (1 / 2) * (x₀² + x₁²)` of the worked 3D example
(**Section 3.1**, `main.tex:286`). -/
@[expose] noncomputable def ex3Hamiltonian :
    C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), EuclideanSpace ℝ (Fin 3); ℝ⟯ :=
  let c := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.smoothCoord
  (1 / 2 : ℝ) • (c 0 ^ 2 + c 1 ^ 2)

private lemma ex3Hamiltonian_derivs :
    let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    let d (i : Fin 3) := TauCeti.lineDerivation ℝ (b i)
    d 0 ex3Hamiltonian = b.smoothCoord 0 ∧
      d 1 ex3Hamiltonian = b.smoothCoord 1 ∧
      d 2 ex3Hamiltonian = 0 := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have hdc : ∀ i j : Fin 3,
      TauCeti.lineDerivation ℝ (b i) (b.smoothCoord j ^ 2) =
        if j = i then (2 : ℝ) • b.smoothCoord j else 0 := fun i j ↦ by
    rw [sq, Derivation.leibniz, b.lineDerivation_smoothCoord i j, smul_eq_mul]
    split_ifs <;> simp only [mul_one, mul_zero, add_zero, two_smul]
  refine ⟨?_, ?_, ?_⟩
  · change TauCeti.lineDerivation ℝ (b 0)
        ((1 / 2 : ℝ) • (b.smoothCoord 0 ^ 2 + b.smoothCoord 1 ^ 2)) =
      b.smoothCoord 0
    rw [Derivation.map_smul, map_add, hdc 0 0, hdc 0 1]
    simp only [↓reduceIte, Fin.isValue, one_ne_zero, add_zero, smul_smul]
    norm_num
  · change TauCeti.lineDerivation ℝ (b 1)
        ((1 / 2 : ℝ) • (b.smoothCoord 0 ^ 2 + b.smoothCoord 1 ^ 2)) =
      b.smoothCoord 1
    rw [Derivation.map_smul, map_add, hdc 1 0, hdc 1 1]
    simp only [↓reduceIte, Fin.isValue, Fin.zero_ne_one, zero_add, smul_smul]
    norm_num
  · change TauCeti.lineDerivation ℝ (b 2)
        ((1 / 2 : ℝ) • (b.smoothCoord 0 ^ 2 + b.smoothCoord 1 ^ 2)) =
      0
    rw [Derivation.map_smul, map_add, hdc 2 0, hdc 2 1]
    simp only [Fin.isValue, show (0 : Fin 3) ≠ 2 by decide, ↓reduceIte,
      show (1 : Fin 3) ≠ 2 by decide, add_zero, smul_zero]

/-- Unperturbed generalized Hamiltonian velocities (`main.tex:281-284`):
`{x₀, H}_{GPB} = x₁`, `{x₁, H}_{GPB} = -x₀`, `{x₂, H}_{GPB} = -4 x₀ x₁`. -/
theorem ex3_unperturbed_velocity :
    let c := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.smoothCoord
    ex3PoissonBracket (c 0) ex3Hamiltonian = c 1 ∧
      ex3PoissonBracket (c 1) ex3Hamiltonian = -c 0 ∧
      ex3PoissonBracket (c 2) ex3Hamiltonian = -4 * c 0 * c 1 := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  obtain ⟨hH0, hH1, hH2⟩ := ex3Hamiltonian_derivs
  have hc := b.lineDerivation_smoothCoord
  refine ⟨?_, ?_, ?_⟩
  · rw [ex3PoissonBracket_def, hc 0 0, hc 1 0, hc 2 0, hH0, hH1, hH2]
    simp
  · rw [ex3PoissonBracket_def, hc 0 1, hc 1 1, hc 2 1, hH0, hH1, hH2]
    simp [one_ne_zero]
  · rw [ex3PoissonBracket_def, hc 0 2, hc 1 2, hc 2 2, hH0, hH1, hH2]
    simp [show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
    ring

/-- Vector field coefficients `c_j` and structural operator coefficients `b_j = -c_j` of the
worked 3D example (`main.tex:296-308`). -/
theorem ex3_structuralCoeffC_and_B
    (s : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), EuclideanSpace ℝ (Fin 3); ℝ⟯) :
    let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    let c := b.smoothCoord
    let d (i : Fin 3) := TauCeti.lineDerivation ℝ (b i)
    let A (i : Fin 3) := structuralDeriv d s i
    structuralCoeffC ex3StructMatrix d s 0 = A 1 + 2 * c 1 * A 2 ∧
      structuralCoeffC ex3StructMatrix d s 1 = -A 0 + 2 * c 0 * A 2 ∧
      structuralCoeffC ex3StructMatrix d s 2 = -2 * c 1 * A 0 - 2 * c 0 * A 1 ∧
      ∀ j : Fin 3, structuralCoeffB ex3StructMatrix d s j =
        -structuralCoeffC ex3StructMatrix d s j := by
  refine ⟨?_, ?_, ?_, fun j ↦ ?_⟩
  · simp [structuralCoeffC_def, Fin.sum_univ_three, ex3StructMatrix]
  · simp [structuralCoeffC_def, Fin.sum_univ_three, ex3StructMatrix]
  · simp [structuralCoeffC_def, Fin.sum_univ_three, ex3StructMatrix]
    ring
  · rw [structuralCoeffB_def, structuralCoeffC_def, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ex3StructMatrix_skew i j]
    ring

/-- TGHS coordinate equations and S-dynamics of the worked 3D example
(**Section 3.1**, `main.tex:293-310`). -/
theorem ex3_tghs_and_wDynamics
    (s : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), EuclideanSpace ℝ (Fin 3); ℝ⟯) :
    let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    let c := b.smoothCoord
    let d (i : Fin 3) := TauCeti.lineDerivation ℝ (b i)
    let dt := nghsTimeDeriv isPoissonBracket_ex3PoissonBracket s ex3Hamiltonian
    let w := wDynamics isPoissonBracket_ex3PoissonBracket s ex3Hamiltonian
    dt (c 0) = c 1 - ex3Hamiltonian * structuralCoeffB ex3StructMatrix d s 0 ∧
      dt (c 1) = -c 0 - ex3Hamiltonian * structuralCoeffB ex3StructMatrix d s 1 ∧
      dt (c 2) = -4 * c 0 * c 1 - ex3Hamiltonian * structuralCoeffB ex3StructMatrix d s 2 ∧
      w = c 1 * d 0 s - c 0 * d 1 s - 4 * c 0 * c 1 * d 2 s := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  obtain ⟨hv0, hv1, hv2⟩ := ex3_unperturbed_velocity
  obtain ⟨hH0, hH1, hH2⟩ := ex3Hamiltonian_derivs
  have hB_s_coord : ∀ k : Fin 3,
      ex3PoissonBracket s (b.smoothCoord k) =
        structuralCoeffB ex3StructMatrix (fun i ↦ TauCeti.lineDerivation ℝ (b i)) s k := by
    intro k
    rw [ex3PoissonBracket_eq_gpbFromMatrix, gpbFromMatrix_apply]
    dsimp only [b]
    simp only [Module.Basis.lineDerivation_smoothCoord, mul_ite, mul_one, mul_zero,
      structuralCoeffB_def, structuralDeriv_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp
  have hw_eq : wDynamics isPoissonBracket_ex3PoissonBracket s ex3Hamiltonian =
      b.smoothCoord 1 * TauCeti.lineDerivation ℝ (b 0) s -
        b.smoothCoord 0 * TauCeti.lineDerivation ℝ (b 1) s -
        4 * b.smoothCoord 0 * b.smoothCoord 1 * TauCeti.lineDerivation ℝ (b 2) s := by
    rw [wDynamics_eq_bracket_s, ex3PoissonBracket_def, hH0, hH1, hH2]
    ring
  refine ⟨?_, ?_, ?_, hw_eq⟩
  · rw [nghsTimeDeriv_apply, hv0, hB_s_coord 0]
  · rw [nghsTimeDeriv_apply, hv1, hB_s_coord 1]
  · rw [nghsTimeDeriv_apply, hv2, hB_s_coord 2]

/-- Existence of a globally smooth function `s : C^∞(ℝ³, ℝ)` agreeing on a neighborhood of any
nonzero point `x₀ ≠ 0` with `y ↦ Real.log (y₀² + y₁² + y₂²)` (**Section 3.1**,
`main.tex:311-313`). -/
theorem exists_smooth_ex3_log_potential {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ≠ 0) :
    ∃ s : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), EuclideanSpace ℝ (Fin 3); ℝ⟯,
      (fun y : EuclideanSpace ℝ (Fin 3) ↦
        Real.log (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2)) =ᶠ[nhds x₀] s := by
  let l2 (y : EuclideanSpace ℝ (Fin 3)) : ℝ := y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2
  have hl2_pos : ∀ y : EuclideanSpace ℝ (Fin 3), y ≠ 0 → 0 < l2 y := fun y hy ↦ by
    have hne : y 0 ≠ 0 ∨ y 1 ≠ 0 ∨ y 2 ≠ 0 := by
      by_contra h
      push Not at h
      apply hy
      ext i
      fin_cases i <;> simp [h]
    rcases hne with h0 | h1 | h2 <;> positivity
  have hl2_cd : ContDiff ℝ (⊤ : ℕ∞) l2 :=
    ((EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.pow 2).add
      ((EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.pow 2) |>.add
      ((EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.pow 2)
  let r := ‖x₀‖
  have hr : 0 < r := norm_pos_iff.mpr hx₀
  let φ : ContDiffBump x₀ := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have hcd : ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ φ y * Real.log (l2 y)) := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y = 0
    · subst hy
      have hev : (fun z ↦ φ z * Real.log (l2 z)) =ᶠ[nhds (0 : EuclideanSpace ℝ (Fin 3))] 0 := by
        have hball := Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 3))
          (by positivity : 0 < r / 4)
        filter_upwards [hball] with z hz
        have hdist : φ.rOut ≤ dist z x₀ := by
          have htri : dist (0 : EuclideanSpace ℝ (Fin 3)) x₀ ≤ dist 0 z + dist z x₀ :=
            dist_triangle 0 z x₀
          have hz' : dist z 0 < r / 4 := Metric.mem_ball.mp hz
          rw [dist_comm 0 z] at htri
          rw [dist_zero_left] at htri
          change r / 2 ≤ dist z x₀
          linarith
        rw [φ.zero_of_le_dist hdist, zero_mul, Pi.zero_apply]
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · have hlog_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun z ↦ Real.log (l2 z)) y :=
        ContDiffAt.log (hl2_cd.contDiffAt) (hl2_pos y hy).ne'
      exact (φ.contDiff.contDiffAt).mul hlog_cd
  let s : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), EuclideanSpace ℝ (Fin 3); ℝ⟯ :=
    ⟨fun y ↦ φ y * Real.log (l2 y), hcd.contMDiff⟩
  refine ⟨s, ?_⟩
  filter_upwards [φ.eventuallyEq_one] with y hy
  have hy1 : φ y = 1 := hy
  change Real.log (l2 y) = φ y * Real.log (l2 y)
  rw [hy1, one_mul]

/-- Explicit evaluation of the worked 3D example (**Section 3.1**, `main.tex:314-317`) at any
`x₀ ≠ 0` for any smooth `s` locally equal to `Real.log (y₀² + y₁² + y₂²)`:
`A_i(x₀) = 2 x₀_i / l²`, exact `c₁, c₂, c₃`, and `w(x₀) = -8 x₀₀ x₀₁ x₀₂ / l²`. -/
theorem ex3_log_potential_eval {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ≠ 0)
    (s : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), EuclideanSpace ℝ (Fin 3); ℝ⟯)
    (hs : (fun y : EuclideanSpace ℝ (Fin 3) ↦ Real.log (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2)) =ᶠ[nhds x₀]
      s) :
    let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    let d (i : Fin 3) := TauCeti.lineDerivation ℝ (b i)
    let l2 := x₀ 0 ^ 2 + x₀ 1 ^ 2 + x₀ 2 ^ 2
    (∀ i : Fin 3, structuralDeriv d s i x₀ = 2 * x₀ i / l2) ∧
      structuralCoeffC ex3StructMatrix d s 0 x₀ = 2 * (x₀ 1 + 2 * x₀ 1 * x₀ 2) / l2 ∧
      structuralCoeffC ex3StructMatrix d s 1 x₀ = (-2 * x₀ 0 + 4 * x₀ 0 * x₀ 2) / l2 ∧
      structuralCoeffC ex3StructMatrix d s 2 x₀ = -8 * x₀ 0 * x₀ 1 / l2 ∧
      wDynamics isPoissonBracket_ex3PoissonBracket s ex3Hamiltonian x₀ =
        -8 * x₀ 0 * x₀ 1 * x₀ 2 / l2 := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let d (i : Fin 3) := TauCeti.lineDerivation ℝ (b i)
  let l2 : ℝ := x₀ 0 ^ 2 + x₀ 1 ^ 2 + x₀ 2 ^ 2
  have hl2 : 0 < l2 := by
    have hne : x₀ 0 ≠ 0 ∨ x₀ 1 ≠ 0 ∨ x₀ 2 ≠ 0 := by
      by_contra h
      push Not at h
      apply hx₀
      ext i
      fin_cases i <;> simp [h]
    rcases hne with h0 | h1 | h2 <;> positivity
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    (2 * x₀ 0) • (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) +
      (2 * x₀ 1) • (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) +
      (2 * x₀ 2) • (EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
  have hL_quad : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2)
      L x₀ := by
    have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0 ^ 2)
        ((2 * x₀ 0) • (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) x₀ := by
      simpa [smul_smul] using ((EuclideanSpace.proj 0 :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.pow 2)
    have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 1 ^ 2)
        ((2 * x₀ 1) • (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) x₀ := by
      simpa [smul_smul] using ((EuclideanSpace.proj 1 :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.pow 2)
    have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 2 ^ 2)
        ((2 * x₀ 2) • (EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) x₀ := by
      simpa [smul_smul] using ((EuclideanSpace.proj 2 :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.pow 2)
    exact (h0.add h1).add h2
  have hlog :
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ Real.log (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2))
        (l2⁻¹ • L) x₀ := by
    simpa only [Function.comp_def] using
      (Real.hasDerivAt_log hl2.ne').comp_hasFDerivAt x₀ hL_quad
  have hfs : fderiv ℝ (⇑s) x₀ = l2⁻¹ • L := by
    rw [← hs.fderiv_eq]
    exact hlog.fderiv
  have hA : ∀ i : Fin 3, structuralDeriv d s i x₀ = 2 * x₀ i / l2 := fun i ↦ by
    rw [structuralDeriv_apply, TauCeti.lineDerivation_apply_apply, hfs, smul_apply, smul_eq_mul]
    have hbi : L (b i) = 2 * x₀ i := by
      simp only [L, add_apply, smul_apply, smul_eq_mul, PiLp.proj_apply]
      fin_cases i <;> simp [b, EuclideanSpace.basisFun_apply]
    rw [hbi, div_eq_inv_mul]
  obtain ⟨hc0, hc1, hc2, _⟩ := ex3_structuralCoeffC_and_B s
  obtain ⟨_, _, _, hw⟩ := ex3_tghs_and_wDynamics s
  have hbcoord : ∀ i : Fin 3,
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.smoothCoord i x₀ = x₀ i := fun i ↦ by
    simp [Module.Basis.smoothCoord_apply, OrthonormalBasis.toBasis]
  have h2fn : (2 : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), EuclideanSpace ℝ (Fin 3); ℝ⟯) = 1 + 1 :=
    one_add_one_eq_two.symm
  have h2pt : (2 : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), EuclideanSpace ℝ (Fin 3); ℝ⟯) x₀ = 2 := by
    rw [h2fn, ContMDiffMap.coe_add, Pi.add_apply, ContMDiffMap.coe_one, Pi.one_apply]
    norm_num
  have h4pt : (4 : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), EuclideanSpace ℝ (Fin 3); ℝ⟯) x₀ = 4 := by
    have h4fn : (4 : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), EuclideanSpace ℝ (Fin 3); ℝ⟯) =
        (2 + 2) := by norm_num
    rw [h4fn, ContMDiffMap.coe_add, Pi.add_apply, h2pt]
    norm_num
  refine ⟨hA, ?_, ?_, ?_, ?_⟩
  · have hpt := congrArg (· x₀) hc0
    simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_mul, Pi.add_apply, Pi.mul_apply] at hpt
    rw [hpt, hbcoord 1, h2pt, hA 1, hA 2]
    ring
  · have hpt := congrArg (· x₀) hc1
    simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_neg, ContMDiffMap.coe_mul, Pi.add_apply,
      Pi.neg_apply, Pi.mul_apply] at hpt
    rw [hpt, hbcoord 0, h2pt, hA 0, hA 2]
    ring
  · have hpt := congrArg (· x₀) hc2
    simp only [ContMDiffMap.coe_sub, ContMDiffMap.coe_mul, ContMDiffMap.coe_neg, Pi.sub_apply,
      Pi.mul_apply, Pi.neg_apply] at hpt
    rw [hpt, hbcoord 0, hbcoord 1, h2pt, hA 0, hA 1]
    ring
  · have hpt := congrArg (· x₀) hw
    simp only [ContMDiffMap.coe_sub, ContMDiffMap.coe_mul, Pi.sub_apply, Pi.mul_apply] at hpt
    rw [hpt, hbcoord 0, hbcoord 1, h4pt, ← structuralDeriv_apply d s 0,
      ← structuralDeriv_apply d s 1, ← structuralDeriv_apply d s 2, hA 0, hA 1, hA 2]
    ring

end WorkedExample3D

/-! ### Supplementary Gauge-Covariant Operator and Reciprocal Tensor Identities -/

section PreservedGaugeOperators

attribute [local instance] LieRing.ofAssociativeRing

private lemma sum_smul_derivation_apply {A ι : Type*} [CommRing A] [Algebra ℝ A]
    (s : Finset ι) (f : ι → A) (X : ι → Derivation ℝ A A) (a : A) :
    (∑ k ∈ s, f k • X k) a = ∑ k ∈ s, f k * X k a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk, add_apply, smul_apply, smul_eq_mul, ih]

/-- Expansion of the gauge curvature operator `F_{ij} = [D_i, D_j]` in terms of structure
constants `c_{ij}^k` when `[X_i, X_j] = ∑ k, c_{ij}^k • X_k`. -/
theorem curvatureOp_eq_sum {A ι : Type*} [CommRing A] [Algebra ℝ A] [Fintype ι]
    (X : ι → Derivation ℝ A A) (χ : A) (c : ι → ι → ι → A)
    (hX : ∀ i j, ⁅X i, X j⁆ = ∑ k : ι, c i j k • X k) (i j : ι) :
    curvatureOp X χ i j = ∑ k : ι, c i j k • covariantDerivOp X χ k := by
  ext g
  have hg : ⁅X i, X j⁆ g = ∑ k : ι, c i j k * X k g := by
    rw [hX i j, sum_smul_derivation_apply]
  have hχ : ⁅X i, X j⁆ χ = ∑ k : ι, c i j k * X k χ := by
    rw [hX i j, sum_smul_derivation_apply]
  rw [Derivation.commutator_apply] at hg hχ
  rw [curvatureOp_apply, LinearMap.sum_apply]
  simp only [LinearMap.smul_apply, smul_eq_mul, covariantDerivOp_apply, map_add,
    Derivation.leibniz]
  calc
    X i (X j g) + X i χ * X j g + (X j χ * X i g + g * X i (X j χ) + X i χ * (X j χ * g)) -
        (X j (X i g) + X j χ * X i g + (X i χ * X j g + g * X j (X i χ) + X j χ * (X i χ * g)))
      = (X i (X j g) - X j (X i g)) + (X i (X j χ) - X j (X i χ)) * g := by ring
    _ = (∑ k : ι, c i j k * X k g) + (∑ k : ι, c i j k * X k χ) * g := by rw [hg, hχ]
    _ = ∑ k : ι, c i j k * (X k g + X k χ * g) := by
          rw [Finset.sum_mul, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          ring

/-- Expansion of the Qsu operator `q_i = ∑ j, v^j • F_{ij}` in terms of the Qsu coefficients
`w_i^k = ∑ j, v^j * c_{ij}^k` and gauge-covariant operators `D_k`. -/
theorem qsuOp_eq_sum {A ι : Type*} [CommRing A] [Algebra ℝ A] [Fintype ι]
    (X : ι → Derivation ℝ A A) (χ : A) (c : ι → ι → ι → A) (v : ι → A)
    (hX : ∀ i j, ⁅X i, X j⁆ = ∑ k : ι, c i j k • X k) (i : ι) :
    qsuOp X χ v i = ∑ k : ι, qsuCoeff v c i k • covariantDerivOp X χ k := by
  rw [qsuOp_def]
  simp_rw [curvatureOp_eq_sum X χ c hX, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_smul, qsuCoeff_def]

/-- Antisymmetry `F_{ij} = -F_{ji}` of the gauge curvature operator. -/
theorem curvatureOp_skew {A ι : Type*} [CommRing A] [Algebra ℝ A]
    (X : ι → Derivation ℝ A A) (χ : A) (i j : ι) :
    curvatureOp X χ i j = -curvatureOp X χ j i := by
  rw [curvatureOp_def, curvatureOp_def, lie_skew]

/-- Vanishing of the gauge curvature operator `F_{ij} = 0` when all derivations `X_i` commute. -/
theorem curvatureOp_eq_zero_of_commute {A ι : Type*} [CommRing A] [Algebra ℝ A]
    (X : ι → Derivation ℝ A A) (χ : A) (hX : ∀ i j, ⁅X i, X j⁆ = 0) (i j : ι) :
    curvatureOp X χ i j = 0 := by
  ext g
  have hg : ⁅X i, X j⁆ g = 0 := by
    rw [hX i j]
    rfl
  have hχ : ⁅X i, X j⁆ χ = 0 := by
    rw [hX i j]
    rfl
  rw [Derivation.commutator_apply, sub_eq_zero] at hg hχ
  rw [curvatureOp_apply, LinearMap.zero_apply]
  simp only [covariantDerivOp_apply, map_add, Derivation.leibniz, smul_eq_mul]
  rw [hg, hχ]
  ring

/-- Vanishing of the Qsu operator `q_i = 0` when all derivations `X_i` commute. -/
theorem qsuOp_eq_zero_of_commute {A ι : Type*} [CommRing A] [Algebra ℝ A] [Fintype ι]
    (X : ι → Derivation ℝ A A) (χ : A) (v : ι → A)
    (hX : ∀ i j, ⁅X i, X j⁆ = 0) (i : ι) :
    qsuOp X χ v i = 0 := by
  rw [qsuOp_def]
  simp [curvatureOp_eq_zero_of_commute X χ hX]

private lemma lie_lineDerivation_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u w : E) :
    ⁅TauCeti.lineDerivation ℝ u, TauCeti.lineDerivation ℝ w⁆ = 0 := by
  refine Derivation.ext fun f ↦ ?_
  rw [Derivation.commutator_apply, zero_apply]
  have hcomm := LinearMap.congr_fun (TauCeti.commute_lineDerivation (𝕜 := ℝ) u w).eq f
  exact sub_eq_zero.mpr hcomm

/-- Vanishing of the gauge curvature operator for coordinate directional derivations
`TauCeti.lineDerivation ℝ (b i)` on `EuclideanSpace ℝ (Fin m)`. -/
theorem curvatureOp_lineDerivation_eq_zero (m : ℕ)
    (b : Module.Basis (Fin m) ℝ (EuclideanSpace ℝ (Fin m)))
    (χ : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin m)), EuclideanSpace ℝ (Fin m); ℝ⟯)
    (i j : Fin m) :
    curvatureOp (fun k ↦ TauCeti.lineDerivation ℝ (b k)) χ i j = 0 :=
  curvatureOp_eq_zero_of_commute _ χ (fun k l ↦ lie_lineDerivation_eq_zero (b k) (b l)) i j

/-- Vanishing of the Qsu operator for coordinate directional derivations
`TauCeti.lineDerivation ℝ (b i)` on `EuclideanSpace ℝ (Fin m)`. -/
theorem qsuOp_lineDerivation_eq_zero (m : ℕ)
    (b : Module.Basis (Fin m) ℝ (EuclideanSpace ℝ (Fin m)))
    (χ : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin m)), EuclideanSpace ℝ (Fin m); ℝ⟯)
    (v : Fin m → C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin m)), EuclideanSpace ℝ (Fin m); ℝ⟯)
    (i : Fin m) :
    qsuOp (fun k ↦ TauCeti.lineDerivation ℝ (b k)) χ v i = 0 :=
  qsuOp_eq_zero_of_commute _ χ v (fun k l ↦ lie_lineDerivation_eq_zero (b k) (b l)) i

/-- Expansion of the scalar Qsu force `t_k = q_k H` in terms of covariant derivatives `D_j H` and
generalized forces `F_j = -D_j H`. -/
theorem qsuForceScalar_eq_sum {A ι : Type*} [CommRing A] [Algebra ℝ A] [Fintype ι]
    (X : ι → Derivation ℝ A A) (χ : A) (c : ι → ι → ι → A) (v : ι → A) (H : A)
    (hX : ∀ i j, ⁅X i, X j⁆ = ∑ r : ι, c i j r • X r) (k : ι) :
    qsuForceScalar X χ v H k = (∑ j : ι, qsuCoeff v c k j * covariantDerivOp X χ j H) ∧
      qsuForceScalar X χ v H k = -∑ j : ι, qsuCoeff v c k j * generalizedForce X χ H j := by
  have h1 : qsuForceScalar X χ v H k = ∑ j : ι, qsuCoeff v c k j * covariantDerivOp X χ j H := by
    rw [qsuForceScalar_def, qsuOp_eq_sum X χ c v hX k, LinearMap.sum_apply]
    simp only [LinearMap.smul_apply, smul_eq_mul]
  refine ⟨h1, h1.trans ?_⟩
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [generalizedForce_def, mul_neg, neg_neg]

/-- Identification of the covariant curl of the generalized force `u_{kj} = D_j F_k - D_k F_j` with
the curvature operator applied to the Hamiltonian, `F_{kj} H`. -/
theorem reciprocalCurlForce_eq_curvatureOp {A ι : Type*} [CommRing A] [Algebra ℝ A]
    (X : ι → Derivation ℝ A A) (χ H : A) (k j : ι) :
    reciprocalCurlForce X χ H k j = curvatureOp X χ k j H := by
  rw [reciprocalCurlForce_def, generalizedForce_def, generalizedForce_def,
    map_neg, map_neg, curvatureOp_apply]
  ring

/-- Expression of the covariant curl of the generalized force as the negated structure-constant
contraction `u_{kj} = -∑ i, c_{kj}^i F_i`. -/
theorem reciprocalCurlForce_eq_neg_structureForce {A ι : Type*} [CommRing A] [Algebra ℝ A]
    [Fintype ι] (X : ι → Derivation ℝ A A) (χ : A) (c : ι → ι → ι → A) (H : A)
    (hX : ∀ i j, ⁅X i, X j⁆ = ∑ r : ι, c i j r • X r) (k j : ι) :
    reciprocalCurlForce X χ H k j = -reciprocalStructureForce X χ c H k j := by
  rw [reciprocalCurlForce_eq_curvatureOp, curvatureOp_eq_sum X χ c hX k j,
    LinearMap.sum_apply, reciprocalStructureForce_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LinearMap.smul_apply, smul_eq_mul, generalizedForce_def, mul_neg, neg_neg]

/-- Antisymmetry `u_{jk} = -u_{kj}` of the covariant curl of the generalized force. -/
theorem reciprocalCurlForce_skew {A ι : Type*} [CommRing A] [Algebra ℝ A]
    (X : ι → Derivation ℝ A A) (χ H : A) (j k : ι) :
    reciprocalCurlForce X χ H j k = -reciprocalCurlForce X χ H k j := by
  rw [reciprocalCurlForce_eq_curvatureOp, reciprocalCurlForce_eq_curvatureOp,
    curvatureOp_skew, LinearMap.neg_apply]

/-- Rewriting the skew-symmetric pairing `∑ i j, J_{ij} (D_i H) A_j` in terms of the
generalized force components `F_i = -D_i H`. -/
theorem wDynamics_eq_force_pairing {A ι : Type*} [CommRing A] [Algebra ℝ A] [Fintype ι]
    (X : ι → Derivation ℝ A A) (χ H w : A) (J : ι → ι → A)
    (hJ : ∀ i j, J i j = -J j i)
    (hw : w = ∑ i : ι, ∑ j : ι, J i j * covariantDerivOp X χ i H * structuralDeriv X χ j) :
    w = ∑ i : ι, ∑ j : ι, J j i * generalizedForce X χ H i * structuralDeriv X χ j := by
  rw [hw]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hJ i j, generalizedForce_def]
  ring

/-- Supplementary reciprocal force pairing `(F_{ij} H, q_i H)` with `(u_{ij}, t_i)` and
`(-∑ k, c_{ij}^k F_k, -∑ k, w_i^k F_k)`. -/
theorem reciprocalForce_theorem {A ι : Type*} [CommRing A] [Algebra ℝ A] [Fintype ι]
    (X : ι → Derivation ℝ A A) (χ : A) (c : ι → ι → ι → A) (v : ι → A) (H : A)
    (hX : ∀ i j, ⁅X i, X j⁆ = ∑ k : ι, c i j k • X k) (i j : ι) :
    (curvatureOp X χ i j H, qsuOp X χ v i H) =
        (reciprocalCurlForce X χ H i j, qsuForceScalar X χ v H i) ∧
      (curvatureOp X χ i j H, qsuOp X χ v i H) =
        (-reciprocalStructureForce X χ c H i j,
          -∑ k : ι, qsuCoeff v c i k * generalizedForce X χ H k) := by
  refine ⟨Prod.ext (reciprocalCurlForce_eq_curvatureOp X χ H i j).symm rfl, Prod.ext ?_ ?_⟩
  · rw [← reciprocalCurlForce_eq_curvatureOp, reciprocalCurlForce_eq_neg_structureForce X χ c H hX]
  · exact (qsuForceScalar_eq_sum X χ c v H hX i).2

/-- Skew-indexed form of `reciprocalForce_theorem` pairing `(F_{ij} H, q_i H)` with
`(-u_{ji}, t_i)`. -/
theorem reciprocalForce_theorem_skew {A ι : Type*} [CommRing A] [Algebra ℝ A] [Fintype ι]
    (X : ι → Derivation ℝ A A) (χ : A) (c : ι → ι → ι → A) (v : ι → A) (H : A)
    (hX : ∀ i j, ⁅X i, X j⁆ = ∑ k : ι, c i j k • X k) (i j : ι) :
    (curvatureOp X χ i j H, qsuOp X χ v i H) =
        (-reciprocalCurlForce X χ H j i, qsuForceScalar X χ v H i) ∧
      (curvatureOp X χ i j H, qsuOp X χ v i H) =
        (-reciprocalStructureForce X χ c H i j,
          -∑ k : ι, qsuCoeff v c i k * generalizedForce X χ H k) := by
  have hmain := reciprocalForce_theorem X χ c v H hX i j
  refine ⟨?_, hmain.2⟩
  rw [reciprocalCurlForce_skew X χ H j i, neg_neg]
  exact hmain.1

/-- Non-Abelian Lie algebra example on `C^∞(ℝ²)` generated by `∂_x` and `e^x ∂_y` showing
`curvatureOp X χ 0 1 H ≠ reciprocalCurlForce X χ H 1 0`. -/
theorem reciprocalForce_unrepaired_counterexample :
    ∃ (X : Fin 2 →
        Derivation ℝ
          C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), EuclideanSpace ℝ (Fin 2); ℝ⟯
          C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), EuclideanSpace ℝ (Fin 2); ℝ⟯)
      (χ : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), EuclideanSpace ℝ (Fin 2); ℝ⟯)
      (c : Fin 2 → Fin 2 → Fin 2 →
        C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), EuclideanSpace ℝ (Fin 2); ℝ⟯)
      (H : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), EuclideanSpace ℝ (Fin 2); ℝ⟯),
      (∀ i j, ⁅X i, X j⁆ = ∑ k : Fin 2, c i j k • X k) ∧
        curvatureOp X χ 0 1 H ≠ reciprocalCurlForce X χ H 1 0 := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let expX : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), EuclideanSpace ℝ (Fin 2); ℝ⟯ :=
    ⟨fun p ↦ Real.exp (b.smoothCoord 0 p),
      Real.contDiff_exp.contMDiff.comp (b.smoothCoord 0).contMDiff⟩
  let X : Fin 2 →
      Derivation ℝ
        C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), EuclideanSpace ℝ (Fin 2); ℝ⟯
        C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), EuclideanSpace ℝ (Fin 2); ℝ⟯ :=
    ![TauCeti.lineDerivation ℝ (b 0), expX • TauCeti.lineDerivation ℝ (b 1)]
  let c : Fin 2 → Fin 2 → Fin 2 →
      C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), EuclideanSpace ℝ (Fin 2); ℝ⟯ :=
    fun i j k ↦ if i = 0 ∧ j = 1 ∧ k = 1 then 1 else if i = 1 ∧ j = 0 ∧ k = 1 then -1 else 0
  have hexpX : TauCeti.lineDerivation ℝ (b 0) expX = expX := by
    ext p
    rw [TauCeti.lineDerivation_apply_apply]
    have hd : HasFDerivAt (⇑expX)
        (Real.exp (b.coord 0 p) • LinearMap.toContinuousLinearMap (b.coord 0)) p := by
      have h1 : (⇑expX : EuclideanSpace ℝ (Fin 2) → ℝ) = Real.exp ∘ (b.coord 0) := by
        ext q
        change Real.exp (b.smoothCoord 0 q) = Real.exp (b.coord 0 q)
        rw [Module.Basis.smoothCoord_apply]
      rw [h1]
      exact (Real.hasDerivAt_exp (b.coord 0 p)).comp_hasFDerivAt p
        (LinearMap.toContinuousLinearMap (b.coord 0)).hasFDerivAt
    rw [hd.fderiv]
    simp only [smul_apply, LinearMap.coe_toContinuousLinearMap',
      Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
      smul_eq_mul, mul_one]
    change Real.exp (b.coord 0 p) = Real.exp (b.smoothCoord 0 p)
    rw [Module.Basis.smoothCoord_apply]
  have hlie01 : ⁅X 0, X 1⁆ = X 1 := by
    refine Derivation.ext fun f ↦ ?_
    rw [Derivation.commutator_apply]
    change TauCeti.lineDerivation ℝ (b 0) (expX * TauCeti.lineDerivation ℝ (b 1) f) -
        expX * TauCeti.lineDerivation ℝ (b 1) (TauCeti.lineDerivation ℝ (b 0) f) =
      expX * TauCeti.lineDerivation ℝ (b 1) f
    have hcomm : TauCeti.lineDerivation ℝ (b 0) (TauCeti.lineDerivation ℝ (b 1) f) =
        TauCeti.lineDerivation ℝ (b 1) (TauCeti.lineDerivation ℝ (b 0) f) :=
      LinearMap.congr_fun (TauCeti.commute_lineDerivation (𝕜 := ℝ) (b 0) (b 1)).eq f
    rw [Derivation.leibniz, hexpX, hcomm, smul_eq_mul, smul_eq_mul]
    ring
  have hlie10 : ⁅X 1, X 0⁆ = -X 1 := by rw [← lie_skew, hlie01]
  have hX : ∀ i j, ⁅X i, X j⁆ = ∑ k : Fin 2, c i j k • X k := by
    intro i j
    fin_cases i
    · fin_cases j
      · simp [c]
      · simp [c, hlie01]
    · fin_cases j
      · simp [c, hlie10]
      · simp [c]
  refine ⟨X, 0, c, b.smoothCoord 1, hX, fun heq ↦ ?_⟩
  have hcurv : curvatureOp X 0 0 1 (b.smoothCoord 1) = expX := by
    rw [curvatureOp_eq_sum X 0 c hX 0 1, LinearMap.sum_apply, Fin.sum_univ_two]
    simp only [c, Fin.isValue, Fin.zero_ne_one, and_false, ↓reduceIte, zero_smul,
      LinearMap.zero_apply, zero_add, and_self, one_smul, covariantDerivOp_apply, map_zero,
      zero_mul, add_zero]
    change (expX • TauCeti.lineDerivation ℝ (b 1)) (b.smoothCoord 1) = expX
    rw [smul_apply, b.lineDerivation_smoothCoord 1 1]
    simp
  have hcurl : reciprocalCurlForce X 0 (b.smoothCoord 1) 1 0 = -expX := by
    rw [reciprocalCurlForce_eq_curvatureOp, curvatureOp_skew, LinearMap.neg_apply, hcurv]
  rw [hcurv, hcurl] at heq
  have h0 := congrArg (· (0 : EuclideanSpace ℝ (Fin 2))) heq
  simp only [ContMDiffMap.coe_neg, Pi.neg_apply] at h0
  have hexp0 : expX (0 : EuclideanSpace ℝ (Fin 2)) = 1 := by
    change Real.exp (b.smoothCoord 0 0) = 1
    rw [Module.Basis.smoothCoord_apply, map_zero, Real.exp_zero]
  rw [hexp0] at h0
  norm_num at h0

/-- Expansion of the anticommutator force operator
`(D_k ∘ M_{F_j} + M_{F_j} ∘ D_k) g = 2 F_j D_k g + (X_k F_j) g`. -/
theorem anticommutatorForceOp_apply_eq {A ι : Type*} [CommRing A] [Algebra ℝ A]
    (X : ι → Derivation ℝ A A) (χ H : A) (k j : ι) (g : A) :
    anticommutatorForceOp X χ H k j g =
      2 * generalizedForce X χ H j * covariantDerivOp X χ k g +
        X k (generalizedForce X χ H j) * g := by
  rw [anticommutatorForceOp_apply, covariantDerivOp_apply, covariantDerivOp_apply,
    Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  ring

/-- Covariant divergence identity when the coordinate velocities satisfy
`dt x_k = ∑ j, W_{kj} F_j`. -/
theorem sum_covariantDerivOp_of_velocity_eq_mul_force {A : Type*} [CommRing A] [Algebra ℝ A]
    (m : ℕ) (X : Fin m → Derivation ℝ A A) (χ : A) (dt : Derivation ℝ A A) (w H : A)
    (x : Fin m → A) (W : Fin m → Fin m → A)
    (hx : ∀ l k : Fin m, X l (x k) = if l = k then 1 else 0)
    (hdt : ∀ k : Fin m, dt (x k) = ∑ j : Fin m, W k j * generalizedForce X χ H j) :
    ∑ k : Fin m, covariantDerivOp X χ k (covariantTimeOp dt w (x k)) =
      (∑ k : Fin m, ∑ j : Fin m, X k (W k j * generalizedForce X χ H j)) +
        (∑ k : Fin m, ∑ j : Fin m,
          structuralDeriv X χ k * (W k j * generalizedForce X χ H j)) +
        (∑ k : Fin m, x k * covariantDerivOp X χ k w) + (m : ℝ) • w := by
  rw [sum_covariantDerivOp_covariantTimeOp_coord m X χ dt w x hx]
  congr 1
  congr 1
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hdt k, map_sum]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hdt k, Finset.mul_sum]

/-- Divergence-free specialization (`∑ k, X_k (dt x_k) = 0`) of the covariant divergence identity
for velocities `dt x_k = ∑ j, W_{kj} F_j`. -/
theorem sum_covariantDerivOp_of_velocity_eq_mul_force_of_div_zero {A : Type*} [CommRing A]
    [Algebra ℝ A] (m : ℕ) (X : Fin m → Derivation ℝ A A) (χ : A) (dt : Derivation ℝ A A)
    (w H : A) (x : Fin m → A) (W : Fin m → Fin m → A)
    (hx : ∀ l k : Fin m, X l (x k) = if l = k then 1 else 0)
    (hdt : ∀ k : Fin m, dt (x k) = ∑ j : Fin m, W k j * generalizedForce X χ H j)
    (hdiv : ∑ k : Fin m, X k (dt (x k)) = 0) :
    ∑ k : Fin m, covariantDerivOp X χ k (covariantTimeOp dt w (x k)) =
      (∑ k : Fin m, ∑ j : Fin m, structuralDeriv X χ k * (W k j * generalizedForce X χ H j)) +
        (∑ k : Fin m, x k * covariantDerivOp X χ k w) + (m : ℝ) • w := by
  rw [sum_covariantDerivOp_covariantTimeOp_coord m X χ dt w x hx, hdiv, zero_add]
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hdt k, Finset.mul_sum]

/-- Action of the non-Abelian gauge curvature operator `F_{ij} = [D_i, D_j]` on the covariant time
derivative `D_t x_l` of an arbitrary observable `x_l`, retaining `∑ k, c_{ij}^k * w * X_k (x_l)`
without imposing `X_l (x_k) = δ_{lk}`. -/
theorem curvatureOp_covariantTimeOp_coord {A ι : Type*} [CommRing A] [Algebra ℝ A] [Fintype ι]
    (X : ι → Derivation ℝ A A) (χ : A) (c : ι → ι → ι → A)
    (dt : Derivation ℝ A A) (w : A) (x : ι → A)
    (hX : ∀ i j, ⁅X i, X j⁆ = ∑ k : ι, c i j k • X k) (i j l : ι) :
    curvatureOp X χ i j (covariantTimeOp dt w (x l)) =
      (∑ k : ι, c i j k * X k (dt (x l))) +
        (∑ k : ι, c i j k * dt (x l) * structuralDeriv X χ k) +
        (∑ k : ι, c i j k * w * X k (x l)) +
        (∑ k : ι, x l * c i j k * covariantDerivOp X χ k w) := by
  rw [curvatureOp_eq_sum X χ c hX i j, LinearMap.sum_apply]
  have hterm : ∀ k : ι,
      (c i j k • covariantDerivOp X χ k) (covariantTimeOp dt w (x l)) =
        c i j k * X k (dt (x l)) + c i j k * dt (x l) * structuralDeriv X χ k +
          c i j k * w * X k (x l) +
          x l * c i j k * covariantDerivOp X χ k w := fun k ↦ by
    rw [LinearMap.smul_apply, smul_eq_mul,
      covariantDerivOp_covariantTimeOp_apply X χ dt w (x l) k]
    ring
  simp_rw [hterm, Finset.sum_add_distrib]

/-- Diagonal index specialization (`l = i`) of `curvatureOp_covariantTimeOp_coord` for
non-Abelian derivation frames `X`. -/
theorem curvatureOp_covariantTimeOp_coord_self {A ι : Type*} [CommRing A] [Algebra ℝ A] [Fintype ι]
    (X : ι → Derivation ℝ A A) (χ : A) (c : ι → ι → ι → A)
    (dt : Derivation ℝ A A) (w : A) (x : ι → A)
    (hX : ∀ i j, ⁅X i, X j⁆ = ∑ k : ι, c i j k • X k) (i j : ι) :
    curvatureOp X χ i j (covariantTimeOp dt w (x i)) =
      (∑ k : ι, c i j k * X k (dt (x i))) +
        (∑ k : ι, c i j k * dt (x i) * structuralDeriv X χ k) +
        (∑ k : ι, c i j k * w * X k (x i)) +
        (∑ k : ι, x i * c i j k * covariantDerivOp X χ k w) :=
  curvatureOp_covariantTimeOp_coord X χ c dt w x hX i j i

/-- Summed form of `curvatureOp_covariantTimeOp_coord_self` over `i : ι` for skew-symmetric
structure functions `c_{ij}^k = -c_{ji}^k`. -/
theorem sum_curvatureOp_covariantTimeOp_coord {A ι : Type*} [CommRing A] [Algebra ℝ A] [Fintype ι]
    (X : ι → Derivation ℝ A A) (χ : A) (c : ι → ι → ι → A)
    (dt : Derivation ℝ A A) (w : A) (x : ι → A)
    (hX : ∀ i j, ⁅X i, X j⁆ = ∑ k : ι, c i j k • X k)
    (hc : ∀ i j k : ι, c i j k = -c j i k) (j : ι) :
    ∑ i : ι, curvatureOp X χ i j (covariantTimeOp dt w (x i)) =
      (∑ i : ι, ∑ k : ι, c i j k * X k (dt (x i))) -
        (∑ k : ι, qsuCoeff (fun i ↦ dt (x i)) c j k * structuralDeriv X χ k) +
        (∑ i : ι, ∑ k : ι, c i j k * w * X k (x i)) +
        (∑ k : ι, (∑ i : ι, x i * c i j k) * covariantDerivOp X χ k w) := by
  simp_rw [curvatureOp_covariantTimeOp_coord_self X χ c dt w x hX _ j, Finset.sum_add_distrib]
  have hqsu :
      (∑ i : ι, ∑ k : ι, c i j k * dt (x i) * structuralDeriv X χ k) =
        -(∑ k : ι, qsuCoeff (fun i ↦ dt (x i)) c j k * structuralDeriv X χ k) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [qsuCoeff_apply, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hc i j k]
    ring
  have htheta :
      (∑ i : ι, ∑ k : ι, x i * c i j k * covariantDerivOp X χ k w) =
        ∑ k : ι, (∑ i : ι, x i * c i j k) * covariantDerivOp X χ k w := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_mul]
  rw [hqsu, htheta, sub_eq_add_neg]

/-- Operator form of the Qsu decomposition: subtracting `∑ k, w_j^k • X_k` from `qsuOp X χ v j`
leaves scalar multiplication by `∑ k, w_j^k * A_k`. -/
theorem qsuOp_sub_sum_derivation_eq_mulLeft {A ι : Type*} [CommRing A] [Algebra ℝ A] [Fintype ι]
    (X : ι → Derivation ℝ A A) (χ : A) (c : ι → ι → ι → A) (v : ι → A)
    (hX : ∀ i j, ⁅X i, X j⁆ = ∑ k : ι, c i j k • X k) (j : ι) :
    qsuOp X χ v j - (∑ k : ι, qsuCoeff v c j k • (X k).toLinearMap) =
      LinearMap.mulLeft ℝ (∑ k : ι, qsuCoeff v c j k * structuralDeriv X χ k) := by
  refine LinearMap.ext fun f ↦ ?_
  rw [qsuOp_eq_sum X χ c v hX j, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.sum_apply,
    LinearMap.mulLeft_apply, Finset.sum_mul, sub_eq_iff_eq_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [LinearMap.smul_apply, smul_eq_mul, covariantDerivOp_apply, Derivation.coeFn_coe,
    structuralDeriv_apply]
  ring

/-- Algebraic incompatibility of non-Abelian structure functions with dual coordinates: if
`⁅X_i, X_j⁆ = ∑ k, c_{ij}^k • X_k` and `X_l (x_k) = δ_{lk}`, then `c_{ij}^r = 0` for all `i, j, r`
and `curvatureOp X χ i j = 0`. -/
theorem structureConstants_eq_zero_of_dual_coords {A ι : Type*} [CommRing A] [Algebra ℝ A]
    [Fintype ι] [DecidableEq ι] (X : ι → Derivation ℝ A A) (χ : A) (c : ι → ι → ι → A)
    (x : ι → A) (hX : ∀ i j, ⁅X i, X j⁆ = ∑ k : ι, c i j k • X k)
    (hx : ∀ l k : ι, X l (x k) = if l = k then 1 else 0) :
    (∀ i j r : ι, c i j r = 0) ∧ (∀ i j : ι, curvatureOp X χ i j = 0) := by
  have hc : ∀ i j r : ι, c i j r = 0 := fun i j r ↦ by
    have heval := congrArg (· (x r)) (hX i j)
    rw [Derivation.commutator_apply, sum_smul_derivation_apply, hx j r, hx i r] at heval
    have hi : X i (if j = r then (1 : A) else 0) = 0 := by
      split_ifs
      · exact Derivation.map_one_eq_zero (X i)
      · exact map_zero (X i)
    have hj : X j (if i = r then (1 : A) else 0) = 0 := by
      split_ifs
      · exact Derivation.map_one_eq_zero (X j)
      · exact map_zero (X j)
    rw [hi, hj, sub_self] at heval
    have hsum : (∑ k : ι, c i j k * X k (x r)) = c i j r := by
      simp_rw [hx _ r, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
    exact hsum.symm.trans heval.symm
  refine ⟨hc, fun i j ↦ ?_⟩
  rw [curvatureOp_eq_sum X χ c hX i j]
  exact Finset.sum_eq_zero fun k _ ↦ by rw [hc i j k, zero_smul]

/-- Operator composition identity `F_{ij} ∘ D_t = (∑ k, c_{ij}^k • D_k) ∘ D_t`. -/
theorem curvatureOp_comp_covariantTimeOp {A ι : Type*} [CommRing A] [Algebra ℝ A] [Fintype ι]
    (X : ι → Derivation ℝ A A) (χ : A) (c : ι → ι → ι → A) (dt : Derivation ℝ A A) (w : A)
    (hX : ∀ i j, ⁅X i, X j⁆ = ∑ k : ι, c i j k • X k) (i j : ι) :
    curvatureOp X χ i j ∘ₗ covariantTimeOp dt w =
      (∑ k : ι, c i j k • covariantDerivOp X χ k) ∘ₗ covariantTimeOp dt w := by
  rw [curvatureOp_eq_sum X χ c hX i j]

/-- Decomposition of `reciprocalTensor dt w p X χ k j` under `dt p_r = F_r` into curvature
`F_{kj} H`, momentum commutator `(X_j p_k - X_k p_j) w`, and angular-momentum operator terms
`L_{kj}(w) + (L_{kj} χ) w`. -/
theorem reciprocalTensor_eq {A ι : Type*} [CommRing A] [Algebra ℝ A]
    (dt : Derivation ℝ A A) (w : A) (p : ι → A) (X : ι → Derivation ℝ A A) (χ H : A)
    (hp : ∀ r : ι, dt (p r) = generalizedForce X χ H r) (k j : ι) :
    reciprocalTensor dt w p X χ k j =
      curvatureOp X χ k j H + (X j (p k) - X k (p j)) * w +
        angularMomentumDerivOp X p k j w + angularMomentumDerivOp X p k j χ * w := by
  rw [reciprocalTensor_def, covariantTimeOp_apply, covariantTimeOp_apply, hp k, hp j]
  simp only [covariantDerivOp_apply, generalizedForce_def, angularMomentumDerivOp_apply,
    curvatureOp_apply, map_add, map_neg, Derivation.leibniz, smul_eq_mul]
  ring

/-- Structure-constant expansion of `reciprocalTensor_eq`. -/
theorem reciprocalTensor_eq_structure {A ι : Type*} [CommRing A] [Algebra ℝ A] [Fintype ι]
    (dt : Derivation ℝ A A) (w : A) (p : ι → A) (X : ι → Derivation ℝ A A) (χ : A)
    (c : ι → ι → ι → A) (H : A) (hp : ∀ r : ι, dt (p r) = generalizedForce X χ H r)
    (hX : ∀ i j, ⁅X i, X j⁆ = ∑ r : ι, c i j r • X r) (k j : ι) :
    reciprocalTensor dt w p X χ k j =
      (∑ r : ι, c k j r * covariantDerivOp X χ r H) + (X j (p k) - X k (p j)) * w +
        angularMomentumDerivOp X p k j w + angularMomentumDerivOp X p k j χ * w := by
  rw [reciprocalTensor_eq dt w p X χ H hp k j, curvatureOp_eq_sum X χ c hX k j,
    LinearMap.sum_apply]
  simp only [LinearMap.smul_apply, smul_eq_mul]

/-- Curl-force form of `reciprocalTensor_eq` expressing `f_{kj}` in terms of
`u_{kj} = reciprocalCurlForce X χ H k j`. -/
theorem reciprocalTensor_eq_curlForce {A ι : Type*} [CommRing A] [Algebra ℝ A]
    (dt : Derivation ℝ A A) (w : A) (p : ι → A) (X : ι → Derivation ℝ A A) (χ H : A)
    (hp : ∀ r : ι, dt (p r) = generalizedForce X χ H r) (k j : ι) :
    reciprocalTensor dt w p X χ k j =
      reciprocalCurlForce X χ H k j + (X j (p k) - X k (p j)) * w +
        angularMomentumDerivOp X p k j w + angularMomentumDerivOp X p k j χ * w := by
  rw [reciprocalTensor_eq dt w p X χ H hp k j, reciprocalCurlForce_eq_curvatureOp]

/-- Simplified `reciprocalTensor_eq` when `X_j p_k = X_k p_j`. -/
theorem reciprocalTensor_eq_of_comm {A ι : Type*} [CommRing A] [Algebra ℝ A]
    (dt : Derivation ℝ A A) (w : A) (p : ι → A) (X : ι → Derivation ℝ A A) (χ H : A)
    (k j : ι) (hp : ∀ r : ι, dt (p r) = generalizedForce X χ H r)
    (hcomm : X j (p k) = X k (p j)) :
    reciprocalTensor dt w p X χ k j =
      curvatureOp X χ k j H + angularMomentumDerivOp X p k j w +
        angularMomentumDerivOp X p k j χ * w := by
  rw [reciprocalTensor_eq dt w p X χ H hp k j, hcomm, sub_self, zero_mul, add_zero]

/-- Antisymmetry `f_{jk} = -f_{kj}` of `reciprocalTensor`. -/
theorem reciprocalTensor_skew {A ι : Type*} [CommRing A] [Algebra ℝ A]
    (dt : Derivation ℝ A A) (w : A) (p : ι → A) (X : ι → Derivation ℝ A A) (χ : A)
    (j k : ι) :
    reciprocalTensor dt w p X χ j k = -reciprocalTensor dt w p X χ k j := by
  rw [reciprocalTensor_def, reciprocalTensor_def, neg_sub]

end PreservedGaugeOperators

end Papers.arxiv_1711_04629

end
