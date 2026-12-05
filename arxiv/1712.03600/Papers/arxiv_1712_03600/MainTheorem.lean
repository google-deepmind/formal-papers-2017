module

/- Source paper attribution (adapted work):
   Derived from David Oscari, "Explicit linear pfaffian representations of plane curves up to
   degree 5", arXiv:1712.03600 (v1), https://arxiv.org/abs/1712.03600.
   Copyright © 2017 David Oscari.
   Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   legal code: https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranty (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: No endorsement by the original author or arXiv is implied. -/

public import Papers.arxiv_1712_03600.LowDegree
public import Papers.arxiv_1712_03600.DegreeFour
public import Papers.arxiv_1712_03600.DegreeFive

import Mathlib.Tactic.IntervalCases

/-!
# Main Theorem: Linear Pfaffian Representations of Plane Curves up to Degree 5

Assembles the degree-by-degree constructions from `LowDegree`, `DegreeFour`, and `DegreeFive` to
prove Theorem 1.1 of David Oscari's preprint *"Explicit linear pfaffian representations of plane
curves up to degree 5"* (`arXiv:1712.03600v1`): over any commutative ring `R`, every homogeneous
polynomial `f ∈ R[x, y, z]` of positive degree `d` with `1 ≤ d ≤ 5` admits a linear Pfaffian
`R`-representation (and a nice representation for `1 ≤ d ≤ 4`), together with determinant-square
certificates `det(M) = f²` and explicit plane-curve witnesses (Fermat quartic, Klein quartic, and
a quintic curve witness smooth in characteristic `0` and `2`) across arbitrary commutative rings
`R`.

## Main declarations

* `Papers.arxiv_1712_03600.admitsLinearPfaffianRepr_of_le_five`: Theorem 1.1 for every commutative
  ring `R` and homogeneous ternary form `f` of degree `1 ≤ d ≤ 5`.
* `Papers.arxiv_1712_03600.exists_linearPfaffianRepr_det_sq_of_le_five`: linear Pfaffian
  representation coupled with the determinantal identity `det(linearPencil A) = f ^ 2`
  (Problem `(*)`).
* `Papers.arxiv_1712_03600.exists_nice_linearPfaffianRepr_of_le_four`: existence of a nice linear
  Pfaffian representation (Definition 3.1) for all degrees `1 ≤ d ≤ 4`.
* `Papers.arxiv_1712_03600.fermatQuartic`, `Papers.arxiv_1712_03600.isHomogeneous_fermatQuartic`,
  `Papers.arxiv_1712_03600.fermatQuartic_nice_linearPfaffianRepr`: explicit nice `8 × 8` Pfaffian
  representation and `det = f ^ 2` certificate for the Fermat quartic `x⁴ + y⁴ + z⁴`.
* `Papers.arxiv_1712_03600.kleinQuartic`, `Papers.arxiv_1712_03600.isHomogeneous_kleinQuartic`,
  `Papers.arxiv_1712_03600.kleinQuartic_nice_linearPfaffianRepr`: explicit nice `8 × 8` Pfaffian
  representation for the Klein quartic `x³y + y³z + z³x`.
* `Papers.arxiv_1712_03600.smoothQuinticWitness`,
  `Papers.arxiv_1712_03600.isHomogeneous_smoothQuinticWitness`,
  `Papers.arxiv_1712_03600.smoothQuinticWitness_linearPfaffianRepr`: explicit `10 × 10` Pfaffian
  representation and `det = f ^ 2` certificate for the quintic `x⁵ + y⁵ + z⁵ + x²y²z`.

## Source correspondence

* Theorem 1.1 (Section 1 & Section 3):
  `Papers.arxiv_1712_03600.admitsLinearPfaffianRepr_of_le_five`,
  `Papers.arxiv_1712_03600.exists_linearPfaffianRepr_det_sq_of_le_five`.
* Section 3 nice-global summary (lines 426–427):
  `Papers.arxiv_1712_03600.exists_nice_linearPfaffianRepr_of_le_four`.

## Formalization Notes

See `README.md` (`## Formalization Notes`) and `DegreeFour` regarding the sign adjustment for the
degree-4 matrix in equation (3), repaired by row/column-7 sign conjugation (`degFourMatrices`).
-/

@[expose] public section

namespace Papers.arxiv_1712_03600

/-! ### 1. Main Theorem (Theorem 1.1) -/

section MainTheorem

/-- Over any commutative ring `R`, every homogeneous polynomial `f(x, y, z)` in `R[x, y, z]` of
positive degree `d` with `1 ≤ d ≤ 5` admits a linear Pfaffian `R`-representation. -/
theorem admitsLinearPfaffianRepr_of_le_five {R : Type*} [CommRing R] {d : ℕ}
    (hd₁ : 1 ≤ d) (hd₅ : d ≤ 5) {f : MvPolynomial (Fin 3) R} (hf : f.IsHomogeneous d) :
    AdmitsLinearPfaffianRepr d f := by
  interval_cases d
  · exact admitsLinearPfaffianRepr_of_deg_one hf
  · exact admitsLinearPfaffianRepr_of_deg_two hf
  · exact admitsLinearPfaffianRepr_of_deg_three hf
  · exact admitsLinearPfaffianRepr_of_deg_four hf
  · exact admitsLinearPfaffianRepr_of_deg_five hf

/-- For any commutative ring `R`, `1 ≤ d ≤ 5`, and homogeneous `f ∈ R[x, y, z]` of degree `d`,
there exist `2d × 2d` alternating matrices `A₀, A₁, A₂` over `R` such that
`Pf(x₀ A₀ + x₁ A₁ + x₂ A₂) = f` and `det(x₀ A₀ + x₁ A₁ + x₂ A₂) = f ^ 2`. -/
theorem exists_linearPfaffianRepr_det_sq_of_le_five {R : Type*} [CommRing R] {d : ℕ}
    (hd₁ : 1 ≤ d) (hd₅ : d ≤ 5) {f : MvPolynomial (Fin 3) R} (hf : f.IsHomogeneous d) :
    ∃ A : Fin 3 → Matrix (Fin (2 * d)) (Fin (2 * d)) R,
      IsLinearPfaffianRepr f A ∧ (linearPencil A).det = f ^ 2 := by
  obtain ⟨A, hA⟩ := admitsLinearPfaffianRepr_of_le_five hd₁ hd₅ hf
  exact ⟨A, hA, hA.det_eq_sq⟩

/-- Over any commutative ring `R`, every homogeneous ternary polynomial `f` of degree `d` with
`1 ≤ d ≤ 4` admits a nice linear Pfaffian `R`-representation. -/
theorem exists_nice_linearPfaffianRepr_of_le_four {R : Type*} [CommRing R] {d : ℕ}
    (hd₁ : 1 ≤ d) (hd₄ : d ≤ 4) {f : MvPolynomial (Fin 3) R} (hf : f.IsHomogeneous d) :
    ∃ A : Fin 3 → Matrix (Fin (2 * d)) (Fin (2 * d)) R, IsNiceLinearPfaffianRepr d f A := by
  interval_cases d
  · exact exists_nice_linearPfaffianRepr_of_deg_one hf
  · exact exists_nice_linearPfaffianRepr_of_deg_two hf
  · exact exists_nice_linearPfaffianRepr_of_deg_three hf
  · obtain ⟨A, hnice, _⟩ := exists_nice_linearPfaffianRepr_of_deg_four hf
    exact ⟨A, hnice⟩

end MainTheorem

/-! ### 2. Concrete Plane-Curve Witnesses -/

section PlaneCurveWitnesses

/-- The Fermat quartic ternary polynomial `x₀⁴ + x₁⁴ + x₂⁴` over a commutative ring `R`. -/
noncomputable def fermatQuartic (R : Type*) [CommRing R] : MvPolynomial (Fin 3) R :=
  MvPolynomial.X 0 ^ 4 + MvPolynomial.X 1 ^ 4 + MvPolynomial.X 2 ^ 4

/-- Definitional unfolding of `fermatQuartic`. -/
theorem fermatQuartic_def (R : Type*) [CommRing R] :
    fermatQuartic R = MvPolynomial.X 0 ^ 4 + MvPolynomial.X 1 ^ 4 + MvPolynomial.X 2 ^ 4 :=
  rfl

/-- `fermatQuartic R` is homogeneous of degree `4`. -/
theorem isHomogeneous_fermatQuartic (R : Type*) [CommRing R] :
    (fermatQuartic R).IsHomogeneous 4 := by
  rw [fermatQuartic_def]
  exact ((MvPolynomial.isHomogeneous_X_pow 0 4).add
    (MvPolynomial.isHomogeneous_X_pow 1 4)).add
    (MvPolynomial.isHomogeneous_X_pow 2 4)

/-- The Fermat quartic admits an explicit nice `8 × 8` linear Pfaffian representation with
`det(linearPencil A) = f ^ 2` over every commutative ring `R` (including characteristic `2`). -/
theorem fermatQuartic_nice_linearPfaffianRepr (R : Type*) [CommRing R] :
    ∃ A : Fin 3 → Matrix (Fin (2 * 4)) (Fin (2 * 4)) R,
      IsNiceLinearPfaffianRepr 4 (fermatQuartic R) A ∧
      IsLinearPfaffianRepr (fermatQuartic R) A ∧
      (linearPencil A).det = (fermatQuartic R) ^ 2 := by
  obtain ⟨A, hnice, hrepr, _⟩ :=
    exists_nice_linearPfaffianRepr_of_deg_four (isHomogeneous_fermatQuartic R)
  exact ⟨A, hnice, hrepr, hrepr.det_eq_sq⟩

/-- The Klein quartic ternary polynomial `x₀³ x₁ + x₁³ x₂ + x₂³ x₀` over a commutative ring `R`. -/
noncomputable def kleinQuartic (R : Type*) [CommRing R] : MvPolynomial (Fin 3) R :=
  MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 +
    MvPolynomial.X 1 ^ 3 * MvPolynomial.X 2 +
    MvPolynomial.X 2 ^ 3 * MvPolynomial.X 0

/-- Definitional unfolding of `kleinQuartic`. -/
theorem kleinQuartic_def (R : Type*) [CommRing R] :
    kleinQuartic R =
      MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 +
        MvPolynomial.X 1 ^ 3 * MvPolynomial.X 2 +
        MvPolynomial.X 2 ^ 3 * MvPolynomial.X 0 :=
  rfl

/-- `kleinQuartic R` is homogeneous of degree `4`. -/
theorem isHomogeneous_kleinQuartic (R : Type*) [CommRing R] :
    (kleinQuartic R).IsHomogeneous 4 := by
  rw [kleinQuartic_def]
  have h1 : ((MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) R) ^ 3 *
      MvPolynomial.X (1 : Fin 3)).IsHomogeneous 4 :=
    (MvPolynomial.isHomogeneous_X_pow (0 : Fin 3) 3).mul (MvPolynomial.isHomogeneous_X R 1)
  have h2 : ((MvPolynomial.X (1 : Fin 3) : MvPolynomial (Fin 3) R) ^ 3 *
      MvPolynomial.X (2 : Fin 3)).IsHomogeneous 4 :=
    (MvPolynomial.isHomogeneous_X_pow (1 : Fin 3) 3).mul (MvPolynomial.isHomogeneous_X R 2)
  have h3 : ((MvPolynomial.X (2 : Fin 3) : MvPolynomial (Fin 3) R) ^ 3 *
      MvPolynomial.X (0 : Fin 3)).IsHomogeneous 4 :=
    (MvPolynomial.isHomogeneous_X_pow (2 : Fin 3) 3).mul (MvPolynomial.isHomogeneous_X R 0)
  exact (h1.add h2).add h3

/-- The Klein quartic admits an explicit nice `8 × 8` linear Pfaffian representation with
`det(linearPencil A) = f ^ 2` over every commutative ring `R`. -/
theorem kleinQuartic_nice_linearPfaffianRepr (R : Type*) [CommRing R] :
    ∃ A : Fin 3 → Matrix (Fin (2 * 4)) (Fin (2 * 4)) R,
      IsNiceLinearPfaffianRepr 4 (kleinQuartic R) A ∧
      IsLinearPfaffianRepr (kleinQuartic R) A ∧
      (linearPencil A).det = (kleinQuartic R) ^ 2 := by
  obtain ⟨A, hnice, hrepr, _⟩ :=
    exists_nice_linearPfaffianRepr_of_deg_four (isHomogeneous_kleinQuartic R)
  exact ⟨A, hnice, hrepr, hrepr.det_eq_sq⟩

/-- A quintic plane curve witness `x₀⁵ + x₁⁵ + x₂⁵ + x₀² x₁² x₂` over a commutative ring `R`
(defining a smooth plane quintic in characteristic `0` and characteristic `2`, e.g., over `ℚ` and
`ZMod 2`). -/
noncomputable def smoothQuinticWitness (R : Type*) [CommRing R] : MvPolynomial (Fin 3) R :=
  MvPolynomial.X 0 ^ 5 + MvPolynomial.X 1 ^ 5 + MvPolynomial.X 2 ^ 5 +
    MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2

/-- Definitional unfolding of `smoothQuinticWitness`. -/
theorem smoothQuinticWitness_def (R : Type*) [CommRing R] :
    smoothQuinticWitness R =
      MvPolynomial.X 0 ^ 5 + MvPolynomial.X 1 ^ 5 + MvPolynomial.X 2 ^ 5 +
        MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 :=
  rfl

/-- `smoothQuinticWitness R` is homogeneous of degree `5`. -/
theorem isHomogeneous_smoothQuinticWitness (R : Type*) [CommRing R] :
    (smoothQuinticWitness R).IsHomogeneous 5 := by
  rw [smoothQuinticWitness_def]
  have h1 := MvPolynomial.isHomogeneous_X_pow (R := R) (0 : Fin 3) 5
  have h2 := MvPolynomial.isHomogeneous_X_pow (R := R) (1 : Fin 3) 5
  have h3 := MvPolynomial.isHomogeneous_X_pow (R := R) (2 : Fin 3) 5
  have h4 : ((MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) R) ^ 2 *
      MvPolynomial.X (1 : Fin 3) ^ 2 * MvPolynomial.X (2 : Fin 3)).IsHomogeneous 5 :=
    ((MvPolynomial.isHomogeneous_X_pow (0 : Fin 3) 2).mul
      (MvPolynomial.isHomogeneous_X_pow (1 : Fin 3) 2)).mul (MvPolynomial.isHomogeneous_X R 2)
  exact ((h1.add h2).add h3).add h4

/-- `smoothQuinticWitness R` admits a `10 × 10` linear Pfaffian representation with
`det(linearPencil A) = f ^ 2` over every commutative ring `R`. -/
theorem smoothQuinticWitness_linearPfaffianRepr (R : Type*) [CommRing R] :
    ∃ A : Fin 3 → Matrix (Fin (2 * 5)) (Fin (2 * 5)) R,
      IsLinearPfaffianRepr (smoothQuinticWitness R) A ∧
      (linearPencil A).det = (smoothQuinticWitness R) ^ 2 :=
  exists_linearPfaffianRepr_det_sq_of_le_five (by omega) (by omega)
    (isHomogeneous_smoothQuinticWitness R)

end PlaneCurveWitnesses

end Papers.arxiv_1712_03600
