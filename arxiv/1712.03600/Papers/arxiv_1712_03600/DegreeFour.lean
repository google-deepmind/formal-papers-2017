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

public import Papers.arxiv_1712_03600.Defs

/-!
# Explicit Linear Pfaffian Representation for Degree-4 Ternary Forms

Formalizes the degree-`4` explicit linear Pfaffian representation from Section 3 of David Oscari's
preprint *"Explicit linear pfaffian representations of plane curves up to degree 5"*
(`arXiv:1712.03600v1`), together with the degree-`4` case of Theorem 1.1 and a signed-congruence
resolution of the sign adjustment in equation (3).

## Main declarations

* `Papers.arxiv_1712_03600.degFourMonom`: equivalence `Fin 15 ≃ TernaryMonom 4` matching the
  monomial ordering `(x⁴, y⁴, z⁴, x³y, x²y², xy³, x³z, x²z², xz³, y³z, y²z², yz³, x²yz, xy²z, xyz²)`
  from Section 3.
* `Papers.arxiv_1712_03600.rawDegFourMatrices`,
  `Papers.arxiv_1712_03600.pfaffian_ternaryPencil_rawDegFour`,
  `Papers.arxiv_1712_03600.rawDegFour_not_isLinearPfaffianRepr_counterexample`: the literal `8 × 8`
  alternating matrices from equation (3), exact evaluation of their ternary pencil Pfaffian as
  `-f(x, y, z)`, and the concrete degree-`4` counterexample `f = x₀⁴` over `ℤ` showing
  `Pf = -f ≠ f`.
* `Papers.arxiv_1712_03600.degFourFlipMatrix`, `Papers.arxiv_1712_03600.degFourMatrices`,
  `Papers.arxiv_1712_03600.degFourMatrices_eq_congr_raw`,
  `Papers.arxiv_1712_03600.pfaffian_ternaryPencil_degFour`: conjugation by
  `diag(1, 1, 1, 1, 1, 1, -1, 1)` (det `-1`) repairing the sign of equation (3) to yield
  `Pf = +f(x, y, z)`.
* `Papers.arxiv_1712_03600.degFourGlobalMatrices`,
  `Papers.arxiv_1712_03600.isNiceGlobalPfaffianRepr_degFour`,
  `Papers.arxiv_1712_03600.admitsLinearPfaffianRepr_of_deg_four`,
  `Papers.arxiv_1712_03600.exists_nice_linearPfaffianRepr_of_deg_four`: nice global representation
  over `ℤ[Θ_α]` (Definition 3.1) and the degree-`4` case of Theorem 1.1 over every commutative
  ring `R`.

## Source correspondence

* Section 3 (lines 435–440): `Papers.arxiv_1712_03600.degFourMonom`,
  `Papers.arxiv_1712_03600.genericTernaryForm_four_eq`.
* Equation (3) (Section 3, lines 474–516): `Papers.arxiv_1712_03600.rawDegFourMatrices`,
  `Papers.arxiv_1712_03600.degFourMatrices`,
  `Papers.arxiv_1712_03600.pfaffian_ternaryPencil_degFour`.
* Theorem 1.1 (degree `4`) and Definition 3.1: `Papers.arxiv_1712_03600.degFourGlobalMatrices`,
  `Papers.arxiv_1712_03600.isNiceGlobalPfaffianRepr_degFour`,
  `Papers.arxiv_1712_03600.admitsLinearPfaffianRepr_of_deg_four`,
  `Papers.arxiv_1712_03600.exists_nice_linearPfaffianRepr_of_deg_four`.

## Formalization Notes

* In `arXiv:1712.03600v1`, the explicit `8 × 8` matrix `M_f` displayed in Section 3, equation (3)
  has Pfaffian `-f(x, y, z)` rather than `+f(x, y, z)`, verified by
  `Papers.arxiv_1712_03600.pfaffian_ternaryPencil_rawDegFour` and
  `Papers.arxiv_1712_03600.rawDegFour_not_isLinearPfaffianRepr_counterexample`. Conjugating row
  and column `7` (0-indexed `6`) by `-1` via `Papers.arxiv_1712_03600.degFourFlipMatrix` preserves
  the nice entry conditions and yields `Pf(M_f') = +f(x, y, z)`. See `README.md`
  (`## Formalization Notes`).
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_1712_03600

/-! ### 1. Degree-4 Monomial Bijection -/

section Monomials

/-- Explicit exponent triples `(a, b, c)` for the `15` degree-`4` ternary monomials in the
canonical quartic basis ordering. -/
def degFourTriple : Fin 15 → ℕ × ℕ × ℕ :=
  ![(4, 0, 0), (0, 4, 0), (0, 0, 4), (3, 1, 0), (2, 2, 0),
    (1, 3, 0), (3, 0, 1), (2, 0, 2), (1, 0, 3), (0, 3, 1),
    (0, 2, 2), (0, 1, 3), (2, 1, 1), (1, 2, 1), (1, 1, 2)]

/-- Definitional unfolding of `degFourTriple`. -/
theorem degFourTriple_def (k : Fin 15) :
    degFourTriple k =
      ![(4, 0, 0), (0, 4, 0), (0, 0, 4), (3, 1, 0), (2, 2, 0),
        (1, 3, 0), (3, 0, 1), (2, 0, 2), (1, 0, 3), (0, 3, 1),
        (0, 2, 2), (0, 1, 3), (2, 1, 1), (1, 2, 1), (1, 1, 2)] k :=
  rfl

/-- Inverse index map sending exponent pair `(a, b)` of a degree-4 monomial to `Fin 15`. -/
def degFourInvTriple (a b : ℕ) : Fin 15 :=
  if a = 4 then (0 : Fin 15)
  else if a = 3 then if b = 1 then 3 else 6
  else if a = 2 then if b = 2 then 4 else if b = 1 then 12 else 7
  else if a = 1 then if b = 3 then 5 else if b = 2 then 13 else if b = 1 then 14 else 8
  else if a = 0 then if b = 4 then 1 else if b = 3 then 9 else if b = 2 then 10
    else if b = 1 then 11 else 2
  else 0

/-- Definitional unfolding of `degFourInvTriple`. -/
theorem degFourInvTriple_def (a b : ℕ) :
    degFourInvTriple a b =
      (if a = 4 then (0 : Fin 15)
      else if a = 3 then if b = 1 then 3 else 6
      else if a = 2 then if b = 2 then 4 else if b = 1 then 12 else 7
      else if a = 1 then if b = 3 then 5 else if b = 2 then 13 else if b = 1 then 14 else 8
      else if a = 0 then if b = 4 then 1 else if b = 3 then 9 else if b = 2 then 10
        else if b = 1 then 11 else 2
      else 0) :=
  rfl

private theorem degFourTriple_inv (a b c : ℕ) (h : a + b + c = 4) :
    degFourTriple (degFourInvTriple a b) = (a, b, c) := by
  obtain rfl : c = 4 - (a + b) := by omega
  rcases a with _ | _ | _ | _ | _ | a
  · rcases b with _ | _ | _ | _ | _ | b <;> first | omega | rfl
  · rcases b with _ | _ | _ | _ | b <;> first | omega | rfl
  · rcases b with _ | _ | _ | b <;> first | omega | rfl
  · rcases b with _ | _ | b <;> first | omega | rfl
  · rcases b with _ | b <;> first | omega | rfl
  · omega

/-- Explicit ordering bijection `Fin 15 ≃ TernaryMonom 4` matching the 15 degree-4 ternary
monomials `(x⁴, y⁴, z⁴, x³y, x²y², xy³, x³z, x²z², xz³, y³z, y²z², yz³, x²yz, xy²z, xyz²)`. -/
noncomputable def degFourMonom : Fin 15 ≃ TernaryMonom 4 where
  toFun k :=
    ⟨monom3 (degFourTriple k).1 (degFourTriple k).2.1 (degFourTriple k).2.2, by
      rw [degree_monom3]
      fin_cases k <;> rfl⟩
  invFun α := degFourInvTriple (α.1 0) (α.1 1)
  left_inv k := by fin_cases k <;> rfl
  right_inv α := by
    have hdeg : α.1 0 + α.1 1 + α.1 2 = 4 := by
      simpa [Finsupp.degree_eq_weight_one, Finsupp.weight_apply, Finsupp.sum_fintype,
        Fin.sum_univ_three, add_assoc] using α.2
    have ht := degFourTriple_inv (α.1 0) (α.1 1) (α.1 2) hdeg
    apply Subtype.ext
    change monom3 (degFourTriple (degFourInvTriple (α.1 0) (α.1 1))).1
      (degFourTriple (degFourInvTriple (α.1 0) (α.1 1))).2.1
      (degFourTriple (degFourInvTriple (α.1 0) (α.1 1))).2.2 = α.1
    rw [ht]
    ext i
    fin_cases i <;> simp

/-- Definitional unfolding of `(degFourMonom k).1`. -/
theorem degFourMonom_def (k : Fin 15) :
    (degFourMonom k).1 =
      monom3 (degFourTriple k).1 (degFourTriple k).2.1 (degFourTriple k).2.2 :=
  rfl

@[simp] theorem degFourMonom_val_zero : (degFourMonom 0).1 = monom3 4 0 0 := rfl
@[simp] theorem degFourMonom_val_one : (degFourMonom 1).1 = monom3 0 4 0 := rfl
@[simp] theorem degFourMonom_val_two : (degFourMonom 2).1 = monom3 0 0 4 := rfl
@[simp] theorem degFourMonom_val_three : (degFourMonom 3).1 = monom3 3 1 0 := rfl
@[simp] theorem degFourMonom_val_four : (degFourMonom 4).1 = monom3 2 2 0 := rfl
@[simp] theorem degFourMonom_val_five : (degFourMonom 5).1 = monom3 1 3 0 := rfl
@[simp] theorem degFourMonom_val_six : (degFourMonom 6).1 = monom3 3 0 1 := rfl
@[simp] theorem degFourMonom_val_seven : (degFourMonom 7).1 = monom3 2 0 2 := rfl
@[simp] theorem degFourMonom_val_eight : (degFourMonom 8).1 = monom3 1 0 3 := rfl
@[simp] theorem degFourMonom_val_nine : (degFourMonom 9).1 = monom3 0 3 1 := rfl
@[simp] theorem degFourMonom_val_ten : (degFourMonom 10).1 = monom3 0 2 2 := rfl
@[simp] theorem degFourMonom_val_eleven : (degFourMonom 11).1 = monom3 0 1 3 := rfl
@[simp] theorem degFourMonom_val_twelve : (degFourMonom 12).1 = monom3 2 1 1 := rfl
@[simp] theorem degFourMonom_val_thirteen : (degFourMonom 13).1 = monom3 1 2 1 := rfl
@[simp] theorem degFourMonom_val_fourteen : (degFourMonom 14).1 = monom3 1 1 2 := rfl

/-- Explicit 15-term expansion of `genericTernaryForm 4` along
`degFourMonom`. -/
theorem genericTernaryForm_four_eq :
    genericTernaryForm 4 =
      MvPolynomial.C (MvPolynomial.X (degFourMonom 0)) * MvPolynomial.X 0 ^ 4 +
      MvPolynomial.C (MvPolynomial.X (degFourMonom 1)) * MvPolynomial.X 1 ^ 4 +
      MvPolynomial.C (MvPolynomial.X (degFourMonom 2)) * MvPolynomial.X 2 ^ 4 +
      MvPolynomial.C (MvPolynomial.X (degFourMonom 3)) * MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 +
      MvPolynomial.C (MvPolynomial.X (degFourMonom 4)) * MvPolynomial.X 0 ^ 2 *
        MvPolynomial.X 1 ^ 2 +
      MvPolynomial.C (MvPolynomial.X (degFourMonom 5)) * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 3 +
      MvPolynomial.C (MvPolynomial.X (degFourMonom 6)) * MvPolynomial.X 0 ^ 3 * MvPolynomial.X 2 +
      MvPolynomial.C (MvPolynomial.X (degFourMonom 7)) * MvPolynomial.X 0 ^ 2 *
        MvPolynomial.X 2 ^ 2 +
      MvPolynomial.C (MvPolynomial.X (degFourMonom 8)) * MvPolynomial.X 0 * MvPolynomial.X 2 ^ 3 +
      MvPolynomial.C (MvPolynomial.X (degFourMonom 9)) * MvPolynomial.X 1 ^ 3 * MvPolynomial.X 2 +
      MvPolynomial.C (MvPolynomial.X (degFourMonom 10)) * MvPolynomial.X 1 ^ 2 *
        MvPolynomial.X 2 ^ 2 +
      MvPolynomial.C (MvPolynomial.X (degFourMonom 11)) * MvPolynomial.X 1 * MvPolynomial.X 2 ^ 3 +
      MvPolynomial.C (MvPolynomial.X (degFourMonom 12)) * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 *
        MvPolynomial.X 2 +
      MvPolynomial.C (MvPolynomial.X (degFourMonom 13)) * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 *
        MvPolynomial.X 2 +
      MvPolynomial.C (MvPolynomial.X (degFourMonom 14)) * MvPolynomial.X 0 * MvPolynomial.X 1 *
        MvPolynomial.X 2 ^ 2 := by
  rw [genericTernaryForm_eq_sum_equiv degFourMonom]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  simp [monomial_monom3_one]
  ring

end Monomials

/-! ### 2. Literal Printed Matrix `M_f` and Its `-f` Pfaffian -/

section RawMatrices

/-- The unadjusted explicit `8 × 8` alternating matrix triple `(A₀, A₁, A₂)` for ternary
quartics, constructed from upper-triangular entries via `skewOfUpper`. -/
def rawDegFourMatrices {S : Type*} [CommRing S] (θ : Fin 15 → S) :
    Fin 3 → Matrix (Fin (2 * 4)) (Fin (2 * 4)) S :=
  ![skewOfUpper fun i j ↦ match (i : ℕ), (j : ℕ) with
      | 0, 1 => θ 0
      | 0, 2 => θ 5
      | 0, 4 => θ 3
      | 2, 3 => 1
      | 2, 4 => θ 14
      | 2, 7 => θ 8
      | 4, 5 => 1
      | 4, 7 => θ 7
      | 6, 7 => -1
      | _, _ => 0,
    skewOfUpper fun i j ↦ match (i : ℕ), (j : ℕ) with
      | 0, 2 => θ 1
      | 0, 4 => θ 4
      | 1, 5 => -1
      | 1, 7 => θ 13
      | 2, 4 => θ 10
      | 3, 7 => -1
      | 4, 6 => 1
      | _, _ => 0,
    skewOfUpper fun i j ↦ match (i : ℕ), (j : ℕ) with
      | 0, 1 => θ 6
      | 0, 2 => θ 9
      | 0, 4 => θ 12
      | 0, 5 => -1
      | 1, 6 => -1
      | 2, 4 => θ 11
      | 2, 7 => θ 2
      | 3, 4 => 1
      | _, _ => 0]

/-- Definitional unfolding of `rawDegFourMatrices`. -/
theorem rawDegFourMatrices_def {S : Type*} [CommRing S] (θ : Fin 15 → S) :
    rawDegFourMatrices θ =
      ![skewOfUpper fun i j ↦ match (i : ℕ), (j : ℕ) with
          | 0, 1 => θ 0
          | 0, 2 => θ 5
          | 0, 4 => θ 3
          | 2, 3 => 1
          | 2, 4 => θ 14
          | 2, 7 => θ 8
          | 4, 5 => 1
          | 4, 7 => θ 7
          | 6, 7 => -1
          | _, _ => 0,
        skewOfUpper fun i j ↦ match (i : ℕ), (j : ℕ) with
          | 0, 2 => θ 1
          | 0, 4 => θ 4
          | 1, 5 => -1
          | 1, 7 => θ 13
          | 2, 4 => θ 10
          | 3, 7 => -1
          | 4, 6 => 1
          | _, _ => 0,
        skewOfUpper fun i j ↦ match (i : ℕ), (j : ℕ) with
          | 0, 1 => θ 6
          | 0, 2 => θ 9
          | 0, 4 => θ 12
          | 0, 5 => -1
          | 1, 6 => -1
          | 2, 4 => θ 11
          | 2, 7 => θ 2
          | 3, 4 => 1
          | _, _ => 0] :=
  rfl

/-- Evaluation of `rawDegFourMatrices` at index `0`. -/
theorem rawDegFourMatrices_zero {S : Type*} [CommRing S] (θ : Fin 15 → S) :
    rawDegFourMatrices θ 0 =
      skewOfUpper fun i j ↦ match (i : ℕ), (j : ℕ) with
        | 0, 1 => θ 0
        | 0, 2 => θ 5
        | 0, 4 => θ 3
        | 2, 3 => 1
        | 2, 4 => θ 14
        | 2, 7 => θ 8
        | 4, 5 => 1
        | 4, 7 => θ 7
        | 6, 7 => -1
        | _, _ => 0 :=
  rfl

/-- Evaluation of `rawDegFourMatrices` at index `1`. -/
theorem rawDegFourMatrices_one {S : Type*} [CommRing S] (θ : Fin 15 → S) :
    rawDegFourMatrices θ 1 =
      skewOfUpper fun i j ↦ match (i : ℕ), (j : ℕ) with
        | 0, 2 => θ 1
        | 0, 4 => θ 4
        | 1, 5 => -1
        | 1, 7 => θ 13
        | 2, 4 => θ 10
        | 3, 7 => -1
        | 4, 6 => 1
        | _, _ => 0 :=
  rfl

/-- Evaluation of `rawDegFourMatrices` at index `2`. -/
theorem rawDegFourMatrices_two {S : Type*} [CommRing S] (θ : Fin 15 → S) :
    rawDegFourMatrices θ 2 =
      skewOfUpper fun i j ↦ match (i : ℕ), (j : ℕ) with
        | 0, 1 => θ 6
        | 0, 2 => θ 9
        | 0, 4 => θ 12
        | 0, 5 => -1
        | 1, 6 => -1
        | 2, 4 => θ 11
        | 2, 7 => θ 2
        | 3, 4 => 1
        | _, _ => 0 :=
  rfl

private theorem forall_fin_three {P : Fin 3 → Prop} :
    (∀ k, P k) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ k ↦ by
    fin_cases k
    · exact h0
    · exact h1
    · exact h2⟩

/-- Each matrix in `rawDegFourMatrices` is alternating. -/
theorem isAlternating_rawDegFourMatrices {S : Type*} [CommRing S] (θ : Fin 15 → S) :
    ∀ k : Fin 3, (rawDegFourMatrices θ k).IsAlternating := by
  refine forall_fin_three.mpr ⟨?_, ?_, ?_⟩
  · rw [rawDegFourMatrices_zero]; exact isAlternating_skewOfUpper _
  · rw [rawDegFourMatrices_one]; exact isAlternating_skewOfUpper _
  · rw [rawDegFourMatrices_two]; exact isAlternating_skewOfUpper _

/-- Ring-homomorphism base change on `rawDegFourMatrices`. -/
@[simp]
theorem map_rawDegFourMatrices {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (θ : Fin 15 → R) (k : Fin 3) :
    (rawDegFourMatrices θ k).map φ = rawDegFourMatrices (φ ∘ θ) k := by
  revert k
  refine forall_fin_three.mpr ⟨?_, ?_, ?_⟩
  · rw [rawDegFourMatrices_zero, rawDegFourMatrices_zero, map_skewOfUpper]
    congr 1; ext i j; split <;> simp
  · rw [rawDegFourMatrices_one, rawDegFourMatrices_one, map_skewOfUpper]
    congr 1; ext i j; split <;> simp
  · rw [rawDegFourMatrices_two, rawDegFourMatrices_two, map_skewOfUpper]
    congr 1; ext i j; split <;> simp

private theorem rawDegFour_entry0 {S : Type*} [CommRing S] (θ : Fin 15 → S)
    {i j : Fin (2 * 4)} (hij : i < j) {v : S}
    (hv : (match (i : ℕ), (j : ℕ) with
      | 0, 1 => θ 0 | 0, 2 => θ 5 | 0, 4 => θ 3
      | 2, 3 => 1 | 2, 4 => θ 14 | 2, 7 => θ 8
      | 4, 5 => 1 | 4, 7 => θ 7 | 6, 7 => -1 | _, _ => 0) = v) :
    rawDegFourMatrices θ 0 i j = v := by
  rw [rawDegFourMatrices_zero, skewOfUpper_apply_of_lt _ hij, hv]

private theorem rawDegFour_entry1 {S : Type*} [CommRing S] (θ : Fin 15 → S)
    {i j : Fin (2 * 4)} (hij : i < j) {v : S}
    (hv : (match (i : ℕ), (j : ℕ) with
      | 0, 2 => θ 1 | 0, 4 => θ 4 | 1, 5 => -1
      | 1, 7 => θ 13 | 2, 4 => θ 10 | 3, 7 => -1
      | 4, 6 => 1 | _, _ => 0) = v) :
    rawDegFourMatrices θ 1 i j = v := by
  rw [rawDegFourMatrices_one, skewOfUpper_apply_of_lt _ hij, hv]

private theorem rawDegFour_entry2 {S : Type*} [CommRing S] (θ : Fin 15 → S)
    {i j : Fin (2 * 4)} (hij : i < j) {v : S}
    (hv : (match (i : ℕ), (j : ℕ) with
      | 0, 1 => θ 6 | 0, 2 => θ 9 | 0, 4 => θ 12
      | 0, 5 => -1 | 1, 6 => -1 | 2, 4 => θ 11
      | 2, 7 => θ 2 | 3, 4 => 1 | _, _ => 0) = v) :
    rawDegFourMatrices θ 2 i j = v := by
  rw [rawDegFourMatrices_two, skewOfUpper_apply_of_lt _ hij, hv]

private theorem rawDegFour_pencil_entry {S : Type*} [CommRing S]
    (x y z : S) (θ : Fin 15 → S) (i j : Fin (2 * 4)) (hij : i < j) (v₀ v₁ v₂ : S) {res : S}
    (h₀ : (match (i : ℕ), (j : ℕ) with
      | 0, 1 => θ 0 | 0, 2 => θ 5 | 0, 4 => θ 3
      | 2, 3 => 1 | 2, 4 => θ 14 | 2, 7 => θ 8
      | 4, 5 => 1 | 4, 7 => θ 7 | 6, 7 => -1 | _, _ => 0) = v₀)
    (h₁ : (match (i : ℕ), (j : ℕ) with
      | 0, 2 => θ 1 | 0, 4 => θ 4 | 1, 5 => -1
      | 1, 7 => θ 13 | 2, 4 => θ 10 | 3, 7 => -1
      | 4, 6 => 1 | _, _ => 0) = v₁)
    (h₂ : (match (i : ℕ), (j : ℕ) with
      | 0, 1 => θ 6 | 0, 2 => θ 9 | 0, 4 => θ 12
      | 0, 5 => -1 | 1, 6 => -1 | 2, 4 => θ 11
      | 2, 7 => θ 2 | 3, 4 => 1 | _, _ => 0) = v₂)
    (hres : x * v₀ + y * v₁ + z * v₂ = res) :
    ternaryPencil x y z (rawDegFourMatrices θ 0) (rawDegFourMatrices θ 1)
        (rawDegFourMatrices θ 2) i j = res := by
  rw [ternaryPencil_apply, rawDegFour_entry0 θ hij h₀, rawDegFour_entry1 θ hij h₁,
    rawDegFour_entry2 θ hij h₂, hres]

/-- Exact Pfaffian of the ternary pencil built from `rawDegFourMatrices`, evaluating
to `-f(x, y, z)`. -/
theorem pfaffian_ternaryPencil_rawDegFour {S : Type*} [CommRing S]
    (x y z : S) (θ : Fin 15 → S) :
    (ternaryPencil x y z (rawDegFourMatrices θ 0) (rawDegFourMatrices θ 1)
      (rawDegFourMatrices θ 2)).pfaffian =
      -(θ 0 * x ^ 4 + θ 1 * y ^ 4 + θ 2 * z ^ 4 + θ 3 * x ^ 3 * y + θ 4 * x ^ 2 * y ^ 2 +
        θ 5 * x * y ^ 3 + θ 6 * x ^ 3 * z + θ 7 * x ^ 2 * z ^ 2 + θ 8 * x * z ^ 3 +
        θ 9 * y ^ 3 * z + θ 10 * y ^ 2 * z ^ 2 + θ 11 * y * z ^ 3 +
        θ 12 * x ^ 2 * y * z + θ 13 * x * y ^ 2 * z + θ 14 * x * y * z ^ 2) := by
  let M := ternaryPencil x y z (rawDegFourMatrices θ 0) (rawDegFourMatrices θ 1)
    (rawDegFourMatrices θ 2)
  have e := @rawDegFour_pencil_entry S _ x y z θ
  have h01 : M 0 1 = x * θ 0 + z * θ 6 := e 0 1 (by decide) (θ 0) 0 (θ 6) rfl rfl rfl (by ring)
  have h02 : M 0 2 = x * θ 5 + y * θ 1 + z * θ 9 :=
    e 0 2 (by decide) (θ 5) (θ 1) (θ 9) rfl rfl rfl (by ring)
  have h03 : M 0 3 = 0 := e 0 3 (by decide) 0 0 0 rfl rfl rfl (by ring)
  have h04 : M 0 4 = x * θ 3 + y * θ 4 + z * θ 12 :=
    e 0 4 (by decide) (θ 3) (θ 4) (θ 12) rfl rfl rfl (by ring)
  have h05 : M 0 5 = -z := e 0 5 (by decide) 0 0 (-1) rfl rfl rfl (by ring)
  have h06 : M 0 6 = 0 := e 0 6 (by decide) 0 0 0 rfl rfl rfl (by ring)
  have h07 : M 0 7 = 0 := e 0 7 (by decide) 0 0 0 rfl rfl rfl (by ring)
  have h12 : M 1 2 = 0 := e 1 2 (by decide) 0 0 0 rfl rfl rfl (by ring)
  have h13 : M 1 3 = 0 := e 1 3 (by decide) 0 0 0 rfl rfl rfl (by ring)
  have h14 : M 1 4 = 0 := e 1 4 (by decide) 0 0 0 rfl rfl rfl (by ring)
  have h15 : M 1 5 = -y := e 1 5 (by decide) 0 (-1) 0 rfl rfl rfl (by ring)
  have h16 : M 1 6 = -z := e 1 6 (by decide) 0 0 (-1) rfl rfl rfl (by ring)
  have h17 : M 1 7 = y * θ 13 := e 1 7 (by decide) 0 (θ 13) 0 rfl rfl rfl (by ring)
  have h23 : M 2 3 = x := e 2 3 (by decide) 1 0 0 rfl rfl rfl (by ring)
  have h24 : M 2 4 = x * θ 14 + y * θ 10 + z * θ 11 :=
    e 2 4 (by decide) (θ 14) (θ 10) (θ 11) rfl rfl rfl (by ring)
  have h25 : M 2 5 = 0 := e 2 5 (by decide) 0 0 0 rfl rfl rfl (by ring)
  have h26 : M 2 6 = 0 := e 2 6 (by decide) 0 0 0 rfl rfl rfl (by ring)
  have h27 : M 2 7 = x * θ 8 + z * θ 2 := e 2 7 (by decide) (θ 8) 0 (θ 2) rfl rfl rfl (by ring)
  have h34 : M 3 4 = z := e 3 4 (by decide) 0 0 1 rfl rfl rfl (by ring)
  have h35 : M 3 5 = 0 := e 3 5 (by decide) 0 0 0 rfl rfl rfl (by ring)
  have h36 : M 3 6 = 0 := e 3 6 (by decide) 0 0 0 rfl rfl rfl (by ring)
  have h37 : M 3 7 = -y := e 3 7 (by decide) 0 (-1) 0 rfl rfl rfl (by ring)
  have h45 : M 4 5 = x := e 4 5 (by decide) 1 0 0 rfl rfl rfl (by ring)
  have h46 : M 4 6 = y := e 4 6 (by decide) 0 1 0 rfl rfl rfl (by ring)
  have h47 : M 4 7 = x * θ 7 := e 4 7 (by decide) (θ 7) 0 0 rfl rfl rfl (by ring)
  have h56 : M 5 6 = 0 := e 5 6 (by decide) 0 0 0 rfl rfl rfl (by ring)
  have h57 : M 5 7 = 0 := e 5 7 (by decide) 0 0 0 rfl rfl rfl (by ring)
  have h67 : M 6 7 = -x := e 6 7 (by decide) (-1) 0 0 rfl rfl rfl (by ring)
  have hpf8 : M.pfaffian = (M.submatrix id id).pfaffian := by rw [Matrix.submatrix_id_id]
  change M.pfaffian = _
  rw [hpf8, pfaffian_submatrix_fin8 M id]
  simp only [id_eq, h03, h06, h07, zero_mul, sub_zero, add_zero]
  simp only [pfaffian_submatrix_fin6, vec6_zero, vec6_one, vec6_two,
    vec6_three, vec6_four, vec6_five, h12, h13, h14, h25, h26,
    zero_mul, sub_zero, add_zero]
  simp only [pfaffian_submatrix_fin4, vec4_zero, vec4_one, vec4_two,
    vec4_three, h01, h02, h04, h05, h15, h16, h17, h23, h24, h25, h26, h27,
    h34, h35, h36, h37, h45, h46, h47, h56, h57, h67]
  ring

/-- Concrete counterexample over `ℤ` for the degree-`4` homogeneous polynomial `f = x₀⁴`: the
unadjusted matrix triple `A_raw` yields `Pf(linearPencil A_raw) = -f ≠ f` (while
`det(linearPencil A_raw) = f ^ 2` holds). -/
theorem rawDegFour_not_isLinearPfaffianRepr_counterexample :
    let f : MvPolynomial (Fin 3) ℤ := (MvPolynomial.X 0) ^ 4
    let A_raw : Fin 3 → Matrix (Fin (2 * 4)) (Fin (2 * 4)) ℤ :=
      fun k ↦ rawDegFourMatrices (fun i ↦ f.coeff (degFourMonom i).1) k
    f.IsHomogeneous 4 ∧
      (∀ k, (A_raw k).IsAlternating) ∧
      (linearPencil A_raw).pfaffian = -f ∧
      (linearPencil A_raw).pfaffian ≠ f ∧
      ¬ IsLinearPfaffianRepr f A_raw ∧
      (linearPencil A_raw).det = f ^ 2 := by
  intro f A_raw
  have hf_eq : f = MvPolynomial.monomial (monom3 4 0 0) (1 : ℤ) := by
    simp [f, monomial_monom3_one]
  have hf_hom : f.IsHomogeneous 4 := by
    rw [hf_eq]
    exact MvPolynomial.isHomogeneous_monomial 1 (by simp)
  have hA_alt : ∀ k, (A_raw k).IsAlternating := fun k ↦ isAlternating_rawDegFourMatrices _ k
  have hcoeff : ∀ i : Fin 15, f.coeff (degFourMonom i).1 = if i = 0 then (1 : ℤ) else 0 := by
    intro i
    rw [hf_eq, MvPolynomial.coeff_monomial, ← degFourMonom_val_zero]
    have heq : (degFourMonom 0).1 = (degFourMonom i).1 ↔ i = 0 := by
      rw [Subtype.coe_inj, degFourMonom.injective.eq_iff, eq_comm]
    simp only [heq]
  have hpf : (linearPencil A_raw).pfaffian = -f := by
    rw [linearPencil_finThree_eq_ternaryPencil]
    have hmap : ∀ k, (A_raw k).map (MvPolynomial.C : ℤ →+* MvPolynomial (Fin 3) ℤ) =
        rawDegFourMatrices (MvPolynomial.C ∘ fun i ↦ f.coeff (degFourMonom i).1) k :=
      fun k ↦ map_rawDegFourMatrices MvPolynomial.C _ k
    rw [hmap 0, hmap 1, hmap 2, pfaffian_ternaryPencil_rawDegFour]
    simp only [Function.comp_apply, hcoeff, Fin.isValue]
    simp [f]
  have hne : (linearPencil A_raw).pfaffian ≠ f := by
    rw [hpf]
    intro heq
    have hc := congrArg (fun p : MvPolynomial (Fin 3) ℤ ↦ p.coeff (monom3 4 0 0)) heq
    rw [MvPolynomial.coeff_neg, hf_eq, MvPolynomial.coeff_monomial] at hc
    simp at hc
  have hnot : ¬ IsLinearPfaffianRepr f A_raw := fun h ↦ hne h.2
  have hdet : (linearPencil A_raw).det = f ^ 2 := by
    have halt := isAlternating_linearPencil hA_alt
    rw [← Matrix.pfaffian_sq_eq_det halt.transpose_eq_neg halt.diag_eq_zero, hpf, neg_sq]
  exact ⟨hf_hom, hA_alt, hpf, hne, hnot, hdet⟩

end RawMatrices

/-! ### 3. Congruence-Repaired Matrix `M_f'` and Theorem 1.1 for `d = 4` -/

section RepairedMatrices

/-- Sign-flipping diagonal matrix `diag(1, 1, 1, 1, 1, 1, -1, 1)` of determinant `-1`, used to
conjugate row/column `6` (1-indexed `7`) of `rawDegFourMatrices`. -/
def degFourFlipMatrix (S : Type*) [CommRing S] : Matrix (Fin (2 * 4)) (Fin (2 * 4)) S :=
  Matrix.diagonal ![1, 1, 1, 1, 1, 1, -1, 1]

/-- Definitional unfolding of `degFourFlipMatrix`. -/
theorem degFourFlipMatrix_def (S : Type*) [CommRing S] :
    degFourFlipMatrix S = Matrix.diagonal ![1, 1, 1, 1, 1, 1, -1, 1] :=
  rfl

/-- Determinant of `degFourFlipMatrix S` is `-1`. -/
@[simp]
theorem degFourFlipMatrix_det (S : Type*) [CommRing S] : (degFourFlipMatrix S).det = -1 := by
  rw [degFourFlipMatrix_def, Matrix.det_diagonal, Fin.prod_univ_eight]
  simp

/-- Congruence-repaired `8 × 8` alternating matrix triple `(A₀', A₁', A₂')`, obtained from
`rawDegFourMatrices` by conjugating row/column `6` (1-indexed `7`) by `-1`
(`(0, 6, 7) ↦ 1`, `(1, 4, 6) ↦ -1`, `(2, 1, 6) ↦ 1`). -/
def degFourMatrices {S : Type*} [CommRing S] (θ : Fin 15 → S) :
    Fin 3 → Matrix (Fin (2 * 4)) (Fin (2 * 4)) S :=
  ![skewOfUpper fun i j ↦ match (i : ℕ), (j : ℕ) with
      | 0, 1 => θ 0
      | 0, 2 => θ 5
      | 0, 4 => θ 3
      | 2, 3 => 1
      | 2, 4 => θ 14
      | 2, 7 => θ 8
      | 4, 5 => 1
      | 4, 7 => θ 7
      | 6, 7 => 1
      | _, _ => 0,
    skewOfUpper fun i j ↦ match (i : ℕ), (j : ℕ) with
      | 0, 2 => θ 1
      | 0, 4 => θ 4
      | 1, 5 => -1
      | 1, 7 => θ 13
      | 2, 4 => θ 10
      | 3, 7 => -1
      | 4, 6 => -1
      | _, _ => 0,
    skewOfUpper fun i j ↦ match (i : ℕ), (j : ℕ) with
      | 0, 1 => θ 6
      | 0, 2 => θ 9
      | 0, 4 => θ 12
      | 0, 5 => -1
      | 1, 6 => 1
      | 2, 4 => θ 11
      | 2, 7 => θ 2
      | 3, 4 => 1
      | _, _ => 0]

/-- Definitional unfolding of `degFourMatrices`. -/
theorem degFourMatrices_def {S : Type*} [CommRing S] (θ : Fin 15 → S) :
    degFourMatrices θ =
      ![skewOfUpper fun i j ↦ match (i : ℕ), (j : ℕ) with
          | 0, 1 => θ 0
          | 0, 2 => θ 5
          | 0, 4 => θ 3
          | 2, 3 => 1
          | 2, 4 => θ 14
          | 2, 7 => θ 8
          | 4, 5 => 1
          | 4, 7 => θ 7
          | 6, 7 => 1
          | _, _ => 0,
        skewOfUpper fun i j ↦ match (i : ℕ), (j : ℕ) with
          | 0, 2 => θ 1
          | 0, 4 => θ 4
          | 1, 5 => -1
          | 1, 7 => θ 13
          | 2, 4 => θ 10
          | 3, 7 => -1
          | 4, 6 => -1
          | _, _ => 0,
        skewOfUpper fun i j ↦ match (i : ℕ), (j : ℕ) with
          | 0, 1 => θ 6
          | 0, 2 => θ 9
          | 0, 4 => θ 12
          | 0, 5 => -1
          | 1, 6 => 1
          | 2, 4 => θ 11
          | 2, 7 => θ 2
          | 3, 4 => 1
          | _, _ => 0] :=
  rfl

/-- Evaluation of `degFourMatrices` at index `0`. -/
theorem degFourMatrices_zero {S : Type*} [CommRing S] (θ : Fin 15 → S) :
    degFourMatrices θ 0 =
      skewOfUpper fun i j ↦ match (i : ℕ), (j : ℕ) with
        | 0, 1 => θ 0
        | 0, 2 => θ 5
        | 0, 4 => θ 3
        | 2, 3 => 1
        | 2, 4 => θ 14
        | 2, 7 => θ 8
        | 4, 5 => 1
        | 4, 7 => θ 7
        | 6, 7 => 1
        | _, _ => 0 :=
  rfl

/-- Evaluation of `degFourMatrices` at index `1`. -/
theorem degFourMatrices_one {S : Type*} [CommRing S] (θ : Fin 15 → S) :
    degFourMatrices θ 1 =
      skewOfUpper fun i j ↦ match (i : ℕ), (j : ℕ) with
        | 0, 2 => θ 1
        | 0, 4 => θ 4
        | 1, 5 => -1
        | 1, 7 => θ 13
        | 2, 4 => θ 10
        | 3, 7 => -1
        | 4, 6 => -1
        | _, _ => 0 :=
  rfl

/-- Evaluation of `degFourMatrices` at index `2`. -/
theorem degFourMatrices_two {S : Type*} [CommRing S] (θ : Fin 15 → S) :
    degFourMatrices θ 2 =
      skewOfUpper fun i j ↦ match (i : ℕ), (j : ℕ) with
        | 0, 1 => θ 6
        | 0, 2 => θ 9
        | 0, 4 => θ 12
        | 0, 5 => -1
        | 1, 6 => 1
        | 2, 4 => θ 11
        | 2, 7 => θ 2
        | 3, 4 => 1
        | _, _ => 0 :=
  rfl

/-- Each matrix in `degFourMatrices` is alternating. -/
theorem isAlternating_degFourMatrices {S : Type*} [CommRing S] (θ : Fin 15 → S) :
    ∀ k : Fin 3, (degFourMatrices θ k).IsAlternating := by
  refine forall_fin_three.mpr ⟨?_, ?_, ?_⟩
  · rw [degFourMatrices_zero]; exact isAlternating_skewOfUpper _
  · rw [degFourMatrices_one]; exact isAlternating_skewOfUpper _
  · rw [degFourMatrices_two]; exact isAlternating_skewOfUpper _

/-- Ring-homomorphism base change on `degFourMatrices`. -/
@[simp]
theorem map_degFourMatrices {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (θ : Fin 15 → R) (k : Fin 3) :
    (degFourMatrices θ k).map φ = degFourMatrices (φ ∘ θ) k := by
  revert k
  refine forall_fin_three.mpr ⟨?_, ?_, ?_⟩
  · rw [degFourMatrices_zero, degFourMatrices_zero, map_skewOfUpper]
    congr 1; ext i j; split <;> simp
  · rw [degFourMatrices_one, degFourMatrices_one, map_skewOfUpper]
    congr 1; ext i j; split <;> simp
  · rw [degFourMatrices_two, degFourMatrices_two, map_skewOfUpper]
    congr 1; ext i j; split <;> simp

private theorem diagonal_mul_skewOfUpper_mul_diagonal {S : Type*} [CommRing S]
    (d : Fin (2 * 4) → S) (u : Fin (2 * 4) → Fin (2 * 4) → S) :
    (Matrix.diagonal d)ᵀ * skewOfUpper u * Matrix.diagonal d =
      skewOfUpper (fun i j ↦ d i * u i j * d j) := by
  have htr : (Matrix.diagonal d)ᵀ = Matrix.diagonal d := by
    ext i j
    by_cases hij : i = j
    · simp [hij]
    · simp [hij, Ne.symm hij]
  ext i j
  rw [htr, Matrix.mul_diagonal, Matrix.diagonal_mul]
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [hij, mul_assoc]
  · simp
  · simp [hji]
    ring

private theorem degFourFlipVec_eq {S : Type*} [CommRing S] (i : Fin (2 * 4)) :
    (![(1 : S), 1, 1, 1, 1, 1, -1, 1] i) = if (i : ℕ) = 6 then -1 else 1 := by
  fin_cases i <;> rfl

private theorem degFourFlip_congr_aux {S : Type*} [CommRing S]
    (u v : Fin (2 * 4) → Fin (2 * 4) → S)
    (h6l : ∀ j : Fin (2 * 4), (-1 : S) * u 6 j * (if (j : ℕ) = 6 then -1 else 1) = v 6 j)
    (h6r : ∀ i : Fin (2 * 4), (if (i : ℕ) = 6 then (-1 : S) else 1) * u i 6 * (-1) = v i 6)
    (hne : ∀ i j : Fin (2 * 4), (i : ℕ) ≠ 6 → (j : ℕ) ≠ 6 → u i j = v i j) :
    (degFourFlipMatrix S)ᵀ * skewOfUpper u * degFourFlipMatrix S =
      skewOfUpper v := by
  rw [degFourFlipMatrix_def, diagonal_mul_skewOfUpper_mul_diagonal]
  congr 1; ext i j
  rw [degFourFlipVec_eq, degFourFlipVec_eq]
  by_cases hi6 : (i : ℕ) = 6 <;> by_cases hj6 : (j : ℕ) = 6
  · have : i = 6 := Fin.ext hi6; subst this; simpa [hj6] using h6l j
  · have : i = 6 := Fin.ext hi6; subst this; simpa [hj6] using h6l j
  · have : j = 6 := Fin.ext hj6; subst this; simpa [hi6] using h6r i
  · simp [hi6, hj6, hne i j hi6 hj6]

/-- Congruence identity `(degFourFlipMatrix S)ᵀ * rawDegFourMatrices θ k * degFourFlipMatrix S =
degFourMatrices θ k`. -/
theorem degFourMatrices_eq_congr_raw {S : Type*} [CommRing S] (θ : Fin 15 → S) (k : Fin 3) :
    (degFourFlipMatrix S)ᵀ * rawDegFourMatrices θ k * degFourFlipMatrix S =
      degFourMatrices θ k := by
  revert k
  refine forall_fin_three.mpr ⟨?_, ?_, ?_⟩
  · rw [rawDegFourMatrices_zero, degFourMatrices_zero]
    refine degFourFlip_congr_aux _ _
      (fun j ↦ by fin_cases j <;> simp)
      (fun i ↦ by fin_cases i <;> simp)
      (fun i j hi6 hj6 ↦ by split <;> simp_all)
  · rw [rawDegFourMatrices_one, degFourMatrices_one]
    refine degFourFlip_congr_aux _ _
      (fun j ↦ by fin_cases j <;> simp)
      (fun i ↦ by fin_cases i <;> simp)
      (fun i j hi6 hj6 ↦ by split <;> simp_all)
  · rw [rawDegFourMatrices_two, degFourMatrices_two]
    refine degFourFlip_congr_aux _ _
      (fun j ↦ by fin_cases j <;> simp)
      (fun i ↦ by fin_cases i <;> simp)
      (fun i j hi6 hj6 ↦ by split <;> simp_all)

/-- Exact Pfaffian of the ternary pencil built from the congruence-repaired degree-`4` matrices
`degFourMatrices`, evaluating to `+f(x, y, z)`. -/
theorem pfaffian_ternaryPencil_degFour {S : Type*} [CommRing S]
    (x y z : S) (θ : Fin 15 → S) :
    (ternaryPencil x y z (degFourMatrices θ 0) (degFourMatrices θ 1)
      (degFourMatrices θ 2)).pfaffian =
      θ 0 * x ^ 4 + θ 1 * y ^ 4 + θ 2 * z ^ 4 + θ 3 * x ^ 3 * y + θ 4 * x ^ 2 * y ^ 2 +
        θ 5 * x * y ^ 3 + θ 6 * x ^ 3 * z + θ 7 * x ^ 2 * z ^ 2 + θ 8 * x * z ^ 3 +
        θ 9 * y ^ 3 * z + θ 10 * y ^ 2 * z ^ 2 + θ 11 * y * z ^ 3 +
        θ 12 * x ^ 2 * y * z + θ 13 * x * y ^ 2 * z + θ 14 * x * y * z ^ 2 := by
  let P := degFourFlipMatrix S
  let M_raw := ternaryPencil x y z (rawDegFourMatrices θ 0) (rawDegFourMatrices θ 1)
    (rawDegFourMatrices θ 2)
  have hM_alt : M_raw.IsAlternating :=
    (((isAlternating_rawDegFourMatrices θ 0).smul x).add
      ((isAlternating_rawDegFourMatrices θ 1).smul y)).add
      ((isAlternating_rawDegFourMatrices θ 2).smul z)
  have hcong : Pᵀ * M_raw * P =
      ternaryPencil x y z (degFourMatrices θ 0) (degFourMatrices θ 1) (degFourMatrices θ 2) := by
    simp only [M_raw, ternaryPencil_def]
    rw [Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul,
      Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
      degFourMatrices_eq_congr_raw θ 0, degFourMatrices_eq_congr_raw θ 1,
      degFourMatrices_eq_congr_raw θ 2]
  rw [← hcong, Matrix.pfaffian_transpose_mul_mul hM_alt.transpose_eq_neg hM_alt.diag_eq_zero P,
    degFourFlipMatrix_det, pfaffian_ternaryPencil_rawDegFour]
  ring

/-- Universal degree-`4` linear Pfaffian representation matrices over `ℤ[Θ_α]` built from
`degFourMatrices` and `degFourMonom`. -/
noncomputable def degFourGlobalMatrices :
    Fin 3 → Matrix (Fin (2 * 4)) (Fin (2 * 4)) (MvPolynomial (TernaryMonom 4) ℤ) :=
  degFourMatrices (fun i ↦ MvPolynomial.X (degFourMonom i))

/-- Definitional unfolding of `degFourGlobalMatrices`. -/
theorem degFourGlobalMatrices_def :
    degFourGlobalMatrices = degFourMatrices (fun i ↦ MvPolynomial.X (degFourMonom i)) :=
  rfl

/-- Evaluation of `degFourGlobalMatrices` at index `k`. -/
theorem degFourGlobalMatrices_apply (k : Fin 3) :
    degFourGlobalMatrices k = degFourMatrices (fun i ↦ MvPolynomial.X (degFourMonom i)) k :=
  rfl

/-- `degFourGlobalMatrices` is a linear Pfaffian representation of
`genericTernaryForm 4`. -/
theorem isLinearPfaffianRepr_degFourGlobalMatrices :
    IsLinearPfaffianRepr (genericTernaryForm 4) degFourGlobalMatrices := by
  refine ⟨fun k ↦ isAlternating_degFourMatrices _ k, ?_⟩
  rw [linearPencil_finThree_eq_ternaryPencil, degFourGlobalMatrices_apply 0,
    degFourGlobalMatrices_apply 1, degFourGlobalMatrices_apply 2,
    map_degFourMatrices, map_degFourMatrices, map_degFourMatrices,
    pfaffian_ternaryPencil_degFour, genericTernaryForm_four_eq]
  simp only [Function.comp_apply, Fin.isValue]

private def degFourSlot :
    Fin 15 → Fin 3 × { p : Fin (2 * 4) × Fin (2 * 4) // p.1 < p.2 } :=
  ![(0, ⟨(0, 1), by decide⟩),
    (1, ⟨(0, 2), by decide⟩),
    (2, ⟨(2, 7), by decide⟩),
    (0, ⟨(0, 4), by decide⟩),
    (1, ⟨(0, 4), by decide⟩),
    (0, ⟨(0, 2), by decide⟩),
    (2, ⟨(0, 1), by decide⟩),
    (0, ⟨(4, 7), by decide⟩),
    (0, ⟨(2, 7), by decide⟩),
    (2, ⟨(0, 2), by decide⟩),
    (1, ⟨(2, 4), by decide⟩),
    (2, ⟨(2, 4), by decide⟩),
    (2, ⟨(0, 4), by decide⟩),
    (1, ⟨(1, 7), by decide⟩),
    (0, ⟨(2, 4), by decide⟩)]

private theorem degFourGlobalMatrices_slot (j : Fin 15) :
    degFourGlobalMatrices (degFourSlot j).1 (degFourSlot j).2.1.1 (degFourSlot j).2.1.2 =
      MvPolynomial.X (degFourMonom j) := by
  fin_cases j
  · simp [degFourSlot, degFourGlobalMatrices_apply, degFourMatrices_zero]
  · simp [degFourSlot, degFourGlobalMatrices_apply, degFourMatrices_one]
  · simp [degFourSlot, degFourGlobalMatrices_apply, degFourMatrices_two]
  · simp [degFourSlot, degFourGlobalMatrices_apply, degFourMatrices_zero]
  · simp [degFourSlot, degFourGlobalMatrices_apply, degFourMatrices_one]
  · simp [degFourSlot, degFourGlobalMatrices_apply, degFourMatrices_zero]
  · simp [degFourSlot, degFourGlobalMatrices_apply, degFourMatrices_two]
  · simp [degFourSlot, degFourGlobalMatrices_apply, degFourMatrices_zero]
  · simp [degFourSlot, degFourGlobalMatrices_apply, degFourMatrices_zero]
  · simp [degFourSlot, degFourGlobalMatrices_apply, degFourMatrices_two]
  · simp [degFourSlot, degFourGlobalMatrices_apply, degFourMatrices_one]
  · simp [degFourSlot, degFourGlobalMatrices_apply, degFourMatrices_two]
  · simp [degFourSlot, degFourGlobalMatrices_apply, degFourMatrices_two]
  · simp [degFourSlot, degFourGlobalMatrices_apply, degFourMatrices_one]
  · simp [degFourSlot, degFourGlobalMatrices_apply, degFourMatrices_zero]

private theorem degFourGlobalMatrices_upper_dichotomy_zero
    (i j : Fin (2 * 4)) (hij : i < j) :
    (∃ idx : Fin 15, (0, ⟨(i, j), hij⟩) = degFourSlot idx ∧
      degFourGlobalMatrices 0 i j = MvPolynomial.X (degFourMonom idx)) ∨
    degFourGlobalMatrices 0 i j ∈ ({-1, 0, 1} : Set (MvPolynomial (TernaryMonom 4) ℤ)) := by
  rw [degFourGlobalMatrices_apply, degFourMatrices_zero, skewOfUpper_apply_of_lt _ hij]
  fin_cases i <;> fin_cases j
  all_goals first
    | exact absurd hij (by decide)
    | exact Or.inl ⟨0, by simp [degFourSlot], rfl⟩
    | exact Or.inl ⟨5, by simp [degFourSlot], rfl⟩
    | exact Or.inl ⟨3, by simp [degFourSlot], rfl⟩
    | exact Or.inl ⟨14, by simp [degFourSlot], rfl⟩
    | exact Or.inl ⟨8, by simp [degFourSlot], rfl⟩
    | exact Or.inl ⟨7, by simp [degFourSlot], rfl⟩
    | exact Or.inr (by simp)

private theorem degFourGlobalMatrices_upper_dichotomy_one
    (i j : Fin (2 * 4)) (hij : i < j) :
    (∃ idx : Fin 15, (1, ⟨(i, j), hij⟩) = degFourSlot idx ∧
      degFourGlobalMatrices 1 i j = MvPolynomial.X (degFourMonom idx)) ∨
    degFourGlobalMatrices 1 i j ∈ ({-1, 0, 1} : Set (MvPolynomial (TernaryMonom 4) ℤ)) := by
  rw [degFourGlobalMatrices_apply, degFourMatrices_one, skewOfUpper_apply_of_lt _ hij]
  fin_cases i <;> fin_cases j
  all_goals first
    | exact absurd hij (by decide)
    | exact Or.inl ⟨1, by simp [degFourSlot], rfl⟩
    | exact Or.inl ⟨4, by simp [degFourSlot], rfl⟩
    | exact Or.inl ⟨13, by simp [degFourSlot], rfl⟩
    | exact Or.inl ⟨10, by simp [degFourSlot], rfl⟩
    | exact Or.inr (by simp)

private theorem degFourGlobalMatrices_upper_dichotomy_two
    (i j : Fin (2 * 4)) (hij : i < j) :
    (∃ idx : Fin 15, (2, ⟨(i, j), hij⟩) = degFourSlot idx ∧
      degFourGlobalMatrices 2 i j = MvPolynomial.X (degFourMonom idx)) ∨
    degFourGlobalMatrices 2 i j ∈ ({-1, 0, 1} : Set (MvPolynomial (TernaryMonom 4) ℤ)) := by
  rw [degFourGlobalMatrices_apply, degFourMatrices_two, skewOfUpper_apply_of_lt _ hij]
  fin_cases i <;> fin_cases j
  all_goals first
    | exact absurd hij (by decide)
    | exact Or.inl ⟨6, by simp [degFourSlot], rfl⟩
    | exact Or.inl ⟨9, by simp [degFourSlot], rfl⟩
    | exact Or.inl ⟨12, by simp [degFourSlot], rfl⟩
    | exact Or.inl ⟨11, by simp [degFourSlot], rfl⟩
    | exact Or.inl ⟨2, by simp [degFourSlot], rfl⟩
    | exact Or.inr (by simp)

private theorem degFourGlobalMatrices_upper_dichotomy
    (k : Fin 3) (i j : Fin (2 * 4)) (hij : i < j) :
    (∃ idx : Fin 15, (k, ⟨(i, j), hij⟩) = degFourSlot idx ∧
      degFourGlobalMatrices k i j = MvPolynomial.X (degFourMonom idx)) ∨
    degFourGlobalMatrices k i j ∈ ({-1, 0, 1} : Set (MvPolynomial (TernaryMonom 4) ℤ)) := by
  revert k
  refine forall_fin_three.mpr ⟨degFourGlobalMatrices_upper_dichotomy_zero i j hij,
    degFourGlobalMatrices_upper_dichotomy_one i j hij,
    degFourGlobalMatrices_upper_dichotomy_two i j hij⟩

/-- `degFourGlobalMatrices` is a *nice* global linear Pfaffian representation of
degree `4`. -/
theorem isNiceGlobalPfaffianRepr_degFour :
    IsNiceGlobalPfaffianRepr 4 degFourGlobalMatrices := by
  refine ⟨isLinearPfaffianRepr_degFourGlobalMatrices, ?_, ?_⟩
  · intro k i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · rcases degFourGlobalMatrices_upper_dichotomy k i j hij with ⟨idx, _, heq⟩ | hconst
      · exact Or.inr ⟨degFourMonom idx, Or.inl heq⟩
      · exact Or.inl hconst
    · left
      rw [degFourGlobalMatrices_apply,
        (isAlternating_degFourMatrices (fun i ↦ MvPolynomial.X (degFourMonom i)) k).diag_eq_zero i]
      simp
    · have hsymm : degFourGlobalMatrices k i j = -degFourGlobalMatrices k j i :=
        (isAlternating_degFourMatrices _ k).apply_symm j i
      rcases degFourGlobalMatrices_upper_dichotomy k j i hji with ⟨idx, _, heq⟩ | hconst
      · exact Or.inr ⟨degFourMonom idx, Or.inr (by rw [hsymm, heq])⟩
      · left
        rw [hsymm]
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hconst ⊢
        rcases hconst with h | h | h
        · right; right; rw [h, neg_neg]
        · right; left; rw [h, neg_zero]
        · left; rw [h]
  · intro α
    let idx := degFourMonom.symm α
    have hα : α = degFourMonom idx := (degFourMonom.apply_symm_apply α).symm
    rw [hα]
    refine ⟨degFourSlot idx, Or.inl (degFourGlobalMatrices_slot idx), fun q hq ↦ ?_⟩
    rcases q with ⟨k, ⟨⟨i, j⟩, hij⟩⟩
    dsimp only at hq
    rcases degFourGlobalMatrices_upper_dichotomy k i j hij with ⟨jdx, hslot, heq⟩ | hconst
    · have hX : (MvPolynomial.X (degFourMonom jdx) : MvPolynomial (TernaryMonom 4) ℤ) =
            MvPolynomial.X (degFourMonom idx) ∨
          (MvPolynomial.X (degFourMonom jdx) : MvPolynomial (TernaryMonom 4) ℤ) =
            -MvPolynomial.X (degFourMonom idx) := by
        simpa [heq] using hq
      have hj_eq : jdx = idx := by
        let coeffAt := fun p : MvPolynomial (TernaryMonom 4) ℤ ↦
          p.coeff (Finsupp.single (degFourMonom jdx) 1)
        rcases hX with hX | hX
        · have hc := congrArg coeffAt hX
          simp only [coeffAt, MvPolynomial.coeff_X, ite_true] at hc
          split_ifs at hc with hs
          · exact degFourMonom.injective ((Finsupp.single_left_inj (by omega)).mp hs).symm
          · omega
        · have hc := congrArg coeffAt hX
          simp only [coeffAt, MvPolynomial.coeff_X, ite_true, MvPolynomial.coeff_neg] at hc
          split_ifs at hc; omega
      rw [hslot, hj_eq]
    · exfalso
      have hX_ne_C : ∀ c ∈ ({-1, 0, 1} : Set (MvPolynomial (TernaryMonom 4) ℤ)),
          c ≠ MvPolynomial.X (degFourMonom idx) ∧ c ≠ -MvPolynomial.X (degFourMonom idx) := by
        let coeffAt := fun p : MvPolynomial (TernaryMonom 4) ℤ ↦
          p.coeff (Finsupp.single (degFourMonom idx) 1)
        have hnz : (0 : TernaryMonom 4 →₀ ℕ) ≠ Finsupp.single (degFourMonom idx) 1 :=
          (Finsupp.single_ne_zero.mpr one_ne_zero).symm
        rintro c (rfl | rfl | rfl) <;> constructor <;> intro h <;>
          have hc := congrArg coeffAt h <;>
          simp [coeffAt, MvPolynomial.coeff_X, MvPolynomial.coeff_one, hnz] at hc
      have hbad := hX_ne_C _ hconst
      rcases hq with hq | hq
      · exact hbad.1 hq
      · exact hbad.2 hq

/-- Specialization of `degFourGlobalMatrices` along `coeffEvalHom 4 f` yields
`degFourMatrices (fun i ↦ f.coeff (degFourMonom i).1)`. -/
theorem degFourGlobalMatrices_map_coeffEvalHom {R : Type*} [CommRing R]
    (f : MvPolynomial (Fin 3) R) (k : Fin 3) :
    (degFourGlobalMatrices k).map (coeffEvalHom 4 f) =
      degFourMatrices (fun i ↦ f.coeff (degFourMonom i).1) k := by
  rw [degFourGlobalMatrices_apply, map_degFourMatrices]
  congr 1
  ext i
  simp

/-- Explicit linear Pfaffian `R`-representation for any homogeneous degree-`4` ternary polynomial
`f` over an arbitrary commutative ring `R`. -/
theorem isLinearPfaffianRepr_degFour {R : Type*} [CommRing R]
    {f : MvPolynomial (Fin 3) R} (hf : f.IsHomogeneous 4) :
    IsLinearPfaffianRepr f (degFourMatrices (fun i ↦ f.coeff (degFourMonom i).1)) := by
  have hspec := isNiceGlobalPfaffianRepr_degFour.1.spec_of_generic hf
  have heq : (fun k ↦ (degFourGlobalMatrices k).map (coeffEvalHom 4 f)) =
      degFourMatrices (fun i ↦ f.coeff (degFourMonom i).1) :=
    funext (degFourGlobalMatrices_map_coeffEvalHom f)
  rwa [heq] at hspec

/-- Over any commutative ring `R`, every homogeneous ternary polynomial `f` of degree `4` admits a
linear Pfaffian `R`-representation. -/
theorem admitsLinearPfaffianRepr_of_deg_four {R : Type*} [CommRing R]
    {f : MvPolynomial (Fin 3) R} (hf : f.IsHomogeneous 4) :
    AdmitsLinearPfaffianRepr 4 f :=
  admitsLinearPfaffianRepr_of_generic isNiceGlobalPfaffianRepr_degFour.1 hf

/-- Over any commutative ring `R`, every homogeneous degree-`4` ternary polynomial `f` admits a
nice linear Pfaffian `R`-representation. -/
theorem exists_nice_linearPfaffianRepr_of_deg_four {R : Type*} [CommRing R]
    {f : MvPolynomial (Fin 3) R} (hf : f.IsHomogeneous 4) :
    ∃ A : Fin 3 → Matrix (Fin (2 * 4)) (Fin (2 * 4)) R,
      IsNiceLinearPfaffianRepr 4 f A ∧ IsLinearPfaffianRepr f A ∧
        (∀ k i j, A k i j ∈ ({-1, 0, 1} : Set R) ∨
          ∃ α : TernaryMonom 4, A k i j = f.coeff α.1 ∨ A k i j = -f.coeff α.1) :=
  ⟨_, isNiceGlobalPfaffianRepr_degFour.spec hf⟩

end RepairedMatrices

end Papers.arxiv_1712_03600
