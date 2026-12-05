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
# Degree-5 Linear Pfaffian Representations

Explicit `10 × 10` linear Pfaffian representation of the generic ternary homogeneous polynomial of
degree `5` over `ℤ`, proof that this representation is not *nice* (Definition 3.1), and
specialization to arbitrary homogeneous ternary quintics over any commutative ring `R`.

## Main declarations

* `Papers.arxiv_1712_03600.degFiveExponents`, `Papers.arxiv_1712_03600.degFiveMonom`: explicit
  bijection `Fin 21 ≃ TernaryMonom 5` matching the `21` monomials of a generic ternary quintic.
* `Papers.arxiv_1712_03600.degFiveA23`, `Papers.arxiv_1712_03600.degFiveA29`,
  `Papers.arxiv_1712_03600.degFiveA39`, `Papers.arxiv_1712_03600.degFiveB23`,
  `Papers.arxiv_1712_03600.degFiveB29`, `Papers.arxiv_1712_03600.degFiveB39`,
  `Papers.arxiv_1712_03600.degFiveB68`, `Papers.arxiv_1712_03600.degFiveB69`,
  `Papers.arxiv_1712_03600.degFiveC23`: auxiliary polynomial entries in `[\tilde{a}_{ij}]`,
  `[\tilde{b}_{ij}]`, `[\tilde{c}_{ij}]`.
* `Papers.arxiv_1712_03600.degFiveUpper`, `Papers.arxiv_1712_03600.degFiveMatrices`: explicit
  `10 × 10` alternating matrices over any commutative ring `S` given a `21`-tuple of coefficients.
* `Papers.arxiv_1712_03600.pfaffian_ternaryPencil_degFive`: evaluation of
  `Pf(x A₀ + y A₁ + z A₂)` as the explicit degree-`5` ternary form.
* `Papers.arxiv_1712_03600.degFiveGlobalMatrices`,
  `Papers.arxiv_1712_03600.isLinearPfaffianRepr_degFiveGlobalMatrices`: universal linear Pfaffian
  representation of `genericTernaryForm 5` over `ℤ[Θ_α]`.
* `Papers.arxiv_1712_03600.not_isNiceGlobalPfaffianRepr_degFive`: proof that
  `degFiveGlobalMatrices` fails to be a nice global representation.
* `Papers.arxiv_1712_03600.admitsLinearPfaffianRepr_of_deg_five`: every homogeneous ternary
  quintic over any commutative ring `R` admits a linear Pfaffian `R`-representation.

## Source correspondence

* Equations (4) and (5) (Section 3, `arXiv:1712.03600v1`):
  `Papers.arxiv_1712_03600.degFiveA23`–`Papers.arxiv_1712_03600.degFiveC23`,
  `Papers.arxiv_1712_03600.degFiveUpper`, `Papers.arxiv_1712_03600.degFiveMatrices`,
  `Papers.arxiv_1712_03600.degFiveGlobalMatrices`.
* Definition 3.1 and non-niceness observation (Section 3, line 427):
  `Papers.arxiv_1712_03600.not_isNiceGlobalPfaffianRepr_degFive`.
* Theorem 1.1 (degree-5 case): `Papers.arxiv_1712_03600.degFiveMonom`,
  `Papers.arxiv_1712_03600.pfaffian_ternaryPencil_degFive`,
  `Papers.arxiv_1712_03600.isLinearPfaffianRepr_degFiveGlobalMatrices`,
  `Papers.arxiv_1712_03600.admitsLinearPfaffianRepr_of_deg_five`.

## Formalization Notes

In `main.tex` (Section 3, line 525), the variable `x` before `[\tilde{a}_{ij}]` is omitted in
prose (the full expression appears in line 468); the matrix entries and Pfaffian identity are
unaffected. See `README.md` (`## Formalization Notes`).
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_1712_03600

/-! ### 1. Degree-5 Monomial Bijection -/

section Monomials

/-- Exponent triple `(a, b, c)` of the `k`-th degree-5 ternary monomial (`0 ≤ k < 21`). -/
def degFiveExponents (k : Fin 21) : ℕ × ℕ × ℕ :=
  match k.1 with
  | 0 => (5, 0, 0)
  | 1 => (0, 5, 0)
  | 2 => (0, 0, 5)
  | 3 => (4, 1, 0)
  | 4 => (3, 2, 0)
  | 5 => (2, 3, 0)
  | 6 => (1, 4, 0)
  | 7 => (4, 0, 1)
  | 8 => (3, 0, 2)
  | 9 => (2, 0, 3)
  | 10 => (1, 0, 4)
  | 11 => (0, 4, 1)
  | 12 => (0, 3, 2)
  | 13 => (0, 2, 3)
  | 14 => (0, 1, 4)
  | 15 => (3, 1, 1)
  | 16 => (1, 3, 1)
  | 17 => (1, 1, 3)
  | 18 => (2, 2, 1)
  | 19 => (2, 1, 2)
  | _ => (1, 2, 2)

private def degFiveIndex (a b : ℕ) : Fin 21 :=
  match a, b with
  | 5, 0 => 0
  | 0, 5 => 1
  | 0, 0 => 2
  | 4, 1 => 3
  | 3, 2 => 4
  | 2, 3 => 5
  | 1, 4 => 6
  | 4, 0 => 7
  | 3, 0 => 8
  | 2, 0 => 9
  | 1, 0 => 10
  | 0, 4 => 11
  | 0, 3 => 12
  | 0, 2 => 13
  | 0, 1 => 14
  | 3, 1 => 15
  | 1, 3 => 16
  | 1, 1 => 17
  | 2, 2 => 18
  | 2, 1 => 19
  | 1, 2 => 20
  | _, _ => 0

/-- Every exponent triple in `degFiveExponents` has total degree `5`. -/
theorem degFiveExponents_degree (k : Fin 21) :
    (monom3 (degFiveExponents k).1 (degFiveExponents k).2.1
      (degFiveExponents k).2.2).degree = 5 := by
  rw [degree_monom3]
  fin_cases k <;> rfl

private theorem degFiveIndex_exponents (k : Fin 21) :
    degFiveIndex (degFiveExponents k).1 (degFiveExponents k).2.1 = k := by
  fin_cases k <;> rfl

private theorem degFiveExponents_index_fin6 (a b : Fin 6) (hab : a.1 + b.1 ≤ 5) :
    degFiveExponents (degFiveIndex a.1 b.1) = (a.1, b.1, 5 - a.1 - b.1) := by
  revert a b hab
  decide

private theorem degFiveExponents_index {a b c : ℕ} (habc : a + b + c = 5) :
    degFiveExponents (degFiveIndex a b) = (a, b, c) := by
  have h6 := degFiveExponents_index_fin6 ⟨a, by omega⟩ ⟨b, by omega⟩ (by dsimp; omega)
  have hc : 5 - a - b = c := by omega
  simpa [hc] using h6

/-- Explicit bijection `Fin 21 ≃ TernaryMonom 5` matching the indexing of a generic ternary
quintic. -/
noncomputable def degFiveMonom : Fin 21 ≃ TernaryMonom 5 where
  toFun k := ⟨monom3 (degFiveExponents k).1 (degFiveExponents k).2.1 (degFiveExponents k).2.2,
    degFiveExponents_degree k⟩
  invFun α := match α.1 0, α.1 1 with
    | 5, 0 => 0
    | 0, 5 => 1
    | 0, 0 => 2
    | 4, 1 => 3
    | 3, 2 => 4
    | 2, 3 => 5
    | 1, 4 => 6
    | 4, 0 => 7
    | 3, 0 => 8
    | 2, 0 => 9
    | 1, 0 => 10
    | 0, 4 => 11
    | 0, 3 => 12
    | 0, 2 => 13
    | 0, 1 => 14
    | 3, 1 => 15
    | 1, 3 => 16
    | 1, 1 => 17
    | 2, 2 => 18
    | 2, 1 => 19
    | 1, 2 => 20
    | _, _ => 0
  left_inv k := by
    change degFiveIndex
      (monom3 (degFiveExponents k).1 (degFiveExponents k).2.1 (degFiveExponents k).2.2 0)
      (monom3 (degFiveExponents k).1 (degFiveExponents k).2.1 (degFiveExponents k).2.2 1) = k
    simp only [monom3_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact degFiveIndex_exponents k
  right_inv α := by
    apply Subtype.ext
    have hdeg : α.1 0 + α.1 1 + α.1 2 = 5 := by
      simpa [Finsupp.degree_eq_weight_one, Finsupp.weight_apply, Finsupp.sum_fintype,
        Fin.sum_univ_three, add_assoc] using α.2
    have hpair := degFiveExponents_index hdeg
    change monom3 (degFiveExponents (degFiveIndex (α.1 0) (α.1 1))).1
      (degFiveExponents (degFiveIndex (α.1 0) (α.1 1))).2.1
      (degFiveExponents (degFiveIndex (α.1 0) (α.1 1))).2.2 = α.1
    rw [hpair]
    ext i
    fin_cases i <;> rfl

/-- Coordinate evaluation of `degFiveMonom`. -/
@[simp]
theorem degFiveMonom_val (k : Fin 21) :
    (degFiveMonom k).1 =
      monom3 (degFiveExponents k).1 (degFiveExponents k).2.1 (degFiveExponents k).2.2 :=
  rfl

end Monomials

/-! ### 2. Explicit 10 × 10 Matrices for Degree 5 -/

section Matrices

variable {S : Type*} [CommRing S]

/-- Auxiliary entry `a_{2,3}` (0-indexed `(1, 2)`) in the first degree-5 matrix `[\tilde{a}]`. -/
def degFiveA23 (φ : Fin 21 → S) : S :=
  -2 * φ 5 * φ 4 * φ 2 - φ 5 * φ 17 - φ 4 * φ 13 + 1 - φ 16

/-- Auxiliary entry `a_{2,9}` (0-indexed `(1, 8)`) in the first degree-5 matrix `[\tilde{a}]`. -/
def degFiveA29 (φ : Fin 21 → S) : S :=
  -φ 5 * φ 4 * φ 10 - φ 14 * φ 4 ^ 2 - φ 4 * φ 20 + φ 15

/-- Auxiliary entry `a_{3,9}` (0-indexed `(2, 8)`) in the first degree-5 matrix `[\tilde{a}]`. -/
def degFiveA39 (φ : Fin 21 → S) : S :=
  -φ 4 * φ 2 - φ 17

/-- Auxiliary entry `b_{2,3}` (0-indexed `(1, 2)`) in the second degree-5 matrix `[\tilde{b}]`. -/
def degFiveB23 (φ : Fin 21 → S) : S :=
  -φ 5 ^ 2 * φ 2 - φ 11 - φ 5 * φ 13

/-- Auxiliary entry `b_{2,9}` (0-indexed `(1, 8)`) in the second degree-5 matrix `[\tilde{b}]`. -/
def degFiveB29 (φ : Fin 21 → S) : S :=
  φ 4 ^ 2 * φ 2 + φ 4 * φ 17 - φ 5 ^ 2 * φ 10 - φ 5 * φ 14 * φ 4 - φ 5 * φ 20 - φ 8 + φ 18

/-- Auxiliary entry `b_{3,9}` (0-indexed `(2, 8)`) in the second degree-5 matrix `[\tilde{b}]`. -/
def degFiveB39 (φ : Fin 21 → S) : S :=
  -φ 5 * φ 2 - φ 13

/-- Auxiliary entry `b_{6,8}` (0-indexed `(5, 7)`) in the second degree-5 matrix `[\tilde{b}]`. -/
def degFiveB68 (φ : Fin 21 → S) : S :=
  φ 5 * φ 10 + φ 14 * φ 4 + φ 20

/-- Auxiliary entry `b_{6,9}` (0-indexed `(5, 8)`) in the second degree-5 matrix `[\tilde{b}]`. -/
def degFiveB69 (φ : Fin 21 → S) : S :=
  -φ 4 * φ 10 - 1 - φ 19

/-- Auxiliary entry `c_{2,3}` (0-indexed `(1, 2)`) in the third degree-5 matrix `[\tilde{c}]`. -/
def degFiveC23 (φ : Fin 21 → S) : S :=
  -φ 5 * φ 14 - φ 12

/-- Strictly upper-triangular entry rule for the three `10 × 10` alternating matrices of degree 5.
-/
def degFiveUpper (φ : Fin 21 → S) (k : Fin 3) (i j : Fin (2 * 5)) : S :=
  if k = 0 then
    if i = 0 then if j = 1 then φ 0 else 0
    else if i = 1 then
      if j = 2 then degFiveA23 φ
      else if j = 4 then φ 6
      else if j = 6 then φ 4
      else if j = 7 then -φ 8
      else if j = 8 then degFiveA29 φ
      else 0
    else if i = 2 then
      if j = 3 then 1 else if j = 8 then degFiveA39 φ else 0
    else if i = 4 then if j = 5 then 1 else 0
    else if i = 6 then if j = 7 then 1 else 0
    else if i = 8 then if j = 9 then 1 else 0
    else 0
  else if k = 1 then
    if i = 0 then
      if j = 1 then φ 3 else if j = 2 then 1 else 0
    else if i = 1 then
      if j = 2 then degFiveB23 φ
      else if j = 4 then φ 1
      else if j = 6 then φ 5
      else if j = 8 then degFiveB29 φ
      else 0
    else if i = 2 then
      if j = 7 then φ 14 else if j = 8 then degFiveB39 φ else 0
    else if i = 3 then if j = 7 then 1 else 0
    else if i = 5 then
      if j = 7 then degFiveB68 φ
      else if j = 8 then degFiveB69 φ
      else if j = 9 then 1
      else 0
    else if i = 6 then if j = 8 then 1 else 0
    else 0
  else
    if i = 0 then
      if j = 1 then φ 7 else if j = 4 then 1 else 0
    else if i = 1 then
      if j = 2 then degFiveC23 φ else if j = 9 then 1 else 0
    else if i = 2 then if j = 7 then φ 2 else 0
    else if i = 3 then if j = 8 then 1 else 0
    else if i = 5 then
      if j = 6 then 1 else if j = 8 then -φ 9 else 0
    else if i = 7 then if j = 8 then -φ 10 else 0
    else 0

/-- The three `10 × 10` alternating matrices forming the linear Pfaffian representation of a
generic degree-5 ternary polynomial with coefficients `φ : Fin 21 → S`. -/
def degFiveMatrices (φ : Fin 21 → S) : Fin 3 → Matrix (Fin (2 * 5)) (Fin (2 * 5)) S :=
  fun k ↦ skewOfUpper (degFiveUpper φ k)

/-- Definitional unfolding of `degFiveMatrices`. -/
theorem degFiveMatrices_def (φ : Fin 21 → S) (k : Fin 3) :
    degFiveMatrices φ k = skewOfUpper (degFiveUpper φ k) :=
  rfl

/-- Every matrix in `degFiveMatrices φ` is alternating. -/
theorem isAlternating_degFiveMatrices (φ : Fin 21 → S) (k : Fin 3) :
    (degFiveMatrices φ k).IsAlternating :=
  isAlternating_skewOfUpper _

/-- Entrywise evaluation of `degFiveMatrices φ` strictly above the diagonal. -/
@[simp]
theorem degFiveMatrices_apply_of_lt (φ : Fin 21 → S) (k : Fin 3) {i j : Fin (2 * 5)}
    (hij : i < j) :
    degFiveMatrices φ k i j = degFiveUpper φ k i j :=
  skewOfUpper_apply_of_lt _ hij

/-- Mapping a ring homomorphism across `degFiveMatrices`. -/
@[simp]
theorem map_degFiveMatrices {T : Type*} [CommRing T] (f : S →+* T) (φ : Fin 21 → S)
    (k : Fin 3) :
    (degFiveMatrices φ k).map f = degFiveMatrices (f ∘ φ) k := by
  rw [degFiveMatrices_def, degFiveMatrices_def, map_skewOfUpper]
  congr 1
  ext i j
  simp only [degFiveUpper, degFiveA23, degFiveA29, degFiveA39, degFiveB23, degFiveB29,
    degFiveB39, degFiveB68, degFiveB69, degFiveC23, apply_ite f, map_add, map_sub, map_mul,
    map_neg, map_pow, map_one, map_zero, map_ofNat, Function.comp_apply]

end Matrices

/-! ### 3. Pfaffian Identity for the Degree-5 Pencil -/

section PfaffianComputation

variable {S : Type*} [CommRing S]

private theorem pencil_lt (x y z : S) (φ : Fin 21 → S) {i j : Fin (2 * 5)} (hij : i < j) :
    ternaryPencil x y z (degFiveMatrices φ 0) (degFiveMatrices φ 1) (degFiveMatrices φ 2) i j =
      x * degFiveUpper φ 0 i j + y * degFiveUpper φ 1 i j + z * degFiveUpper φ 2 i j := by
  rw [ternaryPencil_apply, degFiveMatrices_apply_of_lt _ _ hij,
    degFiveMatrices_apply_of_lt _ _ hij, degFiveMatrices_apply_of_lt _ _ hij]

private theorem sub4_4569 (x y z : S) (φ : Fin 21 → S) :
    ((ternaryPencil x y z (degFiveMatrices φ 0) (degFiveMatrices φ 1)
        (degFiveMatrices φ 2)).submatrix (vec4 4 5 6 9)
        (vec4 4 5 6 9)).pfaffian = 0 := by
  rw [pfaffian_submatrix_fin4]
  simp only [vec4_zero, vec4_one, vec4_two, vec4_three,
    pencil_lt x y z φ (by decide : (4 : Fin 10) < 6),
    pencil_lt x y z φ (by decide : (4 : Fin 10) < 9),
    pencil_lt x y z φ (by decide : (6 : Fin 10) < 9)]
  simp [degFiveUpper]

private theorem sub6_456789 (x y z : S) (φ : Fin 21 → S) :
    ((ternaryPencil x y z (degFiveMatrices φ 0) (degFiveMatrices φ 1)
        (degFiveMatrices φ 2)).submatrix (vec6 4 5 6 7 8 9)
        (vec6 4 5 6 7 8 9)).pfaffian = x ^ 3 := by
  rw [pfaffian_submatrix_fin6]
  simp only [vec6_zero, vec6_one, vec6_two, vec6_three,
    vec6_four, vec6_five,
    pencil_lt x y z φ (by decide : (4 : Fin 10) < 5),
    pencil_lt x y z φ (by decide : (4 : Fin 10) < 6),
    pencil_lt x y z φ (by decide : (4 : Fin 10) < 7),
    pencil_lt x y z φ (by decide : (4 : Fin 10) < 8),
    pencil_lt x y z φ (by decide : (4 : Fin 10) < 9)]
  simp only [degFiveUpper, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero, zero_mul,
    sub_zero]
  rw [pfaffian_submatrix_fin4]
  simp only [vec4_zero, vec4_one, vec4_two, vec4_three,
    pencil_lt x y z φ (by decide : (6 : Fin 10) < 7),
    pencil_lt x y z φ (by decide : (6 : Fin 10) < 8),
    pencil_lt x y z φ (by decide : (6 : Fin 10) < 9),
    pencil_lt x y z φ (by decide : (7 : Fin 10) < 9),
    pencil_lt x y z φ (by decide : (8 : Fin 10) < 9)]
  simp only [degFiveUpper, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero, zero_mul,
    sub_zero]
  ring

private theorem pencil_3_4 (x y z : S) (φ : Fin 21 → S) :
    ternaryPencil x y z (degFiveMatrices φ 0) (degFiveMatrices φ 1)
      (degFiveMatrices φ 2) 3 4 = 0 := by
  rw [pencil_lt x y z φ (by decide : (3 : Fin 10) < 4)]; simp [degFiveUpper]

private theorem pencil_3_5 (x y z : S) (φ : Fin 21 → S) :
    ternaryPencil x y z (degFiveMatrices φ 0) (degFiveMatrices φ 1)
      (degFiveMatrices φ 2) 3 5 = 0 := by
  rw [pencil_lt x y z φ (by decide : (3 : Fin 10) < 5)]; simp [degFiveUpper]

private theorem pencil_3_6 (x y z : S) (φ : Fin 21 → S) :
    ternaryPencil x y z (degFiveMatrices φ 0) (degFiveMatrices φ 1)
      (degFiveMatrices φ 2) 3 6 = 0 := by
  rw [pencil_lt x y z φ (by decide : (3 : Fin 10) < 6)]; simp [degFiveUpper]

private theorem pencil_3_7 (x y z : S) (φ : Fin 21 → S) :
    ternaryPencil x y z (degFiveMatrices φ 0) (degFiveMatrices φ 1)
      (degFiveMatrices φ 2) 3 7 = y := by
  rw [pencil_lt x y z φ (by decide : (3 : Fin 10) < 7)]; simp [degFiveUpper]

private theorem pencil_3_8 (x y z : S) (φ : Fin 21 → S) :
    ternaryPencil x y z (degFiveMatrices φ 0) (degFiveMatrices φ 1)
      (degFiveMatrices φ 2) 3 8 = z := by
  rw [pencil_lt x y z φ (by decide : (3 : Fin 10) < 8)]; simp [degFiveUpper]

private theorem pencil_3_9 (x y z : S) (φ : Fin 21 → S) :
    ternaryPencil x y z (degFiveMatrices φ 0) (degFiveMatrices φ 1)
      (degFiveMatrices φ 2) 3 9 = 0 := by
  rw [pencil_lt x y z φ (by decide : (3 : Fin 10) < 9)]; simp [degFiveUpper]

private theorem sub6_345689 (x y z : S) (φ : Fin 21 → S) :
    ((ternaryPencil x y z (degFiveMatrices φ 0) (degFiveMatrices φ 1)
        (degFiveMatrices φ 2)).submatrix (vec6 3 4 5 6 8 9)
        (vec6 3 4 5 6 8 9)).pfaffian = 0 := by
  rw [pfaffian_submatrix_fin6]
  simp only [vec6_zero, vec6_one, vec6_two, vec6_three,
    vec6_four, vec6_five, pencil_3_4, pencil_3_5, pencil_3_6, pencil_3_9,
    sub4_4569, mul_zero, zero_mul, add_zero, sub_self]

private theorem sub6_345679 (x y z : S) (φ : Fin 21 → S) :
    ((ternaryPencil x y z (degFiveMatrices φ 0) (degFiveMatrices φ 1)
        (degFiveMatrices φ 2)).submatrix (vec6 3 4 5 6 7 9)
        (vec6 3 4 5 6 7 9)).pfaffian = 0 := by
  rw [pfaffian_submatrix_fin6]
  simp only [vec6_zero, vec6_one, vec6_two, vec6_three,
    vec6_four, vec6_five, pencil_3_4, pencil_3_5, pencil_3_6, pencil_3_9,
    sub4_4569, mul_zero, zero_mul, add_zero, sub_self]

private theorem sub6_356789 (x y z : S) (φ : Fin 21 → S) :
    ((ternaryPencil x y z (degFiveMatrices φ 0) (degFiveMatrices φ 1)
        (degFiveMatrices φ 2)).submatrix (vec6 3 5 6 7 8 9)
        (vec6 3 5 6 7 8 9)).pfaffian = y ^ 3 := by
  rw [pfaffian_submatrix_fin6]
  simp only [vec6_zero, vec6_one, vec6_two, vec6_three,
    vec6_four, vec6_five, pencil_3_5, pencil_3_6, pencil_3_7, pencil_3_8,
    pencil_3_9, zero_mul, add_zero, pfaffian_submatrix_fin4, vec4_zero,
    vec4_one, vec4_two, vec4_three]
  simp only [pencil_lt x y z φ (by decide : (5 : Fin 10) < 6),
    pencil_lt x y z φ (by decide : (5 : Fin 10) < 9),
    pencil_lt x y z φ (by decide : (6 : Fin 10) < 7),
    pencil_lt x y z φ (by decide : (6 : Fin 10) < 8),
    pencil_lt x y z φ (by decide : (6 : Fin 10) < 9),
    pencil_lt x y z φ (by decide : (7 : Fin 10) < 9),
    pencil_lt x y z φ (by decide : (8 : Fin 10) < 9)]
  simp only [degFiveUpper, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add]
  ring

private theorem sub6_345789 (x y z : S) (φ : Fin 21 → S) :
    ((ternaryPencil x y z (degFiveMatrices φ 0) (degFiveMatrices φ 1)
        (degFiveMatrices φ 2)).submatrix (vec6 3 4 5 7 8 9)
        (vec6 3 4 5 7 8 9)).pfaffian = x ^ 2 * y := by
  rw [pfaffian_submatrix_fin6]
  simp only [vec6_zero, vec6_one, vec6_two, vec6_three,
    vec6_four, vec6_five, pencil_3_4, pencil_3_5, pencil_3_7, pencil_3_8,
    pencil_3_9, zero_mul, sub_zero, add_zero, pfaffian_submatrix_fin4, vec4_zero,
    vec4_one, vec4_two, vec4_three]
  simp only [pencil_lt x y z φ (by decide : (4 : Fin 10) < 5),
    pencil_lt x y z φ (by decide : (4 : Fin 10) < 7),
    pencil_lt x y z φ (by decide : (4 : Fin 10) < 8),
    pencil_lt x y z φ (by decide : (4 : Fin 10) < 9),
    pencil_lt x y z φ (by decide : (7 : Fin 10) < 9),
    pencil_lt x y z φ (by decide : (8 : Fin 10) < 9)]
  simp only [degFiveUpper, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero, zero_mul,
    sub_zero]
  ring

private theorem sub6_345678 (x y z : S) (φ : Fin 21 → S) :
    ((ternaryPencil x y z (degFiveMatrices φ 0) (degFiveMatrices φ 1)
        (degFiveMatrices φ 2)).submatrix (vec6 3 4 5 6 7 8)
        (vec6 3 4 5 6 7 8)).pfaffian = x ^ 2 * z - x * y ^ 2 := by
  rw [pfaffian_submatrix_fin6]
  simp only [vec6_zero, vec6_one, vec6_two, vec6_three,
    vec6_four, vec6_five, pencil_3_4, pencil_3_5, pencil_3_6, pencil_3_7,
    pencil_3_8, zero_mul, sub_zero, add_zero, pfaffian_submatrix_fin4, vec4_zero,
    vec4_one, vec4_two, vec4_three]
  simp only [pencil_lt x y z φ (by decide : (4 : Fin 10) < 5),
    pencil_lt x y z φ (by decide : (4 : Fin 10) < 6),
    pencil_lt x y z φ (by decide : (4 : Fin 10) < 7),
    pencil_lt x y z φ (by decide : (4 : Fin 10) < 8),
    pencil_lt x y z φ (by decide : (6 : Fin 10) < 7),
    pencil_lt x y z φ (by decide : (6 : Fin 10) < 8)]
  simp only [degFiveUpper, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero, zero_mul,
    sub_zero]
  ring

private theorem pencil_2_3 (x y z : S) (φ : Fin 21 → S) :
    ternaryPencil x y z (degFiveMatrices φ 0) (degFiveMatrices φ 1)
      (degFiveMatrices φ 2) 2 3 = x := by
  rw [pencil_lt x y z φ (by decide : (2 : Fin 10) < 3)]; simp [degFiveUpper]

private theorem pencil_2_5 (x y z : S) (φ : Fin 21 → S) :
    ternaryPencil x y z (degFiveMatrices φ 0) (degFiveMatrices φ 1)
      (degFiveMatrices φ 2) 2 5 = 0 := by
  rw [pencil_lt x y z φ (by decide : (2 : Fin 10) < 5)]; simp [degFiveUpper]

private theorem pencil_2_6 (x y z : S) (φ : Fin 21 → S) :
    ternaryPencil x y z (degFiveMatrices φ 0) (degFiveMatrices φ 1)
      (degFiveMatrices φ 2) 2 6 = 0 := by
  rw [pencil_lt x y z φ (by decide : (2 : Fin 10) < 6)]; simp [degFiveUpper]

private theorem pencil_2_7 (x y z : S) (φ : Fin 21 → S) :
    ternaryPencil x y z (degFiveMatrices φ 0) (degFiveMatrices φ 1)
      (degFiveMatrices φ 2) 2 7 = y * φ 14 + z * φ 2 := by
  rw [pencil_lt x y z φ (by decide : (2 : Fin 10) < 7)]; simp [degFiveUpper]

private theorem pencil_2_8 (x y z : S) (φ : Fin 21 → S) :
    ternaryPencil x y z (degFiveMatrices φ 0) (degFiveMatrices φ 1)
      (degFiveMatrices φ 2) 2 8 = x * degFiveA39 φ + y * degFiveB39 φ := by
  rw [pencil_lt x y z φ (by decide : (2 : Fin 10) < 8)]; simp [degFiveUpper]

private theorem pencil_2_9 (x y z : S) (φ : Fin 21 → S) :
    ternaryPencil x y z (degFiveMatrices φ 0) (degFiveMatrices φ 1)
      (degFiveMatrices φ 2) 2 9 = 0 := by
  rw [pencil_lt x y z φ (by decide : (2 : Fin 10) < 9)]; simp [degFiveUpper]

private theorem sub6_235789 (x y z : S) (φ : Fin 21 → S) :
    ((ternaryPencil x y z (degFiveMatrices φ 0) (degFiveMatrices φ 1)
        (degFiveMatrices φ 2)).submatrix (vec6 2 3 5 7 8 9)
        (vec6 2 3 5 7 8 9)).pfaffian =
      -y * z ^ 2 * φ 2 - y ^ 2 * z * φ 14 - y ^ 3 * φ 13 - y ^ 3 * φ 2 * φ 5
        - x * y * z * φ 10 - x * y ^ 2 * φ 17 - x * y ^ 2 * φ 2 * φ 4 + x ^ 2 * y * φ 20
        + x ^ 2 * y * φ 5 * φ 10 + x ^ 2 * y * φ 4 * φ 14 := by
  rw [pfaffian_submatrix_fin6]
  simp only [vec6_zero, vec6_one, vec6_two, vec6_three,
    vec6_four, vec6_five, pencil_2_3, pencil_2_5, pencil_2_7, pencil_2_8,
    pencil_2_9, zero_mul, add_zero, pfaffian_submatrix_fin4, vec4_zero,
    vec4_one, vec4_two, vec4_three, pencil_3_5, pencil_3_7, pencil_3_8,
    pencil_3_9]
  simp only [pencil_lt x y z φ (by decide : (5 : Fin 10) < 7),
    pencil_lt x y z φ (by decide : (5 : Fin 10) < 8),
    pencil_lt x y z φ (by decide : (5 : Fin 10) < 9),
    pencil_lt x y z φ (by decide : (7 : Fin 10) < 8),
    pencil_lt x y z φ (by decide : (7 : Fin 10) < 9),
    pencil_lt x y z φ (by decide : (8 : Fin 10) < 9)]
  simp only [degFiveUpper, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add,
    degFiveA39, degFiveB39, degFiveB68, degFiveB69]
  ring

private theorem sub6_235689 (x y z : S) (φ : Fin 21 → S) :
    ((ternaryPencil x y z (degFiveMatrices φ 0) (degFiveMatrices φ 1)
        (degFiveMatrices φ 2)).submatrix (vec6 2 3 5 6 8 9)
        (vec6 2 3 5 6 8 9)).pfaffian = x * y ^ 2 + x ^ 2 * z := by
  rw [pfaffian_submatrix_fin6]
  simp only [vec6_zero, vec6_one, vec6_two, vec6_three,
    vec6_four, vec6_five, pencil_2_3, pencil_2_5, pencil_2_6, pencil_2_9,
    zero_mul, add_zero, sub_zero, pfaffian_submatrix_fin4, vec4_zero,
    vec4_one, vec4_two, vec4_three, pencil_3_5, pencil_3_6, pencil_3_9]
  simp only [pencil_lt x y z φ (by decide : (5 : Fin 10) < 6),
    pencil_lt x y z φ (by decide : (5 : Fin 10) < 9),
    pencil_lt x y z φ (by decide : (6 : Fin 10) < 8),
    pencil_lt x y z φ (by decide : (6 : Fin 10) < 9),
    pencil_lt x y z φ (by decide : (8 : Fin 10) < 9)]
  simp only [degFiveUpper, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add]
  ring

private theorem sub6_235679 (x y z : S) (φ : Fin 21 → S) :
    ((ternaryPencil x y z (degFiveMatrices φ 0) (degFiveMatrices φ 1)
        (degFiveMatrices φ 2)).submatrix (vec6 2 3 5 6 7 9)
        (vec6 2 3 5 6 7 9)).pfaffian = x ^ 2 * y := by
  rw [pfaffian_submatrix_fin6]
  simp only [vec6_zero, vec6_one, vec6_two, vec6_three,
    vec6_four, vec6_five, pencil_2_3, pencil_2_5, pencil_2_6, pencil_2_9,
    zero_mul, add_zero, sub_zero, pfaffian_submatrix_fin4, vec4_zero,
    vec4_one, vec4_two, vec4_three, pencil_3_5, pencil_3_6, pencil_3_9]
  simp only [pencil_lt x y z φ (by decide : (5 : Fin 10) < 6),
    pencil_lt x y z φ (by decide : (5 : Fin 10) < 9),
    pencil_lt x y z φ (by decide : (6 : Fin 10) < 7),
    pencil_lt x y z φ (by decide : (6 : Fin 10) < 9),
    pencil_lt x y z φ (by decide : (7 : Fin 10) < 9)]
  simp only [degFiveUpper, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add]
  ring

private theorem sub6_235678 (x y z : S) (φ : Fin 21 → S) :
    ((ternaryPencil x y z (degFiveMatrices φ 0) (degFiveMatrices φ 1)
        (degFiveMatrices φ 2)).submatrix (vec6 2 3 5 6 7 8)
        (vec6 2 3 5 6 7 8)).pfaffian =
      -z ^ 3 * φ 2 - y * z ^ 2 * φ 14 - y ^ 2 * z * φ 13 - y ^ 2 * z * φ 2 * φ 5
        - x * z ^ 2 * φ 10 - x * y * z * φ 17 - x * y * z * φ 2 * φ 4 - x * y ^ 2 * φ 20
        - x * y ^ 2 * φ 5 * φ 10 - x * y ^ 2 * φ 4 * φ 14 - x ^ 2 * z * φ 9 - x ^ 2 * y
        - x ^ 2 * y * φ 19 - x ^ 2 * y * φ 4 * φ 10 := by
  rw [pfaffian_submatrix_fin6]
  simp only [vec6_zero, vec6_one, vec6_two, vec6_three,
    vec6_four, vec6_five, pencil_2_3, pencil_2_5, pencil_2_6, pencil_2_7,
    pencil_2_8, zero_mul, sub_zero, add_zero, pfaffian_submatrix_fin4, vec4_zero,
    vec4_one, vec4_two, vec4_three, pencil_3_5, pencil_3_6, pencil_3_7,
    pencil_3_8]
  simp only [pencil_lt x y z φ (by decide : (5 : Fin 10) < 6),
    pencil_lt x y z φ (by decide : (5 : Fin 10) < 7),
    pencil_lt x y z φ (by decide : (5 : Fin 10) < 8),
    pencil_lt x y z φ (by decide : (6 : Fin 10) < 7),
    pencil_lt x y z φ (by decide : (6 : Fin 10) < 8),
    pencil_lt x y z φ (by decide : (7 : Fin 10) < 8)]
  simp only [degFiveUpper, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add,
    degFiveA39, degFiveB39, degFiveB68, degFiveB69]
  ring

private theorem pfaffian_sub23456789 (x y z : S) (φ : Fin 21 → S) :
    ((ternaryPencil x y z (degFiveMatrices φ 0) (degFiveMatrices φ 1)
        (degFiveMatrices φ 2)).submatrix (vec8 2 3 4 5 6 7 8 9)
        (vec8 2 3 4 5 6 7 8 9)).pfaffian = x ^ 4 := by
  rw [pfaffian_submatrix_fin8]
  simp only [vec8_zero, vec8_one, vec8_two, vec8_three,
    vec8_four, vec8_five, vec8_six, vec8_seven,
    pencil_lt x y z φ (by decide : (2 : Fin 10) < 3),
    pencil_lt x y z φ (by decide : (2 : Fin 10) < 4),
    pencil_lt x y z φ (by decide : (2 : Fin 10) < 5),
    pencil_lt x y z φ (by decide : (2 : Fin 10) < 6),
    pencil_lt x y z φ (by decide : (2 : Fin 10) < 9)]
  simp only [degFiveUpper, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero, zero_mul,
    sub_zero, sub6_456789, sub6_345689, sub6_345679]
  ring

private theorem pfaffian_sub13456789 (x y z : S) (φ : Fin 21 → S) :
    ((ternaryPencil x y z (degFiveMatrices φ 0) (degFiveMatrices φ 1)
        (degFiveMatrices φ 2)).submatrix (vec8 1 3 4 5 6 7 8 9)
        (vec8 1 3 4 5 6 7 8 9)).pfaffian =
      -y ^ 4 * φ 1 - x * y ^ 2 * z - x * y ^ 3 * φ 6 + x ^ 2 * z ^ 2
        - x ^ 2 * y ^ 2 * φ 5 - x ^ 3 * y * φ 4 := by
  rw [pfaffian_submatrix_fin8]
  simp only [vec8_zero, vec8_one, vec8_two, vec8_three,
    vec8_four, vec8_five, vec8_six, vec8_seven,
    pencil_lt x y z φ (by decide : (1 : Fin 10) < 3),
    pencil_lt x y z φ (by decide : (1 : Fin 10) < 4),
    pencil_lt x y z φ (by decide : (1 : Fin 10) < 5),
    pencil_lt x y z φ (by decide : (1 : Fin 10) < 6),
    pencil_lt x y z φ (by decide : (1 : Fin 10) < 9)]
  simp only [degFiveUpper, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero, zero_mul,
    sub_zero, sub6_356789, sub6_345789, sub6_345689, sub6_345679, sub6_345678]
  ring

private theorem pfaffian_sub12356789 (x y z : S) (φ : Fin 21 → S) :
    ((ternaryPencil x y z (degFiveMatrices φ 0) (degFiveMatrices φ 1)
        (degFiveMatrices φ 2)).submatrix (vec8 1 2 3 5 6 7 8 9)
        (vec8 1 2 3 5 6 7 8 9)).pfaffian =
      -z ^ 4 * φ 2 - y * z ^ 3 * φ 14 - y ^ 2 * z ^ 2 * φ 13 - y ^ 3 * z * φ 12
        - y ^ 4 * φ 11 - x * z ^ 3 * φ 10 - x * y * z ^ 2 * φ 17 - x * y ^ 2 * z * φ 20
        + x * y ^ 3 - x * y ^ 3 * φ 16 - x ^ 2 * z ^ 2 * φ 9 - x ^ 2 * y * z
        - x ^ 2 * y * z * φ 19 - x ^ 2 * y ^ 2 * φ 18 - x ^ 3 * z * φ 8 - x ^ 3 * y * φ 15 := by
  rw [pfaffian_submatrix_fin8]
  simp only [vec8_zero, vec8_one, vec8_two, vec8_three,
    vec8_four, vec8_five, vec8_six, vec8_seven,
    pencil_lt x y z φ (by decide : (1 : Fin 10) < 2),
    pencil_lt x y z φ (by decide : (1 : Fin 10) < 3),
    pencil_lt x y z φ (by decide : (1 : Fin 10) < 5),
    pencil_lt x y z φ (by decide : (1 : Fin 10) < 6),
    pencil_lt x y z φ (by decide : (1 : Fin 10) < 7),
    pencil_lt x y z φ (by decide : (1 : Fin 10) < 8),
    pencil_lt x y z φ (by decide : (1 : Fin 10) < 9)]
  simp only [degFiveUpper, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero, zero_mul,
    sub_zero, sub6_356789, sub6_235789, sub6_235689, sub6_235679, sub6_235678,
    degFiveA23, degFiveA29, degFiveB23, degFiveB29, degFiveC23]
  ring

/-- The Pfaffian of the degree-5 linear matrix pencil evaluates to the explicit generic ternary
quintic polynomial. -/
theorem pfaffian_ternaryPencil_degFive (x y z : S) (φ : Fin 21 → S) :
    (ternaryPencil x y z (degFiveMatrices φ 0) (degFiveMatrices φ 1)
        (degFiveMatrices φ 2)).pfaffian =
      φ 0 * x ^ 5 + φ 1 * y ^ 5 + φ 2 * z ^ 5
        + φ 3 * x ^ 4 * y + φ 4 * x ^ 3 * y ^ 2 + φ 5 * x ^ 2 * y ^ 3 + φ 6 * x * y ^ 4
        + φ 7 * x ^ 4 * z + φ 8 * x ^ 3 * z ^ 2 + φ 9 * x ^ 2 * z ^ 3 + φ 10 * x * z ^ 4
        + φ 11 * y ^ 4 * z + φ 12 * y ^ 3 * z ^ 2 + φ 13 * y ^ 2 * z ^ 3 + φ 14 * y * z ^ 4
        + φ 15 * x ^ 3 * y * z + φ 16 * x * y ^ 3 * z + φ 17 * x * y * z ^ 3
        + φ 18 * x ^ 2 * y ^ 2 * z + φ 19 * x ^ 2 * y * z ^ 2 + φ 20 * x * y ^ 2 * z ^ 2 := by
  rw [pfaffian_fin10]
  simp only [pencil_lt x y z φ (by decide : (0 : Fin 10) < 1),
    pencil_lt x y z φ (by decide : (0 : Fin 10) < 2),
    pencil_lt x y z φ (by decide : (0 : Fin 10) < 3),
    pencil_lt x y z φ (by decide : (0 : Fin 10) < 4),
    pencil_lt x y z φ (by decide : (0 : Fin 10) < 5),
    pencil_lt x y z φ (by decide : (0 : Fin 10) < 6),
    pencil_lt x y z φ (by decide : (0 : Fin 10) < 7),
    pencil_lt x y z φ (by decide : (0 : Fin 10) < 8),
    pencil_lt x y z φ (by decide : (0 : Fin 10) < 9)]
  simp only [degFiveUpper, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero, zero_mul,
    sub_zero, pfaffian_sub23456789, pfaffian_sub13456789, pfaffian_sub12356789]
  ring

end PfaffianComputation

/-! ### 4. Global Representation, Non-Niceness, and Theorem 1.1 for `d = 5` -/

section GlobalAndTheorem

/-- Universal `10 × 10` linear Pfaffian representation matrices of `genericTernaryForm 5` over
`ℤ[Θ_α]`. -/
noncomputable def degFiveGlobalMatrices :
    Fin 3 → Matrix (Fin (2 * 5)) (Fin (2 * 5)) (MvPolynomial (TernaryMonom 5) ℤ) :=
  degFiveMatrices (fun k ↦ MvPolynomial.X (degFiveMonom k))

/-- Definitional unfolding of `degFiveGlobalMatrices`. -/
theorem degFiveGlobalMatrices_def :
    degFiveGlobalMatrices = degFiveMatrices (fun k ↦ MvPolynomial.X (degFiveMonom k)) :=
  rfl

private theorem sum_univ_twentyOne {M : Type*} [AddCommMonoid M] (f : Fin 21 → M) :
    ∑ k : Fin 21, f k =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 +
      f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 + f 20 := by
  iterate 20 rw [Fin.sum_univ_castSucc]
  rw [Fin.sum_univ_one]
  rfl

private theorem degFiveMonom_monomial_eq (k : Fin 21) (a b c : ℕ)
    (hk : (degFiveExponents k).1 = a ∧ (degFiveExponents k).2.1 = b ∧
      (degFiveExponents k).2.2 = c) :
    (MvPolynomial.monomial (degFiveMonom k).1 (1 : MvPolynomial (TernaryMonom 5) ℤ) :
        MvPolynomial (Fin 3) (MvPolynomial (TernaryMonom 5) ℤ)) =
      MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b * MvPolynomial.X 2 ^ c := by
  rw [degFiveMonom_val, hk.1, hk.2.1, hk.2.2, monomial_monom3_one]

/-- `degFiveGlobalMatrices` is a linear Pfaffian representation of the universal
degree-5 ternary form `genericTernaryForm 5` over `ℤ[Θ_α]`. -/
theorem isLinearPfaffianRepr_degFiveGlobalMatrices :
    IsLinearPfaffianRepr (genericTernaryForm 5) degFiveGlobalMatrices := by
  rw [isLinearPfaffianRepr_iff]
  refine ⟨fun k ↦ isAlternating_degFiveMatrices _ k, ?_⟩
  rw [linearPencil_finThree_eq_ternaryPencil, degFiveGlobalMatrices_def, map_degFiveMatrices,
    map_degFiveMatrices, map_degFiveMatrices, pfaffian_ternaryPencil_degFive,
    genericTernaryForm_eq_sum_equiv degFiveMonom, sum_univ_twentyOne]
  simp only [Function.comp_apply]
  rw [degFiveMonom_monomial_eq 0 5 0 0 ⟨rfl, rfl, rfl⟩,
    degFiveMonom_monomial_eq 1 0 5 0 ⟨rfl, rfl, rfl⟩,
    degFiveMonom_monomial_eq 2 0 0 5 ⟨rfl, rfl, rfl⟩,
    degFiveMonom_monomial_eq 3 4 1 0 ⟨rfl, rfl, rfl⟩,
    degFiveMonom_monomial_eq 4 3 2 0 ⟨rfl, rfl, rfl⟩,
    degFiveMonom_monomial_eq 5 2 3 0 ⟨rfl, rfl, rfl⟩,
    degFiveMonom_monomial_eq 6 1 4 0 ⟨rfl, rfl, rfl⟩,
    degFiveMonom_monomial_eq 7 4 0 1 ⟨rfl, rfl, rfl⟩,
    degFiveMonom_monomial_eq 8 3 0 2 ⟨rfl, rfl, rfl⟩,
    degFiveMonom_monomial_eq 9 2 0 3 ⟨rfl, rfl, rfl⟩,
    degFiveMonom_monomial_eq 10 1 0 4 ⟨rfl, rfl, rfl⟩,
    degFiveMonom_monomial_eq 11 0 4 1 ⟨rfl, rfl, rfl⟩,
    degFiveMonom_monomial_eq 12 0 3 2 ⟨rfl, rfl, rfl⟩,
    degFiveMonom_monomial_eq 13 0 2 3 ⟨rfl, rfl, rfl⟩,
    degFiveMonom_monomial_eq 14 0 1 4 ⟨rfl, rfl, rfl⟩,
    degFiveMonom_monomial_eq 15 3 1 1 ⟨rfl, rfl, rfl⟩,
    degFiveMonom_monomial_eq 16 1 3 1 ⟨rfl, rfl, rfl⟩,
    degFiveMonom_monomial_eq 17 1 1 3 ⟨rfl, rfl, rfl⟩,
    degFiveMonom_monomial_eq 18 2 2 1 ⟨rfl, rfl, rfl⟩,
    degFiveMonom_monomial_eq 19 2 1 2 ⟨rfl, rfl, rfl⟩,
    degFiveMonom_monomial_eq 20 1 2 2 ⟨rfl, rfl, rfl⟩]
  simp only [pow_zero, pow_one, mul_one, one_mul, ← mul_assoc]

/-- The explicit degree-5 global representation `degFiveGlobalMatrices` is not
*nice* (`IsNiceGlobalPfaffianRepr`). -/
theorem not_isNiceGlobalPfaffianRepr_degFive :
    ¬ IsNiceGlobalPfaffianRepr 5 degFiveGlobalMatrices := by
  classical
  intro h
  have hmem := (isNiceGlobalPfaffianRepr_iff 5 degFiveGlobalMatrices).mp h |>.2.1 0 1 2
  let e : MvPolynomial (TernaryMonom 5) ℤ := degFiveGlobalMatrices 0 1 2
  let v : TernaryMonom 5 → ℤ := fun α ↦
    if α = degFiveMonom 5 ∨ α = degFiveMonom 4 ∨ α = degFiveMonom 2 then 2 else 0
  have he_val : MvPolynomial.eval v e = -15 := by
    have h012 : e = degFiveA23 (fun k ↦ MvPolynomial.X (degFiveMonom k)) := by
      change degFiveGlobalMatrices 0 1 2 = _
      rw [degFiveGlobalMatrices_def, degFiveMatrices_apply_of_lt _ _ (by decide)]
      rfl
    have hne13 : degFiveMonom 13 ≠ degFiveMonom 5 ∧ degFiveMonom 13 ≠ degFiveMonom 4 ∧
        degFiveMonom 13 ≠ degFiveMonom 2 :=
      ⟨degFiveMonom.injective.ne (by decide), degFiveMonom.injective.ne (by decide),
        degFiveMonom.injective.ne (by decide)⟩
    have hne16 : degFiveMonom 16 ≠ degFiveMonom 5 ∧ degFiveMonom 16 ≠ degFiveMonom 4 ∧
        degFiveMonom 16 ≠ degFiveMonom 2 :=
      ⟨degFiveMonom.injective.ne (by decide), degFiveMonom.injective.ne (by decide),
        degFiveMonom.injective.ne (by decide)⟩
    have hne17 : degFiveMonom 17 ≠ degFiveMonom 5 ∧ degFiveMonom 17 ≠ degFiveMonom 4 ∧
        degFiveMonom 17 ≠ degFiveMonom 2 :=
      ⟨degFiveMonom.injective.ne (by decide), degFiveMonom.injective.ne (by decide),
        degFiveMonom.injective.ne (by decide)⟩
    rw [h012, degFiveA23]
    simp only [map_sub, map_add, map_mul, map_neg, map_ofNat, map_one, MvPolynomial.eval_X,
      v, hne13, hne16, hne17, or_self, ↓reduceIte, true_or, or_true]
    norm_num
  rcases hmem with hconst | ⟨α, hX | hnegX⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hconst
    rcases hconst with h1 | h0 | h1
    · have hv := congrArg (MvPolynomial.eval v) h1
      rw [he_val, map_neg, map_one] at hv
      omega
    · have hv := congrArg (MvPolynomial.eval v) h0
      rw [he_val, map_zero] at hv
      omega
    · have hv := congrArg (MvPolynomial.eval v) h1
      rw [he_val, map_one] at hv
      omega
  · have hv := congrArg (MvPolynomial.eval v) hX
    rw [he_val, MvPolynomial.eval_X] at hv
    dsimp only [v] at hv
    split_ifs at hv
  · have hv := congrArg (MvPolynomial.eval v) hnegX
    rw [he_val, map_neg, MvPolynomial.eval_X] at hv
    dsimp only [v] at hv
    split_ifs at hv
    omega

/-- Every homogeneous ternary polynomial of degree `5` over any commutative ring `R` admits a
linear Pfaffian `R`-representation. -/
theorem admitsLinearPfaffianRepr_of_deg_five {R : Type*} [CommRing R]
    {f : MvPolynomial (Fin 3) R} (hf : f.IsHomogeneous 5) :
    AdmitsLinearPfaffianRepr 5 f :=
  admitsLinearPfaffianRepr_of_generic isLinearPfaffianRepr_degFiveGlobalMatrices hf

end GlobalAndTheorem

end Papers.arxiv_1712_03600
